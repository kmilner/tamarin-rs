//! Embed the web assets and compiled graph renderer in the executable: the
//! pinned upstream GUI with `patches/gui/series` applied.
#![allow(clippy::disallowed_macros)] // Cargo build directives.

use std::collections::{hash_map::DefaultHasher, BTreeMap};
use std::fs;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::Command;

fn collect(dir: &Path, prefix: &str, assets: &mut BTreeMap<String, PathBuf>) {
    for entry in fs::read_dir(dir).expect("read GUI asset directory") {
        let path = entry.expect("read GUI asset").path();
        let name = path
            .file_name()
            .unwrap()
            .to_str()
            .expect("UTF-8 asset name");
        let key = format!("{prefix}{name}");
        if path.is_dir() {
            collect(&path, &format!("{key}/"), assets);
        } else {
            assets.insert(key, path);
        }
    }
}

fn main() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    // The shared build dependency has initialized missing upstream sources
    // before this script or tamarin-term/theory can embed them.
    let upstream = Path::new(tamarin_build::UPSTREAM_DIR);
    let out = PathBuf::from(std::env::var_os("OUT_DIR").expect("OUT_DIR"));
    let script = root.join("scripts/build_gui.sh");
    // The build copies its sources with gui_sources.sh, which applies the
    // patches in patches/gui to the copy. Cargo scans a watched directory
    // recursively.
    for input in [
        script.clone(),
        root.join("scripts/gui_sources.sh"),
        root.join("patches/gui"),
        upstream.join("data"),
    ] {
        println!("cargo:rerun-if-changed={}", input.display());
    }
    for input in [
        "src",
        "package.json",
        "package-lock.json",
        "tsconfig.json",
        "vite.config.js",
    ] {
        println!(
            "cargo:rerun-if-changed={}",
            upstream.join("frontend").join(input).display()
        );
    }
    // Keep generated files inside Cargo's output directory. Separate profiles,
    // target directories and concurrent builds must not replace each other's GUI.
    // Watch source inputs only: watching the outputs would make them trigger
    // another frontend build.
    let gui = out.join("gui");
    let status = Command::new("bash")
        .arg(&script)
        .arg(&gui)
        .status()
        .expect("Could not run the GUI build; install Bash, Node.js and npm");
    assert!(
        status.success(),
        "GUI build failed ({status}); see the npm output above"
    );
    let dist = gui.join("frontend/dist");
    for name in [
        "intdot-graph.es.js",
        "intdot-staticgraph.es.js",
        "intdot-dynamicgraph.es.js",
        "intdot-style.css",
    ] {
        assert!(
            fs::metadata(dist.join(name)).is_ok_and(|metadata| metadata.len() > 0),
            "GUI build did not produce {name}"
        );
    }
    let mut assets = BTreeMap::new();
    collect(&gui.join("data"), "", &mut assets);
    let mut frontend = BTreeMap::new();
    collect(&dist, "", &mut frontend);
    for (name, path) in frontend {
        let prefix = if name.ends_with(".css") { "css" } else { "js" };
        assets.insert(format!("{prefix}/{name}"), path);
    }

    // Include the same upstream corrections as the on-disk override routes.
    let name = "js/tamarin-prover-ui.js";
    let patch = "src/handlers/cancel_request.js";
    println!("cargo:rerun-if-changed={patch}");
    let patch = fs::read(patch).expect("UI patch");
    let asset = assets.get_mut(name).expect("UI asset");
    let mut bytes = fs::read(&asset).expect("read UI asset");
    if !bytes.ends_with(&patch) {
        bytes.extend_from_slice(&patch);
    }
    *asset = out.join(Path::new(name).file_name().unwrap());
    fs::write(&asset, bytes).expect("write patched UI asset");

    let mut generated = String::from("const EMBEDDED_ASSETS: &[(&str, &[u8], &str)] = &[\n");
    for (name, path) in assets {
        let bytes = fs::read(&path).expect("read asset");
        let mut hash = DefaultHasher::new();
        bytes.hash(&mut hash);
        let etag = format!("\"{:016x}\"", hash.finish());
        generated.push_str(&format!(
            "({name:?}, include_bytes!({path:?}), {etag:?}),\n"
        ));
    }
    generated.push_str("];\n");
    fs::write(out.join("gui_assets.rs"), generated).expect("write asset table");
}
