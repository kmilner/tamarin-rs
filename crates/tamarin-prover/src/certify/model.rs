//! Prepare: embed the input selected by the parser, with its flags and only
//! the active includes, as the module's spthy block.
use super::lean_string;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::Component;
use tamarin_parser::IncludedFile;

fn include_block(files: &[IncludedFile]) -> Result<String, String> {
    let mut sorted = BTreeMap::new();
    let mut required_dirs = BTreeSet::new();
    for file in files {
        let mut parts = Vec::new();
        for part in file.path.components() {
            match part {
                Component::Normal(piece) => {
                    parts.push(piece.to_str().ok_or("non-UTF8 include path")?)
                }
                Component::CurDir => (),
                Component::ParentDir if !parts.is_empty() => {
                    // Lean reads the verbatim include. Walking a/../b requires
                    // a to exist even if the snapshot contains no files in it.
                    required_dirs.insert(parts.join("/"));
                    parts.pop();
                }
                _ => {
                    return Err(format!(
                        "cannot embed include outside the input directory: {}",
                        file.path.display()
                    ))
                }
            }
        }
        let rel = parts.join("/");
        if let Some(prev) = sorted.insert(rel.clone(), &file.text)
            && prev != &file.text
        {
            return Err(format!("included file {rel} changed during parsing"));
        }
    }
    // #tamarin_sources creates the parents of the recorded files. A path
    // through an otherwise empty directory cannot be replayed verbatim.
    for path in sorted.keys() {
        for (i, _) in path.match_indices('/') {
            required_dirs.remove(&path[..i]);
        }
    }
    if let Some(dir) = required_dirs.first() {
        return Err(format!(
            "cannot embed include through {dir}/..: no included file creates directory {dir} in Lean. Use a direct relative include path"
        ));
    }
    let mut body = String::new();
    for (path, text) in sorted {
        write!(body, "\n  ({}, {})", lean_string(&path), lean_string(text)).unwrap();
    }
    let digest = format!("{:x}", Sha256::digest(body.as_bytes()));
    let dir = format!(".tamarin-sources/{}", &digest[..24]);
    Ok(format!(
        "set_option tamarin.includeDir \"{dir}\"\n#tamarin_sources \"{dir}\"{body}\n"
    ))
}

pub(super) fn embed(
    src: &str,
    flags: &[&str],
    files: &[IncludedFile],
    redundant_ku: bool,
) -> Result<String, String> {
    if src
        .lines()
        .any(|line| line.trim_start().starts_with("#end_spthy"))
    {
        return Err("input contains the reserved Lean delimiter #end_spthy".into());
    }
    let mut out = String::new();
    if !files.is_empty() {
        out.push_str("import TamarinDyLean.DSL.Sources\n");
    }
    out.push_str("\nopen Tamarin.DSL\nset_option tamarin.corpusLemmas true\n");
    if redundant_ku {
        out.push_str("set_option tamarin.certifyRedundantKU true\n");
    }
    if !flags.is_empty() {
        writeln!(
            out,
            "set_option tamarin.flags {}",
            lean_string(&flags.join(","))
        )
        .unwrap();
    }
    if !files.is_empty() {
        out.push_str(&include_block(files)?);
    }
    out.push('\n');
    out.push_str(&src.replace("\r\n", "\n"));
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out.push_str("#end_spthy\n");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn include_snapshot_preserves_directory_walks_within_the_root() {
        let file = |path: &str| IncludedFile {
            path: path.into(),
            text: "#define ACTIVE".into(),
        };
        let block = include_block(&[file("a/b/../../x"), file("a/../x"), file("a/b/y")]).unwrap();
        assert!(
            block.ends_with("\n  (\"a/b/y\", \"#define ACTIVE\")\n  (\"x\", \"#define ACTIVE\")\n")
        );
        let error = include_block(&[file("a/b/../../x"), file("a/b2/y")]).unwrap_err();
        assert!(error.contains("through a/b/.."));
        assert!(include_block(&[file("a/../../x")]).is_err());
    }
}
