// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Port of HS `Main.Mode.Batch.run` and the CLI's other modes. Batch mode
//! loads each file through the shared `theory_loader` pipeline and then
//! prints the open theory (`--parse-only`, `-m`), the precomputation summary
//! (`--precompute-only`) or the proved closed theory (`prettyClosedTheory`)
//! with the `summary of summaries`.

// Sanctioned stdout path: this is the batch-mode CLI output module — it emits
// the analyzed-theory document and progress lines to stdout by design (the
// byte-parity surface itself).  `println!`/`print!` are the intended output
// mechanism here, so the `disallowed_macros` convention freeze is allowed for
// this file.  (Library crates stay guarded; only the binary's output paths and
// examples carry this allow.)
#![allow(clippy::disallowed_macros)]

use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use tamarin_term::maude_proc::MaudeHandle;
use tamarin_theory::constraint::solver::search::{ProofNode, ProofStatus};
use tamarin_theory::constraint::system::System;
use tamarin_theory::module::ModuleType;

use tamarin_server::theory_loader::{
    close_theory_with_source, lemma_matches, load_theory, translate_and_check_theory,
    ClosedTheoryLoad, LoadError, TheoryLoadOptions, TranslateModule,
};

use crate::cli::{Args, Subcommand};

#[derive(Debug, PartialEq, Eq)]
pub enum RunError {
    /// An ordinary CLI/runtime error, rendered with the port's `error:` prefix.
    Regular(String),
    /// An exception which escapes to Haskell's top-level runtime handler.
    GhcException(String),
    /// A fatal wellformedness report, printed on stdout by Batch.handleError.
    UnsupportedInput {
        in_file: String,
        report: tamarin_theory::wellformedness::WfReport,
    },
    /// HS `WarningError` under `--quit-on-warning`, printed by
    /// [`print_quit_on_warning`].
    Warning(tamarin_theory::wellformedness::WfReport),
}

impl std::fmt::Display for RunError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Regular(message) | Self::GhcException(message) => f.write_str(message),
            Self::UnsupportedInput { in_file, report } => write!(
                f,
                "unsupported rule semantics in {in_file}:\n{}",
                tamarin_theory::pretty_theory::render_console_wf_error_report(report)
            ),
            Self::Warning(report) => f.write_str(
                &tamarin_theory::pretty_theory::render_wf_error_report(report),
            ),
        }
    }
}

impl std::error::Error for RunError {}

impl RunError {
    /// The batch rendering of a shared-pipeline failure for `in_file`.
    fn load(error: LoadError, in_file: &str) -> Self {
        match error {
            LoadError::Exception(message) => Self::GhcException(message),
            LoadError::UnsupportedInput(report) => Self::UnsupportedInput {
                in_file: in_file.to_owned(),
                report,
            },
            LoadError::Warning(report) => Self::Warning(report),
            LoadError::Other(message) => Self::Regular(message),
        }
    }
}

fn warning_report(report: &tamarin_theory::wellformedness::WfReport) -> String {
    let details = tamarin_theory::pretty_theory::render_wf_error_report(report);
    format!(
        "\nWARNING: the following wellformedness checks failed!\n\n{}\n",
        details.trim_end_matches('\n')
    )
}

/// Batch.hs `handleError (WarningError report)`: the report block on stdout,
/// then `die`.
pub fn print_quit_on_warning(report: &tamarin_theory::wellformedness::WfReport) {
    println!("{}", warning_report(report));
    eprintln!("quit-on-warning mode selected - aborting on wellformedness errors.");
}

/// Batch.hs `handleError (UnsupportedInputError report)`: the report goes to
/// stdout; only the abort message goes to stderr. No theory or summary follows.
pub fn print_unsupported_input(in_file: &str, report: &tamarin_theory::wellformedness::WfReport) {
    let report = tamarin_theory::pretty_theory::render_console_wf_error_report(report);
    println!(
        "\nERROR: unsupported rule semantics in {in_file}:\n\n{}\n",
        report.trim_end_matches('\n')
    );
    eprintln!("Unsupported rule semantics - aborting before proof search.");
}

/// Classified as the loader classifies it; no proof error becomes a report.
impl From<tamarin_theory::prove::ProveError> for RunError {
    fn from(error: tamarin_theory::prove::ProveError) -> Self {
        match LoadError::from(error) {
            LoadError::Exception(message) => Self::GhcException(message),
            LoadError::Other(message) => Self::Regular(message),
            LoadError::UnsupportedInput(_) | LoadError::Warning(_) => {
                unreachable!("a proof error is never a wellformedness report")
            }
        }
    }
}

impl From<tamarin_theory::tools::rule_variants::VariantsError> for RunError {
    fn from(error: tamarin_theory::tools::rule_variants::VariantsError) -> Self {
        Self::Regular(error.to_string())
    }
}

/// HS `showProofStatus` (Theory/Proof.hs). An all-traces lemma is the
/// `ExistsNoTrace` system quantifier, an exists-trace lemma `ExistsSomeTrace`.
pub(crate) fn show_proof_status(exists_trace: bool, status: ProofStatus) -> &'static str {
    match (exists_trace, status) {
        (false, ProofStatus::TraceFound) => "falsified - found trace",
        (false, ProofStatus::Complete) => "verified",
        (true, ProofStatus::Complete) => "falsified - no trace found",
        (true, ProofStatus::TraceFound) => "verified",
        (_, ProofStatus::Unfinishable) => "analysis cannot be finished",
        (_, ProofStatus::Incomplete) => "analysis incomplete",
        (_, ProofStatus::Undetermined) => "analysis undetermined",
        (_, ProofStatus::Invalidated) => "proof has been invalidated",
    }
}

/// One `prettyClosedSummary` line (ClosedTheory.hs):
/// `<lemma> (<quantifier>): <showProofStatus> (<N> steps)`.
fn format_lemma_summary_line(r: &LemmaResult) -> String {
    let quantifier = if r.exists_trace {
        "exists-trace"
    } else {
        "all-traces"
    };
    format!(
        "{} ({}): {} ({} steps)",
        r.name,
        quantifier,
        show_proof_status(r.exists_trace, r.status),
        r.proof_steps
    )
}

#[derive(Debug, Clone)]
pub(crate) struct LemmaResult {
    pub name: String,
    /// HS `getProofStatus` folded over the whole proof tree.
    pub status: ProofStatus,
    /// Proof-tree node count — matches HS's "(N steps)" in
    /// `--prove` output (`foldProof proofStepSummary`, ClosedTheory.hs,
    /// summing one per ProofStep via `foldProof`, Theory/Proof.hs).
    pub proof_steps: usize,
    /// `true` for `exists-trace` lemmas, `false` for `all-traces`.
    /// Drives the trace-quantifier label in the summary.
    pub exists_trace: bool,
}

#[derive(Debug, Clone)]
pub(crate) struct FileResult {
    pub in_file: String,
    pub out_file: Option<String>,
    pub results: Vec<LemmaResult>,
    pub elapsed_ms: u128,
    /// Number of wellformedness check failures for this file.
    /// Surfaced in `summary of summaries` per HS's format.
    pub wf_count: usize,
}

/// Top-level dispatch. Reports any error as a `RunError` and returns
/// the exit code the binary should use (0 for success).
///
/// `--help` and `--version` never reach this point — clap answers them
/// inside `parse_args`' error path.
pub fn run(args: &Args) -> Result<i32, RunError> {
    match args.subcommand {
        Subcommand::Batch if args.cert.is_some() => {
            crate::certify::check_request(args).map_err(RunError::Regular)?;
            run_batch(args)
        }
        Subcommand::Batch => run_batch(args),
        Subcommand::Interactive => run_interactive(args),
        Subcommand::Variants => run_variants(args),
        Subcommand::Test => run_test(args),
        Subcommand::InputManifest => run_input_manifest(args),
    }
}

fn run_input_manifest(args: &Args) -> Result<i32, RunError> {
    use std::collections::BTreeSet;
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;
    use tamarin_parser::ast::TheoryItem;
    use tamarin_parser::{LemmaAttr, ParseErrorKind};

    // Manifest rows are line-oriented, so raw paths cannot safely contain a
    // tab or newline. Prefix a byte-for-byte hex encoding with `x:`; the shared
    // shell reader decodes it only when a path is actually consumed. Besides
    // making the delimiters unambiguous, this avoids `Path::display()`'s lossy
    // replacement of non-UTF-8 Unix path bytes.
    let path_field = |path: &Path| {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let bytes = path.as_os_str().as_bytes();
        let mut encoded = String::with_capacity(2 + bytes.len() * 2);
        encoded.push_str("x:");
        for &byte in bytes {
            encoded.push(HEX[(byte >> 4) as usize] as char);
            encoded.push(HEX[(byte & 0x0f) as usize] as char);
        }
        encoded
    };

    let root = PathBuf::from(
        args.in_files
            .first()
            .ok_or_else(|| RunError::Regular("input-manifest requires one file".into()))?,
    );
    let source = fs::read_to_string(&root)
        .map_err(|error| RunError::Regular(format!("{}: {error}", root.display())))?;
    let flags: Vec<&str> = args.defines.iter().map(String::as_str).collect();
    let (theory, aliases) = match tamarin_parser::parse_theory_with_manifest(
        &source,
        &flags,
        root.clone(),
        args.diff,
        // The load's parse-time `duplicate rule` check, so a theory the load
        // rejects is a syntax rejection here too.
        Some(Box::new(tamarin_theory::elaborate::RuleConflicts::default())),
    ) {
        Ok(manifest) => manifest,
        Err(error) => {
            eprintln!(
                "error: {}",
                error.render_plain_with_source(&root.to_string_lossy(), &source)
            );
            // The cache harness may conservatively scan rejected syntax (3),
            // but missing/unreadable active inputs (1) must stop cache creation.
            // Keep this protocol in sync with scripts/gate_common.sh.
            return Ok(match error.kind() {
                ParseErrorKind::IncludeIo { .. } => 1,
                _ => 3,
            });
        }
    };

    let has_lemmas = theory.items.iter().any(|item| {
        matches!(
            item,
            TheoryItem::Lemma(_)
                | TheoryItem::DiffLemma(_)
                | TheoryItem::AccLemma(_)
                | TheoryItem::EquivLemma(_, _)
                | TheoryItem::DiffEquivLemma(_)
        )
    });
    println!("M\thas_lemmas\t{}", u8::from(has_lemmas));

    let mut seen_sources = BTreeSet::new();
    for alias in &aliases {
        let row = format!(
            "S\t{}\t{}",
            path_field(&alias.physical),
            alias.staged.as_deref().map_or_else(String::new, path_field)
        );
        if seen_sources.insert(row.clone()) {
            println!("{row}");
        }
    }

    let mut oracle_rows = BTreeSet::new();
    let mut add_heuristic = |raw: &str, source_file: Option<&str>| {
        let source_file = source_file.unwrap_or_else(|| root.to_str().unwrap_or_default());
        for oracle in tamarin_theory::prove::oracle_paths_for_heuristic(raw, source_file, None) {
            let oracle = PathBuf::from(oracle);
            if !oracle.is_file() {
                continue;
            }
            let source_aliases = aliases
                .iter()
                .filter(|alias| alias.physical == Path::new(source_file));
            for alias in source_aliases {
                let staged = staged_oracle_path(alias, &oracle);
                oracle_rows.insert(format!(
                    "O\t{}\t{}",
                    path_field(&oracle),
                    staged.as_deref().map_or_else(String::new, path_field)
                ));
            }
        }
    };
    if args.heuristic.is_none() {
        for item in &theory.items {
            match item {
                TheoryItem::Heuristic { raw, source_file } => {
                    add_heuristic(raw, source_file.as_deref())
                }
                TheoryItem::Lemma(lemma) => {
                    for attr in &lemma.attributes {
                        if let LemmaAttr::Heuristic(raw) = attr {
                            add_heuristic(raw, lemma.source_file.as_deref());
                        }
                    }
                }
                TheoryItem::DiffLemma(lemma) => {
                    for attr in &lemma.attributes {
                        if let LemmaAttr::Heuristic(raw) = attr {
                            add_heuristic(raw, lemma.source_file.as_deref());
                        }
                    }
                }
                TheoryItem::AccLemma(lemma) => {
                    for attr in &lemma.attributes {
                        if let LemmaAttr::Heuristic(raw) = attr {
                            add_heuristic(raw, lemma.source_file.as_deref());
                        }
                    }
                }
                _ => {}
            }
        }
    }
    if let Some(raw) = args.heuristic.as_deref() {
        let root_alias = aliases.first();
        let has_oracle_override = args
            .oracle_name
            .as_deref()
            .is_some_and(|name| !name.is_empty());
        for oracle in tamarin_theory::prove::oracle_paths_for_heuristic(
            raw,
            root.to_str().unwrap_or_default(),
            args.oracle_name.as_deref(),
        ) {
            let oracle = PathBuf::from(oracle);
            if oracle.is_file() {
                let staged = if has_oracle_override {
                    None
                } else {
                    root_alias.and_then(|alias| staged_oracle_path(alias, &oracle))
                };
                oracle_rows.insert(format!(
                    "O\t{}\t{}",
                    path_field(&oracle),
                    staged.as_deref().map_or_else(String::new, path_field)
                ));
            }
        }
    }
    for row in oracle_rows {
        println!("{row}");
    }
    Ok(0)
}

fn staged_oracle_path(
    source: &tamarin_parser::InputAlias,
    oracle: &std::path::Path,
) -> Option<PathBuf> {
    let staged = source.staged.as_ref()?;
    let source_dir = source.physical.parent()?;
    let relative = oracle.strip_prefix(source_dir).ok()?;
    Some(
        staged
            .parent()
            .unwrap_or_else(|| std::path::Path::new(""))
            .join(relative),
    )
}

/// Check Maude and GraphViz availability (HS Main.Mode.Test); the Haskell
/// unification suite is not run here. Qualify batch-tamarin's required
/// `All tests successful` marker to identify which checks ran.
/// Return 0 if both tools pass, otherwise 1.
fn run_test(args: &Args) -> Result<i32, RunError> {
    println!("Self-testing the tamarin-prover installation.\n");
    println!("*** Testing the availability of the required tools ***");
    // HS `ensureMaude` (Test.hs) runs its two probes through `testProcess`,
    // so the whole maude block lands on STDERR — the `***` topic lines around
    // it are the only part of this section on stdout.  A maude that cannot be
    // started aborts the run inside the probe, so `success_maude` is `false`
    // only for a maude that ran but failed a check.
    let (success_maude, _) = ensure_maude(args, &maude_invocation_path(args));
    // Test.hs — a bare `putStrLn ""` separates the two tool blocks.
    println!();
    // HS `ensureGraphVizDot` (Test.hs) reads `dotPath`
    // (Environment.hs): the `--with-dot` value, else the bare `"dot"`.
    let dot_cmd = args.dot_path.as_deref().unwrap_or("dot");
    // HS `successGraphVizDot = isJust maybeSuccessGraphVizDot` (Test.hs):
    // a missing/unavailable `dot` is a test FAILURE, not a silent skip.
    let success_graphviz = crate::probe::ensure_graph_viz_dot(dot_cmd).is_some();
    println!("\n*** TEST SUMMARY ***");
    // HS `success = successMaude && successGraphVizDot && successTerm`
    // (Test.hs); on failure it warns and `exitFailure` (Test.hs).
    if success_maude && success_graphviz {
        println!("All tests successful (Maude/GraphViz availability checks only).");
        println!("The tamarin-prover should work as intended.\n");
        // Test.hs is `putStrLn "\n           :-) happy proving (-:\n"`, so
        // the smiley is followed by a blank line — the leading one is already
        // supplied by the line above.
        println!("           :-) happy proving (-:\n");
        Ok(0)
    } else {
        println!("\nWARNING: Some tests failed.");
        println!("The tamarin-prover might NOT WORK AS INTENDED.\n");
        Ok(1)
    }
}

/// HS `Main.Mode.Intruder.run` (Intruder.hs): dump the DH then the
/// bilinear-pairing intruder variants, and with `-O` write them to files
/// (`writeRules`).
fn run_variants(args: &Args) -> Result<i32, RunError> {
    let maude_path = maude_invocation_path(args);
    // HS runs `ensureMaude` before starting either handle; its verdict is
    // discarded.
    let _ = ensure_maude(args, &maude_path);
    let start_maude = |sig| {
        MaudeHandle::start(&maude_path, sig).map_err(|e| {
            RunError::Regular(format!(
                "failed to start maude at {:?}: {:?}",
                maude_path, e
            ))
        })
    };
    // Two separate handles, as HS: `dhIntruderRules False` on `dhMaudeSig`,
    // then `bpIntruderRules False` on `bpMaudeSig`, generated at runtime.
    // HS computes the variants purely, so a Maude failure aborts the mode.
    let generation_failed = |e: tamarin_term::maude_proc::MaudeError| {
        RunError::Regular(format!("intruder variant generation failed: {e}"))
    };
    let maude = start_maude(tamarin_term::maude_sig::dh_maude_sig())?;
    let dh_rules =
        tamarin_theory::intruder_rules::dh_intruder_rules(&maude).map_err(generation_failed)?;
    let bp_maude = start_maude(tamarin_term::maude_sig::bp_maude_sig())?;
    let bp_rules =
        tamarin_theory::intruder_rules::bp_intruder_rules(&bp_maude).map_err(generation_failed)?;
    // HS `putStrLn (dhS ++ bpS)` where each block is `renderDoc .
    // prettyIntruderVariants` (Theory/Model/Rule.hs):
    // blank-line-separated `rule (modulo AC) NAME:` rules with HughesPJ body
    // wrapping (`sep`/`fsep` at the standard width) and NO trailing newline —
    // so the DH and BP blocks abut (the DH `d_inv` body directly precedes the
    // BP `c_pmult` header with no separating newline).  `putStrLn` appends the
    // single trailing newline.
    let dh_s = tamarin_theory::pretty_formula::pretty_intruder_variants(&dh_rules);
    let bp_s = tamarin_theory::pretty_formula::pretty_intruder_variants(&bp_rules);
    print!("{}{}", dh_s, bp_s);
    println!();
    // HS `writeRules` (Intruder.hs): with `-O`/`--Output` the two blocks
    // ALSO go to `<outDir>/data/intruder_variants_{dh,bp}.spthy`
    // (`dhIntruderVariantsFile`/`bpIntruderVariantsFile`,
    // TheoryLoader.hs) — each block alone, without the newline
    // `putStrLn` gave the stdout dump.  `writeFileWithDirs` creates the `data`
    // level; a bare `-O` records `""`, which `</>` resolves against the cwd.
    if let Some(out_dir) = &args.output_dir {
        for (rel, body) in [
            ("data/intruder_variants_dh.spthy", &dh_s),
            ("data/intruder_variants_bp.spthy", &bp_s),
        ] {
            let path = PathBuf::from(out_dir).join(rel);
            if let Err(io) = write_file_with_dirs(&path.to_string_lossy(), body) {
                return Err(RunError::GhcException(io));
            }
        }
    }
    Ok(0)
}

/// Default port matches Haskell `Web.Settings.defaultPort` (3001).
const DEFAULT_INTERACTIVE_PORT: u16 = 3001;

/// Run the interactive web UI. Mirrors `Main.Mode.Interactive.run`:
/// builds a [`tamarin_server::ServerConfig`] from the CLI flags, eagerly
/// loads any positional `.spthy` files into the theory store, and serves
/// HTTP until SIGINT/SIGTERM. Returns 0 on graceful shutdown.
fn run_interactive(args: &Args) -> Result<i32, RunError> {
    use std::net::{IpAddr, Ipv4Addr, SocketAddr};

    if args.in_files.is_empty() {
        return Err(RunError::Regular(
            "no working directory specified — pass a directory of .spthy \
             files or one or more .spthy paths"
                .to_string(),
        ));
    }
    // Validate the workdir/theories before any tool probe runs (a typo'd
    // path should fail fast, not after the maude banner).
    for f in &args.in_files {
        if !std::path::Path::new(f).exists() {
            return Err(RunError::Regular(format!(
                "directory '{}' does not exist",
                f
            )));
        }
    }

    init_rayon_pool(args);

    // Haskell defaults: 3001 on 127.0.0.1.  clap has already parsed
    // `--port` as a `u16` (an unreadable value is a usage error).
    let port = args.port.unwrap_or(DEFAULT_INTERACTIVE_PORT);

    // `--interface` accepts a literal IP address. Haskell's `*4` / `*` /
    // `*6` magic strings bind to all interfaces; mirror those.
    let iface_str = args
        .interface
        .clone()
        .unwrap_or_else(|| "127.0.0.1".to_string());
    let ip: IpAddr = match iface_str.as_str() {
        "*" | "*4" => IpAddr::V4(Ipv4Addr::UNSPECIFIED),
        "*6" => IpAddr::V6(std::net::Ipv6Addr::UNSPECIFIED),
        other => other.parse::<IpAddr>().map_err(|e| {
            RunError::Regular(format!(
                "could not parse --interface={:?} as an IP address: {}\n\
                 Use --interface=\"*4\" to bind to all IPv4 interfaces.",
                other, e,
            ))
        })?,
    };
    let bind_addr = SocketAddr::new(ip, port);

    // Use the embedded GUI unless the user explicitly overrides it.
    let data_dir = args.data_dir.clone().map(PathBuf::from);
    let frontend_dist = data_dir
        .as_deref()
        .and_then(tamarin_server::handlers::static_files::frontend_dist);

    let mut cfg =
        tamarin_server::ServerConfig::new(bind_addr, data_dir, maude_invocation_path(args));
    // HS `withWebUI` closes over the CLI's `TheoryLoadOptions` for every web
    // load: startup, upload and reload (Interactive.hs). `--bound` reaches
    // nothing: every autoprove route replaces `apBound` with the URL's
    // (`getAutoProverR`'s `adapt`, Web/Handler.hs).
    cfg.load = mk_theory_load_options(args, cfg.load.maude_path.clone())?;
    // One best-effort collection after Stop completes proof cleanup.
    cfg.cancel_cleanup = Some(|| {
        // Initialize the cleanup thread's heap before collecting.
        // SAFETY: the process main heap remains valid; collection preserves live
        // allocations and attempts to purge shared arenas.
        unsafe { rustfs_mimalloc_sys::mi_heap_collect(rustfs_mimalloc_sys::mi_heap_main(), true) }
    });
    cfg.frontend_dist = frontend_dist;
    // `--with-dot` / `--with-json` — HS stores `readOutputCommand as`
    // (Environment.hs) as `WebUI.outputCmd` (Interactive.hs,
    // Web/Types.hs); the graph route then spawns `ocGraphCommand` —
    // `dot` args for `OutDot` (Web/Theory.hs), `<cmd> <img>
    // <json>` for `OutJSON` (Web/Theory.hs).  `--with-json` wins
    // when both are given, exactly as `readOutputCommand` prefers it.
    cfg.dot_path = args.dot_path.clone().unwrap_or_else(|| "dot".to_string());
    cfg.json_path = args.json_path.clone();
    cfg.image_format = match args.image_format {
        Some(crate::cli::ImageFormat::Png) => tamarin_server::ImageFormat::Png,
        Some(crate::cli::ImageFormat::Svg) | None => tamarin_server::ImageFormat::Svg,
    };

    // Positional args are theory files (Haskell uses a working
    // directory, but we accept either: a single dir arg, or one-or-more
    // .spthy paths).
    let theory_paths: Vec<PathBuf> = collect_theory_paths(&args.in_files)?;

    // HS interactive runs the tool checks BEFORE the banner
    // (Interactive.hs): `ensureMaudeAndGetVersion` prints the
    // maude block (Console.hs) and `ensureGraphVizDot` the
    // GraphViz block (Environment.hs), both on stderr.  Neither is
    // gated on any flag — `--quiet` leaves them in place (see `Args::quiet`).
    // The version data feeds HS's `__versionPrettyPrint__` argument, which
    // this port's web UI does not surface, so only the probe's stderr and its
    // abort-on-missing-maude matter here.
    let _ = ensure_maude(args, &cfg.load.maude_path);
    // HS picks the graph-tool check by `(readOutputCommand as).ocFormat`
    // (Interactive.hs): `--with-json` selects `ensureGraphCommand`
    // (Environment.hs) and the `GraphViz tool:` block does not run at
    // all; otherwise `ensureGraphVizDot` (Environment.hs) runs.  Both
    // results are discarded (`_ <-`), so an unavailable tool never aborts
    // startup.  `--with-json` also overrides `--with-dot` (Environment.hs).
    let dot_cmd = args.dot_path.as_deref().unwrap_or("dot");
    if let Some(json_cmd) = args.json_path.as_deref() {
        let _ = crate::probe::ensure_graph_command(json_cmd);
    } else {
        let _ = crate::probe::ensure_graph_viz_dot(dot_cmd);
    }

    // HS startup banner (Interactive.hs) — stdout (`putStrLn`),
    // including the "Loading the security protocol theories" line and
    // the trailing blank line (`intercalate "\n" [.., ""]` plus
    // putStrLn's newline).  HS shows `workDir </> "*.spthy"`; we accept
    // dir-or-files, so a single dir arg renders HS-style and explicit
    // file paths are listed verbatim.
    let loading_what = match &args.in_files[..] {
        [one] if std::path::Path::new(one).is_dir() => {
            format!("{}", std::path::Path::new(one).join("*.spthy").display())
        }
        files => files.join(", "),
    };
    // The banner's URL is HS `serverUrl` (Interactive.hs): the
    // INTERFACE string with the `*`/`*4`/`*6` wildcards displayed as
    // 127.0.0.1 — not the bind address, whose host would render as 0.0.0.0
    // and whose port is the `Word16` truncation.
    let display_host = match iface_str.as_str() {
        "*" | "*4" | "*6" => "127.0.0.1",
        other => other,
    };
    println!(
        "The server is starting up on port {}.\nBrowse to http://{}:{} once the server is ready.\n\nLoading the security protocol theories '{}' ...\n",
        port, display_host, port, loading_what,
    );

    // Proof work runs on `spawn_blocking` threads. The 64 MiB stacks
    // (virtual, committed on use) hold the recursive HughesPJ Doc builders
    // on fact-heavy panes, where GHC grows its stack on demand.
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .thread_stack_size(64 * 1024 * 1024)
        .build()
        .map_err(|e| RunError::Regular(format!("failed to build tokio runtime: {}", e)))?;
    match runtime.block_on(tamarin_server::serve(cfg, theory_paths)) {
        Ok(()) => Ok(0),
        // `serve` printed the report and the abort message.
        Err(e) if e.is::<tamarin_server::QuitOnWarning>() => Ok(1),
        Err(e) => Err(RunError::Regular(format!("server error: {}", e))),
    }
}

/// Expand the positional input list into a list of `.spthy` files.
/// Haskell's interactive mode takes a single working directory; we
/// accept either a directory (whose `.spthy` files we glob) or any
/// number of `.spthy` files (the path Tamarin batch mode uses).
fn collect_theory_paths(in_files: &[String]) -> Result<Vec<std::path::PathBuf>, RunError> {
    let mut out: Vec<PathBuf> = Vec::new();
    for f in in_files {
        let p = PathBuf::from(f);
        if p.is_dir() {
            let entries = std::fs::read_dir(&p).map_err(|e| {
                RunError::Regular(format!("could not read directory {}: {}", p.display(), e))
            })?;
            for e in entries.flatten() {
                let ep = e.path();
                if ep.extension().and_then(|s| s.to_str()) == Some("spthy") {
                    out.push(ep);
                }
            }
        } else {
            out.push(p);
        }
    }
    out.sort();
    Ok(out)
}

/// Map a CLI `--stop-on-trace` value to its `CutStrategy`.
fn stop_on_trace_cut(
    s: &crate::cli::StopOnTrace,
) -> tamarin_theory::constraint::solver::context::CutStrategy {
    use tamarin_theory::constraint::solver::context::CutStrategy;
    match s {
        crate::cli::StopOnTrace::Dfs => CutStrategy::Dfs,
        crate::cli::StopOnTrace::SeqDfs => CutStrategy::SeqDfs,
        crate::cli::StopOnTrace::Bfs => CutStrategy::Bfs,
        crate::cli::StopOnTrace::Sorry => CutStrategy::AfterSorry,
        crate::cli::StopOnTrace::None => CutStrategy::Nothing,
    }
}

/// HS `ensureMaude` (Console.hs) on `maude_path`, reporting the name HS
/// would: the `--with-maude` value, else the default's basename.
fn ensure_maude(args: &Args, maude_path: &str) -> (bool, String) {
    let reported: &str = if args.maude_path.is_some() {
        maude_path
    } else {
        std::path::Path::new(maude_path)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or(maude_path)
    };
    crate::probe::ensure_maude(reported, maude_path)
}

/// The maude binary this run invokes: the `--with-maude` path when given,
/// else the probed default.  HS `ensureMaude` reads the same `maudePath`
/// for both the version check and every later maude spawn (Console.hs), so the reported version is always the invoked binary's.
fn maude_invocation_path(args: &Args) -> String {
    args.maude_path.clone().unwrap_or_else(default_maude_path)
}

/// GHC's runtime report of an unguarded `openFile` failure:
/// `<path>: openFile: <reason>`. A directory is `inappropriate type (is a
/// directory)` (GHC.IO.FD); other reasons are [`io_exception_reason`].
fn open_file_error(in_file: &str, e: &std::io::Error) -> RunError {
    let reason = if e.kind() == std::io::ErrorKind::IsADirectory {
        "inappropriate type (is a directory)".to_string()
    } else {
        io_exception_reason(e)
    };
    RunError::GhcException(format!("{in_file}: openFile: {reason}"))
}

/// Report a non-UTF-8 input the way GHC's runtime does.
///
/// The file OPENED, so this failure is not `openFile`'s but the decoder's,
/// raised from `hGetContents` and naming the first byte it rejected in decimal
/// (GHC.IO.Encoding.Failure).  `valid_up_to` indexes exactly that byte — the
/// start of the offending sequence, so a truncated `c3 28` reports 195.
fn decode_error(in_file: &str, e: &std::string::FromUtf8Error) -> RunError {
    let bad = e
        .as_bytes()
        .get(e.utf8_error().valid_up_to())
        .copied()
        .unwrap_or_default();
    RunError::GhcException(format!(
        "{in_file}: hGetContents: invalid argument \
         (cannot decode byte sequence starting from {bad})"
    ))
}

/// HS `mkOutPath`'s miss — `-o=` with no `-O` — `die`s with this exact line
/// (Batch.hs) instead of falling back to stdout: the line on stderr,
/// stdout empty, exit 1.  Returns that exit code for the caller to propagate.
fn missing_output_path() -> i32 {
    eprintln!("Please specify a valid output file/directory");
    1
}

/// GHC's `show` for an `IOException` from an unguarded write:
/// `<path>: <op>: <description> (<strerror>)` (GHC.IO.Exception), where `op`
/// is `withFile`, `withBinaryFile` or `createDirectory`.
fn write_io_exception(path: &str, op: &str, e: &std::io::Error) -> String {
    format!("{path}: {op}: {}", io_exception_reason(e))
}

/// The `<description> (<strerror>)` tail of an `IOException`'s `show` — see
/// [`write_io_exception`], whose two halves this is the errno-derived one of.
/// Shared with [`open_file_error`], which prefixes the same tail with
/// its own `openFile` frame.
///
/// The errnos remain explicit because GHC's buckets differ from Rust's
/// `ErrorKind` classifications (for example EROFS and ELOOP).
fn io_exception_reason(e: &std::io::Error) -> String {
    let errno = e.raw_os_error();
    // Named constants rather than literals: ENAMETOOLONG, ELOOP and EDQUOT
    // have different numbers on Linux and the BSDs (36/40/122 against 63/62/69
    // on macOS), so a literal table silently stops matching off-Linux and the
    // reason falls back to Rust's own message instead of GHC's.  GHC resolves
    // the same names through the platform's `errno.h`.
    let ioe_type = match errno {
        Some(libc::EPERM) | Some(libc::EACCES) | Some(libc::EROFS) => Some("permission denied"),
        Some(libc::ENOENT) => Some("does not exist"),
        Some(libc::EEXIST) => Some("already exists"),
        Some(libc::ENOTDIR) | Some(libc::EISDIR) => Some("inappropriate type"),
        Some(libc::EINVAL) | Some(libc::ENAMETOOLONG) | Some(libc::ELOOP) => {
            Some("invalid argument")
        }
        Some(libc::ENOSPC) | Some(libc::EMLINK) | Some(libc::EDQUOT) => Some("resource exhausted"),
        _ => None,
    };
    let rust = e.to_string();
    match (ioe_type, errno) {
        (Some(t), Some(n)) => {
            let strerror = rust
                .strip_suffix(&format!(" (os error {n})"))
                .unwrap_or(&rust);
            format!("{t} ({strerror})")
        }
        _ => rust,
    }
}

/// HS `writeFileWithDirs` (Main/Utils.hs): create the target's parent
/// directories, then write `body` VERBATIM.  Neither step is guarded there,
/// so a failure escapes as the [`write_io_exception`] text — returned here for
/// the caller to report as a [`RunError::GhcException`].
fn write_file_with_dirs(path: &str, body: &str) -> Result<(), String> {
    if let Some(parent) = std::path::Path::new(path).parent()
        && !parent.as_os_str().is_empty()
    {
        create_dirs(parent).map_err(|(dir, e)| {
            write_io_exception(&dir.to_string_lossy(), "createDirectory", &e)
        })?;
    }
    fs::write(path, body).map_err(|e| write_io_exception(path, "withFile", &e))
}

/// `createDirectoryIfMissing True` (directory's `createDirs`): try the DEEPEST
/// directory first and walk UP only while `mkdir` reports `ENOENT`, retrying
/// each level on the way back down.  The `IOException` a failure raises names
/// the level that raised it, so that order decides which ancestor the report
/// blames: a missing chain blames the shallowest unreachable link, while an
/// `EEXIST`/`ENOTDIR` stops at the level that hit it.  `std`'s
/// `create_dir_all` walks the same levels but re-raises under the path it was
/// called with, which is why it cannot serve here.
///
/// `Err` carries that level alongside its error.
fn create_dirs(dir: &std::path::Path) -> Result<(), (std::path::PathBuf, std::io::Error)> {
    let blame = |e: std::io::Error| (dir.to_path_buf(), e);
    match create_dir_once(dir) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            // `parents` bottoms out at the first path component, whose
            // `createDir` gets no not-exist handler and reports itself.
            match dir.parent() {
                Some(p) if !p.as_os_str().is_empty() => create_dirs(p)?,
                _ => return Err(blame(e)),
            }
            create_dir_once(dir).map_err(blame)
        }
        r => r.map_err(blame),
    }
}

/// `createDir`'s own `mkdir` step: an `EEXIST` naming a path that is already a
/// directory is swallowed — `mkdir` cannot tell an existing directory from an
/// existing file, so the type is checked here — and every other outcome is the
/// caller's.  `EEXIST` is the only errno that reaches the check: Linux reports
/// an existing directory that way even when its parent denies write.
fn create_dir_once(dir: &std::path::Path) -> std::io::Result<()> {
    fs::create_dir(dir).or_else(|e| {
        if e.kind() == std::io::ErrorKind::AlreadyExists && dir.is_dir() {
            Ok(())
        } else {
            Err(e)
        }
    })
}

/// HS `traceLabelOptions` (Batch.hs): the fixed middle segment of an
/// `outputTraces` label.  Batch always feeds it `defaultGraphOptions`
/// (Graph.hs) and `defaultDotOptions` (Theory/Constraint/System/Dot.hs) — Batch.hs
/// hard-codes both, so no CLI flag (`--no-compress` included) can move it.
/// Every input is a compile-time constant, so the segment is derived once and
/// reused by every label the run emits.
fn trace_label_options() -> &'static str {
    static LABEL: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    LABEL.get_or_init(|| {
        let o = tamarin_theory::constraint::system::graph::GraphOptions::default();
        // `show graphOptions._goSimplificationLevel` — the derived `Show`, i.e.
        // the bare constructor name `SL0`..`SL3`.
        let s1 = format!("{:?}", o.simplification_level);
        let s2 = if o.show_auto_source { "AS1" } else { "AS0" };
        let s3 = if o.clustering_similar_names {
            "CL1"
        } else {
            "CL0"
        };
        let s4 = if o.abbreviate { "A1" } else { "A0" };
        let s5 = if o.compress { "C1" } else { "C0" };
        // `_doNodeStyle`: RS has no `DotOptions` type — `constraint::system::dot` renders
        // `CompactBoringNodes` unconditionally, which is `defaultDotOptions`.
        let s6 = "NB";
        format!("{}-{}-{}-{}-{}-{}", s1, s2, s3, s4, s5, s6)
    })
}

/// HS `traceOutputLabel` (Batch.hs): the digraph id (`--output-dot`)
/// and `jgLabel` (`--output-json`) of one serialised trace.
///
/// There is NO separator between the lemma name and the proof path
/// (Batch.hs is `++ lemma._lName ++ intercalate "-" proofPath`).
/// HS's single-case methods use the empty case name, so the path's first
/// element is usually `""` and a real label reads `…_<lemma>-<case1>-<case2>`.
fn trace_output_label(theory_name: &str, lemma_name: &str, path: &[String]) -> String {
    format!(
        "trace_{}_{}_{}{}",
        theory_name,
        trace_label_options(),
        lemma_name,
        path.join("-")
    )
}

/// Did the run ask for serialised traces?  Gates the three places
/// `--output-dot` / `--output-json` cost anything: the solver's solved-`System`
/// retention, the per-lemma collection in the prove loop, and
/// [`write_output_traces`] itself.
fn wants_trace_output(args: &Args) -> bool {
    args.trace_dot.is_some() || args.trace_json.is_some()
}

/// HS `outputTraces` (Batch.hs), once per input file: the DOT and JSON
/// writers truncate, so the last file's traces survive. `traces` is in
/// lemma order, then `proofSystems`' case walk; both writers stream per graph.
fn write_output_traces(args: &Args, traces: Vec<(String, System)>) -> Result<(), String> {
    use std::io::Write;
    let opts = tamarin_theory::constraint::system::graph::GraphOptions::default();
    if let Some(p) = &args.trace_dot {
        // `intercalate "\n" $ map serializeDot labelledSystems`.  Each graph
        // already ends `}\n`, so the separator yields one blank line between
        // graphs; an empty list is `intercalate "\n" [] == ""`, a 0-byte file.
        // `writeFile` — an unguarded text write, so a failure escapes as
        // GHC's `withFile` IOException.
        let io = |e: &std::io::Error| write_io_exception(p, "withFile", e);
        let mut w = std::io::BufWriter::new(fs::File::create(p).map_err(|e| io(&e))?);
        for (i, (label, sys)) in traces.iter().enumerate() {
            let graph =
                tamarin_theory::constraint::system::dot::system_to_dot_labeled(sys, &opts, label);
            if i > 0 {
                w.write_all(b"\n").map_err(|e| io(&e))?;
            }
            w.write_all(graph.as_bytes()).map_err(|e| io(&e))?;
        }
        w.flush().map_err(|e| io(&e))?;
    }
    if let Some(p) = &args.trace_json {
        // `sequentsToJSONPretty graphOptions labelledSystems` — one document
        // for all graphs; an empty list is `{"graphs": []}`.  Batch does NOT
        // pre-abbreviate the systems (that is the web proof route only).
        // `BL.writeFile` — the lazy-ByteString writer, whose IOException
        // names `withBinaryFile` instead.
        let io = |e: &std::io::Error| write_io_exception(p, "withBinaryFile", e);
        let mut w = std::io::BufWriter::new(fs::File::create(p).map_err(|e| io(&e))?);
        tamarin_theory::constraint::system::json::write_sequents_json_pretty(&opts, traces, &mut w)
            .map_err(|e| io(&e))?;
        w.flush().map_err(|e| io(&e))?;
    }
    Ok(())
}

/// Port of HS `mkTheoryLoadOptions` (TheoryLoader.hs): assemble the
/// record from the parsed argv.  clap has already validated the enum-valued
/// flags (`--stop-on-trace`, `--partial-evaluation`, `--output-module`), so
/// only `--heuristic=` (an explicit empty ranking) can still fail here.
fn mk_theory_load_options(args: &Args, maude_path: String) -> Result<TheoryLoadOptions, RunError> {
    // A bare `--heuristic` records the default `s` in `parse_args`; only an
    // explicit `--heuristic=` reaches this with an empty ranking list.
    if args.heuristic.as_deref() == Some("") {
        return Err(RunError::Regular(
            "--heuristic: at least one ranking must be given".to_string(),
        ));
    }
    let output_module = args.output_module.as_deref().map(|s| {
        ModuleType::from_show(s)
            .expect("clap's --output-module value_parser matches ModuleType's show strings")
    });
    Ok(TheoryLoadOptions {
        prove_mode: args.prove_mode,
        lemma_names: args.lemma_names.clone(),
        stop_on_trace: args.stop_on_trace.as_ref().map(stop_on_trace_cut),
        heuristic: args.heuristic.clone(),
        oracle_name: args.oracle_name.clone(),
        oracle_only: args.oracle_only,
        // TheoryLoader.hs: `SUMMARY` → `Summary`, `VERBOSE` → `Tracing`.
        partial_evaluation: args.partial_evaluation.as_ref().map(|style| match style {
            crate::cli::PartialEval::Summary => tamarin_theory::tools::EvaluationStyle::Summary,
            crate::cli::PartialEval::Verbose => tamarin_theory::tools::EvaluationStyle::Tracing,
        }),
        defines: args.defines.clone(),
        quit_on_warning: args.quit_on_warning,
        auto_sources: args.auto_sources,
        output_module,
        parse_only_mode: args.parse_only,
        precompute_only_mode: args.precompute_only,
        derivation_checks: args
            .derivcheck_timeout
            .unwrap_or(tamarin_theory::deriv_check::DerivCheckTimeout::DEFAULT),
        ndc_check: !args.no_ndc,
        parameters: tamarin_theory::constraint::solver::sources::IntegerParameters::with_overrides(
            args.open_chains,
            args.saturation,
        ),
        maude_path,
        // `--processors=1` means one shared Maude: byte-identical to sequential.
        maude_processes: args.effective_maude_processes(),
        quiet: args.quiet,
    })
}

/// No proof step requested: every lemma keeps its default `Sorry` proof.
fn skipped_results(elaborated: &tamarin_theory::theory::Theory) -> Vec<LemmaResult> {
    elaborated
        .lemmas()
        .map(|l| LemmaResult {
            name: l.name.clone(),
            // The default `Sorry` proof is `IncompleteProof`.
            status: ProofStatus::Incomplete,
            // HS counts the default `Sorry` placeholder proof
            // as 1 step (one `LNode (ProofStep Sorry ...)` —
            // see `foldProof proofStepSummary`, ClosedTheory.hs).
            // Match it.
            proof_steps: 1,
            exists_trace: matches!(
                l.trace_quantifier,
                tamarin_theory::theory::TraceQuantifier::ExistsTrace,
            ),
        })
        .collect()
}

/// What [`prove_theory`] hands back to the render/output phase: the
/// per-lemma summary rows, the proof bodies for the closed-theory render, and
/// the labelled solved systems `--output-dot` / `--output-json` serialise.
pub(super) struct ClosedOutcome {
    pub(super) results: Vec<LemmaResult>,
    proved_lemmas: Vec<tamarin_theory::pretty_theory::ProvedLemma>,
    pub(super) trace_systems: Vec<(String, System)>,
    pub(super) exports: std::collections::BTreeMap<String, ExportedProof>,
}

/// A proof record written by [`write_certificate`] and its summary.
pub(super) struct ExportedProof {
    pub(super) path: std::path::PathBuf,
    /// The record's header with the root proof method (see
    /// `docs/certificate-format.md`).
    pub(super) header: serde_json::Value,
}

impl ExportedProof {
    /// The theory file the record refers to, next to the record.
    pub(super) fn theory_file(&self) -> Option<std::path::PathBuf> {
        let name = self.header["theoryFile"].as_str()?;
        Some(self.path.with_file_name(name))
    }
}

/// The CLI half of HS `constructAutoProver` (TheoryLoader.hs).
/// When `--heuristic` is given it OVERRIDES the per-lemma / theory
/// heuristic for every lemma (HS `selectHeuristic`, Theory/Proof.hs).
fn cli_heuristic(opts: &TheoryLoadOptions) -> tamarin_theory::prove::CliHeuristic {
    tamarin_theory::prove::CliHeuristic {
        raw: opts.heuristic.clone(),
        oracle_name: opts.oracle_name.clone(),
        oracle_only: opts.oracle_only,
    }
}

/// Prepare the rule variants and source patterns shared by the batch proof
/// loop and `--precompute-only` statistics.
fn build_prover_session(
    args: &Args,
    st: &ClosedTheoryLoad,
    opts: &TheoryLoadOptions,
    cli_heuristic: tamarin_theory::prove::CliHeuristic,
) -> Result<tamarin_theory::prove::ProverSession, RunError> {
    Ok(tamarin_theory::prove::ProverSession::build(
        &st.theory,
        st.maude.clone(),
        tamarin_theory::prove::ProverSessionOptions {
            maude_pool: st.maude_pool.clone(),
            cli_heuristic,
            cut: st.cut,
            ndc_cache: Some(st.ndc_cache.clone()),
            parameters: opts.parameters,
            sys_retention: if args.cert.is_some() || wants_trace_output(args) {
                tamarin_theory::constraint::solver::search::SysRetention::KeepSolved
            } else {
                tamarin_theory::constraint::solver::search::SysRetention::DropAll
            },
            show_saturation_steps: true,
        },
    )?)
}

/// HS `proveTheory`, the last step of `closeTranslatedTheory`: run the
/// selected lemmas' auto-prover and, without `--prove`, the close-time
/// `checkAndExtendProver` replay of stored proofs.
fn prove_theory(
    args: &Args,
    st: &ClosedTheoryLoad,
    opts: &TheoryLoadOptions,
    prepared: Option<&crate::certify::Prepared>,
) -> Result<ClosedOutcome, RunError> {
    let standalone = prepared.is_some();
    let want_traces = standalone || wants_trace_output(args);
    let targets = prepared.map(|p| &p.targets);
    let is_target = |lemma: &tamarin_theory::theory::Lemma| {
        opts.prove_mode
            && targets.as_ref().map_or_else(
                || lemma_matches(&opts.lemma_names, &lemma.name),
                |set| set.contains_key(&lemma.name),
            )
    };
    let has_target = st.theory.lemmas().any(is_target);
    if !has_target && !st.theory.lemmas().any(|lemma| lemma.proof.is_some()) {
        return Ok(ClosedOutcome {
            results: skipped_results(&st.theory),
            proved_lemmas: Vec::new(),
            trace_systems: Vec::new(),
            exports: Default::default(),
        });
    }

    // Only auto-proving is bounded. Replay checks the whole stored proof.
    let target_bound: usize = args.bound.map_or(usize::MAX, |b| b as usize);
    let heuristic = if has_target {
        cli_heuristic(opts)
    } else {
        tamarin_theory::prove::CliHeuristic::default()
    };
    let session = build_prover_session(args, st, opts, heuristic)?;

    let theory_name = st.theory.name.clone();
    // Certificate export: each certificate is written when its lemma is
    // proved, so that a run that is stopped (a time limit, memory) keeps
    // the certificates of the lemmas it finished. A Lean module reads the
    // records from its scratch directory and always keeps a forced proof.
    let cert_out = match (prepared, &args.cert_dir) {
        (Some(prepared), _) => Some((
            prepared.scratch().to_path_buf(),
            session.for_lean_replay(),
            true,
        )),
        (None, Some(dir)) => Some((
            std::path::PathBuf::from(dir),
            session.for_certificate_replay(),
            args.cert_force,
        )),
        (None, None) => None,
    };
    let cert_targets: std::collections::BTreeSet<String> = if cert_out.is_some() {
        st.theory
            .lemmas()
            .filter(|lemma| is_target(lemma))
            .map(|lemma| lemma.name.clone())
            .collect()
    } else {
        Default::default()
    };
    let render = move |l: &tamarin_theory::theory::Lemma, root: ProofNode| {
        let lemma_name = l.name.clone();
        // HS `getProofStatus` folds the WHOLE tree: a stale stored branch is
        // `Undetermined`, absorbed by its freshly proved siblings.
        let status = tamarin_theory::constraint::solver::search::proof_status(&root);
        // A complete tree proves an all-traces lemma or refutes an
        // exists-trace lemma by showing that no matching trace exists.
        let cert_written = match &cert_out {
            Some((dir, session, force))
                if cert_targets.contains(&l.name)
                    && status
                        == tamarin_theory::constraint::solver::search::ProofStatus::Complete =>
            {
                write_certificate(dir, &theory_name, &l.name, *force, session, &root)
            }
            _ => Ok(None),
        };
        let exists_trace = matches!(
            l.trace_quantifier,
            tamarin_theory::theory::TraceQuantifier::ExistsTrace,
        );
        let proof_steps = count_proof_steps(&root);
        let proof_body = Some(tamarin_theory::pretty_theory::pretty_proof_body(&root));
        // HS `systemsWithMetadata` (Batch.hs) reads every lemma's proof
        // tree; this consumes the tree for its solved systems.
        let mut lemma_traces: Vec<(String, System)> = Vec::new();
        if want_traces && (!standalone || cert_targets.contains(&lemma_name)) {
            for (path, sys) in tamarin_theory::constraint::solver::search::into_solved_systems(root)
            {
                lemma_traces.push((
                    if standalone {
                        lemma_name.clone()
                    } else {
                        trace_output_label(&theory_name, &lemma_name, &path)
                    },
                    sys,
                ));
                if standalone {
                    break;
                }
            }
        }
        let proved = tamarin_theory::pretty_theory::ProvedLemma {
            name: lemma_name.clone(),
            proof_body,
        };
        let result = LemmaResult {
            name: lemma_name,
            status,
            proof_steps,
            exists_trace,
        };
        (proved, result, lemma_traces, cert_written)
    };

    // The session joins active proofs and returns results in declaration order.
    let lemma_results =
        session.map_lemma_proofs(|lemma| is_target(lemma).then_some(target_bound), render)?;
    let mut outcome = ClosedOutcome {
        results: Vec::new(),
        proved_lemmas: Vec::new(),
        trace_systems: Vec::new(),
        exports: Default::default(),
    };
    for (proved, result, traces, cert_written) in lemma_results {
        if let Some(export) = cert_written? {
            outcome.exports.insert(result.name.clone(), export);
        }
        outcome.proved_lemmas.push(proved);
        outcome.results.push(result);
        outcome.trace_systems.extend(traces);
    }
    Ok(outcome)
}

fn run_batch(args: &Args) -> Result<i32, RunError> {
    init_rayon_pool(args);
    if args.diff {
        return Err(RunError::Regular(
            "--diff (observational equivalence) is not yet ported to the Rust prover.".to_string(),
        ));
    }
    // `--stop-on-trace` selects HS's `SolutionExtractor` (Theory/Proof.hs,
    // TheoryLoader.hs) and, when the CLI flag is absent, HS
    // additionally consults the theory's in-file `configuration:` block
    // (`configStopOnTrace`, TheoryLoader.hs) — a PER-THEORY value,
    // so each theory's pipeline resolves it (`theory_loader::effective_cut`).

    if args.in_files.is_empty() {
        return Err(RunError::Regular("no input files given".to_string()));
    }
    let mut file_results: Vec<FileResult> = Vec::new();
    // `--parse-only` docs, buffered and printed AFTER the file loop: HS
    // (Batch.hs) runs `mapM (processThy "") inFiles` to completion
    // BEFORE the `mapM_ (putStrLn . renderDoc) docs` — so a parse error in a
    // later file aborts the run (`die`) with NOTHING printed for the earlier
    // files, and the stderr `[Theory X] Theory loaded` markers all precede
    // the stdout docs.
    let mut parse_only_docs: Vec<String> = Vec::new();
    // `--precompute-only` per-file state (HS Batch.hs): like
    // `--parse-only`, HS prints every file's doc to stdout AFTER the file
    // loop (`mapM_ (putStrLn . renderDoc)`), ignoring `-o`/`-O` and
    // skipping the summary block.  The doc's stats force the closed
    // theory lazily at that renderDoc, so each file's `[Saturating Sources]`
    // stderr trace, and any failure to guard its formulas, fires in the
    // PRINT phase (after every file has loaded, and after the earlier files'
    // docs), not during its loop iteration — keep the closed theory here
    // and build its prover session there.
    let mut precompute_pending = Vec::new();

    // The maude binary this run invokes is argv-constant, and resolving the
    // default probes the filesystem — resolve it ONCE here and lend it to the
    // version check and to every file's pipeline state.
    let maude_path = maude_invocation_path(args);

    // HS runs `ensureMaudeAndGetVersion` ONCE at the top of the batch run
    // (Batch.hs), before the first theory is loaded: it writes the
    // tool block to stderr and returns the version data every file's
    // `Generated from:` block reports.  `--parse-only` is the one branch that
    // does NOT run it (Batch.hs), so no probe and no banner there;
    // `--quiet` does not suppress it either (see `Args::quiet`).
    let maude_version: Option<String> = if args.parse_only {
        None
    } else {
        let (_, version_data) = ensure_maude(args, &maude_path);
        // `getVersionIO` splices the version data — which ends in maude's own
        // newline — straight into the block; `BuildInfo` holds the line's
        // content instead, so drop it here.
        Some(version_data.trim_end().to_string())
    };

    let opts: TheoryLoadOptions = mk_theory_load_options(args, maude_path)?;

    // Batch.hs guard order: parseOnly > precomputeOnly > outModule >
    // normal — `--parse-only -m msr` behaves as plain `--parse-only`, and
    // `--prove -m spthy` does not prove.
    let requested_module: Option<ModuleType> = if opts.parse_only_mode || opts.precompute_only_mode
    {
        None
    } else {
        opts.output_module
    };
    let translate_module: Option<TranslateModule> = match requested_module {
        None => None,
        Some(ModuleType::Spthy) => Some(TranslateModule::Spthy),
        Some(ModuleType::SpthyTyped) => Some(TranslateModule::SpthyTyped),
        Some(ModuleType::Msr) => Some(TranslateModule::Msr),
        Some(
            m @ (ModuleType::ProVerifEquivalence | ModuleType::ProVerif | ModuleType::DeepSec),
        ) => {
            return Err(RunError::Regular(format!(
                "--output-module={}: the ProVerif / DeepSec export backends are not yet ported to \
                 the Rust prover.",
                m.as_str()
            )));
        }
    };
    // Translate-only docs, buffered and emitted AFTER the file loop
    // (Batch.hs: `mapM processThy` to completion, then either the
    // `-o`/`-O` writes or `mapM_ (putStrLn . renderDoc)`).
    let mut translate_docs: Vec<String> = Vec::new();

    // The `Generated from:` block's metadata (HS `withVersionAndReport`,
    // TheoryLoader.hs).  Every field is build- or argv-constant, so
    // one value serves every file's render.
    let build_info = tamarin_theory::pretty_theory::BuildInfo {
        tamarin_version: crate::cli::VERSION.to_string(),
        maude_version: maude_version.unwrap_or_else(|| "unknown".to_string()),
        git_revision: crate::cli::GIT_REV.to_string(),
        git_branch: crate::cli::GIT_BRANCH.to_string(),
        compiled_at: crate::cli::BUILD_TIMESTAMP.to_string(),
    };

    for in_file in &args.in_files {
        let t0 = Instant::now();
        // Bytes first, then the decode: the two failures are DIFFERENT HS
        // exceptions — `openFile`'s for a path that cannot be read at all,
        // `hGetContents`' for a file that opens but is not UTF-8.
        let src = match fs::read(in_file) {
            Ok(bytes) => match String::from_utf8(bytes) {
                Ok(s) => s,
                Err(e) => return Err(decode_error(in_file, &e)),
            },
            Err(e) => return Err(open_file_error(in_file, &e)),
        };
        // Thread the including file's directory so `#include "file"` resolves
        // relative to it (HS `takeDirectory inFile0`, Theory/Text/Parser.hs).
        let base_dir = std::path::Path::new(in_file)
            .parent()
            .map(|p| p.to_path_buf());
        let input = if args.cert.is_some() {
            tamarin_parser::parse_theory_with_includes(
                &src,
                &opts.parser_flags(),
                base_dir,
                Box::new(tamarin_theory::elaborate::RuleConflicts::default()),
            )
            .inspect(|(theory, _, _)| {
                tamarin_server::theory_loader::theory_marker(&theory.name, "Theory loaded")
            })
        } else {
            load_theory(&opts, &src, base_dir).map(|theory| (theory, Vec::new(), src.len()))
        };
        let (parsed, includes, model_end) = match input {
            Ok(thy) => thy,
            Err(e) => {
                report_parser_error(e, in_file, &src);
                return Ok(1);
            }
        };

        if opts.parse_only_mode {
            // HS `--parse-only` (Batch.hs): `prettyOpenTheory` of the parsed
            // theory, with no checks, Maude, output files or summary.
            let body = tamarin_server::theory_loader::parse_only_document(parsed, in_file)
                .map_err(|e| RunError::load(e, in_file))?;
            parse_only_docs.push(body);
            continue;
        }

        if let Some(module) = translate_module {
            let (theory, report) = translate_and_check_theory(&opts, parsed, in_file, module)
                .map_err(|e| RunError::load(e, in_file))?;
            // Translate-only render (`prettyOpenTheoryByModule`,
            // TheoryLoader.hs#prettyOpenTheoryByModule, followed by `withVersionAndReport`'s
            // two trailing comment items, TheoryLoader.hs).  The doc
            // is BUFFERED — Batch.hs processes every file before any
            // doc is printed or written.
            //
            // `spthy` and `spthytyped` share `prettyOpenTheory` and differ
            // in how SAPIC processes the open theory;
            // `msr` renders every translation item as empty.
            let wf_block = tamarin_theory::pretty_theory::format_wf_block(&report);
            let body = match module {
                TranslateModule::Msr => {
                    tamarin_theory::pretty_theory::pretty_open_translated_theory_by_module(
                        &theory,
                        &wf_block,
                        &build_info,
                    )
                }
                TranslateModule::Spthy | TranslateModule::SpthyTyped => {
                    tamarin_theory::pretty_theory::pretty_open_theory_by_module(
                        &theory,
                        &wf_block,
                        &build_info,
                    )
                }
            };
            translate_docs.push(body);
            continue;
        }

        if args.cert.is_some() {
            crate::certify::check_parsed(&parsed).map_err(RunError::Regular)?;
        }
        // Auto-sources may split a rule into several labelled variants.
        // Witness replay needs the premises of the original declaration.
        let mut source_theory = None;
        let st = close_theory_with_source(&opts, parsed, in_file, |source, auto_sources| {
            if args.cert.is_some() && auto_sources {
                source_theory = Some(source.clone());
            }
        })
        .map_err(|e| RunError::load(e, in_file))?;
        if opts.precompute_only_mode {
            // HS `--precompute-only` (Batch.hs): the file's
            // doc is `ppWf report $--$ prettyPrecomputation thy''` — the
            // wellformedness WARNING line and a compact 3-line stats
            // overview — NOT the full closed theory.  The stats need the
            // closed theory's guarded formulas and saturated sources,
            // which HS's lazy renderDoc forces in the print phase below.
            precompute_pending.push(st);
            continue;
        }
        st.print_partial_evaluation_trace();
        // A failed proof or certificate export never prints the closed theory.
        // For --cert, report warnings before either operation can fail.
        let wf_block = if args.cert.is_some() && !st.wf_report.is_empty() {
            eprintln!("{}", warning_report(&st.wf_report));
            "/* Wellformedness warnings were printed on stderr. */".to_owned()
        } else {
            tamarin_theory::pretty_theory::format_wf_block(&st.wf_report)
        };
        // Reject a model Lean cannot read before the search.
        let prepared = args
            .cert
            .as_ref()
            .map(|dest| {
                crate::certify::prepare(
                    dest,
                    &src[..model_end],
                    args,
                    &st.theory,
                    &includes,
                    source_theory.as_ref(),
                )
            })
            .transpose()
            .map_err(RunError::Regular)?;
        let closed = prove_theory(args, &st, &opts, prepared.as_ref())?;
        if let Some(prepared) = prepared
            && let Err(e) =
                crate::certify::publish(prepared, &st.theory, &closed, source_theory.as_ref())
        {
            // The verdicts stand without a certificate. Report them first.
            file_results.push(FileResult {
                in_file: in_file.clone(),
                out_file: None,
                results: closed.results,
                elapsed_ms: t0.elapsed().as_millis(),
                wf_count: st.wf_report.len(),
            });
            print_overall_summary(&file_results, opts.prove_mode);
            return Err(RunError::Regular(e));
        }
        // HS `outputTraces` runs only in this close-and-prove
        // branch, before the theory is rendered.
        if wants_trace_output(args)
            && let Err(io) = write_output_traces(args, closed.trace_systems)
        {
            return Err(RunError::GhcException(io));
        }
        let body = tamarin_theory::pretty_theory::pretty_closed_theory(
            &st.theory,
            &closed.proved_lemmas,
            &wf_block,
            &build_info,
        );
        // HS normal mode: `writeOutput` is true whenever `-o`/`-O` was
        // given (Batch.hs), and a `mkOutPath` miss — `-o=` with no
        // `-O` — `die`s with this exact line (Batch.hs) instead
        // of falling back to stdout: markers printed, stdout empty, rc 1.
        // (HS processes every file before dying; with several input
        // files this port dies after the first, an accepted divergence —
        // the condition is argv-constant, so no file output differs.)
        if (args.output_file.is_some() || args.output_dir.is_some())
            && out_path_for(args, in_file).is_none()
        {
            return Ok(missing_output_path());
        }
        if let Err(io) = emit_output(args, in_file, &body) {
            return Err(RunError::GhcException(io));
        }

        file_results.push(FileResult {
            in_file: in_file.clone(),
            out_file: out_path_for(args, in_file),
            results: closed.results,
            elapsed_ms: t0.elapsed().as_millis(),
            wf_count: st.wf_report.len(),
        });
    }

    // HS-faithful: `--parse-only` and `--precompute-only` return from
    // `Batch.hs` before `ppRep` runs, so they skip the `summary of
    // summaries:` block entirely and instead print each file's doc via
    // `mapM_ (putStrLn . renderDoc)` — one trailing newline per doc, always
    // to stdout (`-o`/`-O` ignored), after ALL files were processed.
    // Every other batch run emits the summary on stdout, `--quiet`
    // notwithstanding (see `Args::quiet`).
    if opts.parse_only_mode {
        for doc in &parse_only_docs {
            println!("{}", doc);
        }
    } else if opts.precompute_only_mode {
        // HS precompute arm (Batch.hs): same deferred
        // `mapM_ (putStrLn . renderDoc)` shape as `--parse-only` — all
        // docs to stdout after the file loop, no summary block.  Forcing
        // each file's stats here (traces, then its doc) reproduces HS's
        // renderDoc-time stderr order — see `precompute_pending`.
        for st in &precompute_pending {
            st.print_partial_evaluation_trace();
            let session = build_prover_session(
                args,
                st,
                &opts,
                tamarin_theory::prove::CliHeuristic::default(),
            )?;
            let stats = session.precomputation_stats().map_err(RunError::from)?;
            let wf_len = st.wf_report.len();
            let mut doc = String::new();
            // `ppWf` (Batch.hs) joined by `$--$`: exactly one blank
            // line between the WARNING and the stats, nothing when the
            // report is empty.  Under `--prove` the vcat gains HS's
            // 9-space-indented "might be wrong!" second line —
            // `proveMode` and `precomputeOnlyMode` are set independently
            // (TheoryLoader.hs), so the combination is reachable.
            if wf_len > 0 {
                doc.push_str(&format!(
                    "WARNING: {} wellformedness check failed!\n",
                    wf_len
                ));
                if opts.prove_mode {
                    doc.push_str("         The analysis results might be wrong!\n");
                }
                doc.push('\n');
            }
            doc.push_str(&tamarin_theory::pretty_theory::pretty_precomputation(
                &stats,
            ));
            // The trailing newline comes from `println!` (HS `putStrLn`).
            println!("{}", doc);
        }
    } else if translate_module.is_some() {
        // Translate-only output phase (Batch.hs): every file was
        // processed above; now either write the docs to `-o`/`-O` or print
        // them to stdout.  NO `summary of summaries:` block in this mode.
        if args.output_file.is_some() || args.output_dir.is_some() {
            // `mapM mkOutPath inFiles` (Batch.hs): resolve EVERY
            // path first — a single miss (`-o=` with no `-O`) dies before
            // anything is written.
            let mut out_files: Vec<String> = Vec::with_capacity(args.in_files.len());
            for f in &args.in_files {
                match out_path_for(args, f) {
                    Some(p) => out_files.push(p),
                    None => return Ok(missing_output_path()),
                }
            }
            for (out, doc) in out_files.iter().zip(&translate_docs) {
                // `writeFileWithDirs o (renderDoc d)` — doc written VERBATIM
                // (no trailing newline; the stdout arm's `putStrLn` newline is
                // absent here — 881 vs 882 bytes on typing4.spthy).
                if let Err(io) = write_file_with_dirs(out, doc) {
                    return Err(RunError::GhcException(io));
                }
            }
        } else {
            for doc in &translate_docs {
                // `mapM_ (putStrLn . renderDoc) docs` — exactly one trailing
                // newline per doc.
                println!("{}", doc);
            }
        }
    } else {
        print_overall_summary(&file_results, opts.prove_mode);
    }

    // Every analysis verdict is a successful invocation. Parse, I/O, Maude,
    // guarded-conversion and ranking failures have already returned above.
    Ok(0)
}

/// GHC `+RTS -N`: the worker count for HS's `parMap`/`parList` sites.
/// `--processors` (default: every core); later calls keep the first pool.
fn init_rayon_pool(args: &Args) {
    let n = args.effective_processors();
    // 64 MiB stacks (virtual, committed on use) hold the recursive Doc
    // builders for large theory items, where GHC grows its stack on demand.
    let _ = rayon::ThreadPoolBuilder::new()
        .num_threads(n)
        .stack_size(64 * 1024 * 1024)
        .thread_name(|i| format!("tamarin-rayon-{}", i))
        .build_global();
}

fn default_maude_path() -> String {
    for c in ["/usr/local/bin/maude", "/usr/bin/maude"] {
        if std::path::Path::new(c).exists() {
            return c.to_string();
        }
    }
    "maude".to_string()
}

/// Emit `body` to `--output` / `-O` / stdout.
///
/// The two sinks differ by one byte: HS writes `renderDoc d` VERBATIM to the
/// file (`writeFileWithDirs`, Main/Utils.hs) and `putStrLn`s it to stdout
/// (Batch.hs), and `renderDoc` of a closed theory ends at `end` with
/// no newline.  `body` carries the stdout form (one trailing newline), so the
/// file write drops it — oracle-verified: a v1.13.0 `--output=FILE` run ends
/// the file with the bytes `end`.
///
/// `Err` is the [`write_io_exception`] text for the caller to report as a
/// [`RunError::GhcException`].
fn emit_output(args: &Args, in_file: &str, body: &str) -> Result<(), String> {
    if let Some(out) = out_path_for(args, in_file) {
        write_file_with_dirs(&out, body.strip_suffix('\n').unwrap_or(body))?;
    } else {
        // stdout
        print!("{}", body);
    }
    Ok(())
}

/// Resolve the output path for `in_file` given the user's `-o` / `-O`
/// flags. Returns `None` when output should go to stdout.
pub(crate) fn out_path_for(args: &Args, in_file: &str) -> Option<String> {
    if let Some(of) = &args.output_file
        && !of.is_empty()
    {
        return Some(of.clone());
    }
    if let Some(dir) = &args.output_dir {
        let stem = std::path::Path::new(in_file)
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("theory");
        let mut p = PathBuf::from(dir);
        p.push(format!("{}_analyzed.spthy", stem));
        return Some(p.to_string_lossy().to_string());
    }
    None
}

/// Count proof-tree nodes — the number of `LNode` constructors in the
/// proof tree.  Each `step` in the proof's textual form (a `simplify` /
/// `solve(...) case X` / `qed` / `SOLVED` annotation) corresponds to one
/// ProofNode.  Mirrors HS's `foldProof proofStepSummary` (which sums
/// `const (Sum 1)` over every ProofStep — ClosedTheory.hs via
/// `foldProof`, Theory/Proof.hs).
fn count_proof_steps(node: &tamarin_theory::constraint::solver::search::ProofNode) -> usize {
    1 + node.children.values().map(count_proof_steps).sum::<usize>()
}

fn print_overall_summary(file_results: &[FileResult], prove_mode: bool) {
    // Mirrors HS `summary of summaries:` block (`Main.Mode.Batch`).
    let line = "=".repeat(78);
    println!();
    println!("{}", line);
    println!("summary of summaries:");
    println!();
    for fr in file_results {
        println!("analyzed: {}", fr.in_file);
        // HS `ppRep` (Batch.hs) has TWO `Pretty.text ""` between
        // `analyzed:` and the nested `output:`/`processing time:` block, but
        // HughesPJ collapses adjacent empty lines under `vcat`, so the rendered
        // output is a SINGLE blank line here.  Verified against the v1.13.0
        // binary: `tamarin-prover --prove` emits exactly one blank line between
        // `analyzed:` and `output:`/`processing time:`, so one `println!()` is
        // byte-faithful.
        println!();
        if let Some(out) = &fr.out_file {
            // HS aligns `output:` and `processing time:` columns
            // (`ppRep`, Batch.hs).
            println!("  output:          {}", out);
        }
        println!("  processing time: {:.2}s", fr.elapsed_ms as f64 / 1000.0);
        println!("  ");
        if fr.wf_count > 0 {
            println!("  WARNING: {} wellformedness check failed!", fr.wf_count);
            // HS Batch.hs emits this second line only in prove mode:
            //   [ Pretty.text "         The analysis results might be wrong!"
            //   | thyLoadOptions.proveMode ]
            if prove_mode {
                println!("           The analysis results might be wrong!");
            }
            // HS `summary = ppWf report $--$ prettyClosedSummary` (Batch.hs):
            // `$--$` (above with a blank-line gap) inserts the blank ONLY when
            // both operands are non-empty.  Under the enclosing `nest 2` a
            // blank `Pretty.text ""` renders as `"  "`.  So this separator
            // appears between the warning block and the per-lemma summary
            // lines ONLY when there are summary lines to follow; emitting it
            // unconditionally would add a spurious trailing `"  "` line.
            if !fr.results.is_empty() {
                println!("  ");
            }
        }
        for r in &fr.results {
            println!("  {}", format_lemma_summary_line(r));
        }
        println!();
    }
    println!("{}", line);
}

/// Render the parser's semantic diagnostic with source-labelled spans.
fn report_parser_error(err: tamarin_parser::ParseError, root_name: &str, root_source: &str) {
    use codespan_reporting::term::termcolor::{ColorChoice, StandardStream};
    use std::io::{IsTerminal, Write};

    let color = if std::io::stderr().is_terminal() {
        ColorChoice::Auto
    } else {
        ColorChoice::Never
    };
    let writer = StandardStream::stderr(color);
    let mut writer = writer.lock();
    if emit_parser_error(&mut writer, &err, root_name, root_source).is_err() {
        let _ = writeln!(
            writer,
            "{}",
            err.render_plain_with_source(root_name, root_source)
        );
    }
}

struct ParserDiagnosticFile<'a>(codespan_reporting::files::SimpleFile<&'a str, &'a str>);

impl<'a> ParserDiagnosticFile<'a> {
    fn new(name: &'a str, source: &'a str) -> Self {
        Self(codespan_reporting::files::SimpleFile::new(name, source))
    }
}

impl<'a> codespan_reporting::files::Files<'a> for ParserDiagnosticFile<'a> {
    type FileId = ();
    type Name = &'a str;
    type Source = &'a str;

    fn name(&'a self, (): ()) -> Result<Self::Name, codespan_reporting::files::Error> {
        Ok(*self.0.name())
    }

    fn source(&'a self, (): ()) -> Result<Self::Source, codespan_reporting::files::Error> {
        Ok(*self.0.source())
    }

    fn line_index(
        &'a self,
        (): (),
        byte_index: usize,
    ) -> Result<usize, codespan_reporting::files::Error> {
        codespan_reporting::files::Files::line_index(&self.0, (), byte_index)
    }

    fn line_range(
        &'a self,
        (): (),
        line_index: usize,
    ) -> Result<std::ops::Range<usize>, codespan_reporting::files::Error> {
        codespan_reporting::files::Files::line_range(&self.0, (), line_index)
    }

    fn column_number(
        &'a self,
        (): (),
        line_index: usize,
        byte_index: usize,
    ) -> Result<usize, codespan_reporting::files::Error> {
        let line = self.line_range((), line_index)?;
        let source = *self.0.source();
        let offset = byte_index.clamp(line.start, line.end);
        Ok(
            tamarin_parser::parse_error::line_column(&source[line.clone()], offset - line.start).1
                as usize,
        )
    }
}

fn emit_parser_error(
    writer: &mut impl codespan_reporting::term::termcolor::WriteColor,
    err: &tamarin_parser::ParseError,
    root_name: &str,
    root_source: &str,
) -> Result<(), codespan_reporting::files::Error> {
    use codespan_reporting::diagnostic::{Diagnostic, Label};
    use codespan_reporting::term;

    let source_name = err.source_name().unwrap_or(root_name);
    let source_text = err.source_text().unwrap_or(root_source);
    let mut diagnostic_labels = err.diagnostic_labels_with_source(root_source).into_iter();
    let primary = diagnostic_labels
        .next()
        .expect("parser diagnostics have a primary label");
    let files = ParserDiagnosticFile::new(source_name, source_text);
    let file_id = ();
    let message = primary.message;
    let labels = std::iter::once(Label::primary(file_id, primary.span))
        .chain(
            diagnostic_labels
                .map(|label| Label::secondary(file_id, label.span).with_message(label.message)),
        )
        .collect();
    let diagnostic = Diagnostic::error()
        .with_message(message)
        .with_labels(labels)
        .with_notes(err.diagnostic_notes());
    let config = term::Config {
        tab_width: tamarin_parser::parse_error::PARSEC_TAB_WIDTH as usize,
        ..term::Config::default()
    };
    term::emit_to_write_style(writer, &config, &files, &diagnostic)
}

/// Write the proof certificate of a proved lemma to
/// `<dir>/<theory>.<lemma>.json`, and the rules and sources it refers to to
/// the theory file `<dir>/<theory>.theory.jsonl`: the proof is replayed on a system that
/// records the solver's events (`constraint::solver::cert`).  A proof
/// outside the checker's fragment gives a file that says so; with `force`
/// (`--cert-force`) it still has the proof when only contradictions that the
/// checker lacks put it outside.
fn write_certificate(
    dir: &std::path::Path,
    theory: &str,
    lemma: &str,
    force: bool,
    session: &tamarin_theory::prove::ProverSession,
    root: &ProofNode,
) -> Result<Option<ExportedProof>, RunError> {
    let tree = tamarin_theory::prove::export_certificate_tree_in_session(session, lemma, root);
    let path = dir.join(format!("{theory}.{lemma}.json"));
    let io = |e: std::io::Error| RunError::Regular(format!("cannot write {}: {e}", path.display()));
    std::fs::create_dir_all(dir).map_err(io)?;
    // Publish only a complete file, even when the search is interrupted.
    let temp = replacement_in(dir).map_err(io)?;
    let mut w = std::io::BufWriter::new(temp.as_file());
    // Written as it is made: a large certificate is not held in memory as a
    // whole (one String of the file would double its peak).
    let written = match session.cert_session() {
        Some(cert_session) => tamarin_theory::constraint::solver::cert::write_certificate(
            theory,
            lemma,
            tree,
            cert_session,
            force,
            dir,
            &mut w,
        ),
        None => Err("the prover session does not export certificates".to_string()),
    };
    // A proof that cannot be replayed costs its own certificate only: the
    // file says why (nothing else has been written to it), and the other
    // lemmas are still exported.
    let summary = match written {
        Ok(result) => Some(result.map_err(io)?),
        Err(e) => {
            eprintln!("warning: lemma {lemma}: no certificate: {e}");
            let text =
                tamarin_theory::constraint::solver::cert::error_certificate(theory, lemma, &e);
            std::io::Write::write_all(&mut w, text.as_bytes()).map_err(io)?;
            None
        }
    };
    std::io::Write::flush(&mut w).map_err(io)?;
    drop(w);
    replace(temp, &path).map_err(io)?;
    Ok(summary.map(|header| ExportedProof { path, header }))
}

/// A temporary file in `dir` that will atomically replace an output file.
/// It has the mode a file created in place would have, 0666 under the
/// process umask on Unix, where `NamedTempFile` alone would give 0600.
pub(crate) fn replacement_in(dir: &std::path::Path) -> std::io::Result<tempfile::NamedTempFile> {
    let mut builder = tempfile::Builder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        builder.permissions(fs::Permissions::from_mode(0o666));
    }
    builder.tempfile_in(dir)
}

/// Move a complete temporary file over `dest`. An existing destination
/// keeps its mode.
pub(crate) fn replace(
    temp: tempfile::NamedTempFile,
    dest: &std::path::Path,
) -> std::io::Result<()> {
    if let Ok(meta) = fs::metadata(dest) {
        temp.as_file().set_permissions(meta.permissions())?;
    }
    temp.persist(dest).map(drop).map_err(|e| e.error)
}

#[cfg(test)]
#[path = "run_tests.rs"]
mod tests;
