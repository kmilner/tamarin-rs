// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Port of HS `Main.TheoryLoader` (src/Main/TheoryLoader.hs): the theory
//! load pipeline batch mode and the web UI share, and its options record.
//!
//!   closeTheory             = translateTheory >=> removeTranslationItems
//!                             >=> checkTranslatedTheory
//!                             >=> closeTranslatedTheory >=> withVersionAndReport
//!   translateAndCheckTheory = the same minus closeTranslatedTheory
//!
//! [`load_theory`] parses. [`translate_and_check_theory`] returns an open
//! theory for export, and [`close_theory`] prepares a theory for proving.
//! Batch mode proves the selected lemmas. The web UI builds its proof session
//! lazily.

use std::path::PathBuf;
use std::sync::Arc;

use tamarin_term::algebra_session::{AlgebraSession, MaudePool, SessionCaches};
use tamarin_theory::close_rule::NdcCheckedCache;
use tamarin_theory::closed_theory::{ClosedTheory, PreparedTheory};
use tamarin_theory::constraint::solver::context::{CutStrategy, IntrRuleCache};
use tamarin_theory::constraint::solver::sources::IntegerParameters;
use tamarin_theory::deriv_check::DerivCheckTimeout;
use tamarin_theory::module::ModuleType;
use tamarin_theory::prove::{ConfigBlock, ProveError};
use tamarin_theory::theory::Theory;
use tamarin_theory::tools::rule_variants::VariantsError;
use tamarin_theory::tools::EvaluationStyle;
use tamarin_theory::wellformedness::WfReport;

/// HS `TheoryLoadOptions` (TheoryLoader.hs). Field order follows HS's record;
/// the last three fields are Rust-only.
#[derive(Debug, Clone)]
pub struct TheoryLoadOptions {
    /// HS `proveMode`.
    pub prove_mode: bool,
    /// HS `lemmaNames` (`--prove` ++ `--lemma`).
    pub lemma_names: Vec<String>,
    /// HS `stopOnTrace`; `None` when the flag is absent, so the theory's
    /// `configuration:` block can supply it.
    pub stop_on_trace: Option<CutStrategy>,
    /// HS folds `--heuristic`/`--oraclename` into one `Heuristic`; the port
    /// keeps both raw for `tamarin_theory::prove::CliHeuristic`.
    pub heuristic: Option<String>,
    pub oracle_name: Option<String>,
    /// HS `oracleOnly`.
    pub oracle_only: bool,
    /// HS `partialEvaluation`.
    pub partial_evaluation: Option<EvaluationStyle>,
    /// HS `defines`.
    pub defines: Vec<String>,
    /// HS `quitOnWarning`.
    pub quit_on_warning: bool,
    /// HS `autoSources` (the CLI value; OR-combined with the theory's
    /// `configuration:` block).
    pub auto_sources: bool,
    /// HS `outputModule`.
    pub output_module: Option<ModuleType>,
    /// HS `parseOnlyMode`.
    pub parse_only_mode: bool,
    /// HS `precomputeOnlyMode`.
    pub precompute_only_mode: bool,
    /// HS `derivationChecks`, default resolved (`derivDefault = 5`).
    pub derivation_checks: DerivCheckTimeout,
    /// HS `ndcCheck`.
    pub ndc_check: bool,
    /// HS `openChain` / `saturation`.
    pub parameters: IntegerParameters,
    /// HS `maudePath`.
    pub maude_path: String,
    /// Size of the auxiliary Maude pool; below 2 there is none.
    pub maude_processes: usize,
    /// `--quiet`: drop Rust-side diagnostics that have no HS counterpart.
    pub quiet: bool,
    /// `--algebra-backend`: which algebra backend every session of the
    /// theory runs on.
    pub algebra_backend: tamarin_term::algebra_backend::AlgebraBackend,
}

impl TheoryLoadOptions {
    /// HS `defaultTheoryLoadOptions` with the given Maude binary, on the
    /// Maude backend. The CLI replaces these options with its own
    /// (`--algebra-backend`, native by default in a build with
    /// lean-unification).
    pub fn new(maude_path: String) -> Self {
        Self {
            prove_mode: false,
            lemma_names: Vec::new(),
            stop_on_trace: None,
            heuristic: None,
            oracle_name: None,
            oracle_only: false,
            partial_evaluation: None,
            defines: Vec::new(),
            quit_on_warning: false,
            auto_sources: false,
            output_module: None,
            parse_only_mode: false,
            precompute_only_mode: false,
            derivation_checks: DerivCheckTimeout::DEFAULT,
            ndc_check: true,
            parameters: IntegerParameters::default(),
            maude_path,
            maude_processes: 1,
            quiet: false,
            algebra_backend: tamarin_term::algebra_backend::AlgebraBackend::Maude,
        }
    }

    /// HS `toParserFlags`: `["diff" | diffMode] ++ defines ++
    /// ["quit-on-warning" | quitOnWarning]`. The `diff` element is never
    /// present: diff mode is not ported.
    pub fn parser_flags(&self) -> Vec<&str> {
        let mut flags: Vec<&str> = self.defines.iter().map(String::as_str).collect();
        if self.quit_on_warning {
            flags.push("quit-on-warning");
        }
        flags
    }
}

/// The `-m` modules translate mode renders (HS `ModuleType` minus the export
/// backends).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TranslateModule {
    Spthy,
    SpthyTyped,
    Msr,
}

/// HS `TheoryLoadError` plus the Rust-side failures with no HS counterpart.
#[derive(Debug)]
pub enum LoadError {
    /// An exception HS lets escape to the runtime (`tamarin-prover: <msg>`).
    Exception(String),
    /// HS `UnsupportedInputError`.
    UnsupportedInput(WfReport),
    /// HS `WarningError`, raised by `--quit-on-warning`.
    Warning(WfReport),
    /// A failure HS has no counterpart for.
    Other(String),
}

impl LoadError {
    fn variants(error: VariantsError) -> Self {
        match error {
            VariantsError::UnsupportedInput(report) => Self::UnsupportedInput(report),
            other => Self::Other(other.to_string()),
        }
    }
}

impl From<ProveError> for LoadError {
    fn from(error: ProveError) -> Self {
        match error {
            ProveError::Guarded(message) => Self::Exception(message),
            ProveError::Ranking(error) => Self::Exception(error.to_string()),
            ProveError::InvalidHeuristic(message) => Self::Other(message),
            other => Self::Other(other.to_string()),
        }
    }
}

impl std::fmt::Display for LoadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Exception(message) | Self::Other(message) => f.write_str(message),
            // HS `show` of both report errors.
            Self::UnsupportedInput(report) | Self::Warning(report) => f.write_str(
                tamarin_theory::pretty_theory::render_wf_error_report(report)
                    .trim_end_matches('\n'),
            ),
        }
    }
}

impl std::error::Error for LoadError {}

/// HS `[Theory X] …` progress marker (`traceM`): stderr, never silenced.
pub fn theory_marker(theory_name: &str, msg: &str) {
    eprintln!("[Theory {theory_name}] {msg}");
}

/// Parse the theory with its configured flags and include directory.
pub fn load_theory(
    opts: &TheoryLoadOptions,
    src: &str,
    base_dir: Option<PathBuf>,
) -> Result<tamarin_parser::Theory, tamarin_parser::ParseError> {
    let parsed =
        tamarin_theory::elaborate::parse_theory_checked(src, &opts.parser_flags(), base_dir)?;
    theory_marker(&parsed.name, "Theory loaded");
    Ok(parsed)
}

fn elaboration_error(in_file: &str, e: tamarin_theory::elaborate::ElabError) -> LoadError {
    LoadError::Other(format!("elaboration error in {in_file}: {}", e.message))
}

pub fn parse_only_document(
    mut parsed: tamarin_parser::Theory,
    in_file: &str,
) -> Result<String, LoadError> {
    // Intruder declarations populate the deduction cache, outside the printable items.
    parsed
        .items
        .retain(|item| !matches!(item, tamarin_parser::TheoryItem::IntrRule(_)));
    let open = tamarin_theory::elaborate::elaborate_with_in_file(&parsed, in_file)
        .map_err(|e| elaboration_error(in_file, e))?;
    Ok(tamarin_theory::pretty_theory::pretty_open_theory(&open))
}

/// The closed theory and the resources needed to prove or serve it.
pub struct ClosedTheoryLoad {
    pub theory: ClosedTheory,
    pub wf_report: WfReport,
    pub algebra: AlgebraSession,
    pub maude_pool: Option<Arc<MaudePool>>,
    pub ndc_cache: IntrRuleCache,
    pub cut: CutStrategy,
    pe_trace: String,
    /// Prints the convergence note once more when the load is dropped, if
    /// proving brought the session to rest on an uncertified table.
    _notes: BackendNotes,
}

impl ClosedTheoryLoad {
    /// Emit the trace when the front end first consumes the closed theory.
    pub fn print_partial_evaluation_trace(&self) {
        eprint!("{}", self.pe_trace);
    }
}

/// The once-per-theory notes on stderr of a native or proved-only session.
/// They are Rust-side diagnostics with no oracle counterpart, so `--quiet`
/// drops them, and nothing reaches stdout.
struct BackendNotes {
    theory_name: String,
    algebra: AlgebraSession,
    quiet: bool,
    convergence_noted: std::sync::atomic::AtomicBool,
    refutation_noted: std::sync::atomic::AtomicBool,
}

impl BackendNotes {
    fn new(opts: &TheoryLoadOptions, theory_name: &str, algebra: &AlgebraSession) -> Self {
        Self {
            theory_name: theory_name.to_owned(),
            algebra: algebra.clone(),
            quiet: opts.quiet,
            convergence_noted: std::sync::atomic::AtomicBool::new(false),
            refutation_noted: std::sync::atomic::AtomicBool::new(false),
        }
    }

    /// Tell the user, once per theory, that a proved-only run rests on the
    /// premise that the theory's equations are convergent: the Lean
    /// certifier did not accept the session's rewrite table (see
    /// `AlgebraSession::convergence_assumed`). The three built-in tables are
    /// certified, so only theories with user equations can print it, and
    /// Maude never does: it has no certifier, and makes the assumption for
    /// every theory. Called after each stage of the check, so the line
    /// appears as soon as the table has been built and before any lemma is
    /// attempted, and once more when the load is dropped.
    ///
    /// When the Lean refuter proved the table not convergent (see
    /// `AlgebraSession::convergence_refuted`), one warning line follows the
    /// note: the premise is false, for every backend.
    fn convergence(&self) {
        use std::sync::atomic::Ordering;
        if self.quiet {
            return;
        }
        if !self.convergence_noted.load(Ordering::Relaxed)
            && self.algebra.convergence_assumed()
            && !self.convergence_noted.swap(true, Ordering::Relaxed)
        {
            theory_marker(
                &self.theory_name,
                &format!(
                    "note: {}",
                    tamarin_term::algebra_backend::ASSUMED_CONVERGENT_NOTICE
                ),
            );
        }
        if !self.refutation_noted.load(Ordering::Relaxed)
            && self.algebra.convergence_refuted()
            && !self.refutation_noted.swap(true, Ordering::Relaxed)
        {
            theory_marker(
                &self.theory_name,
                &format!(
                    "warning: {}",
                    tamarin_term::algebra_backend::REFUTED_CONVERGENCE_WARNING
                ),
            );
        }
    }

    /// Tell the user, once per theory, that a proved-only run uses the
    /// theory's own `variants` blocks of rules and declared `rule (modulo
    /// AC)` intruder rules as written (`theory::author_variants_notice`).
    /// Maude and native use them as given too, as upstream Tamarin does, and
    /// do not print it.
    fn author_variants(&self, theory: &Theory) {
        if self.quiet
            || self.algebra.backend() != tamarin_term::algebra_backend::AlgebraBackend::ProvedOnly
        {
            return;
        }
        if let Some(note) = tamarin_theory::theory::author_variants_notice(theory) {
            theory_marker(&self.theory_name, &format!("note: {note}"));
        }
    }
}

/// The catch-all for [`BackendNotes::convergence`]: a theory that left the
/// pipeline early, on an error or otherwise, still gets its line if the
/// session came to rest on an uncertified table.
impl Drop for BackendNotes {
    fn drop(&mut self) {
        self.convergence();
    }
}

/// A backend failure latched by a caller without an error channel
/// (`AlgebraSession::record_failure`) stops the load: nothing built on its
/// placeholder is published.
fn backend_status(algebra: &AlgebraSession) -> Result<(), LoadError> {
    algebra
        .check_backend_status()
        .map_err(|e| LoadError::Other(e.to_string()))
}

/// Print on stderr, before `error` stops the run, the Subterm Convergence
/// and AC Coherence warnings of the theory when `error` says that native's
/// or proved-only's variant computation did not finish or failed: its
/// message points at them, and the wellformedness report that holds them is
/// printed only with the theory. The warnings are `report`'s own entries
/// once it exists (`Some`). Before that (the rule variants failed) they are
/// computed here from `signature`: the subterm convergence check reads the
/// signature, and the AC coherence check asks a new session of the backend
/// on `maude_sig`, which matches and reduces without variants; it is left
/// out if that session fails too. Nothing reaches stdout, and the error
/// passes through unchanged.
pub fn print_equation_warnings(
    opts: &TheoryLoadOptions,
    signature: &tamarin_term::maude_sig::MaudeSig,
    maude_sig: &tamarin_term::maude_sig::MaudeSig,
    report: Option<&WfReport>,
    error: &str,
) {
    use tamarin_theory::wellformedness::equations;
    if opts.algebra_backend.uses_maude()
        || !tamarin_term::algebra_session::is_variant_failure(error)
    {
        return;
    }
    let warnings: Vec<_> = match report {
        Some(report) => report
            .iter()
            .filter(|e| {
                [
                    equations::SUBTERM_CONVERGENCE_TOPIC,
                    equations::AC_COHERENCE_TOPIC,
                ]
                .contains(&e.topic.as_str())
            })
            .cloned()
            .collect(),
        None => {
            let mut warnings = equations::subterm_convergence_report(signature);
            if let Ok(algebra) = AlgebraSession::start_for_tamarin_theory(
                &opts.maude_path,
                maude_sig.clone(),
                opts.algebra_backend,
                Arc::new(SessionCaches::default()),
            ) {
                let coherence = equations::ac_coherence_report(&algebra);
                if algebra.check_backend_status().is_ok() {
                    warnings.extend(coherence);
                }
            }
            warnings
        }
    };
    if !warnings.is_empty() {
        let mut rep = tamarin_theory::pretty_theory::render_wf_error_report(&warnings);
        while rep.ends_with('\n') {
            rep.pop();
        }
        eprintln!("\nWARNING: the following wellformedness checks failed!\n\n{rep}\n");
    }
}

/// HS `closeTheory`'s configuration-block read: the theory's
/// `configuration:` arguments, empty in translate mode (`translateAndCheckTheory`
/// never reads them, so a block that would kill a close run is inert there).
fn read_config_block(
    parsed: &tamarin_parser::Theory,
    will_close: bool,
) -> Result<ConfigBlock, LoadError> {
    let config = match (will_close, parsed.configuration.as_deref()) {
        (true, Some(block)) => tamarin_theory::prove::parse_config_block(block),
        _ => ConfigBlock::default(),
    };
    match &config.flag_error {
        Some(message) => Err(LoadError::Other(format!("configuration block: {message}"))),
        None => Ok(config),
    }
}

/// The cut strategy HS's autoprover runs with: `constructAutoProver`'s
/// `fromMaybe CutDFS` over `configStopOnTrace` (TheoryLoader.hs). The CLI
/// `--stop-on-trace` wins. Otherwise the configuration block's value is read,
/// but only in prove mode, the one place HS forces it; the web's prover is
/// built from the CLI options alone (Interactive.hs). An unreadable value is
/// reported at once, not with HS's deferred `error`.
fn effective_cut(opts: &TheoryLoadOptions, config: &ConfigBlock) -> Result<CutStrategy, LoadError> {
    match (opts.stop_on_trace, config.stop_on_trace.as_deref()) {
        (Some(cut), _) => Ok(cut),
        (None, Some(raw)) if opts.prove_mode => tamarin_theory::prove::parse_stop_on_trace(raw)
            .map_err(|e| LoadError::Other(format!("configuration block: {e}"))),
        _ => Ok(CutStrategy::Dfs),
    }
}

/// A translated, open theory and the load-time choices made from its source.
struct TranslatedTheory {
    theory: Theory,
    report: WfReport,
    maude_sig: tamarin_term::maude_sig::MaudeSig,
    auto_sources: bool,
    cut: CutStrategy,
}

impl TranslatedTheory {
    fn translate(
        opts: &TheoryLoadOptions,
        parsed: tamarin_parser::Theory,
        in_file: &str,
        translate_module: Option<TranslateModule>,
    ) -> Result<Self, LoadError> {
        let mut theory = tamarin_theory::elaborate::elaborate_with_in_file(&parsed, in_file)
            .map_err(|e| elaboration_error(in_file, e))?;
        let config = read_config_block(&parsed, translate_module.is_none())?;
        drop(parsed);
        let cut = effective_cut(opts, &config)?;

        // HS `addParamsOptions`: `addNdcOption` and `addLemmaToProve`.
        theory.options.deduction_chain_check = opts.ndc_check;
        theory.options.lemmas_to_prove = opts.lemma_names.clone();
        let maude_sig = theory.signature.clone();
        theory_marker(&theory.name, "Theory translated");

        // `Acc.checkWellformedness` reads the pre-translation theory.
        let acc_wf = tamarin_accountability::check_wellformedness(&theory);
        // HS `addHeuristic` returns `Nothing` when a `heuristic:` item exists.
        let user_set_heuristic = !theory.heuristic.is_empty();
        // `processOpenTheory`: `spthy` is `pure`, `spthytyped` is
        // `Sapic.typeTheoryForExport`, `msr` and close mode run `Sapic.typeTheory >=>
        // Sapic.translate >=> Acc.translate`.
        let mut report = match translate_module {
            Some(TranslateModule::Spthy | TranslateModule::SpthyTyped) => {
                let wf = tamarin_sapic::apply::sapic_pre_report(&theory);
                if translate_module == Some(TranslateModule::SpthyTyped) {
                    tamarin_sapic::type_theory::type_theory_for_export(&mut theory)
                        .map_err(|e| LoadError::Exception(e.message))?;
                }
                wf
            }
            None | Some(TranslateModule::Msr) => {
                // SAPIC and accountability exceptions (e.g. `duplicate rule`,
                // `CaseTestsUndefined`) escape to GHC's runtime.
                let wf = tamarin_sapic::apply::apply_sapic(&mut theory, user_set_heuristic)
                    .map_err(|e| LoadError::Exception(e.message))?;
                tamarin_accountability::translate(&mut theory)
                    .map_err(|e| LoadError::Exception(e.to_string()))?;
                wf
            }
        };
        report.extend(acc_wf);

        // `-m msr` keeps only the selected lemmas (`filterLemma
        // (lemmaSelector thyOpts)`), before the checks below.
        if translate_module == Some(TranslateModule::Msr) {
            let lemma_names = &opts.lemma_names;
            theory.items.retain(|i| match i {
                tamarin_theory::theory::TheoryItem::Lemma(l) => lemma_matches(lemma_names, &l.name),
                _ => true,
            });
        }
        Ok(Self {
            theory,
            report,
            maude_sig,
            auto_sources: opts.auto_sources || config.auto_sources,
            cut,
        })
    }

    /// The theory's session, on the selected backend, under Tamarin's
    /// contract for the equations (a protocol theory): on Maude the plain
    /// session; on proved-only it lets a table the certifier did not accept
    /// answer under the author's convergence premise instead of failing.
    fn algebra(
        &self,
        opts: &TheoryLoadOptions,
        caches: &Arc<SessionCaches>,
    ) -> Result<AlgebraSession, LoadError> {
        AlgebraSession::start_for_tamarin_theory(
            &opts.maude_path,
            self.maude_sig.clone(),
            opts.algebra_backend,
            Arc::clone(caches),
        )
        .map_err(|e| {
            let refused = matches!(
                &e,
                tamarin_term::algebra_session::AlgebraError::Other(reason)
                    if reason == tamarin_term::algebra_session::NAMED_EQUATIONS_ON_MAUDE
            );
            if opts.algebra_backend.uses_maude() && !refused {
                LoadError::Other(format!("failed to start maude at {:?}", opts.maude_path))
            } else {
                LoadError::Other(e.to_string())
            }
        })
    }

    fn maude_pool(
        &self,
        opts: &TheoryLoadOptions,
        caches: Arc<SessionCaches>,
    ) -> Option<Arc<MaudePool>> {
        // Parallel sites lease pool members instead of serialising on `algebra`.
        // A native or proved-only session has no process to serialise on.
        if opts.maude_processes >= 2 && opts.algebra_backend.uses_maude() {
            match MaudePool::new_with_backend(
                &opts.maude_path,
                self.maude_sig.clone(),
                opts.maude_processes,
                caches,
                opts.algebra_backend,
            ) {
                Ok(pool) => Some(Arc::new(pool)),
                Err(e) => {
                    if !opts.quiet {
                        eprintln!(
                            "[warn] failed to spawn MaudePool({}): {} \
                                — falling back to single shared Maude",
                            opts.maude_processes, e
                        );
                    }
                    None
                }
            }
        } else {
            None
        }
    }
}

fn check_derivations(
    theory: &Theory,
    report: &mut WfReport,
    opts: &TheoryLoadOptions,
    algebra: &AlgebraSession,
    pool: Option<&Arc<MaudePool>>,
    notes: &BackendNotes,
) -> Result<NdcCheckedCache, LoadError> {
    let checked = tamarin_theory::close_rule::check_close_intr_rule(
        algebra,
        Some(&theory.name),
        theory.options.deduction_chain_check,
        &theory.intruder_rules,
        opts.parameters,
    )?;
    notes.convergence();
    // `checkVariableDeducibility`, skipped entirely when disabled.
    let timeout = opts.derivation_checks;
    if timeout.is_enabled() {
        theory_marker(&theory.name, "Derivation checks started");
        report.extend(tamarin_theory::deriv_check::check_message_derivation(
            theory,
            algebra,
            pool,
            timeout,
            Some(checked.cache.clone()),
            opts.parameters,
        )?);
        theory_marker(&theory.name, "Derivation checks ended");
    }
    notes.convergence();

    Ok(checked)
}

/// Translate and check an open theory for export (HS `translateAndCheckTheory`).
pub fn translate_and_check_theory(
    opts: &TheoryLoadOptions,
    parsed: tamarin_parser::Theory,
    in_file: &str,
    module: TranslateModule,
) -> Result<(Theory, WfReport), LoadError> {
    let mut open = TranslatedTheory::translate(opts, parsed, in_file, Some(module))?;
    let caches = Arc::new(SessionCaches::default());
    let algebra = open.algebra(opts, &caches)?;
    let pool = open.maude_pool(opts, caches);
    let notes = BackendNotes::new(opts, &open.theory.name, &algebra);
    // A variant computation that did not finish stops the run here, before
    // the report that explains it is printed.
    let warned = |error: LoadError, theory: &Theory, report: Option<&WfReport>| {
        print_equation_warnings(
            opts,
            &theory.signature,
            &open.maude_sig,
            report,
            &error.to_string(),
        );
        error
    };
    let variants_report = tamarin_theory::tools::rule_variants::prepare_theory_rules(
        &mut open.theory,
        &algebra,
        pool.as_deref(),
        false,
    )
    .map_err(LoadError::variants)
    .and_then(|report| backend_status(&algebra).map(|()| report))
    .map_err(|e| warned(e, &open.theory, None))?;
    open.report.extend(variants_report);
    notes.author_variants(&open.theory);
    notes.convergence();
    check_derivations(
        &open.theory,
        &mut open.report,
        opts,
        &algebra,
        pool.as_ref(),
        &notes,
    )
    .and_then(|_| backend_status(&algebra))
    .map_err(|e| warned(e, &open.theory, Some(&open.report)))?;
    if opts.quit_on_warning && !open.report.is_empty() {
        return Err(LoadError::Warning(open.report));
    }
    Ok((open.theory, open.report))
}

/// HS `closeTheory` up to proof search. Checking sees the open theory.
/// Closing consumes it, adopts the NDC verdicts and applies the requested
/// auto-sources and partial evaluation passes.
pub fn close_theory(
    opts: &TheoryLoadOptions,
    parsed: tamarin_parser::Theory,
    in_file: &str,
) -> Result<ClosedTheoryLoad, LoadError> {
    let mut open = TranslatedTheory::translate(opts, parsed, in_file, None)?;
    let caches = Arc::new(SessionCaches::default());
    let algebra = open.algebra(opts, &caches)?;
    let pool = open.maude_pool(opts, caches);
    let notes = BackendNotes::new(opts, &open.theory.name, &algebra);
    // A variant computation that did not finish stops the run here or in
    // the close, before the report that explains it is printed.
    let signature = open.theory.signature.clone();
    let maude_sig = open.maude_sig.clone();
    let warned = |error: LoadError, report: Option<&WfReport>| {
        print_equation_warnings(opts, &signature, &maude_sig, report, &error.to_string());
        error
    };
    let (prepared, report) = PreparedTheory::prepare(open.theory, &algebra, pool.as_deref())
        .map_err(LoadError::variants)
        .and_then(|prepared| backend_status(&algebra).map(|()| prepared))
        .map_err(|e| warned(e, None))?;
    open.report.extend(report);
    notes.author_variants(prepared.theory());
    notes.convergence();
    let checked = check_derivations(
        prepared.theory(),
        &mut open.report,
        opts,
        &algebra,
        pool.as_ref(),
        &notes,
    )
    .and_then(|checked| backend_status(&algebra).map(|()| checked))
    .map_err(|e| warned(e, Some(&open.report)))?;
    theory_marker(&prepared.theory().name, "Theory closed");
    if opts.quit_on_warning && !open.report.is_empty() {
        return Err(LoadError::Warning(open.report));
    }

    let mut theory = prepared
        .close(&algebra)
        .map_err(LoadError::variants)
        .map_err(|e| warned(e, Some(&open.report)))?;
    for f in checked.ndc_funs {
        theory.join_ndc_in_sig(f, tamarin_term::function_symbols::NdcState::IsNdc);
    }

    let auto_sources = |theory: &mut ClosedTheory| -> Result<(), LoadError> {
        if open.auto_sources {
            theory.apply_auto_sources(
                algebra.clone(),
                pool.clone(),
                Some(&checked.cache),
                opts.parameters,
            )?;
        }
        Ok(())
    };
    auto_sources(&mut theory)?;
    let mut pe_trace = String::new();
    if let Some(style) = opts.partial_evaluation {
        pe_trace = theory
            .apply_partial_evaluation(&algebra, pool.as_deref(), style)
            .map_err(|e| {
                LoadError::Other(format!("partial evaluation of {in_file} failed: {e}"))
            })?;
        auto_sources(&mut theory)?;
    }
    backend_status(&algebra).map_err(|e| warned(e, Some(&open.report)))?;
    Ok(ClosedTheoryLoad {
        theory,
        wf_report: open.report,
        algebra,
        maude_pool: pool,
        ndc_cache: checked.cache,
        cut: open.cut,
        pe_trace,
        _notes: notes,
    })
}

/// HS `lemmaSelector` (TheoryLoader.hs): `[]`, `[""]` and `["",""]` select
/// every lemma; otherwise a pattern ending in `*` matches by prefix and any
/// other pattern (a bare `""` included) by exact name.
pub fn lemma_matches(filter: &[String], lemma_name: &str) -> bool {
    match filter.len() {
        0 => return true,
        1 if filter[0].is_empty() => return true,
        2 if filter[0].is_empty() && filter[1].is_empty() => return true,
        _ => {}
    }
    filter.iter().any(|pat| match pat.strip_suffix('*') {
        Some(prefix) => lemma_name.starts_with(prefix),
        None => pat == lemma_name,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `configStopOnTrace` precedence: the CLI value wins, and the block's
    /// value is read, and so validated, only in prove mode.
    #[test]
    fn effective_cut_follows_config_stop_on_trace() {
        let block = |raw: &str| ConfigBlock {
            stop_on_trace: Some(raw.to_string()),
            ..ConfigBlock::default()
        };
        let mut opts = TheoryLoadOptions::new(String::new());
        let cut = |opts: &TheoryLoadOptions, config: &ConfigBlock| {
            effective_cut(opts, config).map_err(|e| match e {
                LoadError::Other(message) => message,
                _ => unreachable!(),
            })
        };
        assert_eq!(cut(&opts, &block("bfs")), Ok(CutStrategy::Dfs));
        assert_eq!(cut(&opts, &block("xyz")), Ok(CutStrategy::Dfs));
        opts.prove_mode = true;
        assert_eq!(cut(&opts, &ConfigBlock::default()), Ok(CutStrategy::Dfs));
        assert_eq!(cut(&opts, &block("BFS")), Ok(CutStrategy::Bfs));
        assert_eq!(
            cut(&opts, &block("xyz")),
            Err("configuration block: unknown stop-on-trace method: xyz".to_string())
        );
        opts.stop_on_trace = Some(CutStrategy::SeqDfs);
        assert_eq!(cut(&opts, &block("xyz")), Ok(CutStrategy::SeqDfs));
        opts.prove_mode = false;
        assert_eq!(cut(&opts, &block("bfs")), Ok(CutStrategy::SeqDfs));
    }
}
