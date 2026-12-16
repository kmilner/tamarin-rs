//! Checked reduction and the variant certificate check on the table of the
//! theory: the rules of its enabled builtins, which the exports add, and its
//! user rules.
use super::{total, Packet};
use crate::lean_unification::{
    initialize, Error, MatchRows, Theory, Watch, WordSlice, LEAN_THREAD,
};
use crate::lterm::{LNTerm, LVar};
use crate::maude_sig::MaudeSig;
use crate::rewriting::RRule;
use crate::term::Term;
use crate::vterm::Lit;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::sync::Arc;
use tamarin_utils::cancellation;

use tamarin_algebra_sys::{
    tamarin_lean_theory_certify, tamarin_lean_theory_path_reduce, tamarin_lean_theory_reduce,
    tamarin_lean_theory_refute, tamarin_lean_theory_variant_check,
};

/// How a proved export settled one normalization request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Reduced {
    /// The single-path export on a table the certifier accepted.
    Certified(LNTerm),
    /// The single-path export on a table the certifier did not accept: an
    /// irreducible reduct of the input that keeps its sorts. It is the
    /// normal form only under the premise that the table is convergent.
    Path(LNTerm),
    /// The table is not certified and the caller did not ask for a path.
    Undecided,
    /// The term or a rule is outside the module's declarations.
    Unsupported,
}

/// Whether a term is its own normal form, by [`ReductionTable::normal`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Normality {
    /// The reply of the export on a table the certifier accepted is (true)
    /// or is not (false) the term.
    Certified(bool),
    /// The reply of the single-path export on any other table is (true) or
    /// is not (false) the term. Either verdict is proved without the premise
    /// that the table is convergent: the reply is an irreducible reduct of
    /// the term (`theoryPathReduce_correct`), and a reduct of an irreducible
    /// term is that term modulo AC and C (`normal_reduces_equiv`).
    Path(bool),
    /// As [`Reduced::Undecided`].
    Undecided,
    /// As [`Reduced::Unsupported`].
    Unsupported,
}

/// The session's rewrite table in wire form, with the certifier's verdict.
///
/// The table is the theory description and the user rules: their node rows,
/// numbered from 0, and their (lhs, rhs) roots. The rules of the enabled
/// builtins are not among them; the exports add those. Every request passes
/// these words unchanged, and the rows of its terms separately, numbered
/// from 0, over the same variables and names. Lean's
/// `theoryReduce_certified` and `theoryVariantCheck_certified` take
/// `theoryCertify = .accepted` on exactly those table words as their
/// hypothesis, so the verdict cached here is the premise of every such call.
pub(crate) struct ReductionTable {
    packet: Packet,
    certified: bool,
    /// Whether the refuter proved that the table is not convergent
    /// (`theoryRefute_sound`). Asked only of a table the certifier did not
    /// accept on the ladder of depths; `false` carries no information.
    refuted: bool,
    /// Nanoseconds the refuter took, for the session summary; zero when it
    /// was not asked.
    refute_nanos: u64,
    /// Time spent by [`Self::reduce`], for the session summary.
    timing: ReduceTiming,
    /// The verdicts of [`Self::normal`] by the words of their request.
    normal_words: std::sync::Mutex<rustc_hash::FxHashMap<Box<[u64]>, Normality>>,
    /// The depths the certifier was asked at when the table was built, in
    /// order.
    #[cfg(test)]
    certify_depths: Vec<u64>,
}

/// The calls of [`ReductionTable::reduce`] and the nanoseconds they spent
/// encoding the term, in the exports and decoding the reply.
#[derive(Default)]
struct ReduceTiming {
    calls: std::sync::atomic::AtomicU64,
    word_hits: std::sync::atomic::AtomicU64,
    encode: std::sync::atomic::AtomicU64,
    export: std::sync::atomic::AtomicU64,
    decode: std::sync::atomic::AtomicU64,
}

impl ReduceTiming {
    fn add(counter: &std::sync::atomic::AtomicU64, since: std::time::Instant) {
        counter.fetch_add(
            since.elapsed().as_nanos() as u64,
            std::sync::atomic::Ordering::Relaxed,
        );
    }
}

/// The rules of `sig` that are not rules of an enabled builtin theory
/// (Diffie-Hellman, bilinear pairing, exclusive or): the equations of the
/// file and those of the rule-carrying builtins such as pairing. A rule that
/// is also a builtin rule is left to the exports, which add every builtin
/// rule, so no rule is sent twice.
pub(crate) fn user_rules(sig: &MaudeSig) -> Vec<RRule<LNTerm>> {
    let mut builtin = BTreeSet::new();
    if sig.enable_dh {
        builtin.extend(crate::builtin::dh_rules());
    }
    if sig.enable_bp {
        builtin.extend(crate::builtin::bp_rules());
    }
    if sig.enable_xor {
        builtin.extend(crate::builtin::xor_rules());
    }
    sig.rrules()
        .into_iter()
        .filter(|rule| !builtin.contains(rule))
        .collect()
}

/// Rewrite depth requested from the certifier.
const CERTIFIER_DEPTH: u64 = 4;
/// Rewrite depths of the further requests, each made only while the
/// certifier ran out of budget ([`Certification::OutOfBudget`]) at every
/// depth before it. A rejection holds at every depth
/// (`theoryCertify_rejected`), so a rejected table is not asked again. The
/// verdict is sound at every depth. A rule whose normal forms lie deeper
/// than the first depth (a chain of rules, or a right side that another rule
/// rewrites) is accepted from 16. Left sides that nest defined symbols are
/// accepted from about 64 for a trapdoor commitment and from 352 for the
/// 8-ary malleable commitment of the Bluetooth model; at 384 the trapdoor of
/// regression/diff/issue223 takes no longer than at 64 (11 to 13 ms), so one
/// request serves both. A table still out of budget at the last depth costs
/// all three requests: at most 5 ms on the corpus.
const CERTIFIER_RETRY_DEPTHS: [u64; 2] = [16, 384];
/// Work allowance of the refuter, which bounds the rewrite tree it explores
/// from each left side of the table, builtin rules included. On the 15
/// tables of the corpus the certifier refuses, the refuter takes at most
/// 11 ms with the rules of Diffie-Hellman (and bilinear pairing) and at
/// most 3 ms on the others; the 13 it refutes have the left side
/// `unionUD(add(x, y))`, with the reducts `x` and `y`.
const REFUTER_WORK: u64 = 1 << 16;
/// Initial rewrite depth of the single-path exports, doubled on request.
const PATH_DEPTH: u64 = 1 << 16;

/// The certifier's verdict on a table at one depth (Lean's `CertifyVerdict`,
/// the `uint8_t` of `tamarin_lean_theory_certify`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Certification {
    /// 1: the table is certified (`theoryCertify_sound`), and so at every
    /// larger depth (`theoryCertify_mono`).
    Accepted,
    /// 0: no depth accepts the table (`theoryCertify_rejected`), so a larger
    /// depth is no use.
    Rejected,
    /// 2: the work the depth gives ran out before the certifier accepted; a
    /// larger depth may accept the table, reject it or run out again.
    OutOfBudget,
}

/// The certifier's verdict on the table of `packet` at rewrite depth `fuel`:
/// the rules of the theory's builtins and the user rules the packet holds.
fn certify(packet: &Packet, fuel: u64) -> Result<Certification, Error> {
    let theory = packet.theory()?;
    initialize()?;
    let rows = packet.rows();
    // SAFETY: the shim copies all words while the borrowed slices are live.
    let verdict = LEAN_THREAD.with(|_| unsafe {
        tamarin_lean_theory_certify(
            theory.flags(),
            WordSlice::new(theory.free()),
            theory.ac(),
            rows.as_ptr(),
            rows.len(),
            WordSlice::new(&packet.equations),
            fuel,
        )
    });
    match verdict {
        0 => Ok(Certification::Rejected),
        1 => Ok(Certification::Accepted),
        2 => Ok(Certification::OutOfBudget),
        status => Err(Error::InvalidStatus(status)),
    }
}

/// Whether the refuter proves that the table of `packet` is not convergent:
/// the left side of one of its rules, builtin or user rule, has two
/// irreducible reducts that differ modulo AC and C (`theoryRefute_sound`).
/// `fuel` bounds the rewrite tree the refuter explores from each left side.
fn refute(packet: &Packet, fuel: u64) -> Result<bool, Error> {
    let theory = packet.theory()?;
    initialize()?;
    let rows = packet.rows();
    // SAFETY: the shim copies all words while the borrowed slices are live.
    let verdict = LEAN_THREAD.with(|_| unsafe {
        tamarin_lean_theory_refute(
            theory.flags(),
            WordSlice::new(theory.free()),
            theory.ac(),
            rows.as_ptr(),
            rows.len(),
            WordSlice::new(&packet.equations),
            fuel,
        )
    });
    match verdict {
        0 => Ok(false),
        1 => Ok(true),
        status => Err(Error::InvalidStatus(status)),
    }
}

/// The export that answers one normalization request.
#[derive(Clone, Copy)]
enum Kernel {
    Certified,
    Path,
}

/// What the certificate checker said about a proposed family of variants.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FamilyCheck {
    /// Every member is normal, a member subsumes the query, and every
    /// one-step narrowing successor of a member is subsumed by a member. On a
    /// canonical table the family is a complete set of variants.
    Accepted,
    /// The family is not a certificate: `reason` is 1 when member `member`
    /// is not normal, 2 when no member subsumes the query, and 3 when a
    /// narrowing successor of member `member` is not covered.
    Rejected { reason: u8, member: u64 },
    /// The checker ran out of budget before it decided: a rewrite path was
    /// longer than its depth, or the family has more positions to narrow
    /// than its work bound.
    OutOfBudget,
    /// The checker did not decide: the rule shapes are outside its domain,
    /// or the request is outside the module's declarations.
    Undecided,
}

impl ReductionTable {
    /// The table of `sig` over `theory`, the description of `sig`. `None`
    /// when a rule mentions an operator outside the theory.
    pub(crate) fn new(theory: &Arc<Theory>, sig: &MaudeSig) -> Result<Option<Self>, Error> {
        let mut packet = Packet::over(theory);
        // The name constants of the equations take the ids
        // `ConvCtx::with_names` gives them, 0 to n-1, so that the contract
        // export of Maude's listings reads a name of its query as the same
        // atom as that name in the table (`SessionWire.name`). Every other
        // request extends this numbering (`Packet::further`).
        for name in crate::maude_types::equation_names(sig) {
            packet.names.intern(name).ok_or(Error::InvalidStatus(255))?;
        }
        for rule in user_rules(sig) {
            cancellation::check().map_err(|_| Error::Cancelled)?;
            let (Some(lhs), Some(rhs)) = (
                packet.encode_theory(&rule.lhs),
                packet.encode_theory(&rule.rhs),
            ) else {
                return Ok(None);
            };
            packet.equations.extend([lhs, rhs]);
        }
        // A larger depth is asked only while the certifier is out of budget:
        // an acceptance or a rejection is final.
        #[cfg(test)]
        let mut certify_depths = vec![CERTIFIER_DEPTH];
        let mut verdict = certify(&packet, CERTIFIER_DEPTH)?;
        for depth in CERTIFIER_RETRY_DEPTHS {
            if verdict != Certification::OutOfBudget {
                break;
            }
            verdict = certify(&packet, depth)?;
            #[cfg(test)]
            certify_depths.push(depth);
        }
        let certified = verdict == Certification::Accepted;
        // Only a table the ladder did not accept pays for the refuter.
        let started = std::time::Instant::now();
        let refuted = !certified && refute(&packet, REFUTER_WORK)?;
        let refute_nanos = if certified {
            0
        } else {
            started.elapsed().as_nanos() as u64
        };
        Ok(Some(Self {
            packet,
            certified,
            refuted,
            refute_nanos,
            timing: ReduceTiming::default(),
            normal_words: Default::default(),
            #[cfg(test)]
            certify_depths,
        }))
    }

    /// The certifier's verdict on this table at rewrite depth `fuel`.
    #[cfg(test)]
    pub(super) fn verdict_at(&self, fuel: u64) -> Result<Certification, Error> {
        certify(&self.packet, fuel)
    }

    /// Whether the certifier accepts this table at rewrite depth `fuel`.
    #[cfg(test)]
    pub(super) fn certifies(&self, fuel: u64) -> Result<bool, Error> {
        Ok(self.verdict_at(fuel)? == Certification::Accepted)
    }

    pub(crate) fn certified(&self) -> bool {
        self.certified
    }

    /// Whether the refuter proved that the table is not convergent modulo
    /// AC and C: some term has two irreducible reducts that differ modulo
    /// those laws (`theoryRefute_sound`). Never true of a certified table
    /// (`theoryRefute_certified`).
    pub(crate) fn refuted(&self) -> bool {
        self.refuted
    }

    /// Milliseconds the refuter took when the table was built; zero when the
    /// certifier accepted the table and the refuter was not asked.
    pub(crate) fn refute_ms(&self) -> f64 {
        self.refute_nanos as f64 / 1e6
    }

    /// One line on the time [`Self::reduce`] spent, if it was called.
    pub(crate) fn timing_report(&self) -> Option<String> {
        use std::sync::atomic::Ordering::Relaxed;
        let t = &self.timing;
        let calls = t.calls.load(Relaxed);
        let ms = |n: &std::sync::atomic::AtomicU64| n.load(Relaxed) as f64 / 1e6;
        (calls != 0).then(|| {
            format!(
                "[REDUCE_EXPORT] calls={calls} word_hits={} ms_encode={:.1} ms_export={:.1} ms_decode={:.1}",
                t.word_hits.load(Relaxed),
                ms(&t.encode),
                ms(&t.export),
                ms(&t.decode),
            )
        })
    }

    /// The table words, as the certifier saw them.
    pub(super) fn packet(&self) -> &Packet {
        &self.packet
    }

    /// Normalize `input`. On a table the certifier did not accept the
    /// single-path export answers when `follow_path` is set, and the reply is
    /// [`Reduced::Undecided`] otherwise: nothing proves that a table without
    /// a certificate has one normal form per term.
    ///
    /// The single-path exports look for the first match of a rule, which can
    /// take time exponential in the width of an AC product. Each of their
    /// calls stops, with [`Error::Cancelled`] or [`Error::SearchBudget`], when
    /// the request is cancelled or the call takes more than `work` search
    /// steps (zero for no bound).
    pub(crate) fn reduce(
        &self,
        input: &LNTerm,
        follow_path: bool,
        work: u64,
    ) -> Result<Reduced, Error> {
        let started = std::time::Instant::now();
        self.timing
            .calls
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let mut term = self.packet.further();
        let Some(root) = term.encode_theory(input) else {
            return Ok(Reduced::Unsupported);
        };
        ReduceTiming::add(&self.timing.encode, started);
        self.reduce_encoded(&term, root, input, follow_path, work)
    }

    /// Whether `input`, which the caller built through the smart
    /// constructors, is its own normal form: [`Self::reduce`] with the reply
    /// compared with `input`, on the same exports and with the same
    /// declines, and whether the verdict came from the memo. A reply is a function of the words of the request, so the
    /// verdict is memoised by those words: the rows of the term and its root,
    /// in which variables and names are numbered by first occurrence. Two
    /// terms with the same words are the same term up to an injective
    /// renaming of variables and names that keeps their sorts, and the reply
    /// on either decodes to the other's under the same renaming, so the
    /// comparison has the same outcome.
    pub(crate) fn normal(
        &self,
        input: &LNTerm,
        follow_path: bool,
        work: u64,
    ) -> Result<(Normality, bool), Error> {
        let started = std::time::Instant::now();
        let mut term = self.packet.further();
        let Some(root) = term.encode_theory(input) else {
            return Ok((Normality::Unsupported, false));
        };
        let key = term.term_words(root);
        ReduceTiming::add(&self.timing.encode, started);
        if let Some(&verdict) = self.normal_words.lock().unwrap().get(&key) {
            self.timing
                .word_hits
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            return Ok((verdict, true));
        }
        self.timing
            .calls
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let verdict = match self.reduce_encoded(&term, root, input, follow_path, work)? {
            Reduced::Certified(reply) => Normality::Certified(reply == *input),
            Reduced::Path(reply) => Normality::Path(reply == *input),
            Reduced::Undecided => return Ok((Normality::Undecided, false)),
            Reduced::Unsupported => return Ok((Normality::Unsupported, false)),
        };
        self.normal_words.lock().unwrap().insert(key, verdict);
        Ok((verdict, false))
    }

    /// [`Self::reduce`] on the term at `root` of `term`, a block of rows that
    /// follows the table, which encodes `input`.
    fn reduce_encoded(
        &self,
        term: &Packet,
        root: u64,
        input: &LNTerm,
        follow_path: bool,
        work: u64,
    ) -> Result<Reduced, Error> {
        initialize()?;
        let theory = self.packet.theory()?;
        // The table rows are word for word the rows the certifier saw; the
        // rows of the term are numbered from 0.
        let table = self.packet.rows();
        let extra = term.rows();
        let rules = &self.packet.equations;
        let kernel = if self.certified {
            Kernel::Certified
        } else if follow_path {
            Kernel::Path
        } else {
            return Ok(Reduced::Undecided);
        };
        let mut fuel = PATH_DEPTH;
        LEAN_THREAD.with(|_| loop {
            cancellation::check().map_err(|_| Error::Cancelled)?;
            let exported = std::time::Instant::now();
            let mut watch = Watch::new("reduction", work);
            // SAFETY: all slices and the watch live through the call.
            // MatchRows owns the returned array. `table` is at most the
            // number of rows.
            let raw = unsafe {
                let reduce = match kernel {
                    Kernel::Certified => tamarin_lean_theory_reduce,
                    Kernel::Path => tamarin_lean_theory_path_reduce,
                };
                reduce(
                    theory.flags(),
                    WordSlice::new(theory.free()),
                    theory.ac(),
                    table.as_ptr(),
                    table.len(),
                    WordSlice::new(rules),
                    extra.as_ptr(),
                    extra.len(),
                    root,
                    fuel,
                    watch.raw(),
                )
            };
            // A stopped call returned no reply.
            watch.finish()?;
            ReduceTiming::add(&self.timing.export, exported);
            let reply = MatchRows::new(raw)?;
            match (total::header(&reply)?, reply.rows(0), kernel) {
                // More depth always settles a certified table; the reply is
                // never read as an answer before it does. A path on any other
                // table ends whenever the table terminates.
                (3, 1, _) if fuel < u64::MAX => {
                    fuel = fuel.saturating_mul(2);
                }
                // The table is not range restricted, or the reduct lost a sort.
                (2, 1, Kernel::Path) => return Ok(Reduced::Unsupported),
                (1, 2, _) => {
                    let decoded = std::time::Instant::now();
                    let result = read_normal_form(term, &reply, input)?;
                    ReduceTiming::add(&self.timing.decode, decoded);
                    return Ok(match kernel {
                        Kernel::Certified => Reduced::Certified(result),
                        Kernel::Path => Reduced::Path(result),
                    });
                }
                _ => return Err(Error::InvalidStatus(255)),
            }
        })
    }

    /// Ask the certificate checker whether `family` is a complete set of
    /// variants of `query`. `fuel` bounds every rewrite path the checker
    /// follows. `work`, when nonzero, bounds the positions at which the
    /// closure test looks for narrowing steps, added up over the members
    /// ([`Self::variant_check_charge`]): the members whose running total
    /// stays within it are tested, and the reply is then out of budget
    /// unless that was every member. Neither bounds the time spent inside
    /// the unifier on one member. The call is interruptible instead: it
    /// stops, with [`Error::Cancelled`] or [`Error::SearchBudget`], when the
    /// request is cancelled or the call takes more than `search` search steps
    /// (zero for no bound), and then decides nothing.
    ///
    /// A family whose member binds a variable twice, or binds a variable that
    /// is not the query's, is not sent: it is [`FamilyCheck::Undecided`].
    ///
    /// A substitution of a family has a fresh range: a variable of an image
    /// is distinct from every variable of the query, whatever it is called.
    /// The checker reads each row as an ordinary substitution in which an
    /// unlisted variable keeps itself, so a range variable that is spelled
    /// like a query variable is renamed first.
    ///
    /// The request is the table packet, word for word as the certifier saw
    /// it, with the rows of the query and of the images passed separately.
    /// `theoryVariantCheck_certified` then makes an accepted family
    /// a complete set of variants whenever [`Self::certified`] holds; on any
    /// other table that conclusion needs the premise that the table is
    /// canonical.
    pub(crate) fn check_variants(
        &self,
        query: &LNTerm,
        family: &[Vec<(LVar, LNTerm)>],
        fuel: u64,
        work: u64,
        search: u64,
    ) -> Result<FamilyCheck, Error> {
        let Some(request) = self.variant_request(query, family)? else {
            return Ok(FamilyCheck::Undecided);
        };
        initialize()?;
        cancellation::check().map_err(|_| Error::Cancelled)?;
        match request.check(&self.packet, fuel, work, search)?[..] {
            [1] => Ok(FamilyCheck::Accepted),
            [2, reason @ 1..=3, member] => Ok(FamilyCheck::Rejected {
                reason: reason as u8,
                member,
            }),
            // Reason 4: a rule the checker does not narrow with.
            [2, 4, _] => Ok(FamilyCheck::Undecided),
            [3] => Ok(FamilyCheck::OutOfBudget),
            // Status 0 is a malformed packet, which includes a binding whose
            // image does not have the sort of its variable.
            [0] => Err(Error::MalformedVariants),
            _ => Err(Error::InvalidStatus(255)),
        }
    }

    /// What the closure test charges against the work bound for the whole
    /// of `family` (`VariantClosure.charge` in the Lean library): for each
    /// member, the positions that are not variables in the normal form of
    /// every instantiated observation whose query term is not a variable. An
    /// operator modulo AC of `k` arguments counts as its `k - 1` binary
    /// applications. `None` when a normal form is not available.
    ///
    /// This is a diagnostic for choosing a bound, and no part of the check.
    pub(crate) fn variant_check_charge(
        &self,
        query: &LNTerm,
        family: &[Vec<(LVar, LNTerm)>],
    ) -> Result<Option<u64>, Error> {
        fn sites(term: &LNTerm) -> u64 {
            match term {
                Term::Lit(Lit::Var(_)) => 0,
                Term::Lit(_) => 1,
                Term::App(symbol, children) => {
                    let own = if symbol.is_ac() {
                        children.len().saturating_sub(1) as u64
                    } else {
                        1
                    };
                    own + children.iter().map(sites).sum::<u64>()
                }
            }
        }
        let mut charge = 0;
        for member in family {
            let bindings = crate::subst::Subst::from_list(member.clone());
            for observation in observations(query) {
                if matches!(observation, Term::Lit(Lit::Var(_))) {
                    continue;
                }
                let instance = crate::subst::apply_vterm(&bindings, observation.clone());
                // The charge is an estimate: its reductions stop on
                // cancellation only.
                match self.reduce(&instance, true, 0)? {
                    Reduced::Certified(value) | Reduced::Path(value) => {
                        charge += sites(&value);
                    }
                    Reduced::Unsupported | Reduced::Undecided => return Ok(None),
                }
            }
        }
        Ok(Some(charge))
    }

    /// The rows of the query and the family that follow the table. `None`
    /// when a term is outside the theory, or a member binds a variable twice
    /// or binds one that is not the query's.
    fn variant_request(
        &self,
        query: &LNTerm,
        family: &[Vec<(LVar, LNTerm)>],
    ) -> Result<Option<VariantRequest>, Error> {
        use crate::lterm::HasFrees;
        let mut packet = self.packet.further();
        let encode = |packet: &mut Packet, term: &LNTerm| packet.encode_theory(term);
        let mut roots = Vec::new();
        for observation in observations(query) {
            let Some(root) = encode(&mut packet, observation) else {
                return Ok(None);
            };
            roots.push(root);
        }
        let scope: FxHashSet<LVar> = crate::lterm::frees(query).into_iter().collect();
        let mut top = scope.iter().map(|v| v.idx).max().unwrap_or(0);
        for (_, image) in family.iter().flatten() {
            image.for_each_free(&mut |v| top = top.max(v.idx));
        }
        let mut members = Vec::with_capacity(family.len());
        let mut keyed: FxHashSet<LVar> = FxHashSet::default();
        for member in family {
            cancellation::check().map_err(|_| Error::Cancelled)?;
            // The checker certifies the first binding of a repeated variable
            // and only the bindings of the query's variables; the prover
            // reads a member as a map, keeping the last binding, and keeps
            // every binding. A member that binds a variable twice or binds a
            // variable outside the query is not sent, as
            // `unify_check::write_member` does not write one.
            keyed.clear();
            if member
                .iter()
                .any(|(key, _)| !scope.contains(key) || !keyed.insert(*key))
            {
                return Ok(None);
            }
            let mut renamed: FxHashMap<LVar, LVar> = FxHashMap::default();
            let mut overflow = false;
            let mut row = Vec::with_capacity(2 * member.len());
            for (key, image) in member {
                let image = image.clone().map_free(&mut |v| {
                    if !scope.contains(&v) {
                        return v;
                    }
                    *renamed.entry(v).or_insert_with(|| {
                        match top.checked_add(1) {
                            Some(next) => top = next,
                            None => overflow = true,
                        }
                        LVar { idx: top, ..v }
                    })
                });
                let (Some(key), Some(image)) = (
                    encode(&mut packet, &Term::Lit(Lit::Var(*key))),
                    encode(&mut packet, &image),
                ) else {
                    return Ok(None);
                };
                row.extend([key, image]);
            }
            if overflow {
                return Ok(None);
            }
            members.push(row);
        }
        Ok(Some(VariantRequest {
            packet,
            roots,
            members,
        }))
    }
}

/// One request to the certificate checker: the rows of the observed terms
/// and of the images, numbered from 0, the roots of the observed terms, and
/// one row of (variable, image) node pairs per member.
struct VariantRequest {
    packet: Packet,
    roots: Vec<u64>,
    members: Vec<Vec<u64>>,
}

impl VariantRequest {
    /// The single status row of the checker's reply on `table`.
    fn check(&self, table: &Packet, fuel: u64, work: u64, search: u64) -> Result<Vec<u64>, Error> {
        let theory = table.theory()?;
        let rules = &table.equations;
        let table = table.rows();
        let rows = self.packet.rows();
        let members: Vec<WordSlice> = self.members.iter().map(|row| WordSlice::new(row)).collect();
        LEAN_THREAD.with(|_| {
            let mut watch = Watch::new("variant check", search);
            // SAFETY: all slices and the watch live through the call.
            // MatchRows owns the returned array.
            let raw = unsafe {
                tamarin_lean_theory_variant_check(
                    theory.flags(),
                    WordSlice::new(theory.free()),
                    theory.ac(),
                    table.as_ptr(),
                    table.len(),
                    WordSlice::new(rules),
                    rows.as_ptr(),
                    rows.len(),
                    WordSlice::new(&self.roots),
                    members.as_ptr(),
                    members.len(),
                    fuel,
                    work,
                    watch.raw(),
                )
            };
            // A stopped call returned no reply.
            watch.finish()?;
            let reply = MatchRows::new(raw)?;
            if reply.count() != 1 || reply.rows(0) != 1 {
                return Err(Error::InvalidStatus(255));
            }
            let mut words = vec![0; reply.row_size(0, 0)?];
            if reply.copy_row(0, 0, &mut words)? != words.len() {
                return Err(Error::InvalidStatus(255));
            }
            Ok(words)
        })
    }
}

fn read_normal_form(packet: &Packet, reply: &MatchRows, input: &LNTerm) -> Result<LNTerm, Error> {
    let mut words = vec![0; reply.row_size(0, 1)?];
    if reply.copy_row(0, 1, &mut words)? != words.len() {
        return Err(Error::InvalidStatus(255));
    }
    let result = packet.read_term(&words)?;
    let scope = crate::lterm::frees(input);
    if crate::lterm::frees(&result)
        .iter()
        .any(|v| scope.binary_search(v).is_err())
    {
        return Err(Error::InvalidStatus(255));
    }
    Ok(result)
}

/// Normalize the submitted term against the full active table of a theory
/// that the caller takes to be convergent, as the name says. On a table the
/// certifier accepts the reply is the unique normal form, and that is proved.
/// On any other table it is an irreducible reduct along one rewrite path
/// that keeps the sorts of the term, which is the normal form under the
/// caller's premise. `None` when the table is not range restricted, a reduct
/// lost a sort or the request is outside the theory's operators.
pub fn reduction_for_convergent_theory(
    sig: &MaudeSig,
    input: &LNTerm,
) -> Result<Option<LNTerm>, Error> {
    let Some(theory) = Theory::new(sig) else {
        return Ok(None);
    };
    let Some(table) = ReductionTable::new(&Arc::new(theory), sig)? else {
        return Ok(None);
    };
    Ok(match table.reduce(input, true, 0)? {
        Reduced::Certified(result) | Reduced::Path(result) => Some(result),
        Reduced::Undecided | Reduced::Unsupported => None,
    })
}

/// The observations of a variant request: the arguments of a fact, or the
/// term itself.
fn observations(query: &LNTerm) -> &[LNTerm] {
    match query {
        Term::App(crate::function_symbols::FunSym::List, ts) => ts.as_ref(),
        _ => std::slice::from_ref(query),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::function_symbols::AcSym;
    use crate::lterm::{pub_term, LSort};
    use crate::maude_sig::{mset_maude_sig, pair_maude_sig};
    use crate::term::f_app_ac;
    use std::time::{Duration, Instant};

    fn session_table(sig: &MaudeSig) -> ReductionTable {
        let theory = Arc::new(Theory::new(sig).unwrap());
        ReductionTable::new(&theory, sig).unwrap().unwrap()
    }

    /// The identity family for a multiset of `factors` distinct public names
    /// and one variable of sort Node, which makes the product kind-level.
    fn kind_level_identity(factors: u64) -> (FamilyCheck, Duration) {
        let sig = pair_maude_sig().merge(mset_maude_sig());
        let table = session_table(&sig);
        assert!(table.certified());
        let mut terms: Vec<LNTerm> = (0..factors).map(|i| pub_term(format!("p{i}"))).collect();
        terms.push(Term::Lit(Lit::Var(LVar::new("outside", LSort::Node, 0))));
        let query = f_app_ac(AcSym::Union, terms);
        let start = Instant::now();
        let verdict = table
            .check_variants(&query, &[Vec::new()], 1 << 16, 0, 0)
            .unwrap();
        (verdict, start.elapsed())
    }

    /// The checker certifies the first binding of a repeated variable and
    /// says nothing of a binding outside the query, while the prover keeps
    /// the last binding and every binding: such a member is not sent. On the
    /// pairing table and the observations `fst(z), z`, the checker accepts
    /// `{z ↦ z}, {z ↦ pair(x, y), z ↦ x}` read its way, and the prover's
    /// reading `{z ↦ z}, {z ↦ x}` is incomplete.
    #[test]
    fn a_member_with_a_repeated_or_foreign_key_is_not_certified() {
        use crate::function_symbols::{fst_sym, pair_sym, FunSym};
        let sig = pair_maude_sig();
        let table = session_table(&sig);
        assert!(table.certified());
        let var = |name: &str, idx| Term::Lit(Lit::Var(LVar::new(name, LSort::Msg, idx)));
        let app = |f, args: Vec<LNTerm>| Term::App(FunSym::NoEq(f), args.into());
        let (z, x, y) = (var("z", 0), var("x", 1), var("y", 2));
        let key = |name: &str, idx| LVar::new(name, LSort::Msg, idx);
        let query = Term::App(
            FunSym::List,
            vec![app(fst_sym(), vec![z.clone()]), z.clone()].into(),
        );
        let pair = app(pair_sym(), vec![x.clone(), y]);
        let check = |family: &[Vec<(LVar, LNTerm)>]| {
            table.check_variants(&query, family, 1 << 16, 0, 0).unwrap()
        };
        let identity = vec![(key("z", 0), z.clone())];
        assert_eq!(
            check(&[identity.clone(), vec![(key("z", 0), pair.clone())]]),
            FamilyCheck::Accepted
        );
        assert_eq!(
            check(&[
                identity.clone(),
                vec![(key("z", 0), pair.clone()), (key("z", 0), x)]
            ]),
            FamilyCheck::Undecided
        );
        assert_eq!(
            check(&[
                identity,
                vec![(key("z", 0), pair.clone()), (key("w", 3), pair)]
            ]),
            FamilyCheck::Undecided
        );
    }

    /// The class the certifier is proved to accept
    /// (`theoryCertify_subterm`): constructor-pattern rules whose
    /// results are subterms or constants. The builtin tables without an AC
    /// operator are of that shape, `verify` returning `true` included.
    #[test]
    fn constructor_pattern_tables_are_certified() {
        use crate::maude_sig::{
            asym_enc_maude_sig, hash_maude_sig, signature_maude_sig, sym_enc_maude_sig,
        };
        let sig = pair_maude_sig()
            .merge(sym_enc_maude_sig())
            .merge(asym_enc_maude_sig())
            .merge(signature_maude_sig())
            .merge(hash_maude_sig());
        assert!(!sig.rrules().is_empty());
        assert!(session_table(&sig).certified());
    }

    /// `unionUD(add(x, y)) = x` with `add` AC, the equation of the csf26-ac
    /// theories: its left side matches itself in two ways and reduces to
    /// `x` and to `y`, so the table is not convergent, and the refuter, asked
    /// once the certifier did not accept, proves it. A certified table is
    /// never refuted (`theoryRefute_certified`) and the refuter is not
    /// asked; `dup(x) = twice(x, x)` is convergent, so the refuter finds
    /// nothing although the certifier refuses it. The certifier rejects both
    /// refused tables at the first depth, so neither is asked again.
    #[test]
    fn a_left_side_with_two_matches_is_refuted() {
        use crate::function_symbols::{AcFctSym, Constructability, NdcState, NoEqSym, Privacy};
        use crate::rewriting::RRule;
        use crate::subterm_rule::rrule_to_ctxt_st_rule;
        use crate::term::f_app_no_eq;
        let v = |name: &str| Term::Lit(Lit::Var(LVar::new(name, LSort::Msg, 0)));
        let add = AcFctSym::new(
            b"add",
            Privacy::Public,
            Constructability::Constructor,
            NdcState::NotNdc,
        );
        let union = NoEqSym::new(b"unionUD", 1, Privacy::Public, Constructability::Destructor);
        let lhs = f_app_no_eq(
            union,
            vec![f_app_ac(AcSym::AcFct(add), vec![v("x"), v("y")])],
        );
        let mut sig = pair_maude_sig();
        sig.st_fun_syms.insert(union);
        sig.st_ac_fun_syms.insert(add);
        sig.st_rules
            .insert(rrule_to_ctxt_st_rule(&RRule::new(lhs, v("x"))).unwrap());
        let refuted = session_table(&sig.refresh());
        assert!(!refuted.certified());
        assert!(refuted.refuted());
        assert_eq!(refuted.certify_depths, [CERTIFIER_DEPTH]);

        let certified = session_table(&pair_maude_sig());
        assert!(certified.certified());
        assert!(!certified.refuted());
        assert_eq!(certified.certify_depths, [CERTIFIER_DEPTH]);

        let (dup, twice) = (
            NoEqSym::new(b"dup", 1, Privacy::Public, Constructability::Constructor),
            NoEqSym::new(b"twice", 2, Privacy::Public, Constructability::Constructor),
        );
        let mut sig = pair_maude_sig();
        sig.st_fun_syms.extend([dup, twice]);
        // Not a subterm rule: the right side is not below the left side.
        sig.st_rules.insert(crate::subterm_rule::CtxtStRule::new(
            f_app_no_eq(dup, vec![v("x")]),
            crate::subterm_rule::StRhs {
                positions: Vec::new(),
                term: f_app_no_eq(twice, vec![v("x"), v("x")]),
            },
        ));
        let convergent = session_table(&sig.refresh());
        assert!(!convergent.certified());
        assert!(!convergent.refuted());
        assert_eq!(convergent.certify_depths, [CERTIFIER_DEPTH]);
    }

    /// A rejection holds at every depth (`theoryCertify_rejected`), so the
    /// ladder asks the certifier once. `dup(x) = twice(x, x)` copies its
    /// variable, a check that reads no budget: the certifier rejects the
    /// table at the first depth and at every larger one
    /// (`theoryCertify_rejected_mono`).
    #[test]
    fn a_rejected_table_is_asked_once() {
        use crate::function_symbols::{Constructability, NoEqSym, Privacy};
        use crate::term::f_app_no_eq;
        let v = |name: &str| Term::Lit(Lit::Var(LVar::new(name, LSort::Msg, 0)));
        let (dup, twice) = (
            NoEqSym::new(b"dup", 1, Privacy::Public, Constructability::Constructor),
            NoEqSym::new(b"twice", 2, Privacy::Public, Constructability::Constructor),
        );
        let mut sig = pair_maude_sig();
        sig.st_fun_syms.extend([dup, twice]);
        sig.st_rules.insert(crate::subterm_rule::CtxtStRule::new(
            f_app_no_eq(dup, vec![v("x")]),
            crate::subterm_rule::StRhs {
                positions: Vec::new(),
                term: f_app_no_eq(twice, vec![v("x"), v("x")]),
            },
        ));
        let table = session_table(&sig.refresh());
        assert!(!table.certified());
        assert_eq!(table.certify_depths, [CERTIFIER_DEPTH]);
        for depth in [0, CERTIFIER_DEPTH]
            .into_iter()
            .chain(CERTIFIER_RETRY_DEPTHS)
        {
            assert_eq!(
                table.verdict_at(depth).unwrap(),
                Certification::Rejected,
                "depth {depth}"
            );
        }
    }

    /// The tables of the builtins alone are accepted at every depth
    /// (`theoryCertify_builtin`); with the subterm rules of pairing,
    /// encryption, signatures and hashing beside them they are accepted at
    /// depth 0 too, as no row they add spends work. The ladder asks once.
    #[test]
    fn builtin_tables_are_accepted_at_the_first_depth() {
        use crate::maude_sig::{
            bp_maude_sig, dh_maude_sig, hash_maude_sig, signature_maude_sig, sym_enc_maude_sig,
            xor_maude_sig,
        };
        let user = || {
            pair_maude_sig()
                .merge(sym_enc_maude_sig())
                .merge(signature_maude_sig())
                .merge(hash_maude_sig())
        };
        let groups = [
            ("dh", dh_maude_sig()),
            ("dh+bp", dh_maude_sig().merge(bp_maude_sig())),
            ("dh+xor", dh_maude_sig().merge(xor_maude_sig())),
            ("xor", xor_maude_sig()),
        ];
        for (name, group) in groups {
            for (suffix, sig) in [("", group.clone()), ("+user", group.merge(user()))] {
                let table = session_table(&sig.refresh());
                assert!(table.certified(), "{name}{suffix}");
                assert_eq!(table.certify_depths, [CERTIFIER_DEPTH], "{name}{suffix}");
                assert_eq!(
                    table.verdict_at(0).unwrap(),
                    Certification::Accepted,
                    "{name}{suffix}"
                );
            }
        }
    }

    /// A trapdoor commitment beside pairing: `open(commit(m,r,td),r) = m`,
    /// `commit(m2,fake(m1,r,td,m2),td) = commit(m1,r,td)`,
    /// `open(commit(m1,r,td),fake(m1,r,td,m2)) = m2` and
    /// `fake(m1,fake(m,r,td,m1),td,m2) = fake(m,r,td,m2)`. Its left sides nest
    /// defined symbols; the certifier runs out of budget at depths 4 and 16
    /// and accepts the table at 64, and so at the last of
    /// [`CERTIFIER_RETRY_DEPTHS`]: the ladder asks all three depths. Without
    /// the last rule the table is not confluent and stays refused at every
    /// depth of the ladder.
    #[test]
    fn a_trapdoor_commitment_is_certified_on_the_retry_ladder() {
        use crate::function_symbols::{Constructability, NoEqSym, Privacy};
        use crate::rewriting::RRule;
        use crate::subterm_rule::rrule_to_ctxt_st_rule;
        use crate::term::f_app_no_eq;
        let sym = |name: &[u8], arity| {
            NoEqSym::new(name, arity, Privacy::Public, Constructability::Constructor)
        };
        let (commit, open, fake) = (sym(b"commit", 3), sym(b"open", 2), sym(b"fake", 4));
        let v = |name: &str| Term::Lit(Lit::Var(LVar::new(name, LSort::Msg, 0)));
        let (m, m1, m2, r, td) = (v("m"), v("m1"), v("m2"), v("r"), v("td"));
        let app = |f: NoEqSym, args: &[&LNTerm]| {
            f_app_no_eq(f, args.iter().map(|t| (*t).clone()).collect())
        };
        let faked = app(fake, &[&m1, &r, &td, &m2]);
        let rules = [
            RRule::new(app(open, &[&app(commit, &[&m, &r, &td]), &r]), m.clone()),
            RRule::new(
                app(commit, &[&m2, &faked, &td]),
                app(commit, &[&m1, &r, &td]),
            ),
            RRule::new(
                app(open, &[&app(commit, &[&m1, &r, &td]), &faked]),
                m2.clone(),
            ),
            RRule::new(
                app(fake, &[&m1, &app(fake, &[&m, &r, &td, &m1]), &td, &m2]),
                app(fake, &[&m, &r, &td, &m2]),
            ),
        ];
        let table = |count: usize| {
            let mut sig = pair_maude_sig();
            sig.st_fun_syms.extend([commit, open, fake]);
            for rule in &rules[..count] {
                sig.st_rules.insert(rrule_to_ctxt_st_rule(rule).unwrap());
            }
            session_table(&sig.refresh())
        };
        let convergent = table(4);
        assert!(convergent.certified());
        assert_eq!(
            convergent.certify_depths,
            [
                CERTIFIER_DEPTH,
                CERTIFIER_RETRY_DEPTHS[0],
                CERTIFIER_RETRY_DEPTHS[1]
            ]
        );
        assert_eq!(
            convergent.verdict_at(CERTIFIER_DEPTH).unwrap(),
            Certification::OutOfBudget
        );
        assert_eq!(
            convergent.verdict_at(16).unwrap(),
            Certification::OutOfBudget
        );
        assert!(convergent.certifies(64).unwrap());
        let unjoined = table(3);
        assert!(!unjoined.certified());
        for depth in CERTIFIER_RETRY_DEPTHS {
            assert!(!unjoined.certifies(depth).unwrap(), "depth {depth}");
        }
    }

    /// The table sends the rules of the file and of the rule-carrying
    /// builtins, and none of the rules of Diffie-Hellman, bilinear pairing
    /// and exclusive or, which the exports add, even where the file repeats
    /// one of them.
    #[test]
    fn the_session_table_holds_the_user_rules_alone() {
        use crate::builtin::{bp_rules, dh_rules, xor_rules};
        use crate::maude_sig::{bp_maude_sig, minimal_maude_sig, sym_enc_maude_sig, xor_maude_sig};
        let base = minimal_maude_sig(false).merge(sym_enc_maude_sig());
        let mut sig = base
            .clone()
            .merge(bp_maude_sig())
            .merge(xor_maude_sig())
            .refresh();
        assert!(sig.enable_dh);
        let users = user_rules(&sig);
        assert_eq!(users, base.rrules().into_iter().collect::<Vec<_>>());
        let builtin: BTreeSet<_> = dh_rules()
            .into_iter()
            .chain(bp_rules())
            .chain(xor_rules())
            .collect();
        assert!(users.iter().all(|rule| !builtin.contains(rule)));
        // A file equation that is a builtin rule is the builtin's.
        let (repeated, subterm) = xor_rules()
            .into_iter()
            .find_map(|rule| {
                let subterm = crate::subterm_rule::rrule_to_ctxt_st_rule(&rule)?;
                Some((rule, subterm))
            })
            .unwrap();
        sig.st_rules.insert(subterm);
        let sig = sig.refresh();
        assert!(sig.st_rules.iter().any(|r| r.to_rrule() == repeated));
        assert_eq!(user_rules(&sig), users);
        // The rows of the table are those of the user rules.
        let table = session_table(&sig);
        assert_eq!(table.packet.equations.len(), 2 * users.len());
        assert!(table.certified());
    }

    /// The closure test is not exponential in the width of a kind-level AC
    /// product: only the factors outside the sort of the operator are ever
    /// set aside. With the splits of the whole product it took 5.4 s and
    /// 1.43 GB on 20 factors and did not finish 129 under a 12 GB cap; now
    /// each check takes milliseconds. The bound of one second separates the
    /// two by orders of magnitude, and each width gets the fastest of five
    /// checks, so that a loaded machine does not fail the test.
    #[test]
    fn kind_level_product_check_is_not_exponential() {
        let mut slow = Vec::new();
        for factors in [16, 20, 129] {
            let mut fastest = Duration::MAX;
            for _ in 0..5 {
                let (verdict, elapsed) = kind_level_identity(factors);
                assert_eq!(verdict, FamilyCheck::Accepted, "{factors} factors");
                fastest = fastest.min(elapsed);
            }
            if fastest > Duration::from_secs(1) {
                slow.push(format!("{factors} factors: {fastest:?}"));
            }
        }
        assert!(slow.is_empty(), "closure test above 1 s: {slow:?}");
    }

    /// Time the certifier on the builtin group tables, alone and with the
    /// rules of pairing, symmetric encryption, signatures and hashing. Each
    /// line is `table,verdict,fastest ms,median ms` over `CERTIFY_ROUNDS`
    /// calls (default 7); `CERTIFY_ONLY` selects one table by name.
    #[test]
    #[ignore = "timing"]
    fn certify_timing() {
        use crate::maude_sig::{
            bp_maude_sig, dh_maude_sig, hash_maude_sig, signature_maude_sig, sym_enc_maude_sig,
            xor_maude_sig,
        };
        let rounds: usize = std::env::var("CERTIFY_ROUNDS")
            .ok()
            .and_then(|r| r.parse().ok())
            .unwrap_or(7);
        let only = std::env::var("CERTIFY_ONLY").ok();
        let user = || {
            pair_maude_sig()
                .merge(sym_enc_maude_sig())
                .merge(signature_maude_sig())
                .merge(hash_maude_sig())
        };
        let groups = [
            ("dh", dh_maude_sig()),
            ("dh+bp", dh_maude_sig().merge(bp_maude_sig())),
            ("dh+xor", dh_maude_sig().merge(xor_maude_sig())),
            ("xor", xor_maude_sig()),
        ];
        for (name, group) in groups {
            for (suffix, sig) in [("", group.clone()), ("+user", group.merge(user()))] {
                let label = format!("{name}{suffix}");
                if only.as_ref().is_some_and(|o| *o != label) {
                    continue;
                }
                let table = session_table(&sig.refresh());
                let mut times = Vec::new();
                for _ in 0..rounds {
                    let start = Instant::now();
                    let verdict = table.certifies(CERTIFIER_DEPTH).unwrap();
                    times.push(start.elapsed());
                    assert_eq!(verdict, table.certified());
                }
                times.sort();
                eprintln!(
                    "{label},{},{:.2},{:.2}",
                    table.certified(),
                    times[0].as_secs_f64() * 1e3,
                    times[times.len() / 2].as_secs_f64() * 1e3
                );
            }
        }
    }
}
