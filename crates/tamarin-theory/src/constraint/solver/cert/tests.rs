//! Unit tests of the recording and the writer.

use super::*;

#[test]
fn forbidden_exp_requires_a_power_without_known_base_variables() {
    use crate::constraint::constraints::LessAtom;
    use crate::constraint::solver::{context::ProofContext, contradictions::Contradiction};
    use crate::constraint::system::System;
    use crate::fact::{kd_fact, ku_fact};
    use crate::rule::Rule;
    use tamarin_term::builtin::{exp, inv, msg_var, mult, pub_var};
    use tamarin_term::maude_proc::MaudeHandle;
    let Some(mp) = tamarin_test_support::require_maude_path() else {
        return;
    };
    let h = MaudeHandle::start(&mp, tamarin_term::maude_sig::dh_maude_sig()).unwrap();
    let ctx = ProofContext::new(h, vec![]);
    let i = LVar::new("i", LSort::Node, 0);
    let j = LVar::new("j", LSort::Node, 0);
    let x = msg_var("x", 0);
    let y = msg_var("y", 0);
    let g = pub_var("g", 0);
    let z = msg_var("z", 0);
    // The cancellation rows of d_exp, with or without a factor left.
    let fields = |base: LNTerm, power: bool| {
        let (ku, conc) = if power {
            (
                mult(y.clone(), inv(z.clone())),
                exp(base.clone(), y.clone()),
            )
        } else {
            (inv(z.clone()), base.clone())
        };
        let mut sys = System::empty();
        sys.add_node(
            j,
            Rule::new(
                RuleInfo::Intr(IntrRuleACInfo::Coerce),
                vec![],
                vec![],
                vec![ku_fact(x.clone())],
            ),
        );
        sys.add_less(LessAtom::new(j, i, Reason::Adversary));
        sys.add_node(
            i,
            Rule::new(
                RuleInfo::Intr(IntrRuleACInfo::DestrRule {
                    name: b"_exp".to_vec(),
                    remaining_applications: 0,
                    rhs_is_proper_subterm: false,
                    rhs_is_constant: false,
                    funs: vec![],
                }),
                vec![kd_fact(exp(base, z.clone())), ku_fact(ku)],
                vec![kd_fact(conc)],
                vec![],
            ),
        );
        contradiction_fields(&ctx, &sys, Some(&Contradiction::ForbiddenExp))
            .unwrap()
            .into_iter()
            .collect::<BTreeMap<_, _>>()
    };
    let power = fields(g.clone(), true);
    assert_eq!(power["witness"], json!({"node": var(&i)}));
    assert!(!power.contains_key("unsupported"));
    let bare = fields(g, false);
    assert_eq!(bare["witness"], power["witness"]);
    assert_eq!(bare["unsupported"], "contradiction ForbiddenExp");
    // (a message variable in the base: Tamarin's test asks for its `KU`)
    let known = fields(x.clone(), true);
    assert_eq!(known["witness"], power["witness"]);
    assert_eq!(known["unsupported"], "contradiction ForbiddenExp");
}

/// `inTrace`: a node of the graph, the last node, or the time of an
/// unsolved action goal, in the order Tamarin's `isInTrace` asks;
/// `null` for a node of none of them.
#[test]
fn in_trace_says_why_a_node_is_in_the_trace() {
    use crate::constraint::system::System;
    let node = |n: &str| LVar::new(n, LSort::Node, 0);
    let mut sys = System::empty();
    let rule = crate::rule::Rule::new(
        RuleInfo::Intr(IntrRuleACInfo::Coerce),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    sys.add_node(node("n"), rule);
    sys.set_last_atom(Some(node("l")));
    let fa = crate::fact::proto_fact(crate::fact::Multiplicity::Linear, "A", vec![]);
    sys.add_goal(Goal::Action(node("a"), fa.clone()));
    sys.add_goal(Goal::Action(node("n"), fa.clone()));
    assert_eq!(in_trace(&sys, &node("n")), json!({"node": var(&node("n"))}));
    assert_eq!(in_trace(&sys, &node("l")), json!("last"));
    assert_eq!(in_trace(&sys, &node("a")), json!({"action": fact(&fa)}));
    assert_eq!(in_trace(&sys, &node("x")), Value::Null);
}

#[test]
fn pairing_keeps_equation_store_details() {
    let point = json!({"a":[],"f":"EMap","k":"c-builtin"});
    let product = json!({"a":[],"f":"Mult","k":"ac-builtin"});
    let unknown = json!({"a":[],"f":"Other","k":"c-builtin"});
    let xor = json!({"a":[],"f":"Xor","k":"ac-builtin"});
    assert!(!outside_builtin_in(&json!([point, product])));
    assert!(outside_builtin_in(&json!([point, unknown])));
    assert!(outside_builtin_in(&json!([point, xor])));
}

/// A `last` atom is encoded as `{"last": term}` and marks nothing: the
/// reason `last atom` is one of the initial system (`has_last_atom`),
/// which `--cert-force` writes anyway, as a contradiction the checker
/// does not have; the other reasons it does not.
#[test]
fn a_last_atom_is_a_reason_only_in_the_initial_system() {
    let i = Term::Lit(Lit::Var(BVar::Free(LVar::new("i", LSort::Node, 0))));
    let last = Guarded::Atom(ProtoAtom::Last(i.clone()));
    assert_eq!(formula(&last), json!({"ato": {"last": bterm(&i)}}));
    let neg = crate::guarded::gnot(&last);
    assert!(has_last_atom(&neg) && has_last_atom(&last));
    assert!(!has_last_atom(&Guarded::Atom(ProtoAtom::Less(
        i.clone(),
        i
    ))));
    assert!(is_forceable_reason(USER_LAST_REASON));
    assert!(is_forceable_reason(
        "contradiction NonInjectiveFactInstance"
    ));
    assert!(!is_forceable_reason("negated subterm atom"));
    assert!(!is_forceable_reason("induction"));
}

/// `from` of `eqDisj`: none on a first listing; after a `rename` that
/// re-sorts the alternatives, the index of each in the listing before;
/// the last `eqSimp` is the listing a snapshot refers to; a source
/// case's listings, renamed by the application's `inst`, are those of
/// the ids `disjImport` gives them.
#[test]
fn eq_disj_from_follows_the_last_listing() {
    let x = LVar::new("x", LSort::Msg, 1);
    let y = LVar::new("y", LSort::Msg, 1);
    let x2 = LVar::new("x", LSort::Msg, 9);
    let alt = |v: &LVar, c: &str| json!([{"v": var(v), "t": {"c": c, "t": "pub"}}]);
    let last_from = |log: &CertLog| -> Vec<Value> {
        let ev = event_value(log.events().iter().last().unwrap());
        assert_eq!(ev["ev"], "eqDisj");
        ev["conj"]
            .as_array()
            .unwrap()
            .iter()
            .map(|c| c.get("from").cloned().unwrap_or(Value::Null))
            .collect()
    };
    // the disjunctions `conj`, each `{"id", "substs"}`
    let snaps = |conj: Value| -> Vec<Arc<DisjSnap>> {
        let text = |v: &Value| encode(v);
        conj.as_array()
            .unwrap()
            .iter()
            .map(|d| {
                let bindings = d["substs"].as_array().unwrap().iter().map(|s| {
                    s.as_array()
                        .unwrap()
                        .iter()
                        .map(|b| (text(&b["v"]), text(&b["t"])))
                        .collect()
                });
                Arc::new(DisjSnap::new(d["id"].as_i64().unwrap(), bindings.collect()))
            })
            .collect()
    };
    let mut log = CertLog::new(None);
    log.sync_disj(snaps(
        json!([{"id": 0, "substs": [alt(&x, "a"), alt(&y, "b")]}]),
    ));
    assert_eq!(last_from(&log), vec![Value::Null]);
    // y < x2 after x -> x2: the store re-sorts the set
    log.push(rename_event(&[(x, x2)], |_| false));
    log.sync_disj(snaps(
        json!([{"id": 0, "substs": [alt(&y, "b"), alt(&x2, "a")]}]),
    ));
    assert_eq!(last_from(&log), vec![json!([1, 0])]);
    // an eqSimp listing in between
    log.push(json!({"ev": "eqSimp", "id": 0, "rule": "minimize", "substs": [alt(&x2, "a")]}));
    log.sync_disj(snaps(json!([{"id": 0, "substs": [alt(&x2, "a")]}])));
    assert_eq!(last_from(&log), vec![json!([0])]);
    // a case's disjunction 3 comes in as 5 under inst x -> y
    let mut case = CertLog::new(None);
    case.sync_disj(snaps(
        json!([{"id": 3, "substs": [alt(&x, "c"), alt(&x, "d")]}]),
    ));
    log.stage_import(&case, &[(x, y)]);
    log.push(json!({"ev": "disjImport", "ids": [[3, 5]]}));
    log.sync_disj(snaps(json!([{"id": 0, "substs": [alt(&x2, "a")]},
                               {"id": 5, "substs": [alt(&y, "c"), alt(&y, "d")]}])));
    assert_eq!(last_from(&log), vec![json!([0]), json!([0, 1])]);
}

/// `instance` of an `eqs` event: matching modulo AC finds the
/// substitution of the unifier's local variables, checked by applying it.
#[test]
fn instance_of_matches_a_unifier_modulo_ac() {
    use tamarin_term::subst::{apply_vterm, Subst};
    let v = |n: &'static str, i: u64| Term::Lit(Lit::Var(LVar::new(n, LSort::Msg, i)));
    let union = |args: Vec<LNTerm>| tamarin_term::term::f_app_ac(AcSym::Union, args);
    let x = LVar::new("x", LSort::Msg, 0);
    let w = LVar::new("w", LSort::Msg, 0);
    // x -> a ++ b ++ c, w -> c
    let subst = Subst::from_list(vec![
        (x, union(vec![v("a", 1), v("b", 1), v("c", 1)])),
        (w, v("c", 1)),
    ]);
    // x -> y ++ z, w -> z: y must take a ++ b
    let unifier = crate::tools::equation_store::LNSubstVFresh::from_list(vec![
        (x, union(vec![v("y", 2), v("z", 2)])),
        (w, v("z", 2)),
    ]);
    let sigma = instance_of(&unifier, &subst).expect("an instance");
    let sigma = Subst::from_list(sigma);
    for (dom, pattern) in unifier.iter() {
        assert_eq!(
            apply_vterm(&sigma, pattern.clone()),
            apply_vterm(&subst, Term::Lit(Lit::Var(*dom)))
        );
    }
    assert_eq!(
        sigma.image_of(&LVar::new("y", LSort::Msg, 2)),
        Some(&union(vec![v("a", 1), v("b", 1)]))
    );
    // no instance: w -> a, which is not the z of x
    let subst = Subst::from_list(vec![(x, union(vec![v("a", 1), v("b", 1)])), (w, v("d", 1))]);
    assert!(instance_of(&unifier, &subst).is_none());
}

fn events(log: &CertLog) -> Vec<Value> {
    log.events().iter().map(event_value).collect()
}

#[test]
fn a_subst_event_is_written_when_the_applied_substitution_changes() {
    use crate::tools::equation_store::LNSubst;
    let v = |n: &'static str, i: u64| Term::Lit(Lit::Var(LVar::new(n, LSort::Msg, i)));
    let x = LVar::new("x", LSort::Msg, 1);
    let y = LVar::new("y", LSort::Msg, 1);
    let s1: LNSubst = tamarin_term::subst::Subst::from_list(vec![(x, v("a", 1))]);
    let s2: LNSubst = tamarin_term::subst::Subst::from_list(vec![(x, v("a", 1)), (y, v("b", 1))]);
    let s3: LNSubst = tamarin_term::subst::Subst::from_list(vec![(y, v("c", 1))]);
    let mut log = CertLog::new(None);
    log.subst_applied(&s1, true);
    // the same substitution again within the application: nothing
    log.subst_applied(&s1, false);
    // another one: written, as the change of its domain
    log.subst_applied(&s2, false);
    // the start of an application: always written
    log.subst_applied(&s2, true);
    // y's image changes, x leaves the domain
    log.subst_applied(&s3, false);
    assert_eq!(
        events(&log),
        vec![
            json!({"ev": "subst", "add": [var(&x)]}),
            json!({"ev": "subst", "add": [var(&y)]}),
            json!({"ev": "subst"}),
            json!({"ev": "subst", "del": [var(&x)]}),
        ]
    );
}

/// The logs of `table`, as written.
fn written(table: &LogTable) -> Value {
    let mut out = String::new();
    table.write(&BTreeMap::new(), &mut out);
    serde_json::from_str(&out).expect("the logs are JSON")
}

#[test]
fn rules_are_encoded_once_per_replay_session() {
    use crate::constraint::solver::context::ProofContext;
    use tamarin_term::maude_proc::MaudeHandle;

    let Some(mp) = tamarin_test_support::require_maude_path() else {
        return;
    };
    let h = MaudeHandle::start(&mp, tamarin_term::maude_sig::dh_maude_sig()).unwrap();
    let mut ctx = ProofContext::new(h, vec![]);
    let expected = rules_record(&ctx);
    ctx.cert = Some(CertSession::for_lean());
    let first = rules_record(&ctx);
    assert_eq!(first, expected);
    assert!(Arc::ptr_eq(&first, &rules_record(&ctx.clone())));
    ctx.cert = Some(CertSession::new());
    let other = rules_record(&ctx);
    assert_eq!(first, other);
    assert!(!Arc::ptr_eq(&first, &other));
}

#[test]
fn only_flushed_sources_are_shared_between_lemmas() {
    use std::fs;
    let session = CertSession::default();
    session
        .table
        .lock()
        .unwrap()
        .entries
        .push(Arc::new(SourceEntry::new(
            json!({"ev":"test"}),
            false,
            vec![],
            None,
        )));
    let tree = || {
        Ok(ExportedProof {
            proof: json!({"srcId": source_ref(0)}),
            unfit: vec![],
            used: vec![0],
            logs: vec![],
            skips: vec![],
            rules: Arc::new(theory_record("rules", "{}".to_owned())),
            user_last: false,
            restrictions: Value::Null,
        })
    };
    let dir = std::env::temp_dir().join(format!("tamarin_records_{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let write = |dir: &std::path::Path, out: &mut Vec<u8>| {
        write_certificate("T", "L", tree(), &session, false, dir, out).unwrap()
    };
    // An in-memory export and a failed file write must not poison
    // the next worker's first publication of this shared source.
    let expected = certificate("T", "L", tree(), &session, false).unwrap();
    let mut lemma = Vec::new();
    let next = dir.join("next");
    assert!(write(&next, &mut lemma).is_err());
    assert!(lemma.is_empty());
    fs::create_dir(&next).unwrap();
    for path in [&dir, &next] {
        for _ in 0..2 {
            lemma.clear();
            write(path, &mut lemma).unwrap();
            assert_eq!(lemma, expected.as_bytes());
        }
        let file = path.join(theory_file_name("T"));
        let records = fs::read_to_string(&file).unwrap();
        let lines: Vec<Value> = records
            .lines()
            .map(|s| serde_json::from_str(s).unwrap())
            .collect();
        let proof: Value = serde_json::from_slice(&lemma).unwrap();
        assert_eq!(lines.len(), 3);
        assert_eq!(proof["rules"], lines[1]["digest"]);
        assert_eq!(proof["sources"][0], lines[2]["digest"]);
        // Even a complete digest must not hide an interrupted append.
        let partial = records.trim_end();
        fs::write(&file, partial).unwrap();
        lemma.clear();
        let err = write(path, &mut lemma).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
        assert!(lemma.is_empty());
        assert_eq!(fs::read_to_string(&file).unwrap(), partial);
        fs::remove_file(file).unwrap();
    }
    fs::remove_dir(next).unwrap();
    fs::remove_dir(dir).unwrap();
}

/// The theory file is read on from where it was last read or written:
/// the records another writer added since count as there; a file that
/// another writer started again is read whole.
#[test]
fn a_theory_file_is_read_on_from_where_it_was_last_read() {
    use std::collections::BTreeSet;
    use std::fs;
    let dir = std::env::temp_dir().join(format!("tamarin_records_on_{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join(theory_file_name("T"));
    let record = |c: char| {
        let digest = format!("sha256:{}", c.to_string().repeat(64));
        let line = format!("{{\"digest\":\"{digest}\",\"source\":{{}}}}");
        (digest, line)
    };
    let lines = || -> Vec<String> {
        let text = fs::read_to_string(&path).unwrap();
        text.lines().map(str::to_owned).collect()
    };
    let mut published = PublishedTheory::default();
    let store = |published: &mut PublishedTheory, have: &[char], new: &[char]| {
        let want: BTreeSet<String> = have.iter().map(|&c| record(c).0).collect();
        published
            .store(&path, "T", |got| {
                assert_eq!(*got, want);
                Ok(new.iter().map(|&c| record(c)).collect())
            })
            .unwrap()
            .unwrap();
    };
    store(&mut published, &[], &['a']);
    assert!(published.current(&path));
    let mut other = fs::OpenOptions::new().append(true).open(&path).unwrap();
    std::io::Write::write_all(&mut other, format!("{}\n", record('b').1).as_bytes()).unwrap();
    assert!(!published.current(&path));
    store(&mut published, &['a', 'b'], &['b', 'c']);
    assert!(published.current(&path));
    let header = lines()[0].clone();
    assert_eq!(lines()[1..], [record('a').1, record('b').1, record('c').1]);
    fs::write(&path, format!("{{\"other\":1}}\n{}\n", record('d').1)).unwrap();
    store(&mut published, &[], &['a']);
    assert_eq!(lines(), [header, record('a').1]);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn packed_fields_are_local_to_the_table_and_preserve_order_and_sort() {
    let x = json!({"i":1,"n":"x","s":"msg"});
    let t = json!({"i":1,"n":"x","s":"node"});
    let arm = json!({"ev":"eqs","unifiers":[[1],[2]],"chosen":[],"free":[],
                     "eqs":[[1,2]],"posed":[[1,2]]});
    let mut log = CertLog::new(None);
    log.push(
        json!({"ev":"source","srcId":source_ref(5),"new":[x],"inst":[[x,t]],"app":[
            {"ev":"rename","map":[[t,x]],"eliminated":[t]},arm
        ]}),
    );
    log.push(arm.clone());
    log.push(json!({"ev":"eqs","unifiers":[[2],[1]],"eqs":[],"posed":[[1,2]]}));
    log.push(arm);
    let mut table = LogTable::default();
    table.add(log.events(), 0);
    let mut out = String::new();
    table.write(&BTreeMap::from([(5, 0)]), &mut out);
    let got: Value = serde_json::from_str(&out).unwrap();
    let packed = json!({"ev":"eqs","unifiers":0,"chosen":0,"free":[],
                        "eqs":0,"posed":[[1,2]]});
    assert_eq!(
        got,
        json!({
            "entries":[{"ev":[0,1,2,1]}], "vars":[x,t], "unifiers":[[[1],[2]],[[2],[1]]],
            "events":[
                {"ev":"source","srcId":0,"new":[0],"inst":[[0,1]],"app":[
                    {"ev":"rename","map":[[1,0]],"eliminated":[1]},packed
                ]},
                packed,{"ev":"eqs","unifiers":1,"eqs":[],"posed":[[1,2]]}
            ]
        })
    );
}

#[test]
fn deep_events_are_packed_and_get_source_numbers() {
    // A term can exceed serde_json's default parse depth; the recorder
    // reads and the writer packs such an event as any other.
    let mut deep = Value::Null;
    for _ in 0..160 {
        deep = Value::Array(vec![deep]);
    }
    let mut log = CertLog::new(None);
    log.push(json!({"ev":"node","rule":deep}));
    // The recorder also reads events before compacting them.
    assert_eq!(
        event_value(log.events().iter().next().unwrap())["rule"],
        deep
    );
    log.push(json!({"ev":"source","srcId":source_ref(17),
                    "new":[{"i":1,"n":"x","s":"msg"}],"app":[{"ev":"eqs","posed":[deep]}]}));
    let mut table = LogTable::default();
    table.add(log.events(), 0);
    let mut out = String::new();
    table.write(&BTreeMap::from([(17, 2)]), &mut out);
    assert!(!out.contains("$src"));
    let shallow: Value = serde_json::from_str(&out.replace(&deep.to_string(), "null")).unwrap();
    assert_eq!(shallow["events"][1]["srcId"], 2);
    assert_eq!(shallow["events"][1]["new"], json!([0]));
    assert_eq!(shallow["vars"][0]["n"], "x");
    assert_eq!(shallow["entries"][0]["ev"], json!([0, 1]));
}

#[test]
fn interning_text_preserves_distinct_log_prefixes() {
    let sink = CertSink::new();
    let mut a = CertLog::new(Some(sink.clone()));
    let mut b = CertLog::new(Some(sink));
    let event = json!({"ev": "solveGoal"});
    a.push(event.clone());
    b.push(event.clone());
    let x = a.events().iter().next().unwrap();
    let y = b.events().iter().next().unwrap();
    assert!(Arc::ptr_eq(x.as_ref(), y.as_ref()));
    let mut table = LogTable::default();
    assert_eq!(table.add(a.events(), 0), 0);
    assert_eq!(table.add(b.events(), 0), 1);
    assert_eq!(
        written(&table),
        json!({"events":[event], "entries":[{"ev":[0]}, {"ev":[0]}], "vars":[], "unifiers":[]})
    );
}

#[test]
fn premise_failures_require_a_retained_sibling_with_the_same_goal_occurrence() {
    let sink = CertSink::for_source();
    let root = || {
        let mut c = CertLog::new(Some(sink.clone()));
        c.push(json!({"ev": "solveGoal", "goal": {"ev": "premise"}}));
        c
    };
    let branch = |mut c: CertLog, node: Value, reason: &str| {
        c.push(node);
        c.push(json!({"ev":"eqSimp","rule":"tautology"}));
        c.push(json!({"ev":"exploitFr"}));
        c.push(json!({"ev":"premCase"}));
        c.push(json!({"ev":"edges","edges":[[0,1]]}));
        c.push(json!({"ev":"eqs","dead":true,"reason":reason,"unifiers":[]}));
        c.prune("eqStore");
        sink.drain().pop().unwrap()
    };
    let mut table = LogTable::default();
    let goal = root();
    let node = json!({"ev":"node","variantSubsts":[[]]});
    let first = branch(goal.clone(), node.clone(), "noUnifier");
    assert!(!table.implicit_premise(&first));
    table.add(&first.log, 0);
    let mut next = branch(goal.clone(), node.clone(), "noUnifier");
    assert!(table.implicit_premise(&next));
    next.app = Some(SourceApp {
        src: 0,
        case: 0,
        base: 0,
    });
    assert!(!table.implicit_premise(&next));
    next.app = None;
    next.extra.push(("clash", Arc::new(json!(true))));
    assert!(!table.implicit_premise(&next));
    assert!(!table.implicit_premise(&branch(root(), node.clone(), "noUnifier")));
    assert!(!table.implicit_premise(&branch(goal.clone(), node, "emptyDisj")));
    assert!(!table.implicit_premise(&branch(
        goal.clone(),
        json!({"ev":"node","variantSubsts":[[],[]]}),
        "noUnifier"
    )));
    // a node of a rule without variants, whose text shows neither variants
    // nor that there are none
    let plain = json!({"ev":"node","rule":0,"variants":false,"variantSubsts":null});
    assert!(table.implicit_premise(&branch(goal.clone(), plain, "noUnifier")));
    // (a rule with variants that the log does not list)
    let unlisted = json!({"ev":"node","rule":1,"variants":true,"variantSubsts":null});
    assert!(!table.implicit_premise(&branch(goal, unlisted, "noUnifier")));
}

#[test]
fn only_immediate_unification_failures_share_a_chain_marker() {
    let sink = CertSink::for_source();
    let mut goal = CertLog::new(Some(sink.clone()));
    let solve = json!({"ev": "solveGoal", "goal": {"ev": "chain"}});
    goal.push(solve.clone());
    goal.begin_chain();
    assert!(goal.compact_chain_goal());
    let dead = json!({"ev": "eqs", "dead": true, "reason": "noUnifier", "unifiers": []});
    let edges = json!({"ev": "edges", "edges": [[0,1]]});
    let mut direct = goal.clone();
    direct.push(json!({"ev": "chainDirect"}));
    direct.push(edges.clone());
    direct.push(dead.clone());
    direct.prune("eqStore");
    let mut extended = goal.clone();
    extended.push(json!({"ev": "node", "variants": false}));
    extended.push(json!({"ev": "exploitKU"}));
    extended.push(json!({"ev": "less"}));
    extended.push(json!({"ev": "requiresKU"}));
    extended.push(json!({"ev": "chainExt"}));
    extended.push(edges.clone());
    for other in [
        json!({"ev": "eqDisj"}),
        json!({"ev": "eqs", "dead": true, "reason": "emptyDisj", "unifiers": []}),
        json!({"ev": "eqs", "dead": true, "reason": "noUnifier", "unifiers": [[]]}),
    ] {
        let mut branch = extended.clone();
        branch.push(other);
        branch.prune("eqStore");
    }
    extended.push(dead.clone());
    extended.prune("eqStore");
    let pruned = sink.drain();
    assert_eq!(pruned.len(), 5);
    let mut table = LogTable::default();
    for i in [0, 4] {
        assert_eq!(
            pruned_entry(&pruned[i], true, &mut table),
            json!({"why": "deadChain", "phase": "precompute", "log": 0})
        );
    }
    assert_eq!(
        written(&table),
        json!({"events":[solve], "entries":[{"ev":[0]}], "vars":[], "unifiers":[]})
    );
    assert!(pruned[1..4]
        .iter()
        .all(|p| p.why == "eqStore" && p.log.len() > 1));
    // Normal proof steps and case applications always keep the actual
    // unification failure.
    for (sink, app) in [(CertSink::new(), false), (CertSink::for_source(), true)] {
        let mut branch = CertLog::new(Some(sink.clone()));
        branch.push(solve.clone());
        if app {
            branch.set_app(1, 0, 1);
        }
        branch.begin_chain();
        assert!(!branch.compact_chain_goal());
        branch.push(json!({"ev": "chainDirect"}));
        branch.push(edges.clone());
        branch.push(dead.clone());
        branch.prune("eqStore");
        let full = sink.drain();
        assert_eq!(full[0].why, "eqStore");
        assert_eq!(full[0].log.len(), 4);
    }
}

#[test]
fn a_deep_pruning_witness_survives_interning() {
    let sink = CertSink::new();
    let mut log = CertLog::new(Some(sink.clone()));
    let witness = (0..135).fold(Value::Null, |v, _| Value::Array(vec![v]));
    log.prune_with("contradiction", vec![("witness", witness.clone())]);
    let entry = pruned_entry(&sink.drain()[0], true, &mut LogTable::default());
    assert_eq!(entry["witness"], witness);
}

#[test]
fn an_application_of_a_source_case_holds_the_events_after_the_case_log() {
    let sink = CertSink::new();
    let mut log = CertLog::new(Some(sink.clone()));
    log.push(json!({"ev": "solveGoal"}));
    log.set_app(7, 2, log.events().len());
    log.push(json!({"ev": "rename"}));
    let (app, app_events) = log.app_events().expect("an application");
    assert_eq!(
        app,
        SourceApp {
            src: 7,
            case: 2,
            base: 1
        }
    );
    assert_eq!(
        app_events.iter().map(event_value).collect::<Vec<_>>(),
        vec![json!({"ev": "rename"})]
    );
    log.prune("eqStore");
    let pruned = sink.drain();
    assert_eq!(pruned.len(), 1);
    let mut table = LogTable::default();
    assert_eq!(
        pruned_entry(&pruned[0], false, &mut table),
        json!({"why": "eqStore", "srcId": {"$src": 7}, "caseId": 2, "phase": "apply",
               "log": 0})
    );
    assert_eq!(
        written(&table),
        json!({"events":[{"ev":"rename"}], "entries":[{"ev":[0]}], "vars":[], "unifiers":[]})
    );
}

/// A `source` event with the events of its application put in as they
/// are is the event with their values: the same text, references,
/// reasons and packed fields, also for an event of the application
/// whose own text shows no reason, and for one nested deeper than the
/// default limit of the JSON parser.
#[test]
fn an_application_spliced_into_its_source_event_is_the_event_with_its_values() {
    let x = json!({"i": 1, "n": "x", "s": "msg"});
    let deep = (0..130).fold(Value::Null, |v, _| Value::Array(vec![v]));
    let xor = json!({"a": [], "f": "Xor", "k": "ac-builtin"});
    let list = json!({"a": [], "f": "list", "k": "list"});
    let check = |events: Vec<Value>| {
        let mut case = CertLog::new(None);
        events.into_iter().for_each(|e| case.push(e));
        let app: Vec<Event> = case.events().iter().cloned().collect();
        let source = |app: Value| {
            json!({"ev": "source", "srcId": source_ref(3), "caseId": 0, "new": [x],
                   "inst": [[x, x]], "app": app})
        };
        let mut spliced = CertLog::new(None);
        spliced.push_with_app(source(json!([])), &app);
        let mut plain = CertLog::new(None);
        plain.push(source(app.iter().map(event_value).collect()));
        let (a, b) = (
            spliced.events().iter().next().unwrap(),
            plain.events().iter().next().unwrap(),
        );
        assert_eq!(a.text, b.text);
        assert_eq!(a.srcs(), b.srcs());
        assert_eq!(a.outside(), b.outside());
        assert_eq!(a.builtin(), b.builtin());
        let edits = |e: &EventText| -> Vec<_> {
            e.pack().iter().map(|e| (e.start, e.end, e.kind)).collect()
        };
        assert_eq!(edits(a), edits(b));
        assert_eq!(spliced.store_detail(), plain.store_detail());
        (edits(a).len(), a.outside().to_vec())
    };
    let rename = json!({"ev": "rename", "map": [[x, x]], "eliminated": [x]});
    let eqs = json!({"ev": "eqs", "unifiers": [[1], [2]], "eqs": [[1]], "posed": [[1]]});
    let (packed, reasons) = check(vec![
        rename.clone(),
        eqs.clone(),
        json!({"ev": "node", "rule": list}),
        json!({"ev": "node", "rule": xor}),
    ]);
    assert_eq!(packed, 3 + 3 + 2);
    assert_eq!(
        reasons,
        [
            "built-in function symbol Xor (ac-builtin)",
            "built-in function symbol list (list)"
        ]
    );
    let (packed, reasons) = check(vec![rename, eqs, json!({"ev": "node", "rule": list})]);
    assert_eq!(packed, 8);
    assert!(reasons.is_empty());
    let (packed, _) = check(vec![json!({"ev": "eqs", "posed": [deep]})]);
    assert_eq!(packed, 3);
}

/// A branch dropped in a proof step after a source case was applied
/// names the last source event of its log.
#[test]
fn a_dropped_branch_of_a_step_names_the_last_source_applied() {
    let sink = CertSink::new();
    let mut log = CertLog::new(Some(sink.clone()));
    log.push(json!({"ev": "step", "id": 0}));
    let source = |src: usize, case: usize| json!({"ev": "source", "srcId": source_ref(src), "caseId": case, "app": []});
    log.push_with_app(source(4, 1), &[]);
    log.push(json!({"ev": "node", "goal": {"ev": "source"}}));
    let mut other = log.clone();
    log.push(source(6, 2));
    log.push(json!({"ev": "solveGoal"}));
    log.prune("eqStore");
    other.prune("system");
    let mut logs = ExportLogs::default();
    let entries: Vec<Value> = sink
        .drain()
        .iter()
        .map(|p| node_pruned_json(p, &mut logs))
        .collect();
    assert_eq!(
        entries,
        [
            json!({"why": "eqStore", "log": {"$log": 0}, "srcId": {"$src": 6}, "caseId": 2,
                   "phase": "apply"}),
            json!({"why": "system", "log": {"$log": 1}, "srcId": {"$src": 4}, "caseId": 1,
                   "phase": "apply"}),
        ]
    );
}

#[test]
fn a_branch_of_a_precomputation_is_of_its_own_source() {
    let sink = CertSink::new();
    let mut log = CertLog::new(Some(sink.clone()));
    log.push(json!({"ev": "solveGoal"}));
    log.prune_with(
        "system",
        vec![("method", json!("contradiction /* cyclic */"))],
    );
    let pruned = sink.drain();
    let mut table = LogTable::default();
    assert_eq!(
        pruned_entry(&pruned[0], true, &mut table),
        json!({"why": "system", "method": "contradiction /* cyclic */",
               "phase": "precompute", "log": 0})
    );
}

#[test]
fn a_log_shares_with_the_branch_it_parted_from_last() {
    let mut log = CertLog::new(None);
    log.push(json!({"ev": "step", "id": 0}));
    let mut a = log.clone();
    a.push(json!({"ev": "a"}));
    log.push(json!({"ev": "b"}));
    let mut b = log.clone();
    b.push(json!({"ev": "c"}));
    log.push(json!({"ev": "d"}));
    let mut table = LogTable::default();
    table.add(a.events(), 0);
    table.add(b.events(), 0);
    table.add(log.events(), 0);
    // the third log parts from the first after one event, from the
    // second after two: it shares the two
    assert_eq!(
        written(&table),
        json!({
            "events":[{"ev":"step","id":0}, {"ev":"a"}, {"ev":"b"}, {"ev":"c"}, {"ev":"d"}],
            "vars":[], "unifiers":[],
            "entries":[{"ev":[0,1]},
            {"base": 0, "from": 0, "n": 1, "ev": [2,3]},
            {"base": 1, "from": 0, "n": 2, "ev": [4]}]
        })
    );
}

#[test]
fn a_log_that_continues_another_names_the_shared_events() {
    let mut log = CertLog::new(None);
    log.push(json!({"ev": "step", "id": 0}));
    log.push(json!({"ev": "solveGoal"}));
    let mut a = log.clone();
    a.push(json!({"ev": "a"}));
    let mut b = log.clone();
    b.push(json!({"ev": "b"}));
    let mut table = LogTable::default();
    assert_eq!(table.add(a.events(), 0), 0);
    assert_eq!(table.add(b.events(), 0), 1);
    // the same log again: the same number
    assert_eq!(table.add(a.events(), 0), 0);
    assert_eq!(
        written(&table),
        json!({
            "events":[{"ev":"step","id":0}, {"ev":"solveGoal"}, {"ev":"a"}, {"ev":"b"}],
            "vars":[], "unifiers":[],
            "entries":[{"ev":[0,1,2]}, {"base": 0, "from": 0, "n": 2, "ev": [3]}]
        })
    );
}

#[test]
fn a_step_reads_the_sources_applied_since_it_started() {
    let sink = CertSink::new();
    sink.note_source(4, vec![]);
    assert_eq!(sink.take_applied(), vec![(4, 0..0)]);
    assert!(sink.take_applied().is_empty());
    sink.note_source(4, vec![]);
    sink.note_source(2, vec![]);
    assert_eq!(sink.take_applied(), vec![(4, 0..0), (2, 0..0)]);
    // the sources of the whole proof stay noted once each
    assert_eq!(sink.drain_sources(), vec![4, 2]);
}

#[test]
fn repeated_source_applications_name_only_their_own_rejected_cases() {
    let sink = CertSink::new();
    let rejected = |why: &str| Pruned {
        why: why.to_owned(),
        log: Events::default(),
        extra: vec![],
        app: None,
    };
    sink.note_source(4, vec![rejected("b"), rejected("a"), rejected("b")]);
    assert_eq!(sink.take_applied(), vec![(4, 0..3)]);
    sink.note_source(4, vec![rejected("a")]);
    assert_eq!(sink.take_applied(), vec![(4, 3..4)]);
    let dropped = sink.drain_unfit();
    assert_eq!(
        dropped.iter().map(|p| p.why.as_str()).collect::<Vec<_>>(),
        ["b", "a", "b", "a"]
    );
    let mut proof = json!({
        "prunedOther": { UNFIT_REF: [0, 3] },
        "cases": [{"proof": {"prunedOther": { UNFIT_REF: [3, 4] }}}]
    });
    resolve_unfit(&mut proof, &[1, 0, 1, 0]);
    assert_eq!(proof["prunedOther"], json!([0, 1]));
    assert_eq!(proof["cases"][0]["proof"]["prunedOther"], json!([0]));
}

#[test]
#[should_panic(expected = "a reference to a source that the file numbers")]
fn a_reference_to_a_source_the_file_does_not_number_is_an_error() {
    write_text(r#"{"$src":9}"#, &BTreeMap::new(), &mut String::new());
}

#[test]
fn references_to_sources_get_the_numbers_of_the_file() {
    let mut numbering = Numbering::default();
    numbering.note_text(r#"{"ev":"source","srcId":{"$src":5}}"#);
    numbering.note(3);
    numbering.note(5);
    let mut out = String::new();
    write_text(r#"[{"$src":3},{"$src":5}]"#, &numbering.ids, &mut out);
    assert_eq!(out, "[1,0]");
    let mut out = String::new();
    write_expanded(
        &json!({"a": [source_ref(5)]}),
        &[],
        &numbering.ids,
        &mut out,
    );
    assert_eq!(out, r#"{"a":[0]}"#);
}
