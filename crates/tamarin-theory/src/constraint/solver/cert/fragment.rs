//! Fragment check: why a proof is outside the checker's fragment.

use super::*;

// ---------------------------------------------------------------------------
// Fragment check
// ---------------------------------------------------------------------------

/// Evidence selection must not depend on diagnostic wording.
#[derive(Debug, Clone, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum FragmentIssue {
    LastAtom,
    Contradiction(String),
    Other(String),
}

impl FragmentIssue {
    /// For these issues the proof tree is still complete. Lean can check it.
    pub(super) fn retains_proof(&self) -> bool {
        matches!(self, Self::LastAtom | Self::Contradiction(_))
    }

    pub(super) fn text(&self) -> &str {
        match self {
            Self::LastAtom => "last atom",
            Self::Contradiction(msg) | Self::Other(msg) => msg,
        }
    }
}

/// Everything in a certificate that the checker's fragment does not cover:
/// what the encoders marked (`unsupported`), a function symbol that is not
/// free, a variable or constant of a sort other than message, fresh, public
/// natural or node. Each kind of thing is named once.
#[derive(Default)]
pub(super) struct Outside {
    pub(super) blocks: SeenBlocks,
    pub(super) reasons: std::collections::BTreeSet<FragmentIssue>,
}

/// Collect the reasons encoded directly in a JSON value. Logs are
/// checked separately, once per distinct log.
pub(super) fn collect_outside(v: &Value, reasons: &mut std::collections::BTreeSet<FragmentIssue>) {
    match v {
        Value::Array(xs) => xs.iter().for_each(|x| collect_outside(x, reasons)),
        Value::Object(m) => {
            object_reasons(m, reasons);
            m.values().for_each(|x| collect_outside(x, reasons));
        }
        _ => {}
    }
}

/// The reasons that the object `m` itself (not its fields) gives.
fn object_reasons(
    m: &serde_json::Map<String, Value>,
    reasons: &mut std::collections::BTreeSet<FragmentIssue>,
) {
    if let Some(Value::String(w)) = m.get("unsupported") {
        // In the record schema an unsupported method is a contradiction
        // leaf. Atom and rule diagnostics do not carry a proof method.
        reasons.insert(if m.contains_key("method") {
            FragmentIssue::Contradiction(w.clone())
        } else {
            FragmentIssue::Other(w.clone())
        });
    }
    if m.get("ev").and_then(Value::as_str) == Some("unsupported") {
        reasons.insert(FragmentIssue::Other(
            m.get("what")
                .and_then(Value::as_str)
                .unwrap_or("unsupported event")
                .to_string(),
        ));
    }
    if let (Some(Value::String(f)), Some(Value::String(k))) = (m.get("f"), m.get("k"))
        && !matches!(k.as_str(), "free" | "ac" | "ac-union")
        && !(k == "ac-builtin" && (f == DH_MULT || f == "NatPlus"))
        && !(k == "c-builtin" && f == BP_EMAP)
    {
        reasons.insert(FragmentIssue::Other(format!(
            "built-in function symbol {f} ({k})"
        )));
    }
    if let (Some(Value::String(_)), Some(Value::String(t))) = (m.get("c"), m.get("t"))
        && t != "pub"
    {
        reasons.insert(FragmentIssue::Other(format!("constant of kind {t}")));
    }
    if let Some(Value::String(k)) = m.get("kind")
        && let Some(kind) = k.strip_prefix("unsupported:")
    {
        reasons.insert(FragmentIssue::Other(format!("rule kind {kind}")));
    }
}

/// [`collect_outside`] of each event of a log that the walk has not seen.
pub(super) fn collect_outside_events(log: &Events, out: &mut Outside) {
    for e in log.unseen_in_order(&mut out.blocks) {
        out.reasons.extend(e.outside().iter().cloned());
    }
}

/// Whether the JSON text `text` has the kind of a function symbol that
/// [`collect_outside`] reports.
fn has_unlisted_kind(text: &str) -> bool {
    text.match_indices("\"k\":\"").any(|(i, m)| {
        let rest = &text[i + m.len()..];
        let end = rest.find('"').unwrap_or(rest.len());
        !matches!(
            &rest[..end],
            "free" | "ac" | "ac-union" | "ac-builtin" | "c-builtin"
        )
    })
}

/// Whether the text of an event may hold something [`collect_outside`]
/// reports (so that an event without any is not walked).
pub(super) fn may_be_outside(text: &str) -> bool {
    text.contains("unsupported")
        || text.contains("-builtin\"")
        || has_unlisted_kind(text)
        || text
            .match_indices("\"t\":\"")
            .any(|(i, m)| !text[i + m.len()..].starts_with("pub\""))
}

/// [`collect_outside`] of a dropped branch as the file has it.
pub(super) fn collect_outside_pruned(p: &Pruned, out: &mut Outside) {
    // (as one object: the entry's own `unsupported` is a reason)
    let extra: serde_json::Map<String, Value> = p
        .extra
        .iter()
        .map(|(k, v)| (k.to_string(), v.as_ref().clone()))
        .collect();
    collect_outside(&Value::Object(extra), &mut out.reasons);
    match p.app {
        Some(app) => {
            for e in p.log.iter().skip(app.base) {
                out.reasons.extend(e.outside().iter().cloned());
            }
        }
        None => collect_outside_events(&p.log, out),
    }
}
