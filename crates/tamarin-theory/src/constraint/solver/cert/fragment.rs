//! Fragment check: why a proof is outside the checker's fragment.

use super::*;

// ---------------------------------------------------------------------------
// Fragment check
// ---------------------------------------------------------------------------

/// Everything in a certificate that the checker's fragment does not cover:
/// what the encoders marked (`unsupported`), a function symbol that is not
/// free, a variable or constant of a sort other than message, fresh, public
/// or node.  Each kind of thing is named once.
pub(super) struct Outside<'a> {
    pub(super) logs: &'a [Events],
    /// The shared logs already looked at.
    pub(super) seen: Vec<bool>,
    pub(super) blocks: SeenBlocks,
    pub(super) reasons: std::collections::BTreeSet<String>,
}

/// The key of a reference to a log of the export.
pub(super) const LOG_REF: &str = "$log";

/// The log of the export that `v` refers to, if it is a reference.
pub(super) fn log_ref(v: &Value) -> Option<usize> {
    single_key(v, LOG_REF)
}

pub(super) fn single_key(v: &Value, key: &str) -> Option<usize> {
    let m = v.as_object()?;
    (m.len() == 1)
        .then(|| m.get(key)?.as_u64())
        .flatten()
        .map(|k| k as usize)
}

pub(super) fn collect_outside(v: &Value, out: &mut Outside<'_>) {
    if let Some(k) = log_ref(v) {
        if let Some(log) = out.logs.get(k)
            && !std::mem::replace(&mut out.seen[k], true)
        {
            collect_outside_events(log, out);
        }
        return;
    }
    match v {
        Value::Array(xs) => xs.iter().for_each(|x| collect_outside(x, out)),
        Value::Object(m) => {
            object_reasons(m, &mut out.reasons);
            m.values().for_each(|x| collect_outside(x, out));
        }
        _ => {}
    }
}

/// [`collect_outside`] of a value without references to logs (an event).
pub(super) fn value_reasons(v: &Value, reasons: &mut std::collections::BTreeSet<String>) {
    match v {
        Value::Array(xs) => xs.iter().for_each(|x| value_reasons(x, reasons)),
        Value::Object(m) => {
            object_reasons(m, reasons);
            m.values().for_each(|x| value_reasons(x, reasons));
        }
        _ => {}
    }
}

/// The reasons that the object `m` itself (not its fields) gives.
fn object_reasons(
    m: &serde_json::Map<String, Value>,
    reasons: &mut std::collections::BTreeSet<String>,
) {
    if let Some(Value::String(w)) = m.get("unsupported") {
        reasons.insert(w.clone());
    }
    if m.get("ev").and_then(Value::as_str) == Some("unsupported") {
        reasons.insert(
            m.get("what")
                .and_then(Value::as_str)
                .unwrap_or("unsupported event")
                .to_string(),
        );
    }
    if let (Some(Value::String(f)), Some(Value::String(k))) = (m.get("f"), m.get("k"))
        && !matches!(k.as_str(), "free" | "ac" | "ac-union")
        && !(k == "ac-builtin" && f == DH_MULT)
        && !(k == "c-builtin" && f == BP_EMAP)
    {
        reasons.insert(format!("built-in function symbol {f} ({k})"));
    }
    if let (Some(Value::String(_)), Some(Value::String(t))) = (m.get("c"), m.get("t"))
        && t != "pub"
    {
        reasons.insert(format!("constant of kind {t}"));
    }
    if let (Some(Value::String(_)), Some(Value::String(s))) = (m.get("n"), m.get("s"))
        && s == "nat"
    {
        reasons.insert("variable of sort nat".to_string());
    }
    if let Some(Value::String(k)) = m.get("kind")
        && let Some(kind) = k.strip_prefix("unsupported:")
    {
        reasons.insert(format!("rule kind {kind}"));
    }
}

/// The reasons of an event, found when it was recorded.
fn scan_event(e: &Event, out: &mut Outside<'_>) {
    out.reasons.extend(e.outside().iter().cloned());
}

/// [`collect_outside`] of each event of a log that the walk has not seen.
pub(super) fn collect_outside_events(log: &Events, out: &mut Outside<'_>) {
    for e in log.unseen(&mut out.blocks) {
        scan_event(e, out);
    }
}

/// Whether the JSON text `text` has the kind of a function symbol that
/// [`may_be_outside`] does not look for, but [`collect_outside`] reports.
pub(super) fn has_unlisted_kind(text: &str) -> bool {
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
        || text.contains("\"s\":\"nat\"")
        || text
            .match_indices("\"t\":\"")
            .any(|(i, m)| !text[i + m.len()..].starts_with("pub\""))
}

/// [`collect_outside`] of a dropped branch as the file has it.
pub(super) fn collect_outside_pruned(p: &Pruned, out: &mut Outside<'_>) {
    // (as one object: the entry's own `unsupported` is a reason)
    let extra: serde_json::Map<String, Value> = p
        .extra
        .iter()
        .map(|(k, v)| (k.to_string(), v.as_ref().clone()))
        .collect();
    collect_outside(&Value::Object(extra), out);
    match p.app {
        Some(app) => {
            for e in p.log.iter().skip(app.base) {
                scan_event(e, out);
            }
        }
        None => collect_outside_events(&p.log, out),
    }
}
