//! Complete a solved graph of public constructions and sends. The search
//! records required KU actions, but may omit intermediate constructors.
//! Lean checks the completed list against the theory and original formula.
use super::{symbol, Graph, Message, Replay};
use serde::Deserialize;
use std::collections::BTreeMap;
use tamarin_term::maude_sig::MaudeSig;

const MAX_KU: usize = 4096;

impl Message {
    fn public_term(&self, multiset: bool) -> Result<Message, String> {
        match self {
            Message::Atom { name } if name.starts_with('\'') && name.ends_with('\'') => {
                Ok(self.clone())
            }
            Message::Atom { name } => Err(format!("expected a ground public name, got {name}")),
            Message::App { fun, args } => {
                let fun = symbol(fun).to_owned();
                let mut args = args
                    .iter()
                    .map(|arg| arg.public_term(multiset))
                    .collect::<Result<Vec<_>, _>>()?;
                if multiset && fun == "union" {
                    args = args
                        .into_iter()
                        .flat_map(|m| match m {
                            Message::App { fun: f, args } if f == fun => args,
                            m => vec![m],
                        })
                        .collect();
                    args.sort();
                    // Count distinct submultisets (including the empty one)
                    // before allocating any intermediate constructor nodes.
                    let count = args
                        .chunk_by(|a, b| a == b)
                        .fold(1usize, |n, group| n.saturating_mul(group.len() + 1));
                    if count > MAX_KU + 1 {
                        return Err(format!("multiset exceeds {MAX_KU} KU nodes"));
                    }
                }
                Ok(Message::App { fun, args })
            }
        }
    }
}

#[derive(Default)]
struct Recipe {
    multiset: bool,
    known: BTreeMap<Message, usize>,
    events: Vec<(bool, Message)>,
}

impl Recipe {
    fn learn(&mut self, term: &Message) -> Result<usize, String> {
        if let Some(&i) = self.known.get(term) {
            return Ok(i);
        }
        if let Message::App { fun, args } = term {
            if self.multiset && fun == "union" && args.len() > 2 {
                // Every proper submultiset is reached by deleting one
                // occurrence at a time. Equal operands give the same child.
                for i in 0..args.len() {
                    if i > 0 && args[i] == args[i - 1] {
                        continue;
                    }
                    let mut smaller = args.clone();
                    smaller.remove(i);
                    self.learn(&Message::App {
                        fun: fun.clone(),
                        args: smaller,
                    })?;
                }
            } else {
                for arg in args {
                    self.learn(arg)?;
                }
            }
        }
        if self.known.len() >= MAX_KU {
            return Err(format!("construction graph exceeds {MAX_KU} KU nodes"));
        }
        let index = self.events.len();
        self.events.push((false, term.clone()));
        self.known.insert(term.clone(), index);
        Ok(index)
    }
}

pub(in crate::certify) fn recipe(
    value: &serde_json::Value,
    sig: &MaudeSig,
    renames: &BTreeMap<String, String>,
) -> Result<String, String> {
    let graph = Graph::deserialize(value).map_err(|e| format!("invalid trace graph: {e}"))?;
    let mut recipe = Recipe {
        multiset: sig.enable_mset,
        ..Recipe::default()
    };
    let mut positions = BTreeMap::new();
    for node in graph.order()?.nodes {
        let facts = node.facts.as_ref().ok_or("missing graph actions")?;
        let (send, fact) = match (node.kind.as_str(), facts.acts.as_slice()) {
            ("unsolvedActionAtom" | "isConstrRule", [f]) if f.is_ku() => (false, f),
            ("isISendRule", [f]) if f.name == "K" => (true, f),
            _ => {
                return Err(format!(
                    "cannot replay {} as a public construction or send",
                    node.label
                ))
            }
        };
        let term = fact.message()?.public_term(sig.enable_mset)?;
        let mut index = recipe.learn(&term)?;
        if send {
            index = recipe.events.len();
            recipe.events.push((true, term));
        }
        positions.insert(node.id.as_str(), index);
    }
    // An implicit prerequisite may also be an explicit KU action. It
    // can move earlier only if that respects every edge in the solution.
    for edge in graph.parts().flat_map(|g| &g.edges) {
        let pos = |s: &str| positions[s.split(':').next().unwrap()];
        if pos(&edge.source) >= pos(&edge.target) {
            return Err("constructor order conflicts with the solved graph".into());
        }
    }
    let replay = Replay {
        renames: std::borrow::Cow::Borrowed(renames),
        ..Replay::default()
    };
    let events = recipe
        .events
        .iter()
        .map(|(send, term)| {
            let op = if *send { "send" } else { "ku" };
            replay
                .render(term, Some(sig))
                .map(|t| format!(".{op} ({t})"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(format!("[{}]", events.join(",\n  ")))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn atom(name: &str) -> Message {
        Message::Atom {
            name: format!("'{name}'"),
        }
    }

    fn union(args: Vec<Message>) -> Message {
        Message::App {
            fun: "Union".to_owned(),
            args,
        }
    }

    #[test]
    fn nested_unions_share_nodes_without_losing_multiplicity() {
        let a = atom("a");
        let b = atom("b");
        let ab = union(vec![b.clone(), a.clone()]);
        let term = union(vec![a.clone(), ab.clone()])
            .public_term(true)
            .unwrap();
        let mut recipe = Recipe {
            multiset: true,
            ..Recipe::default()
        };
        assert_eq!(recipe.learn(&term).unwrap(), 4);
        let position = |t: Message| recipe.known[&t.public_term(true).unwrap()];
        assert!(position(ab) < position(term.clone()));
        assert!(position(union(vec![a.clone(), a.clone()])) < position(term.clone()));
        let permuted = union(vec![b, a.clone(), a]).public_term(true).unwrap();
        assert_eq!(recipe.learn(&permuted).unwrap(), 4);
        assert_eq!(recipe.events.len(), 5);
    }

    #[test]
    fn checks_size_before_expanding_submultisets() {
        let many = union((0..40).map(|i| atom(&i.to_string())).collect());
        assert!(many.public_term(true).is_err());
        assert!(union(vec![atom("a"); 40]).public_term(true).is_ok());
    }
}
