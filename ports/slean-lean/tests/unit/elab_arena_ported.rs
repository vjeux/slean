//! The native term elaborator's table of the elaborators it ports (`elab/arena_elab/ported.rs`),
//! against Lean's sources.

use lean_types::init::prelude::{Name, NameView};
use lean_types::prelude::*;

/// The declarations `attr` marks for each kind in Lean's elaborator sources
/// (`@[builtin_term_elab «fun»] partial def elabFun`), by the last components of the kinds' and the
/// declarations' names.
fn marked(attr: &str) -> Vec<(String, String)> {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../stdlib/src/Lean/Elab");
    let last = |s: &str| {
        let s = s.rsplit('.').next().unwrap_or(s);
        s.trim_matches(['«', '»']).to_string()
    };
    let mut out = Vec::new();
    for f in std::fs::read_dir(dir).expect("Lean's sources in stdlib/") {
        let path = f.unwrap().path();
        if path.extension().is_none_or(|e| e != "lean") {
            continue;
        }
        for line in std::fs::read_to_string(path).unwrap().lines() {
            if let Some(rest) = line.strip_prefix(&format!("@[{attr} "))
                && let Some((kind, rest)) = rest.split_once(']')
                && let Some((_, decl)) = rest.split_once("def ")
            {
                let decl = decl.split_whitespace().next().unwrap();
                out.push((last(kind), last(decl)));
            }
        }
    }
    out
}

/// spec 027 FR48: each kind's elaborator and macros in the table are the ones Lean's sources mark
/// as its built-in ones, all of them. A name spelled wrong would send its kind to Lean's elaborator
/// for good: right, but slow.
#[test]
fn the_ported_elaborators_are_leans_builtin_ones() {
    let last = |n: &Name| match n.view() {
        NameView::Str { str, .. } => str.as_str().to_string(),
        _ => unreachable!("a dotted name"),
    };
    let of = |all: &[(String, String)], kind: &str| {
        let mut decls: Vec<String> = all
            .iter()
            .filter(|(k, _)| k == kind)
            .map(|(_, d)| d.clone())
            .collect();
        decls.sort();
        decls
    };
    let (elabs, macros) = (marked("builtin_term_elab"), marked("builtin_macro"));
    for (kind, elab, ours) in slean_lean::elab::arena_elab::ported::table() {
        let kind = last(kind);
        assert_eq!(of(&elabs, &kind), [last(elab)], "{kind}");
        let mut ours: Vec<String> = ours.into_iter().map(last).collect();
        ours.sort();
        assert_eq!(of(&macros, &kind), ours, "{kind}");
    }
}
