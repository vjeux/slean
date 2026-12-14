//! Semantic metadata is inert: these routines return a fixed attribute value,
//! never prose to append, never CSS, HTML or script supplied by a descriptor.
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Kind {
    Invariant,
    Tradeoff,
    Edge,
}
impl Kind {
    pub fn attr(self) -> &'static str {
        match self {
            Self::Invariant => "invariant",
            Self::Tradeoff => "tradeoff",
            Self::Edge => "edge",
        }
    }
}
const LABELS: [(&str, Kind); 4] = [
    ("Trade-off", Kind::Tradeoff),
    ("Core invariant", Kind::Invariant),
    ("Key trade-off", Kind::Tradeoff),
    ("Edge case", Kind::Edge),
];
/// Only explicit labels: bold standalone label (colon optional), or a plain
/// colon-terminated prefix / standalone label line. Never match a prose keyword.
pub fn label(first: &str, bold: bool, rest: &str) -> Option<Kind> {
    for (name, kind) in LABELS {
        if bold {
            if first.strip_suffix(':').unwrap_or(first) == name
                && (rest.is_empty() || rest.starts_with([':', '\n', ' ', '\t']))
            {
                return Some(kind);
            }
        } else if let Some(after) = first.strip_prefix(name) {
            let tail = format!("{after}{rest}");
            if tail.is_empty() || tail.starts_with(':') || tail.starts_with('\n') {
                return Some(kind);
            }
        }
    }
    None
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rule {
    pub kind: Kind,
    pub text_sha256: String,
}
pub type Rules = BTreeMap<String, Vec<Rule>>;
pub fn rules(bytes: Option<&[u8]>, slugs: &BTreeSet<&str>) -> Result<Rules> {
    let all: Rules = bytes
        .map(serde_json::from_slice)
        .transpose()
        .context("invalid callouts.json")?
        .unwrap_or_default();
    for (slug, page) in &all {
        ensure!(
            slugs.contains(slug.as_str()),
            "callouts.json: unknown manifest page {slug}"
        );
        let mut hashes = BTreeSet::new();
        for r in page {
            let h = &r.text_sha256;
            ensure!(
                h.len() == 64
                    && h.bytes()
                        .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()),
                "{slug}: invalid paragraph text_sha256 {h}"
            );
            ensure!(
                hashes.insert(h),
                "{slug}: duplicate callout descriptor for {h}"
            );
        }
    }
    Ok(all)
}
#[derive(Debug, Serialize, PartialEq)]
pub struct Annotation {
    pub block_index: usize,
    pub element: String,
    pub attribute: String,
    pub value: String,
}
impl Annotation {
    pub fn new(index: usize, e: &str, a: &str, v: &str) -> Self {
        Self {
            block_index: index,
            element: e.into(),
            attribute: a.into(),
            value: v.into(),
        }
    }
}

/// Classify only fenced listings with genuine evidence. No generic Rust/C/C++
/// fence implies a specific repository/compiler; untyped logs are not layouts.
pub fn listing(lang: Option<&str>, literal: &str) -> Option<&'static str> {
    let lang = lang
        .unwrap_or("")
        .split_whitespace()
        .next()
        .unwrap_or("")
        .to_ascii_lowercase();
    let first = literal
        .lines()
        .find(|s| !s.trim().is_empty())
        .unwrap_or("")
        .trim();
    let comment = ["//", "--", "/*", "# "]
        .iter()
        .find_map(|p| first.strip_prefix(p))
        .unwrap_or("")
        .trim()
        .trim_end_matches("*/")
        .trim();
    // An authored source label is stronger evidence than a language fence.
    const AUTHORED: [&str; 7] = [
        "Lean 4 (stock)",
        "slean (Rust)",
        "Compiled IR",
        "Lean source",
        "Compiled C",
        "Illustrative",
        "Layout",
    ];
    if let Some(s) = AUTHORED.into_iter().find(|s| {
        comment == *s
            || comment
                .strip_prefix(s)
                .is_some_and(|r| r.starts_with([':', ';', ',', '(', ' ']) && !r.trim().is_empty())
    }) {
        return Some(s);
    }
    let note = comment.to_ascii_lowercase();
    let path = comment.split([' ', ',', ':', '\t']).next().unwrap_or("");
    let evidence = |label: &str| {
        note == label
            || note
                .strip_prefix(label)
                .is_some_and(|r| r.starts_with([':', ',', ' ']) && !r.starts_with(" without"))
    };
    match lang.as_str() {
        "compiled-c" | "generated-c" => Some("Compiled C"),
        "ir" | "lean-ir" | "lcnf" => Some("Compiled IR"),
        "layout" | "memory-layout" => Some("Layout"),
        "slean-rust" => Some("slean Rust"),
        "rust" | "rs" | ""
            if (path.starts_with("crates/slean-")
                || path.starts_with("crates/lean-obj/")
                || path.starts_with("slean/crates/"))
                && path.ends_with(".rs")
                || evidence("slean rust") =>
        {
            Some("slean Rust")
        }
        "c" | "cpp" | "c++" | ""
            if path.starts_with("src/include/lean/") || path.starts_with("src/runtime/") =>
        {
            Some("Stock Lean runtime")
        }
        "c" | ""
            if evidence("compiled c")
                || evidence("generated c")
                || evidence("generated by lean") =>
        {
            Some("Compiled C")
        }
        "lean" | "lean4" | ""
            if path.ends_with(".lean")
                && (["src/Lean/", "src/Init/", "src/Std/", "src/lake/"]
                    .iter()
                    .any(|pref| path.starts_with(pref))
                    || note.contains("(lean v")) =>
        {
            Some("Stock Lean source")
        }
        "lean" | "lean4" => Some("Lean source"),
        "" | "text" if evidence("compiled ir") || evidence("compiler ir") => Some("Compiled IR"),
        "" | "text" if evidence("layout") || evidence("memory layout") => Some("Layout"),
        _ => None,
    }
}
