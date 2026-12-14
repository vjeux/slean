//! The only source-to-reader editorial exception: figure title and caption.
//! Descriptors contain plain text, not Markdown, HTML or executable configuration.
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, fs, path::Path};
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Descriptor {
    pub format: String,
    pub caption: String,
    pub title: String,
    pub max_controls: u32,
    #[serde(default)]
    pub direct_manipulation: bool,
}
pub type Descriptors = BTreeMap<String, Descriptor>;
#[derive(Debug, Serialize)]
pub struct Visible {
    pub title: String,
    pub caption: String,
    pub format: String,
    pub max_controls: Option<u32>,
    pub direct_manipulation: Option<bool>,
    pub origin: &'static str,
}

pub fn read(book: &Path, id: &str, file: &str) -> Result<Option<Vec<u8>>> {
    let p = book.join("book-tools/figures").join(id).join(file);
    match fs::symlink_metadata(&p) {
        Ok(m) => {
            ensure!(
                m.is_file() && p.canonicalize()? == p,
                "not an ordinary chapter descriptor file: {}",
                p.display()
            );
            Ok(Some(fs::read(p)?))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e.into()),
    }
}
pub fn descriptors(bytes: Option<&[u8]>) -> Result<Descriptors> {
    bytes
        .map(serde_json::from_slice)
        .transpose()
        .context("invalid captions.json")
        .map(Option::unwrap_or_default)
}
/// Tags are authoring hints only. Never remove arbitrary parenthesized text
/// from a technical title: only the known format suffixes are eligible.
pub fn title_and_format(source: &str) -> (&str, Option<&str>) {
    for tag in [
        "static",
        "interactive",
        "intervention",
        "static diagram",
        "static sequence",
        "comparison",
    ] {
        if let Some(t) = source.strip_suffix(&format!(" ({tag})")) {
            return (t, Some(tag));
        }
    }
    (source, None)
}
fn clean(s: &str) -> bool {
    !s.is_empty()
        && s.trim() == s
        && !s.chars().any(char::is_control)
        && !s.contains("(interactive)")
        && ![
            "Figure ",
            "By hand:",
            "Caption:",
            "Concept:",
            "Initial state:",
            "Reader controls:",
            "Readouts:",
            "Test annotation:",
        ]
        .iter()
        .any(|p| s.starts_with(p))
}
fn caption_ok(s: &str) -> bool {
    // A terminal mark is required, and sentence endings followed by whitespace
    // are boundaries. Decimal points and dotted identifiers are not. Reject
    // ambiguous multi-sentence copy; never take its first N tokens.
    if !clean(s) || s.split_whitespace().count() > 40 || !s.ends_with(['.', '!', '?']) {
        return false;
    }
    !s.split_whitespace()
        .collect::<Vec<_>>()
        .split_last()
        .unwrap()
        .1
        .iter()
        .any(|w| {
            w.trim_end_matches(['\"', '\'', '”', '’', ')', ']'])
                .ends_with(['.', '!', '?'])
        })
}
pub fn choose(
    num: &str,
    name: &str,
    author_caption: &str,
    author_format: Option<&str>,
    overrides: &Descriptors,
) -> Result<Visible> {
    let (bare, tag) = title_and_format(name);
    ensure!(!bare.trim().is_empty(), "{num}: missing author title");
    let (title, caption, format, max_controls, origin) = if let Some(d) = overrides.get(num) {
        ensure!(
            matches!(d.format.as_str(), "static" | "interactive"),
            "{num}: unknown format {}",
            d.format
        );
        ensure!(
            if d.format == "static" {
                d.max_controls == 0 && !d.direct_manipulation
            } else {
                d.max_controls <= 2 && (d.max_controls > 0 || d.direct_manipulation)
            },
            "{num}: static requires zero controls; interactive requires direct manipulation or one or two controls"
        );
        (
            d.title.as_str(),
            d.caption.as_str(),
            d.format.as_str(),
            Some(d.max_controls),
            "descriptor",
        )
    } else {
        (
            bare,
            author_caption,
            author_format.or(tag).unwrap_or("static"),
            None,
            "manuscript",
        )
    };
    ensure!(
        clean(title),
        "{num}: expected a literal single-line title, without a label or format marker"
    );
    ensure!(
        caption_ok(caption),
        "{num}: expected one complete, unlabeled caption sentence; provide a reviewed captions.json entry instead of truncating the source"
    );
    ensure!(!format.trim().is_empty(), "{num}: missing format");
    if format.to_lowercase().starts_with("static") && max_controls.is_some_and(|n| n != 0) {
        bail!("{num}: static format must have zero controls");
    }
    Ok(Visible {
        title: title.into(),
        caption: caption.into(),
        format: format.into(),
        direct_manipulation: overrides.get(num).map(|d| d.direct_manipulation),
        max_controls: max_controls
            .or_else(|| format.to_lowercase().starts_with("static").then_some(0)),
        origin,
    })
}
pub fn escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
}
