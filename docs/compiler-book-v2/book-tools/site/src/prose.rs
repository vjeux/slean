//! Check Markdown prose before typesetting and keep the author's line numbers in review receipts.
use anyhow::{Context, Result, ensure};
use markdown::{ParseOptions, mdast::Node};
use serde::Serialize;
use std::{fs, path::Path};
#[derive(Debug, Serialize)]
pub struct Row {
    pub file: String,
    pub first: usize,
    pub last: usize,
    pub kind: String,
    pub words: usize,
    pub text: String,
}
fn visible(n: &Node, a: &mut String) {
    match n {
        Node::Text(t) => a.push_str(&t.value),
        Node::InlineCode(t) => a.push_str(&t.value),
        Node::Break(_) => a.push(' '),
        _ => {
            if let Some(ch) = n.children() {
                for c in ch {
                    visible(c, a)
                }
            }
        }
    }
}
fn prose(n: &Node, file: &str, rows: &mut Vec<Row>) {
    if matches!(n, Node::Blockquote(_)) {
        let mut t = String::new();
        if let Some(f) = n.children().and_then(|c| c.first()) {
            visible(f, &mut t)
        }
        if t.starts_with("Figure ") {
            return;
        }
    }
    let kind = match n {
        Node::Paragraph(_) => Some("paragraph".to_string()),
        Node::Heading(h) => Some(format!("h{}", h.depth)),
        _ => None,
    };
    if let Some(kind) = kind {
        let mut t = String::new();
        visible(n, &mut t);
        let words = t.split_whitespace().count();
        let p = n.position().expect("Markdown source spans");
        rows.push(Row {
            file: file.into(),
            first: p.start.line,
            last: p.end.line,
            kind,
            words,
            text: t,
        });
        return;
    }
    if matches!(n, Node::Code(_) | Node::Table(_) | Node::Html(_)) {
        return;
    }
    if let Some(children) = n.children() {
        for c in children {
            prose(c, file, rows)
        }
    }
}
pub fn inspect(source: &str, file: &str) -> Result<Vec<Row>> {
    let ast = markdown::to_mdast(source, &ParseOptions::gfm())
        .map_err(|e| anyhow::anyhow!("{file}: {e}"))?;
    let mut rows = Vec::new();
    prose(&ast, file, &mut rows);
    Ok(rows)
}
pub fn enforce(source: &str, file: &str) -> Result<()> {
    for r in inspect(source, file)? {
        if r.kind == "paragraph" {
            let text = r.text.to_lowercase();
            for banned in [
                "the record does not give",
                "evidence about aggregates, not a proof",
                "not a static proof that every",
                "the regression test requires",
                "the oracle suite passed",
                "status: fixed on",
            ] {
                ensure!(
                    !text.contains(banned),
                    "{file}:{}: referee-rejected development/testing disclaimer: {banned:?}",
                    r.first
                );
            }
        }
        if r.kind == "paragraph" {
            ensure!(
                r.words < 130,
                "{}:{}–{}: {}-word paragraph (130 or more blocks publication)",
                r.file,
                r.first,
                r.last,
                r.words
            )
        } else {
            ensure!(
                super::model::heading_ok(&r.text),
                "{}:{}: previously rejected heading {:?}",
                r.file,
                r.first,
                r.text
            )
        }
    }
    Ok(())
}
pub fn check_repetition(
    root: &Path,
    dir: &str,
    approved: &[super::model::ApprovedPage],
) -> Result<()> {
    use std::collections::BTreeMap;
    let mut backbone: BTreeMap<String, usize> = BTreeMap::new();
    for p in approved {
        let f = format!("{}.md", p.slug);
        let src = fs::read_to_string(root.join("chapters").join(dir).join(&f))?;
        let mut after_sources = false;
        for row in inspect(&src, &f)? {
            if row.kind == "h2" {
                after_sources = row.text.eq_ignore_ascii_case("sources");
            }
            if after_sources || row.kind != "paragraph" || row.words < 13 {
                continue;
            }
            let plain = row.text.split_whitespace().collect::<Vec<_>>().join(" ");
            if p.slug == "index" {
                backbone.insert(plain, row.first);
            } else if let Some(n) = backbone.get(&plain) {
                anyhow::bail!(
                    "{f}:{} repeats backbone index.md:{n} verbatim; link the definition and explain the distinct mechanism",
                    row.first
                );
            }
        }
    }
    Ok(())
}
pub fn survey(root: &Path, dir: &str) -> Result<Vec<Row>> {
    ensure!(super::model::part(dir), "bad source directory");
    let input = root.join("chapters").join(dir);
    let mut ps = fs::read_dir(input)?
        .map(|e| e.map(|d| d.path()))
        .collect::<std::io::Result<Vec<_>>>()?;
    ps.sort();
    let mut r = Vec::new();
    for p in ps {
        if p.extension().is_some_and(|e| e == "md") {
            let name = p.file_name().and_then(|x| x.to_str()).context("filename")?;
            r.extend(inspect(&fs::read_to_string(p.clone())?, name)?);
        }
    }
    Ok(r)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn upper_bound_is_inclusive_and_markup_does_not_erase_text() {
        let s = (0..129).map(|_| "word").collect::<Vec<_>>().join(" ");
        assert!(enforce(&s, "a").is_ok());
        assert!(enforce(&format!("- `{s}` [one](https://example.org)"), "a").is_err());
        assert!(enforce(&format!("```lean\n{s} one\n```"), "a").is_ok());
        assert!(enforce(&format!("> {s} one"), "a").is_err());
        assert!(
            enforce(
                &format!("> **Figure 1.1 — Input**\n>\n> - **Private:** {s} one"),
                "a"
            )
            .is_ok()
        );
    }
}
