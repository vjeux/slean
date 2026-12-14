//! Accept STYLE.md's visible figure title/one caption followed by a private `figure-spec` HTML comment. Only three well-typed top-level Markdown blocks can be transformed. All other source bytes pass through untouched; arbitrary HTML is still rejected by the renderer and oracle.
use crate::oracle::Expected;
use anyhow::{Context, Result, ensure};
use markdown::{ParseOptions, mdast::Node};
use std::collections::BTreeMap;
struct Original {
    first: usize,
    last: usize,
    markdown: String,
}
pub struct Prepared {
    pub text: String,
    map: Vec<usize>,
    originals: BTreeMap<String, Original>,
}
fn place(n: &Node) -> Result<(usize, usize)> {
    let p = n.position().context("figure block missing source span")?;
    Ok((p.start.line, p.end.line))
}
fn plain(n: &Node) -> String {
    if let Some(ch) = n.children() {
        ch.iter().map(plain).collect()
    } else {
        n.to_string()
    }
}
fn literal(s: &str) -> String {
    let mut a = String::new();
    for c in s.chars() {
        if c.is_ascii_punctuation() {
            a.push('\\')
        }
        a.push(c)
    }
    a
}
fn labelled(field: &str) -> Option<&'static str> {
    match field.trim().to_ascii_lowercase().as_str() {
        "kind" | "format" => Some("Format:"),
        "shows" | "concept" => Some("Concept:"),
        "data" | "initial" | "initial state" => Some("Initial state:"),
        "control" | "controls" | "intervention" => Some("Intervention:"),
        "check" | "by hand" | "by-hand" => Some("By hand:"),
        "labels" => Some("Labels:"),
        "model" => Some("Model:"),
        "assumptions" => Some("Assumptions:"),
        _ => None,
    }
}
impl Prepared {
    pub fn parse(source: &str) -> Result<Self> {
        let lines = source.split_inclusive('\n').collect::<Vec<_>>();
        let mut a = Self {
            text: String::new(),
            map: vec![],
            originals: BTreeMap::new(),
        };
        let mut i = 0;
        if source.contains("<!-- figure-spec") {
            let tree = markdown::to_mdast(source, &ParseOptions::gfm())
                .map_err(|e| anyhow::anyhow!("{e}"))?;
            let blocks = tree.children().context("not Markdown")?;
            for (b, n) in blocks.iter().enumerate() {
                let Node::Html(note) = n else { continue };
                let note = note.value.trim();
                let Some(meta) = note.strip_prefix("<!-- figure-spec") else {
                    continue;
                };
                let inner = meta
                    .strip_suffix("-->")
                    .context("unterminated figure-spec")?
                    .trim();
                ensure!(
                    !inner.is_empty() && !inner.contains("-->") && !inner.contains("<!--"),
                    "invalid figure-spec comment"
                );
                ensure!(b >= 2, "figure-spec without title and caption");
                let (t, c) = (&blocks[b - 2], &blocks[b - 1]);
                ensure!(
                    matches!(t, Node::Paragraph(_)) && matches!(c, Node::Paragraph(_)),
                    "figure-spec must immediately follow title and caption paragraphs"
                );
                ensure!(
                    t.children()
                        .is_some_and(|k| matches!(k.as_slice(), [Node::Strong(_)])),
                    "expected a bold literal figure title"
                );
                let title = plain(t);
                let (number, _) = title
                    .strip_prefix("Figure ")
                    .and_then(|s| s.split_once(" — "))
                    .context("expected **Figure N.M — Title**")?;
                ensure!(
                    number
                        .split_once('.')
                        .is_some_and(|(a, b)| a.parse::<u32>().is_ok() && b.parse::<u32>().is_ok()),
                    "bad number: {number}"
                );
                let (first, tend) = place(t)?;
                let (cf, cl) = place(c)?;
                let (mf, last) = place(n)?;
                ensure!(
                    first > i && tend < cf && cl < mf,
                    "overlapping figure-spec blocks"
                );
                let mut rows: Vec<(&str, String, usize)> = Vec::new();
                for (j, line) in inner.lines().enumerate() {
                    let s = line.trim().trim_start_matches('-').trim_start();
                    if s.is_empty() {
                        continue;
                    }
                    if let Some((k, v)) = s.split_once(':')
                        && let Some(name) = labelled(k)
                    {
                        rows.push((name, v.trim().into(), (mf + 1 + j).min(last)));
                    } else {
                        let row = rows
                            .last_mut()
                            .context("unknown or unlabeled figure-spec metadata")?;
                        row.1.push(' ');
                        row.1.push_str(s)
                    }
                }
                ensure!(
                    rows.iter().filter(|r| r.0 == "Format:").count() == 1
                        && rows.iter().filter(|r| r.0 == "By hand:").count() == 1,
                    "{number}: private figure-spec needs one kind and one check"
                );
                for (label, val, _) in &mut rows {
                    ensure!(!val.is_empty(), "empty {label} for {number}");
                    if *label == "Format:" {
                        let f = val.split_whitespace().next().unwrap_or("");
                        ensure!(
                            matches!(f, "static" | "interactive"),
                            "{number}: unknown kind"
                        );
                    }
                }
                for (off, s) in lines[i..first - 1].iter().enumerate() {
                    a.text.push_str(s);
                    a.map.push(i + off + 1)
                }
                let mut emit = |v: String, l| {
                    a.text.push_str(&v);
                    a.text.push('\n');
                    a.map.push(l);
                };
                emit(format!("> **{}**", literal(&title)), first);
                emit(">".into(), first);
                emit(
                    format!("> - **Caption:** {}", literal(&plain(c).replace('\n', " "))),
                    cf,
                );
                for (label, val, loc) in &rows {
                    emit(format!("> - **{label}** {}", literal(val)), *loc)
                }
                a.originals.insert(
                    number.into(),
                    Original {
                        first,
                        last,
                        markdown: lines[first - 1..last].concat(),
                    },
                );
                i = last;
            }
        }
        for (off, s) in lines[i..].iter().enumerate() {
            a.text.push_str(s);
            a.map.push(i + off + 1)
        }
        Ok(a)
    }
    pub fn restore(&self, e: &mut Expected) -> Result<()> {
        if self.originals.is_empty() {
            return Ok(());
        }
        let remap = |v: &mut [usize; 2]| -> Result<()> {
            for x in v {
                *x = *self.map.get(*x - 1).context("broken figure source map")?
            }
            Ok(())
        };
        for b in &mut e.blocks {
            remap(&mut b.source_lines)?
        }
        for l in &mut e.source_links {
            remap(&mut l.source_lines)?
        }
        for f in &mut e.figure_specs {
            remap(&mut f.source_lines)?;
            for r in &mut f.rows {
                remap(&mut r.source_lines)?
            }
            for l in &mut f.private_links {
                remap(&mut l.source_lines)?
            }
            if let Some(o) = self.originals.get(&f.id) {
                f.source_lines = [o.first, o.last];
                f.source_markdown = o.markdown.clone();
            }
        }
        Ok(())
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn private_comment_is_not_a_public_paragraph_or_raw_html_escape() -> Result<()> {
        let s = "# Test\n\n**Figure 2.1 — Token ranges**\n\nA token has a start and an end.\n\n<!-- figure-spec\nkind: static\nshows: one box\ndata: `def`\ncheck: 3 bytes\n-->\n\n## After\n\nExact *next* paragraph.\n";
        let p = Prepared::parse(s)?;
        let d = Default::default();
        let (html, _) = crate::render::render(&p.text, 2, "02-syntax", &d)?;
        assert!(html.contains("Token ranges</header>"));
        assert!(!html.contains("3 bytes") && !html.contains("figure-spec"));
        let mut e = crate::oracle::expected("p.md", "digest", &p.text, "02-syntax", &d)?;
        p.restore(&mut e)?;
        assert_eq!(e.blocks.last().unwrap().source_lines, [16, 16]);
        assert_eq!(e.figure_specs[0].source_lines, [3, 12]);
        assert!(
            e.figure_specs[0]
                .source_markdown
                .contains("<!-- figure-spec")
        );
        assert_eq!(e.figure_specs[0].by_hand.as_deref(), Some("3 bytes"));
        assert!(Prepared::parse(&s.replace("check: 3 bytes", "other: broken")).is_err());
        let data = "```html\n<!-- figure-spec\nkind: static\n-->\n```\n";
        assert_eq!(Prepared::parse(data)?.text, data);
        Ok(())
    }
}
