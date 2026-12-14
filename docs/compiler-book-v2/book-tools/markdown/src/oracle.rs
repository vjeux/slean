//! Independent source oracle (markdown-rs MDAST, never renderer output).
use crate::link::{self, Attrs};
use anyhow::{Context, Result, bail, ensure};
use markdown::{Constructs, ParseOptions, mdast::Node};
use serde::Serialize;
use std::collections::BTreeMap;

pub const SELECTOR: &str = "h1,h2,h3,h4,h5,h6,p,pre,th,td,li:not(:has(> p, > ul, > ol, > pre, > blockquote, > table, > hr)),figure>header,figcaption";
#[derive(Debug, PartialEq, Serialize)]
pub struct Mark {
    pub tag: String,
    pub text: String,
    #[serde(flatten)]
    pub attrs: Attrs,
}
#[derive(Debug, PartialEq, Serialize)]
pub struct Content {
    pub path: String,
    pub text: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub figure: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub language: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub marks: Vec<Mark>,
}
#[derive(Debug, Serialize)]
pub struct Block {
    pub source_lines: [usize; 2],
    #[serde(flatten)]
    pub content: Content,
}
#[derive(Debug, Serialize)]
pub struct SourceLink {
    pub source_lines: [usize; 2],
    pub destination: String,
    pub label: String,
    pub href: String,
    pub label_marks: Vec<LabelMark>,
}
#[derive(Debug, PartialEq, Serialize)]
pub struct LabelMark {
    pub path: String,
    pub text: String,
}
fn label_marks(n: &Node, prefix: &str, out: &mut Vec<LabelMark>) {
    for c in n.children().into_iter().flatten() {
        let tag = match c {
            Node::Strong(_) => "strong",
            Node::Emphasis(_) => "em",
            Node::InlineCode(_) => "code",
            _ => continue,
        };
        let path = format!("{prefix}{tag}");
        out.push(LabelMark {
            path: path.clone(),
            text: plain(c),
        });
        label_marks(c, &format!("{path}/"), out);
    }
}
#[derive(Serialize)]
pub struct FigureSpec {
    pub id: String,
    pub source_lines: [usize; 2],
    pub source_markdown: String,
    pub original_title: String,
    pub rows: Vec<SpecRow>,
    pub by_hand: Option<String>,
    pub private_links: Vec<SourceLink>,
    pub visible: crate::visual::Visible,
}
#[derive(Serialize)]
pub struct SpecRow {
    pub source_lines: [usize; 2],
    pub label: String,
    pub text: String,
    pub marks: Vec<Mark>,
}
#[derive(Serialize)]
pub struct Expected {
    pub version: u8,
    pub source: String,
    pub source_sha256: String,
    pub block_selector: &'static str,
    pub table_widths_by_row: Vec<Vec<usize>>,
    pub ordered_list_starts: Vec<u32>,
    pub thematic_breaks: usize,
    pub blocks: Vec<Block>,
    pub figure_specs: Vec<FigureSpec>,
    pub source_links: Vec<SourceLink>,
    pub annotations: Vec<crate::semantic::Annotation>,
}
impl Expected {
    pub fn paragraph_callouts(&mut self, rules: &[crate::semantic::Rule]) -> Result<()> {
        for r in rules {
            let mut hits = self.blocks.iter().enumerate().filter(|(_, b)| {
                b.content.path == "p" && crate::sha(b.content.text.as_bytes()) == r.text_sha256
            });
            let (i, _) = hits.next().with_context(|| {
                format!(
                    "callouts.json: no top-level paragraph with text_sha256 {}",
                    r.text_sha256
                )
            })?;
            ensure!(
                hits.next().is_none(),
                "callouts.json: ambiguous top-level paragraph {}",
                r.text_sha256
            );
            self.annotations.push(crate::semantic::Annotation::new(
                i,
                "p",
                "data-callout",
                r.kind.attr(),
            ));
        }
        self.annotations.sort_by_key(|a| a.block_index);
        Ok(())
    }
}
struct Oracle<'a> {
    source: &'a str,
    lines: Vec<&'a str>,
    chapter: &'a str,
    source_section: Option<u8>,
    descriptors: &'a crate::visual::Descriptors,
    defs: BTreeMap<String, (String, Option<String>)>,
    syntax: Vec<[usize; 2]>,
    out: Expected,
}
fn lines(n: &Node) -> Result<[usize; 2]> {
    let p = n.position().context("missing Markdown position")?;
    Ok([p.start.line, p.end.line])
}
fn plain(n: &Node) -> String {
    if let Some(c) = n.children() {
        c.iter().map(plain).collect()
    } else if let Node::Break(_) = n {
        "\n".into()
    } else {
        n.to_string()
    }
}
impl Oracle<'_> {
    fn marks(&mut self, n: &Node, marks: &mut Vec<Mark>) -> Result<()> {
        let mut attrs = Attrs::default();
        let tag = match n {
            Node::Break(_) | Node::Text(_) => return Ok(()),
            Node::Emphasis(_) => "em",
            Node::Strong(_) => "strong",
            Node::InlineCode(_) => "code",
            Node::Link(_) | Node::LinkReference(_) => {
                let (url, title) = match n {
                    Node::Link(l) => (l.url.as_str(), l.title.as_deref()),
                    Node::LinkReference(r) => {
                        let (u, t) = self
                            .defs
                            .get(&r.identifier)
                            .context("undefined link reference")?;
                        (u.as_str(), t.as_deref())
                    }
                    _ => unreachable!(),
                };
                attrs = link::resolve(url, title, self.chapter, self.source_section.is_some())?;
                let mut inline = vec![];
                label_marks(n, "", &mut inline);
                self.out.source_links.push(SourceLink {
                    source_lines: lines(n)?,
                    destination: url.into(),
                    label: plain(n),
                    href: attrs.href.clone().unwrap(),
                    label_marks: inline,
                });
                "a"
            }
            _ => bail!("unhandled inline Markdown at {:?}", n.position()),
        };
        marks.push(Mark {
            tag: tag.into(),
            text: plain(n),
            attrs,
        });
        for child in n.children().into_iter().flatten() {
            self.marks(child, marks)?;
        }
        Ok(())
    }
    fn add(&mut self, n: &Node, path: &str, figure: Option<&str>) -> Result<()> {
        let loc = lines(n)?;
        let mut marks = vec![];
        let (text, language) = if let Node::Code(c) = n {
            let p = n.position().unwrap();
            let src = &self.source[p.start.offset..p.end.offset];
            let fenced = src.starts_with("```") || src.starts_with("~~~");
            let mut result = c.value.clone();
            if !result.is_empty() || !fenced || loc[1] > loc[0] + 1 {
                result.push('\n');
            }
            // Extra exact-byte check for the book's two column-zero fence forms,
            // in addition to the independent CommonMark code node for all fences.
            fn unquote(s: &str) -> Option<&str> {
                s.strip_prefix("> ").or_else(|| s.strip_prefix('>'))
            }
            let first = self.lines[loc[0] - 1];
            let q = path == "blockquote/pre";
            if fenced
                && (path == "pre" || q)
                && (if q {
                    unquote(first).unwrap_or("")
                } else {
                    first
                })
                .starts_with(['`', '~'])
            {
                let mut raw = String::new();
                for &line in &self.lines[loc[0]..loc[1] - 1] {
                    raw.push_str(if q {
                        line.strip_prefix("> ")
                            .or_else(|| line.strip_prefix('>'))
                            .context("missing quoted fence marker")?
                    } else {
                        line
                    });
                }
                ensure!(
                    raw == result,
                    "literal fence bytes disagree with MDAST at {loc:?}"
                );
            }
            if fenced && let Some(label) = crate::semantic::listing(c.lang.as_deref(), &c.value) {
                self.out.annotations.push(crate::semantic::Annotation::new(
                    self.out.blocks.len(),
                    "pre",
                    "data-code-label",
                    label,
                ));
            }
            (result, c.lang.clone())
        } else {
            for c in n.children().context("missing inline content")? {
                self.marks(c, &mut marks)?;
            }
            (plain(n), None)
        };
        self.out.blocks.push(Block {
            source_lines: loc,
            content: Content {
                path: path.into(),
                text,
                figure: figure.map(str::to_owned),
                language,
                marks,
            },
        });
        Ok(())
    }
    fn walk(&mut self, n: &Node, prefix: &str) -> Result<()> {
        match n {
            Node::Root(r) => {
                for c in &r.children {
                    self.walk(c, prefix)?;
                }
            }
            Node::Heading(h) => {
                if prefix.is_empty() {
                    if self.source_section.is_some_and(|d| h.depth <= d) {
                        self.source_section = None;
                    }
                    if crate::sources_heading(&plain(n)) {
                        self.source_section = Some(h.depth);
                    }
                }
                self.add(n, &format!("{prefix}h{}", h.depth), None)?;
            }
            Node::Paragraph(_) => self.add(n, &format!("{prefix}p"), None)?,
            Node::Code(_) => self.add(n, &format!("{prefix}pre"), None)?,
            Node::ThematicBreak(_) => {
                self.syntax.push(lines(n)?);
                self.out.thematic_breaks += 1;
            }
            Node::Definition(_) => self.syntax.push(lines(n)?),
            Node::Blockquote(q) => {
                let first = q.children.first();
                let title = first.map(plain).unwrap_or_default();
                if let Some(number_and_name) = title.strip_prefix("Figure ") {
                    let (num, name) = number_and_name
                        .split_once(" — ")
                        .context("bad figure heading")?;
                    let start_links = self.out.source_links.len();
                    let loc = lines(n)?;
                    let src = self.lines[loc[0] - 1..loc[1]].concat();
                    let mut rows = vec![];
                    let mut paragraphs = vec![];
                    for child in &q.children[1..] {
                        match child {
                            Node::List(l) if !l.ordered => {
                                for item in &l.children {
                                    paragraphs.push(
                                        one_p(item)
                                            .context("expected a paragraph per figure row")?,
                                    );
                                }
                            }
                            Node::Paragraph(_) => paragraphs.push(child),
                            _ => bail!("invalid authoring block in {num}"),
                        }
                    }
                    for p in paragraphs {
                        let parts = p.children().context("figure row must be a paragraph")?;
                        let label = parts.first().context("figure label missing")?;
                        ensure!(
                            matches!(label, Node::Strong(_)),
                            "{num}: expected bold figure row label"
                        );
                        let mut marks = vec![];
                        for c in parts {
                            self.marks(c, &mut marks)?;
                        }
                        rows.push(SpecRow {
                            source_lines: lines(p)?,
                            label: plain(label),
                            text: plain(p),
                            marks,
                        });
                    }
                    let value = |key: &str| -> Result<Option<&str>> {
                        let matches = rows.iter().filter(|r| r.label == key).collect::<Vec<_>>();
                        ensure!(matches.len() <= 1, "{num} duplicate {key}");
                        Ok(matches
                            .first()
                            .map(|r| r.text.strip_prefix(key).unwrap().trim()))
                    };
                    let original_caption = value("Caption:")?.context("missing author caption")?;
                    let by_hand = value("By hand:")?.map(str::to_owned);
                    let format = value("Format:")?;
                    let visible = crate::visual::choose(
                        num,
                        name,
                        original_caption,
                        format,
                        self.descriptors,
                    )?;
                    if name.ends_with(" (interactive)")
                        && format.is_none()
                        && value("Intervention:")?.is_none()
                    {
                        if value("Control:")?.is_some() {
                            for key in ["Concept:", "Initial state:", "Control:", "By hand:"] {
                                ensure!(
                                    value(key)?.is_some_and(|s| !s.is_empty()),
                                    "{num} single-control spec missing {key}"
                                );
                            }
                        } else {
                            for key in [
                                "Concept:",
                                "Initial state:",
                                "Reader controls:",
                                "Readouts:",
                                "By hand:",
                            ] {
                                ensure!(
                                    value(key)?.is_some_and(|s| !s.is_empty()),
                                    "{num} legacy spec missing {key}"
                                );
                            }
                        }
                    }
                    let caption_lines = rows
                        .iter()
                        .find(|r| r.label == "Caption:")
                        .unwrap()
                        .source_lines;
                    for (path, text, source_lines) in [
                        ("figure/header", &visible.title, lines(&q.children[0])?),
                        ("figure/figcaption", &visible.caption, caption_lines),
                    ] {
                        self.out.blocks.push(Block {
                            source_lines,
                            content: Content {
                                path: path.into(),
                                text: text.clone(),
                                figure: Some(num.into()),
                                language: None,
                                marks: vec![],
                            },
                        });
                    }
                    self.syntax.push(loc); // Exact Markdown, not discarded: retained below for QA only.
                    self.out.figure_specs.push(FigureSpec {
                        id: num.into(),
                        source_lines: loc,
                        source_markdown: src,
                        original_title: title,
                        rows,
                        by_hand,
                        private_links: self.out.source_links.split_off(start_links),
                        visible,
                    });
                } else {
                    if prefix.is_empty()
                        && let Some(Node::Paragraph(p)) = first
                        && let Some(c) = p.children.first()
                    {
                        let bold = matches!(c,Node::Strong(s) if s.children.iter().all(|i|matches!(i,Node::Text(_))));
                        if (bold || matches!(c, Node::Text(_)))
                            && let Some(kind) = crate::semantic::label(
                                &plain(c),
                                bold,
                                &p.children[1..].iter().map(plain).collect::<String>(),
                            )
                        {
                            self.out.annotations.push(crate::semantic::Annotation::new(
                                self.out.blocks.len(),
                                "blockquote",
                                "data-callout",
                                kind.attr(),
                            ));
                        }
                    }
                    for c in &q.children {
                        self.walk(c, &format!("{prefix}blockquote/"))?;
                    }
                }
            }
            Node::List(l) => {
                if l.ordered {
                    self.out.ordered_list_starts.push(l.start.unwrap_or(1));
                }
                let path = format!("{prefix}{}/li", if l.ordered { "ol" } else { "ul" });
                let loose = l.spread
                    || l.children
                        .iter()
                        .any(|i| matches!(i,Node::ListItem(item) if item.spread));
                for item in &l.children {
                    if let Some(p) = one_p(item)
                        && !loose
                    {
                        self.add(p, &path, None)?;
                    } else {
                        for c in item.children().context("invalid list item")? {
                            self.walk(c, &format!("{path}/"))?;
                        }
                    }
                }
            }
            Node::Table(t) => {
                let mut widths = vec![];
                for (i, row) in t.children.iter().enumerate() {
                    let r = row.children().context("missing row")?;
                    widths.push(r.len());
                    let path = format!(
                        "{prefix}table/{}/tr/{}",
                        if i == 0 { "thead" } else { "tbody" },
                        if i == 0 { "th" } else { "td" }
                    );
                    for cell in r {
                        self.add(cell, &path, None)?;
                    }
                }
                self.out.table_widths_by_row.push(widths);
            }
            _ => bail!("unhandled Markdown block at {:?}", n.position()),
        }
        Ok(())
    }
}
fn one_p(n: &Node) -> Option<&Node> {
    match n.children()?.as_slice() {
        [p @ Node::Paragraph(_)] => Some(p),
        _ => None,
    }
}
fn defs(n: &Node, m: &mut BTreeMap<String, (String, Option<String>)>) {
    if let Node::Definition(d) = n {
        m.entry(d.identifier.clone())
            .or_insert_with(|| (d.url.clone(), d.title.clone()));
    }
    for c in n.children().into_iter().flatten() {
        defs(c, m);
    }
}

pub fn expected(
    path: &str,
    hash: &str,
    src: &str,
    chapter: &str,
    descriptors: &crate::visual::Descriptors,
) -> Result<Expected> {
    let opts = ParseOptions {
        constructs: Constructs {
            gfm_table: true,
            ..Default::default()
        },
        ..Default::default()
    };
    let root = markdown::to_mdast(src, &opts).map_err(|e| anyhow::anyhow!("{e}"))?;
    let mut o = Oracle {
        source: src,
        lines: src.split_inclusive('\n').collect(),
        chapter,
        source_section: None,
        descriptors,
        defs: BTreeMap::new(),
        syntax: vec![],
        out: Expected {
            version: 3,
            annotations: vec![],
            figure_specs: vec![],
            source: path.into(),
            source_sha256: hash.into(),
            block_selector: SELECTOR,
            blocks: vec![],
            source_links: vec![],
            table_widths_by_row: vec![],
            ordered_list_starts: vec![],
            thematic_breaks: 0,
        },
    };
    defs(&root, &mut o.defs);
    o.walk(&root, "")?;
    let mut coverage = vec![false; o.lines.len()];
    for [s, e] in o
        .syntax
        .iter()
        .copied()
        .chain(o.out.blocks.iter().map(|b| b.source_lines))
    {
        coverage[s - 1..e].fill(true);
    }
    for (i, (line, covered)) in o.lines.iter().zip(coverage).enumerate() {
        let t = line.trim();
        ensure!(
            covered
                || t.is_empty()
                || t == ">"
                || (t.contains('-') && t.chars().all(|c| "|- :".contains(c))),
            "no provenance for line {}",
            i + 1
        );
    }
    Ok(o.out)
}
