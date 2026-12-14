use pulldown_cmark::{Event, Options, Parser, Tag, TagEnd};
use scraper::{Html, Selector};
use serde::Serialize;

#[derive(Clone, Debug, Serialize)]
pub struct Occ {
    pub page: String,
    pub line: usize,
    pub end_line: usize,
    pub section: String,
    pub in_sources: bool,
    pub kind: String,
    pub destination: String,
    pub markup: String,
}
#[derive(Debug, Serialize)]
pub struct Issue {
    pub page: String,
    pub line: usize,
    pub message: String,
}
#[derive(Default)]
struct Item {
    line: usize,
    links: Vec<String>,
    named: Vec<(usize, String)>,
}
impl Item {
    fn finish(self, page: &str, issues: &mut Vec<Issue>) {
        if self.links.is_empty() {
            issues.push(Issue {
                page: page.into(),
                line: self.line,
                message: "Sources item has no clickable public HTTPS citation".into(),
            });
            return;
        }
        for (line, name) in self.named {
            let base = name.rsplit('/').next().unwrap_or(&name);
            if !self.links.iter().any(|u| {
                u.split(['?', '#'])
                    .next()
                    .unwrap_or("")
                    .split('/')
                    .any(|s| s == base || (hash(base) && s.starts_with(base)))
            }) {
                issues.push(Issue {
                    page: page.into(),
                    line,
                    message: format!("source named without a corresponding destination: {name}"),
                });
            }
        }
    }
}
fn hash(s: &str) -> bool {
    (7..=40).contains(&s.len())
        && s.bytes().all(|c| c.is_ascii_hexdigit())
        && s.bytes().any(|c| c.is_ascii_digit())
}
fn named(s: &str) -> bool {
    hash(s)
        || [".rs", ".lean", ".h", ".cpp", ".md", ".toml"]
            .iter()
            .any(|ext| s.ends_with(ext) && !s.contains(char::is_whitespace))
}
fn absolute(u: &str) -> bool {
    u.get(..8)
        .is_some_and(|s| s.eq_ignore_ascii_case("https://"))
        || u.get(..7)
            .is_some_and(|s| s.eq_ignore_ascii_case("http://"))
        || u.starts_with("//")
}
fn trim_bare(mut s: &str) -> &str {
    loop {
        let t = s.trim_end_matches(['.', ',', ';', ':', '!', '?']);
        if t.ends_with(')') && t.matches(')').count() > t.matches('(').count()
            || t.ends_with(']') && t.matches(']').count() > t.matches('[').count()
        {
            s = &t[..t.len() - 1];
            continue;
        }
        return t;
    }
}
fn bare(text: &str) -> Vec<(usize, &str)> {
    let mut out = Vec::new();
    let mut pos = 0;
    let lower = text.to_ascii_lowercase();
    while let Some(i) = lower[pos..].find("http") {
        let start = pos + i;
        pos = start + 4;
        if !absolute(&text[start..])
            || text[..start]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_')
        {
            continue;
        }
        let tail = &text[start..];
        let n = tail
            .find(|c: char| c.is_whitespace() || "<>\"'`".contains(c))
            .unwrap_or(tail.len());
        let s = trim_bare(&tail[..n]);
        if !s.is_empty() {
            out.push((start, s));
        }
        pos = start + n;
    }
    out
}

pub fn scan(page: &str, md: &str) -> (Vec<Occ>, Vec<Issue>) {
    let mut starts = vec![0];
    starts.extend(md.match_indices('\n').map(|(i, _)| i + 1));
    let line = |p| starts.partition_point(|i| *i <= p);
    let mut out = Vec::new();
    let mut issues = Vec::new();
    let mut sections: Vec<(usize, String)> = Vec::new();
    let mut heading: Option<(usize, String)> = None;
    let mut seen_sources = false;
    let mut source_items = 0;
    let mut items: Vec<Item> = vec![];
    let mut paragraph = None;
    let mut code = false;
    let mut link = 0usize;
    let mut html_link = false;
    let selector = Selector::parse("a[href], img[src]").unwrap();
    for (e, span) in Parser::new_ext(
        md,
        Options::ENABLE_TABLES
            | Options::ENABLE_FOOTNOTES
            | Options::ENABLE_STRIKETHROUGH
            | Options::ENABLE_GFM,
    )
    .into_offset_iter()
    {
        let l = line(span.start);
        let in_src = sections
            .iter()
            .any(|(_, h)| h.eq_ignore_ascii_case("Sources"));
        let raw = &md[span.clone()];
        let top_paragraph = in_src && items.is_empty();
        let mut record = |u: &str, kind: &str, clickable: bool, line_no: usize| {
            if absolute(u) {
                out.push(Occ {
                    page: page.into(),
                    line: line_no,
                    end_line: line(span.end.saturating_sub(1)),
                    section: sections
                        .iter()
                        .map(|(_, s)| s.as_str())
                        .collect::<Vec<_>>()
                        .join(" / "),
                    in_sources: in_src,
                    kind: kind.into(),
                    destination: u.into(),
                    markup: raw.into(),
                });
                if clickable
                    && u.get(..8)
                        .is_some_and(|s| s.eq_ignore_ascii_case("https://"))
                {
                    for it in items.iter_mut().chain(paragraph.iter_mut()) {
                        it.links.push(u.to_owned())
                    }
                }
            }
        };
        match e {
            Event::Start(Tag::Heading { level, .. }) => {
                heading = Some((level as usize, String::new()));
            }
            Event::End(TagEnd::Heading(_)) => {
                let (lv, h) = heading.take().unwrap();
                let h = h.trim().to_string();
                sections.retain(|(a, _)| *a < lv);
                if h.eq_ignore_ascii_case("Sources") {
                    seen_sources = true;
                }
                sections.push((lv, h));
            }
            Event::Start(Tag::Item) if in_src => {
                source_items += 1;
                items.push(Item {
                    line: l,
                    ..Default::default()
                });
            }
            Event::End(TagEnd::Item) if in_src => {
                if let Some(it) = items.pop() {
                    it.finish(page, &mut issues)
                }
            }
            Event::Start(Tag::Paragraph | Tag::TableRow) if top_paragraph => {
                source_items += 1;
                paragraph = Some(Item {
                    line: l,
                    ..Default::default()
                });
            }
            Event::End(TagEnd::Paragraph | TagEnd::TableRow) => {
                if let Some(it) = paragraph.take() {
                    it.finish(page, &mut issues)
                }
            }
            Event::Start(Tag::CodeBlock(_)) => code = true,
            Event::End(TagEnd::CodeBlock) => code = false,
            Event::Start(Tag::Link { dest_url, .. }) => {
                record(&dest_url, "markdown-link", true, l);
                link += 1;
            }
            Event::End(TagEnd::Link) => link = link.saturating_sub(1),
            Event::Start(Tag::Image { dest_url, .. }) => {
                record(&dest_url, "image", false, l);
                link += 1;
            }
            Event::End(TagEnd::Image) => link = link.saturating_sub(1),
            Event::Text(t) if !code => {
                if let Some((_, s)) = &mut heading {
                    s.push_str(&t);
                }
                if link == 0 && !html_link {
                    for (offset, url) in bare(raw) {
                        record(url, "bare-prose", false, line(span.start + offset));
                    }
                }
            }
            Event::Code(t) => {
                if let Some((_, s)) = &mut heading {
                    s.push_str(&t);
                }
                if in_src && link == 0 && !html_link && named(&t) {
                    if let Some(it) = items.last_mut().or(paragraph.as_mut()) {
                        it.named.push((l, t.into_string()));
                    }
                }
            }
            Event::InlineHtml(t) | Event::Html(t) => {
                let frag = Html::parse_fragment(&t);
                let mut at = 0;
                for a in frag.select(&selector) {
                    let clickable = a.value().name() == "a";
                    let k = if clickable { "href" } else { "src" };
                    if let Some(url) = a.value().attr(k) {
                        // Position this element, not the first '<' of a surrounding HTML block.
                        let tag = format!("<{}", a.value().name());
                        let lower = raw[at..].to_ascii_lowercase();
                        let ix = lower
                            .match_indices(&tag)
                            .find_map(|(i, _)| {
                                lower
                                    .as_bytes()
                                    .get(i + tag.len())
                                    .is_some_and(|c| c.is_ascii_whitespace() || *c == b'>')
                                    .then_some(i + at)
                            })
                            .unwrap_or(at);
                        at = (ix + tag.len()).min(raw.len());
                        record(
                            url,
                            if clickable { "html-link" } else { "html-image" },
                            clickable,
                            line(span.start + ix),
                        );
                    }
                }
                if t.trim_start().to_ascii_lowercase().starts_with("<a ") {
                    html_link = !t.to_ascii_lowercase().contains("</a>");
                }
                if t.trim_start().to_ascii_lowercase().starts_with("</a>") {
                    html_link = false;
                }
            }
            _ => {}
        }
    }
    if !seen_sources || source_items == 0 {
        issues.push(Issue {
            page: page.into(),
            line: 1,
            message: if seen_sources {
                "Sources section has no citation items"
            } else {
                "missing Sources section"
            }
            .into(),
        });
    }
    (out, issues)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn markdown_boundaries() {
        let m = "# Test\n\n[wrapped\nlabel](https://lean-lang.org/a_(b)) and <https://peps.python.org/pep-0683/>.\nIn prose: https://doi.org/10.2/abc(x)).\n\n`https://example.com/not`\n\n```url\nhttps://example.com/also-not\n```\n\n## Sources\n\n- [paper][p]\n- no link\n\n[p]: https://arxiv.org/abs/1000.1234\n";
        let (o, i) = scan("x", m);
        assert_eq!(o.len(), 4);
        assert_eq!((o[0].line, o[0].end_line), (3, 4));
        assert_eq!(o[2].destination, "https://doi.org/10.2/abc(x)");
        assert_eq!((o[3].in_sources, o[3].line), (true, 15));
        assert_eq!(i.len(), 1);
        assert_eq!(i[0].line, 16);
    }
    #[test]
    fn headings_and_html() {
        let m = "# A\n## Sources\n### Code\n\n- <a href=\"https://github.com/a/b\">ref</a>\n\n## After\n\n[ref](https://github.com/a/b)\n";
        let (o, i) = scan("p", m);
        assert!(i.is_empty());
        assert_eq!(o.len(), 2);
        assert!(o[0].in_sources && !o[1].in_sources);
    }
    #[test]
    fn naked_and_code_only_arent_citations() {
        let (o, i) = scan(
            "x",
            "## Sources\n\n- `https://foo.com/a`\n- https://doi.org/10/x\n- [one](https://peps.python.org/pep-0683/) and `lost.rs`\n",
        );
        assert_eq!(o.len(), 2);
        assert_eq!(i.len(), 3);
    }
}
