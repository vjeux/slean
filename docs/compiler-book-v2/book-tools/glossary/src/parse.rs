//! Parse a deliberately small vocabulary of glossary blocks. Use an actual Markdown
//! tree for boundaries and decoded text; no regex stripping or HTML passthrough.
use super::*;
use markdown::mdast::Node;

fn plain(n: &Node) -> Result<String> {
    match n {
        Node::Text(t) => Ok(t.value.replace(['\r', '\n'], " ")),
        Node::InlineCode(t) => Ok(t.value.clone()),
        Node::Break(_) => Ok(" ".into()),
        Node::Strong(_)
        | Node::Emphasis(_)
        | Node::Paragraph(_)
        | Node::Heading(_)
        | Node::TableCell(_) => inline(n.children().unwrap()),
        Node::Link(link) => {
            // The label, never the URL, is output. Reject ambiguous or active schemes.
            if let Some((scheme, _)) = link.url.split_once(':')
                && !scheme.contains(['/', '#', '?'])
            {
                ensure!(
                    matches!(scheme.to_ascii_lowercase().as_str(), "http" | "https"),
                    "unsupported link scheme"
                );
            }
            inline(&link.children)
        }
        _ => bail!(
            "unsupported markup at line {} (HTML, images, and non-prose blocks are not glossary text)",
            span(n).0
        ),
    }
}
fn inline(nodes: &[Node]) -> Result<String> {
    nodes.iter().map(plain).collect()
}
fn span(n: &Node) -> (usize, usize) {
    let p = n.position().expect("parsed source positions");
    (p.start.line, p.end.line)
}
fn aliases(s: &str) -> Result<Vec<String>> {
    if s.trim().is_empty() {
        return Ok(vec![]);
    }
    s.split([',', ';'])
        .map(|t| {
            let t = t.trim();
            ensure!(!t.is_empty(), "empty alias");
            Ok(t.to_owned())
        })
        .collect()
}
fn alias_line(s: &str) -> Option<&str> {
    let (l, r) = s.split_once(':')?;
    matches!(l.trim().to_ascii_lowercase().as_str(), "alias" | "aliases").then_some(r.trim())
}
fn term_field(s: &str) -> Result<(String, Vec<String>)> {
    let s = s.trim();
    if let Some((term, tail)) = s.rsplit_once(" (")
        && let Some(inside) = tail.strip_suffix(')')
        && let Some(names) = alias_line(inside)
    {
        return Ok((term.trim_end().into(), aliases(names)?));
    }
    Ok((s.to_owned(), vec![]))
}
fn clean_text(s: &str, definition: bool) -> Result<()> {
    ensure!(!s.trim().is_empty(), "empty term, alias, or definition");
    ensure!(
        !s.chars()
            .any(|c| (c.is_control() && !(definition && c == '\n'))
                || matches!(c,'\u{202a}'..='\u{202e}'|'\u{2066}'..='\u{2069}')),
        "control character in glossary text"
    );
    Ok(())
}
fn entry(
    source: &str,
    lo: usize,
    hi: usize,
    term: String,
    mut extra: Vec<String>,
    definition: String,
) -> Result<Entry> {
    let (term, mut names) = term_field(&term)?;
    names.append(&mut extra);
    clean_text(&term, false)?;
    for a in &names {
        clean_text(a, false)?;
    }
    ensure!(
        names.iter().collect::<BTreeSet<_>>().len() == names.len(),
        "duplicate alias for {term}"
    );
    let definition = definition.trim().to_owned();
    clean_text(&definition, true)?;
    let slug = slug(&term)?;
    let sha256 = sha(&serde_json::to_vec(&(
        "book-glossary/entry/v1",
        &term,
        &slug,
        &names,
        &definition,
    ))?);
    Ok(Entry {
        source: source.into(),
        line_start: lo,
        line_end: hi,
        sha256,
        term: Term {
            term,
            slug,
            definition,
            aliases: names,
        },
    })
}
fn paragraphs(ns: &[Node]) -> Result<(Vec<String>, String)> {
    let mut a = vec![];
    let mut defs = vec![];
    for n in ns {
        let p = plain(n)?;
        if let Some(s) = alias_line(&p) {
            a.extend(aliases(s)?)
        } else {
            defs.push(p.trim().to_owned())
        }
    }
    Ok((a, defs.join("\n\n")))
}
fn item(source: &str, n: &Node) -> Result<Entry> {
    let (lo, hi) = span(n);
    let children = n.children().context("list item")?;
    let Some((Node::Paragraph(p), rest)) = children.split_first() else {
        bail!("expected a term followed by a definition")
    };
    let Some((first, after)) = p.children.split_first() else {
        bail!("empty list item")
    };
    ensure!(
        matches!(first, Node::Strong(_) | Node::InlineCode(_)),
        "expected a bold or code-formatted term at the start of the item"
    );
    let term = plain(first)?;
    let tail = inline(after)?;
    let tail = tail.trim_start();
    let def = tail
        .strip_prefix("—")
        .or_else(|| tail.strip_prefix("–"))
        .or_else(|| tail.strip_prefix("- "))
        .or_else(|| tail.strip_prefix(':'))
        .context("expected a dash or colon after the term")?
        .trim();
    let (a, more) = paragraphs(rest)?;
    let definition = [def, more.as_str()]
        .into_iter()
        .filter(|s| !s.is_empty())
        .collect::<Vec<_>>()
        .join("\n\n");
    entry(source, lo, hi, term, a, definition)
}
fn table(source: &str, n: &Node) -> Result<Vec<Entry>> {
    let (head, rows) = n
        .children()
        .unwrap()
        .split_first()
        .context("empty glossary table")?;
    let keys = head
        .children()
        .unwrap()
        .iter()
        .map(|c| Ok(plain(c)?.trim().to_ascii_lowercase()))
        .collect::<Result<Vec<_>>>()?;
    ensure!(
        keys.iter()
            .all(|k| matches!(k.as_str(), "term" | "alias" | "aliases" | "definition")),
        "unknown glossary table column"
    );
    let term = keys
        .iter()
        .position(|s| s == "term")
        .context("missing Term column")?;
    let def = keys
        .iter()
        .position(|s| s == "definition")
        .context("missing Definition column")?;
    let alias = keys.iter().position(|s| s == "alias" || s == "aliases");
    ensure!(
        keys.len() == 2 + usize::from(alias.is_some()),
        "duplicate glossary table column"
    );
    rows.iter()
        .map(|r| {
            let (lo, hi) = span(r);
            let cells = r.children().unwrap();
            ensure!(
                cells.len() == keys.len(),
                "{source}:{lo}: row has wrong number of cells"
            );
            entry(
                source,
                lo,
                hi,
                plain(&cells[term])?,
                alias
                    .map(|i| aliases(&plain(&cells[i])?))
                    .transpose()?
                    .unwrap_or_default(),
                plain(&cells[def])?,
            )
            .with_context(|| format!("{source}:{lo}"))
        })
        .collect()
}
pub fn parse(source: &str, s: &str) -> Result<Vec<Entry>> {
    let ast = markdown::to_mdast(s, &markdown::ParseOptions::gfm())
        .map_err(|e| anyhow::anyhow!("{source}: {e}"))?;
    let ns = ast.children().unwrap();
    let mut entries = vec![];
    let mut i = 0;
    while i < ns.len() {
        let n = &ns[i];
        let (lo, _) = span(n);
        match n {
            Node::Heading(h) => {
                let name = plain(n)?;
                i += 1;
                let start = i;
                while i < ns.len() && matches!(ns[i], Node::Paragraph(_)) {
                    i += 1;
                }
                // The document title and introduction do not define a glossary term.
                if h.depth == 1 {
                    for p in &ns[start..i] {
                        plain(p)?;
                    }
                    continue;
                }
                if i > start {
                    let (a, def) = paragraphs(&ns[start..i])?;
                    entries.push(
                        entry(source, lo, span(&ns[i - 1]).1, name, a, def)
                            .with_context(|| format!("{source}:{lo}"))?,
                    );
                } else {
                    ensure!(
                        ns.get(i)
                            .is_some_and(|next| matches!(next, Node::List(_) | Node::Table(_))
                                || matches!(next,Node::Heading(sub) if sub.depth>h.depth)),
                        "{source}:{lo}: heading {name:?} has no definition or child entries"
                    );
                }
            }
            Node::List(l) => {
                for it in &l.children {
                    entries.push(
                        item(source, it).with_context(|| format!("{source}:{}", span(it).0))?,
                    );
                }
                i += 1;
            }
            Node::Table(_) => {
                entries.extend(table(source, n).with_context(|| format!("{source}:{lo}"))?);
                i += 1;
            }
            Node::ThematicBreak(_) => {
                i += 1;
            }
            _ => bail!("{source}:{lo}: unexpected block outside a glossary entry"),
        }
    }
    ensure!(
        !entries.is_empty(),
        "{source} exists but contains no glossary entries"
    );
    Ok(entries)
}
