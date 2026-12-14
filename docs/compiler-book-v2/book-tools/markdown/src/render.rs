//! The two special block transforms operate on balanced CommonMark events. Every
//! other block (including non-figure blockquotes) goes through the stock writer.
use anyhow::{Result, bail, ensure};
use pulldown_cmark::{Event, HeadingLevel, Options, Parser, Tag, html};
use std::{collections::BTreeSet, fmt::Write};

type Events<'a, 's> = &'a [Event<'s>];

fn render_html(events: &[Event<'_>]) -> String {
    let mut out = String::new();
    let mut with_metadata = Vec::new();
    let mut i = 0;
    while i < events.len() {
        if let Event::Start(Tag::CodeBlock(pulldown_cmark::CodeBlockKind::Fenced(info))) =
            &events[i]
        {
            let end = i
                + 1
                + events[i + 1..]
                    .iter()
                    .position(|e| matches!(e, Event::End(pulldown_cmark::TagEnd::CodeBlock)))
                    .expect("balanced code block");
            let literal = plain(&events[i + 1..end]);
            if let Some(label) = crate::semantic::listing(Some(info), &literal) {
                let mut stock = String::new();
                html::push_html(&mut stock, events[i..=end].iter().cloned());
                let rest = stock.strip_prefix("<pre>").expect("stock pre wrapper");
                with_metadata.push(Event::Html(
                    format!("<pre data-code-label=\"{label}\">{rest}").into(),
                ));
                i = end + 1;
                continue;
            }
        }
        // Keep author cell markup intact, but emit the scroll region at build time. Without JavaScript a wide table must still scroll locally, not widen the entire folio.
        if matches!(events[i], Event::Start(Tag::Table(_))) {
            let header = events[i + 1..]
                .iter()
                .take_while(|e| !matches!(e, Event::End(pulldown_cmark::TagEnd::TableCell)))
                .cloned()
                .collect::<Vec<_>>();
            let title = plain(&header);
            let title = if title.trim().is_empty() {
                "comparison"
            } else {
                title.trim()
            };
            let title = crate::visual::escape(title).replace('\"', "&quot;");
            with_metadata.push(Event::Html(format!("<div class=\"table-box\" role=\"region\" aria-label=\"Table: {title}\" tabindex=\"0\">").into()));
        }
        with_metadata.push(events[i].clone());
        if matches!(events[i], Event::End(pulldown_cmark::TagEnd::Table)) {
            with_metadata.push(Event::Html("</div>\n".into()));
        }
        i += 1;
    }
    html::push_html(&mut out, with_metadata.into_iter());
    out
}

fn plain(events: &[Event<'_>]) -> String {
    let mut text = String::new();
    for event in events {
        match event {
            Event::Text(s) | Event::Code(s) => text.push_str(s),
            Event::SoftBreak | Event::HardBreak => text.push(' '),
            _ => (),
        }
    }
    text
}

/// Sibling blocks including their start/end; never split a nested fence or list.
fn blocks<'a, 's>(events: Events<'a, 's>) -> Result<Vec<Events<'a, 's>>> {
    let mut result = Vec::new();
    let mut depth = 0usize;
    let mut start = 0;
    for (i, ev) in events.iter().enumerate() {
        match ev {
            Event::Start(_) => depth += 1,
            Event::End(_) => {
                ensure!(depth != 0, "unbalanced Markdown");
                depth -= 1;
            }
            _ => (),
        }
        if depth == 0 {
            result.push(&events[start..=i]);
            start = i + 1;
        }
    }
    ensure!(depth == 0, "unterminated Markdown block");
    Ok(result)
}

fn inner<'a, 's>(block: Events<'a, 's>) -> Events<'a, 's> {
    &block[1..block.len() - 1]
}

fn plate(
    block: &[Event<'_>],
    chapter: u32,
    descriptors: &crate::visual::Descriptors,
) -> Result<Option<String>> {
    let parts = blocks(inner(block))?;
    let Some(title) = parts.first() else {
        return Ok(None);
    };
    if !matches!(title[0], Event::Start(Tag::Paragraph)) {
        return Ok(None);
    }
    let text = plain(title);
    let Some(rest) = text.strip_prefix("Figure ") else {
        return Ok(None);
    };
    let Some((number, name)) = rest.split_once(" — ") else {
        bail!("invalid plate title: {text}")
    };
    ensure!(
        number
            .strip_prefix(&format!("{chapter}."))
            .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())),
        "invalid plate number {number}"
    );
    let mut rows = Vec::new();
    for part in &parts[1..] {
        match &part[0] {
            Event::Start(Tag::List(None)) => {
                for item in blocks(inner(part))? {
                    rows.push(inner(item));
                }
            }
            Event::Start(Tag::Paragraph) => rows.push(inner(part)),
            _ => bail!("unexpected figure spec block in {number}"),
        }
    }
    let mut caption = None;
    let mut format = None;
    for mut row in rows {
        if matches!(row.first(), Some(Event::Start(Tag::Paragraph))) {
            ensure!(
                blocks(row)?.len() == 1,
                "expected a paragraph per figure row"
            );
            row = inner(row);
        }
        let label = blocks(row)?
            .first()
            .copied()
            .ok_or_else(|| anyhow::anyhow!("missing figure label"))?;
        ensure!(
            matches!(label[0], Event::Start(Tag::Strong)),
            "unlabeled row in {number}"
        );
        let value = plain(&row[label.len()..]).trim().to_owned();
        match plain(label).as_str() {
            "Caption:" => {
                ensure!(
                    caption.replace(value).is_none(),
                    "duplicate caption in {number}"
                );
            }
            "Format:" => format = Some(value),
            _ => (),
        }
    }
    let visible = crate::visual::choose(
        number,
        name,
        &caption.ok_or_else(|| anyhow::anyhow!("missing author caption in {number}"))?,
        format.as_deref(),
        descriptors,
    )?;
    let id = number.replace('.', "-");
    Ok(Some(format!(
        "<figure class=\"plate\" id=\"fig-{id}\" data-figure=\"{number}\">\n<header class=\"fig-title\">{}</header>\n<div data-stage class=\"fig-stage\"></div><div data-controls class=\"fig-controls\"></div>\n<figcaption class=\"fig-caption\">{}</figcaption>\n</figure>\n",
        crate::visual::escape(&visible.title),
        crate::visual::escape(&visible.caption)
    )))
}

// Make the non-leaf item in a nested tight list measurable by textContent:
// give its inline runs their ordinary <p> home, leaving simple tight items intact.
fn structure_items<'s>(input: &[Event<'s>]) -> Result<Vec<Event<'s>>> {
    let mut out = Vec::new();
    for b in blocks(input)? {
        if !matches!(b[0], Event::Start(_)) {
            out.extend_from_slice(b);
            continue;
        }
        let inside = inner(b);
        out.push(b[0].clone());
        if matches!(b[0], Event::Start(Tag::Item)) {
            let kids = blocks(inside)?;
            let is_block = |k: &[Event<'s>]| {
                matches!(
                    k[0],
                    Event::Start(
                        Tag::List(_)
                            | Tag::Paragraph
                            | Tag::BlockQuote(_)
                            | Tag::CodeBlock(_)
                            | Tag::Table(_)
                            | Tag::Heading { .. }
                    ) | Event::Rule
                )
            };
            if kids.iter().any(|k| is_block(k)) {
                let mut open = false;
                for k in kids {
                    if is_block(k) {
                        if open {
                            out.push(Event::End(pulldown_cmark::TagEnd::Paragraph));
                            open = false;
                        }
                    } else if !open {
                        out.push(Event::Start(Tag::Paragraph));
                        open = true;
                    }
                    out.extend(structure_items(k)?);
                }
                if open {
                    out.push(Event::End(pulldown_cmark::TagEnd::Paragraph));
                }
            } else {
                out.extend_from_slice(inside);
            }
        } else {
            out.extend(structure_items(inside)?);
        }
        out.push(b.last().unwrap().clone());
    }
    Ok(out)
}

fn explicit_quote(block: &[Event<'_>]) -> Result<Option<crate::semantic::Kind>> {
    let parts = blocks(inner(block))?;
    let Some(p) = parts.first() else {
        return Ok(None);
    };
    if !matches!(p[0], Event::Start(Tag::Paragraph)) {
        return Ok(None);
    }
    let content = inner(p);
    let lead = blocks(content)?;
    let Some(first) = lead.first() else {
        return Ok(None);
    };
    let (label, bold) = match &first[0] {
        Event::Start(Tag::Strong) if inner(first).iter().all(|e| matches!(e, Event::Text(_))) => {
            (plain(first), true)
        }
        Event::Text(t) => (t.to_string(), false),
        _ => return Ok(None),
    };
    let tail = content[first.len()..]
        .iter()
        .map(|e| match e {
            Event::HardBreak | Event::SoftBreak => "\n".to_owned(),
            _ => plain(std::slice::from_ref(e)),
        })
        .collect::<String>();
    Ok(crate::semantic::label(&label, bold, &tail))
}
fn anchor(title: &str, used: &mut BTreeSet<String>) -> String {
    let mut base = String::new();
    let mut separated = false;
    for c in title.chars().flat_map(char::to_lowercase) {
        if c.is_alphanumeric() || c == '_' {
            if separated && !base.is_empty() {
                base.push('-');
            }
            base.push(c);
            separated = false;
        } else {
            separated = true;
        }
    }
    if base.is_empty() {
        base.push_str("section");
    }
    let mut id = base.clone();
    for n in 2.. {
        if used.insert(id.clone()) {
            return id;
        }
        id = format!("{base}-{n}");
    }
    unreachable!()
}

#[cfg(test)]
pub fn render(
    source: &str,
    chapter: u32,
    id: &str,
    descriptors: &crate::visual::Descriptors,
) -> Result<(String, String)> {
    render_page(source, chapter, id, descriptors, &[])
}
pub fn render_page(
    source: &str,
    chapter: u32,
    id: &str,
    descriptors: &crate::visual::Descriptors,
    rules: &[crate::semantic::Rule],
) -> Result<(String, String)> {
    let events =
        structure_items(&Parser::new_ext(source, Options::ENABLE_TABLES).collect::<Vec<_>>())?;
    let mut sources_level = None;
    let mut body = String::new();
    let mut used = BTreeSet::new();
    let mut sections: Vec<(String, Vec<String>)> = Vec::new();
    for original in blocks(&events)? {
        if let Event::Start(Tag::Heading { level, .. }) = &original[0] {
            if sources_level.is_some_and(|s| *level as u8 <= s) {
                sources_level = None;
            }
            if crate::sources_heading(&plain(original)) {
                sources_level = Some(*level as u8);
            }
        }
        let translated = original
            .iter()
            .map(|e| {
                Ok(match e {
                    Event::Start(Tag::Link {
                        dest_url, title, ..
                    }) => Event::InlineHtml(
                        crate::link::resolve(dest_url, Some(title), id, sources_level.is_some())?
                            .html()
                            .into(),
                    ),
                    Event::End(pulldown_cmark::TagEnd::Link) => Event::InlineHtml("</a>".into()),
                    Event::Html(_) | Event::InlineHtml(_) | Event::Start(Tag::Image { .. }) => {
                        bail!("raw HTML or image is not approved static markup")
                    }
                    other => other.clone(),
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let block = translated.as_slice();
        match &block[0] {
            Event::Start(Tag::BlockQuote(_)) => {
                if let Some(figure) = plate(block, chapter, descriptors)? {
                    body.push_str(&figure);
                } else {
                    let stock = render_html(block);
                    if let Some(kind) = explicit_quote(original)? {
                        write!(
                            body,
                            "<blockquote data-callout=\"{}\">{}",
                            kind.attr(),
                            stock
                                .strip_prefix("<blockquote>")
                                .expect("stock quote wrapper")
                        )?;
                    } else {
                        body.push_str(&stock);
                    }
                }
            }
            Event::Start(Tag::Heading {
                level: level @ (HeadingLevel::H2 | HeadingLevel::H3),
                ..
            }) => {
                let id = anchor(&plain(block), &mut used);
                let heading = render_html(inner(block));
                writeln!(body, "<{level} id=\"{id}\">{heading}</{level}>")?;
                let label = inner(original)
                    .iter()
                    .filter(|e| {
                        !matches!(
                            e,
                            Event::Start(Tag::Link { .. })
                                | Event::End(pulldown_cmark::TagEnd::Link)
                        )
                    })
                    .cloned()
                    .collect::<Vec<_>>();
                let entry = format!("<a href=\"#{id}\">{}</a>", render_html(&label));
                if *level == HeadingLevel::H2 {
                    sections.push((entry, vec![]));
                } else if let Some(last) = sections.last_mut() {
                    last.1.push(entry);
                } else {
                    bail!("H3 before the first H2");
                }
            }
            Event::Start(Tag::Paragraph) if !rules.is_empty() => {
                let stock = render_html(block);
                let dom = scraper::Html::parse_fragment(&stock);
                let p = dom
                    .root_element()
                    .child_elements()
                    .next()
                    .expect("rendered paragraph");
                let digest = crate::sha(p.text().collect::<String>().as_bytes());
                if let Some(r) = rules.iter().find(|r| r.text_sha256 == digest) {
                    write!(
                        body,
                        "<p data-callout=\"{}\">{}",
                        r.kind.attr(),
                        stock.strip_prefix("<p>").expect("stock paragraph wrapper")
                    )?;
                } else {
                    body.push_str(&stock);
                }
            }
            _ => body.push_str(&render_html(block)),
        }
    }
    let mut toc = String::from("<ul>\n");
    for (entry, sub) in sections {
        write!(toc, "<li>{entry}")?;
        if !sub.is_empty() {
            toc.push_str("\n<ul>\n");
            for entry in sub {
                writeln!(toc, "<li>{entry}</li>")?;
            }
            toc.push_str("</ul>");
        }
        toc.push_str("</li>\n");
    }
    toc.push_str("</ul>\n");
    Ok((body, toc))
}
