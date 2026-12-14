//! Read what an HTML5 parser sees and compare it against source, not strings
//! substituted into the renderer. No whitespace normalization, even in prose.
use crate::oracle::{Content, Expected, Mark, SELECTOR};
use anyhow::{Context, Result, ensure};
use scraper::{ElementRef, Html, Selector};
use std::collections::HashSet;

fn sel(css: &str) -> Selector {
    Selector::parse(css).expect("static CSS selector")
}
fn text(e: ElementRef<'_>) -> String {
    e.text().collect()
}
fn content(el: ElementRef<'_>) -> Result<Content> {
    let mut path = vec![el.value().name()];
    let mut figure = None;
    for ancestor in el.ancestors().filter_map(ElementRef::wrap) {
        if ancestor.value().name() == "html" {
            break;
        }
        if ancestor.value().name() == "figure" {
            figure = Some(
                ancestor
                    .attr("data-figure")
                    .context("figure number")?
                    .to_owned(),
            );
        }
        if ancestor.value().name() == "div" && ancestor.attr("class") == Some("table-box") {
            let children = ancestor.child_elements().collect::<Vec<_>>();
            ensure!(
                ancestor.attr("role") == Some("region")
                    && ancestor.attr("tabindex") == Some("0")
                    && ancestor
                        .attr("aria-label")
                        .is_some_and(|v| v.starts_with("Table: "))
                    && children.len() == 1
                    && children[0].value().name() == "table",
                "invalid accessible table region"
            );
            continue;
        }
        path.push(ancestor.value().name());
    }
    path.reverse();
    let (language, marks) = if el.value().name() == "pre" {
        let children = el.child_elements().collect::<Vec<_>>();
        ensure!(
            children.len() == 1 && children[0].value().name() == "code",
            "pre needs a single code child"
        );
        (
            children[0]
                .attr("class")
                .map(|c| {
                    c.strip_prefix("language-")
                        .context("invalid code language class")
                        .map(str::to_owned)
                })
                .transpose()?,
            vec![],
        )
    } else {
        let marks = el
            .select(&sel("em,strong,a,code"))
            .map(|e| Mark {
                tag: e.value().name().into(),
                text: text(e),
                attrs: crate::link::Attrs {
                    href: e.attr("href").map(str::to_owned),
                    title: e.attr("title").map(str::to_owned),
                    target: e.attr("target").map(str::to_owned),
                    rel: e.attr("rel").map(str::to_owned),
                    book_page: e.attr("data-book-page").map(str::to_owned),
                    citation: e.attr("data-citation").map(str::to_owned),
                },
            })
            .collect();
        (None, marks)
    };
    Ok(Content {
        path: path.join("/"),
        text: text(el),
        figure,
        language,
        marks,
    })
}

pub fn verify(
    body: &str,
    toc: &str,
    expected: &Expected,
    figures: &[&str],
) -> Result<std::collections::BTreeSet<String>> {
    let doc = Html::parse_fragment(body);
    let nav = Html::parse_fragment(toc);
    ensure!(
        doc.errors.is_empty() && nav.errors.is_empty(),
        "HTML5 parse error: {:?}, {:?}",
        doc.errors,
        nav.errors
    );
    let root = doc.root_element();
    let unit = sel(SELECTOR);
    let actual = root.select(&unit).collect::<Vec<_>>();
    ensure!(
        actual.len() == expected.blocks.len(),
        "expected {} text blocks, got {}",
        expected.blocks.len(),
        actual.len()
    );
    let mut annotations = vec![];
    for e in root.select(&sel("[data-callout],[data-code-label]")) {
        let el = e.value().name();
        let first = if el == "blockquote" {
            e.child_elements()
                .next()
                .context("empty semantic blockquote")?
        } else {
            e
        };
        let i = actual
            .iter()
            .position(|&b| b == first)
            .context("semantic attribute outside manuscript block")?;
        for attr in ["data-callout", "data-code-label"] {
            if let Some(v) = e.attr(attr) {
                annotations.push(crate::semantic::Annotation::new(i, el, attr, v));
            }
        }
    }
    ensure!(
        annotations == expected.annotations,
        "semantic annotation mismatch: expected {:?}, got {:?}",
        expected.annotations,
        annotations
    );
    for (e, b) in actual.into_iter().zip(&expected.blocks) {
        let a = content(e)?;
        ensure!(
            a == b.content,
            "source lines {:?}:\nexpected {:?}\n  actual {:?}",
            b.source_lines,
            b.content,
            a
        );
    }
    // Reject orphan text too: outer wrappers, buttons, or a second bare title
    // must not sneak extra text past the block-to-block comparison.
    for node in root.descendants() {
        if let Some(s) = node.value().as_text()
            && !s.trim().is_empty()
        {
            ensure!(
                node.ancestors()
                    .filter_map(ElementRef::wrap)
                    .any(|e| unit.matches(&e)),
                "text outside manuscript blocks: {s:?}"
            );
        }
    }
    let shape: Vec<Vec<usize>> = root
        .select(&sel("table"))
        .map(|t| {
            t.select(&sel("tr"))
                .map(|r| r.child_elements().count())
                .collect()
        })
        .collect();
    ensure!(
        shape == expected.table_widths_by_row,
        "table boundaries/column count changed"
    );
    ensure!(
        root.select(&sel("h1")).count() == 1,
        "article must have exactly one H1"
    );
    let mut ids = HashSet::new();
    for e in root.select(&sel("[id]")) {
        let id = e.attr("id").unwrap();
        ensure!(!id.is_empty() && ids.insert(id), "empty/duplicate ID: {id}");
    }
    let heads = root.select(&sel("h2,h3")).collect::<Vec<_>>();
    let links = nav.root_element().select(&sel("a")).collect::<Vec<_>>();
    ensure!(links.len() == heads.len(), "TOC count mismatch");
    for (h, a) in heads.iter().zip(links) {
        let id = h.attr("id").context("heading without id")?;
        ensure!(
            a.attr("href") == Some(format!("#{id}").as_str())
                && text(*h) == text(a)
                && h.select(&sel("strong,em,code"))
                    .map(|e| (e.value().name().to_string(), text(e)))
                    .eq(a
                        .select(&sel("strong,em,code"))
                        .map(|e| (e.value().name().to_string(), text(e)))),
            "bad TOC link to {id}"
        );
        let levels = a
            .ancestors()
            .filter_map(ElementRef::wrap)
            .filter(|e| e.value().name() == "ul")
            .count();
        ensure!(
            levels == if h.value().name() == "h2" { 1 } else { 2 },
            "bad TOC depth at {id}"
        );
    }
    let plates = root.select(&sel("figure")).collect::<Vec<_>>();
    ensure!(
        plates.len() == figures.len(),
        "expected {} plates, got {}",
        figures.len(),
        plates.len()
    );
    for (f, &num) in plates.iter().zip(figures) {
        ensure!(
            f.attr("class") == Some("plate")
                && f.attr("id") == Some(format!("fig-{}", num.replace('.', "-")).as_str())
                && f.attr("data-figure") == Some(num),
            "figure {num} hooks"
        );
        let children = f.child_elements().collect::<Vec<_>>();
        let names = children
            .iter()
            .map(|e| e.value().name())
            .collect::<Vec<_>>();
        ensure!(
            names == ["header", "div", "div", "figcaption"],
            "figure {num} layout: {names:?}"
        );
        for (child, key) in children[1..3].iter().zip(["stage", "controls"]) {
            ensure!(
                child.attr("class") == Some(format!("fig-{key}").as_str())
                    && child.attr(&format!("data-{key}")).is_some()
                    && child.children().next().is_none(),
                "invalid {key} in figure {num}"
            );
        }
        for (i, class) in [(0, "fig-title"), (3, "fig-caption")] {
            ensure!(
                children[i].attr("class") == Some(class)
                    && children[i].child_elements().next().is_none()
                    && children[i].value().attrs().count() == 1,
                "{num}: {class} must contain only literal text"
            );
        }
        ensure!(
            f.value().attrs().count() == 3
                && children[1].value().attrs().count() == 2
                && children[2].value().attrs().count() == 2,
            "extra figure attributes in {num}"
        );
    }
    let anchors = root.select(&sel("a")).collect::<Vec<_>>();
    ensure!(
        anchors.len() == expected.source_links.len(),
        "unexpected number of manuscript links"
    );
    for (a, src) in anchors.into_iter().zip(&expected.source_links) {
        let marks = a
            .select(&sel("code,strong,em"))
            .map(|m| {
                let mut path = vec![m.value().name()];
                for p in m
                    .ancestors()
                    .filter_map(ElementRef::wrap)
                    .take_while(|p| *p != a)
                {
                    path.push(p.value().name());
                }
                path.reverse();
                crate::oracle::LabelMark {
                    path: path.join("/"),
                    text: text(m),
                }
            })
            .collect::<Vec<_>>();
        ensure!(
            text(a) == src.label
                && a.attr("href") == Some(src.href.as_str())
                && marks == src.label_marks,
            "source link fidelity at lines {:?}: {}",
            src.source_lines,
            src.destination
        );
    }
    let starts = root
        .select(&sel("ol"))
        .map(|e| e.attr("start").unwrap_or("1").parse::<u32>())
        .collect::<Result<Vec<_>, _>>()?;
    ensure!(
        starts == expected.ordered_list_starts,
        "numbered list starts differ"
    );
    ensure!(
        root.select(&sel("hr")).count() == expected.thematic_breaks,
        "lost thematic break"
    );
    Ok(ids.into_iter().map(str::to_owned).collect())
}
