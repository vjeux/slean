use crate::model::{Content, Leaf, file, sha};
use anyhow::{Context, Result, ensure};
use base64::{Engine, engine::general_purpose::STANDARD};
use flate2::{Compression, GzBuilder};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fmt::Write as _, io::Write as _, path::Path};
pub type Files = BTreeMap<String, Vec<u8>>;
pub fn esc(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}
fn gzip(s: &[u8]) -> Result<String> {
    let mut z = GzBuilder::new()
        .mtime(0)
        .write(Vec::new(), Compression::best());
    z.write_all(s)?;
    Ok(STANDARD.encode(z.finish()?))
}
fn script_json(v: &Value) -> Result<String> {
    Ok(serde_json::to_string(v)?
        .replace('<', "\\u003c")
        .replace('>', "\\u003e")
        .replace('&', "\\u0026")
        .replace('\u{2028}', "\\u2028")
        .replace('\u{2029}', "\\u2029"))
}
pub fn join_root(html: &str, root: &str) -> String {
    html.replace("href=\"__BOOK_ROOT__", &format!("href=\"{root}"))
}
pub fn nav(c: &Content, item: &str, active: &Leaf) -> Result<String> {
    let mut out = "<ol class=\"chapter-tree\">".to_owned();
    for slot in &c.chapters {
        let group: Vec<_> = c
            .leaves
            .iter()
            .filter(|l| l.route.chapter == slot.chapter)
            .collect();
        let Some(front) = group.first() else {
            write!(
                out,
                "<li class=\"chapter-unavailable\"><span class=\"chapter-number\">{:02}</span><span class=\"chapter-topic\">{}</span><span class=\"chapter-availability\">In preparation</span></li>",
                slot.chapter,
                esc(&slot.topic)
            )?;
            continue;
        };
        let open = if slot.id == active.route.chapter_id {
            " open"
        } else {
            ""
        };
        write!(
            out,
            "<li><details class=\"chapter-group\" data-book-chapter=\"{}\"{open}><summary><span class=\"chapter-number\">{:02}</span><span class=\"chapter-name\">{}</span></summary><ol>",
            slot.id,
            slot.chapter,
            esc(&front.route.title)
        )?;
        for (i, p) in group.iter().enumerate() {
            let current = if active.route.key == p.route.key {
                " aria-current=\"page\""
            } else {
                ""
            };
            let number = if i == 0 {
                "§".to_owned()
            } else {
                format!("{i:02}")
            };
            let link = item
                .replace("<a ", &format!("<a{current} "))
                .replace(
                    "data-chapter=\"BOOK_SLUG\"",
                    &format!("data-book-page=\"{}\"", esc(&p.route.key)),
                )
                .replace("BOOK_NUM", &number)
                .replace("BOOK_HREF", &format!("__BOOK_ROOT__{}", esc(&p.route.href)))
                .replace(
                    ">BOOK_LABEL</span>",
                    &format!(" data-nav-title=\"true\">{}</span>", esc(&p.route.title)),
                );
            ensure!(
                !link.contains("BOOK_SLUG")
                    && !link.contains("BOOK_LABEL")
                    && link.contains("data-nav-title="),
                "Astryx SideNavItem slot mismatch"
            );
            write!(out, "<li>{link}</li>")?;
        }
        out.push_str("</ol></details></li>")
    }
    out.push_str("</ol>");
    Ok(out)
}
fn pager(pages: &[Leaf], i: usize) -> String {
    let mut s = String::new();
    for (next, idx) in [(false, i.checked_sub(1)), (true, i.checked_add(1))] {
        let Some(p) = idx.and_then(|n| pages.get(n)) else {
            continue;
        };
        let (class, dir) = if next {
            ("next", "Next →")
        } else {
            ("prev", "← Previous")
        };
        write!(s,"<a class=\"{class}\" data-book-page=\"{}\" href=\"__BOOK_ROOT__{}\"><small>{dir}</small><span>{}</span></a>",esc(&p.route.key),esc(&p.route.href),esc(&p.route.title)).unwrap()
    }
    s
}
fn directory(c: &Content, chapter: u8) -> String {
    let mut s = String::new();
    for p in c.leaves.iter().filter(|x| x.route.chapter == chapter) {
        for f in &p.route.figures {
            write!(s,"<a data-book-page=\"{}\" href=\"__BOOK_ROOT__{}#fig-{}\"><span>{}</span><span>{}</span></a>",esc(&p.route.key),esc(&p.route.href),f.id.replace('.',"-"),esc(&f.id),esc(&f.title)).unwrap()
        }
    }
    s
}
fn pipeline(c: &Content, active: u8) -> String {
    let labels = [
        "Objects",
        "Syntax",
        "Environments",
        "Elaboration",
        "Proof search",
        "Kernel",
        "Execution",
        "Storage",
        "Tooling",
    ];
    let mut out =
        String::from("<nav id=\"stage-strip\" aria-label=\"Compiler pipeline stages\"><ol>");
    for (cno, label) in (1u8..=9).zip(labels) {
        let slot = &c.chapters[usize::from(cno)];
        out.push_str("<li>");
        if let Some(p) = c
            .leaves
            .iter()
            .find(|p| p.route.chapter == cno && p.route.slug == "index")
        {
            let marker = if cno == active {
                " aria-current=\"step\""
            } else {
                ""
            };
            write!(out,"<a data-stage-chapter=\"{}\" data-book-page=\"{}\" href=\"__BOOK_ROOT__{}\" title=\"{}\"{marker}>{label}</a>",slot.id,p.route.key,p.route.href,esc(&p.route.title)).unwrap()
        } else {
            write!(
                out,
                "<span data-stage-chapter=\"{}\" aria-disabled=\"true\">{label}</span>",
                slot.id
            )
            .unwrap()
        }
        out.push_str("</li>")
    }
    out.push_str("</ol></nav>");
    out
}
fn fill(layout: &str, slots: &[(&str, &str)]) -> Result<String> {
    let mut s = layout;
    let mut out = String::new();
    while let Some(i) = s.find("@@") {
        out.push_str(&s[..i]);
        let q = &s[i + 2..];
        let j = q.find("@@").context("unterminated template slot")?;
        let name = &q[..j];
        out.push_str(
            slots
                .iter()
                .find(|(k, _)| *k == name)
                .with_context(|| format!("unsupported template slot {name}"))?
                .1,
        );
        s = &q[j + 2..]
    }
    out.push_str(s);
    Ok(out)
}
pub fn build(tools: &Path, c: &Content, release: bool) -> Result<(Files, Value)> {
    let glossary = crate::gloss::Glossary::load(tools, release)?;
    build_with_glossary(tools, c, release, &glossary)
}
pub fn build_with_glossary(
    tools: &Path,
    c: &Content,
    release: bool,
    g: &crate::gloss::Glossary,
) -> Result<(Files, Value)> {
    let ui = tools.join("site/ui");
    let ax = tools.join("astryx");
    let core = file(&ax.join("tokens.css"))?;
    let pkg: Value = serde_json::from_str(&file(&ax.join("package.json"))?)?;
    ensure!(
        pkg["devDependencies"]["@astryxdesign/core"] == "0.7.24"
            && pkg["devDependencies"]["@astryxdesign/theme-neutral"] == "0.7.24"
            && core.contains("MIT License"),
        "wrong or unlicensed Astryx components"
    );
    let item = file(&ax.join("nav-item.html"))?;
    let ctrl = file(&ax.join("controls.html"))?;
    let card = file(&ax.join("callout.html"))?;
    let theme = file(&ui.join("theme.js"))?;
    let reader = file(&ui.join("reader.js"))?;
    let layout = file(&ui.join("layout.html"))?;
    let css = format!(
        "{core}\n{}\n{}\n.ssr-narrow{{display:none}}@media(max-width:600px){{.ssr-wide{{display:none}}.ssr-narrow{{display:block}}}}\n",
        file(&ui.join("reader.css"))?,
        c.fig_css
    );
    ensure!(
        !css.to_ascii_lowercase().contains("@import"),
        "runtime CSS import"
    );
    let entry = &c.leaves.first().context("empty book")?.route;
    let mut packets = BTreeMap::new();
    let mut directories = BTreeMap::new();
    for p in &c.leaves {
        directories
            .entry(p.route.chapter)
            .or_insert_with(|| directory(c, p.route.chapter));
    }
    let mut pagers = Vec::new();
    for (i, p) in c.leaves.iter().enumerate() {
        let pg = pager(&c.leaves, i);
        let data = serde_json::to_vec(
            &json!({"article":p.article,"toc":p.toc,"pager":pg,"figdir":directories[&p.route.chapter]}),
        )?;
        let packet = gzip(&data)?;
        packets.insert(p.route.key.clone(),json!({"title":p.route.title,"label":p.route.label,"chapter":p.route.chapter_id,"data":packet}));
        pagers.push(pg)
    }
    let glossary = Leaf {
        route: crate::model::Route {
            chapter: 255,
            chapter_id: String::new(),
            key: "glossary".into(),
            slug: "glossary".into(),
            href: "glossary.html".into(),
            title: "Glossary".into(),
            label: "Reference".into(),
            sha256: g.digest.clone(),
            figures: vec![],
            sections: vec![],
        },
        article: g.body.clone(),
        toc: g.toc.clone(),
        targets: Default::default(),
        links: vec![],
    };
    directories.insert(255, String::new());
    pagers.push(String::new());
    packets.insert("glossary".into(),json!({"title":"Glossary","label":"Reference","chapter":"","data":gzip(&serde_json::to_vec(&json!({"article":g.body,"toc":g.toc,"pager":"","figdir":""}))?)?}));
    let archive =
        script_json(&json!({"schema":1,"pages":packets,"entry":entry.key,"glossary":g.terms}))?;
    let mut files = BTreeMap::new();
    for (i, p) in c
        .leaves
        .iter()
        .chain(std::iter::once(&glossary))
        .enumerate()
    {
        let n = nav(c, &item, p)?;
        let title = esc(&p.route.title);
        for (href, root) in [
            (
                Some(p.route.href.as_str()),
                if p.route.key == "glossary" { "" } else { "../" },
            ),
            (if i == 0 { Some("index.html") } else { None }, ""),
        ] {
            let Some(href) = href else { continue };
            let home = format!("{root}{}", entry.href);
            let art = join_root(&p.article, root);
            let toc = join_root(&p.toc, root);
            let links = join_root(&n, root);
            let strip = join_root(&pipeline(c, p.route.chapter), root);
            let figs = join_root(&directories[&p.route.chapter], root);
            let pg = join_root(&pagers[i], root);
            let bytes = fill(
                &layout,
                &[
                    ("TITLE", &title),
                    ("HASH", &p.route.sha256),
                    ("SLUG", &p.route.key),
                    ("ROOT", root),
                    ("HOME", &home),
                    ("HOME_KEY", &entry.key),
                    ("LABEL", &p.route.label),
                    ("ARTICLE", &art),
                    ("TOC", &toc),
                    ("CHAPTER_LINKS", &links),
                    ("FIGURE_LINKS", &figs),
                    ("PAGER", &pg),
                    ("LIBRARY", &archive),
                    ("AX_CONTROL", &ctrl),
                    ("AX_CALLOUT", &card),
                    ("PIPELINE", &strip),
                    ("FIGURE_JS", &c.fig_js),
                    ("CSS", &css),
                    ("THEME_BOOT", &theme),
                    ("READER_JS", &reader),
                ],
            )?
            .into_bytes();
            ensure!(
                bytes.len() < 50 * 1024 * 1024,
                "{href}: exceeds artifact per-file limit"
            );
            ensure!(
                files.insert(href.to_owned(), bytes).is_none(),
                "duplicate route {href}"
            );
        }
    }
    let digests = files
        .iter()
        .map(|(k, v)| (k.clone(), json!({"sha256":sha(v),"bytes":v.len()})))
        .collect::<BTreeMap<_, _>>();
    let fp = sha(serde_json::to_vec(&digests)?);
    let manifest = json!({"schema":1,"stage":if release{"release"}else{"candidate"},"fingerprint":fp,"entry":entry.key,"source_receipts":c.receipts,"figure_sources":c.figure_sources,"auxiliary":[{"key":"glossary","href":"glossary.html","title":"Glossary","sha256":g.digest,"term_count":g.terms.as_array().map(Vec::len)}],"pages":c.leaves.iter().map(|l|&l.route).collect::<Vec<_>>(),"chapters":c.chapters,"files":digests});
    Ok((files, manifest))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::*;
    use std::{
        collections::{BTreeMap, BTreeSet},
        io::Read,
    };
    fn leaf(n: u8, id: &str, slug: &str, title: &str) -> Leaf {
        Leaf {
            route: Route {
                chapter: n,
                chapter_id: id.into(),
                key: format!("{id}/{slug}"),
                slug: slug.into(),
                href: format!("{id}/{slug}.html"),
                title: title.into(),
                label: "".into(),
                sha256: "a".repeat(64),
                figures: vec![],
                sections: vec![],
            },
            article: "".into(),
            toc: "".into(),
            targets: BTreeSet::new(),
            links: vec![],
        }
    }
    #[test]
    fn literal_target_titles_across_chapter_boundaries() {
        let p = vec![
            leaf(1, "01-objects", "index", "Object layout"),
            leaf(
                1,
                "01-objects",
                "01-caches",
                "Address-keyed caches and ABA reuse",
            ),
            leaf(6, "06-kernel", "index", "Kernel checking of A & B"),
        ];
        let s = pager(&p, 1);
        assert!(s.contains("<span>Object layout</span>"));
        assert!(s.contains("<span>Kernel checking of A &amp; B</span>"));
        assert!(s.contains("__BOOK_ROOT__06-kernel/index.html"));
        assert!(pager(&p, 0).contains("<span>Address-keyed caches and ABA reuse</span>"));
        assert!(join_root(&s, "../").contains("href=\"../06-kernel/index.html\""));
        assert!(join_root(&s, "").contains("href=\"06-kernel/index.html\""));
        let catalog = vec![
            ChapterSlot {
                chapter: 1,
                id: "01-objects".into(),
                topic: "irrelevant".into(),
            },
            ChapterSlot {
                chapter: 2,
                id: "02-syntax".into(),
                topic: "Parsing".into(),
            },
            ChapterSlot {
                chapter: 6,
                id: "06-kernel".into(),
                topic: "not a title".into(),
            },
        ];
        let c = Content {
            chapters: catalog,
            leaves: p,
            fig_js: "".into(),
            fig_css: "".into(),
            receipts: BTreeMap::new(),
            figure_sources: BTreeMap::new(),
        };
        let nav=nav(&c,"<a data-chapter=\"BOOK_SLUG\" href=\"BOOK_HREF\"><i>BOOK_NUM</i><span>BOOK_LABEL</span></a>",&c.leaves[0]).unwrap();
        assert!(!nav.contains("href=\"__BOOK_ROOT__02-syntax"));
        assert!(nav.contains("data-nav-title=\"true\">Address-keyed caches and ABA reuse</span>"));
        assert_eq!(nav.matches("aria-current=\"page\"").count(), 1)
    }
    #[test]
    fn packet_round_trips_utf8_verbatim() {
        let s = "Ψ — allocation <tag>\n   & words\n";
        let z = gzip(s.as_bytes()).unwrap();
        assert_eq!(z, gzip(s.as_bytes()).unwrap());
        let bytes = STANDARD.decode(z).unwrap();
        let mut o = String::new();
        flate2::read::GzDecoder::new(bytes.as_slice())
            .read_to_string(&mut o)
            .unwrap();
        assert_eq!(s, o);
        assert!(
            !script_json(&json!({"title":"</script>"}))
                .unwrap()
                .contains('<')
        )
    }
}
