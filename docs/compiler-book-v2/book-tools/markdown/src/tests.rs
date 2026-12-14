use super::*;
use scraper::{Html, Selector};
use serde_json::{Value, json};
pub(super) const INTRO: &str = include_str!("../fixtures/syntax.sample");
pub(super) const SIB: &str = include_str!("../fixtures/sibling.sample");
fn temp() -> Result<tempfile::TempDir> {
    let parent = Path::new(env!("CARGO_MANIFEST_DIR")).join("target/fixture-books");
    fs::create_dir_all(&parent)?;
    Ok(tempfile::tempdir_in(parent)?)
}
fn record(intro: &str, sib: &str) -> Value {
    json!({"chapter":0,"id":"00-introduction","source_dir":"00-introduction","verdict":"PASS","review":"review/test-signoff.md","sources_receipt":"review/test-citations.json","pages":[{"slug":"second","sha256":sha(sib.as_bytes())},{"slug":"index","sha256":sha(intro.as_bytes())}]})
}
pub(super) struct Fixture {
    _root: tempfile::TempDir,
    dir: PathBuf,
    pub(super) out: PathBuf,
    pub(super) manifest: PathBuf,
}
impl Fixture {
    pub(super) fn new(intro: &str, sib: &str) -> Result<Self> {
        let t = temp()?;
        let root = t.path();
        let dir = root.join("chapters/00-introduction");
        let out = root.join("generated");
        let manifest = root.join("book-tools/approved/00-introduction.json");
        fs::create_dir_all(&dir)?;
        fs::create_dir_all(manifest.parent().unwrap())?;
        fs::create_dir_all(root.join("review"))?;
        fs::write(
            root.join("review/test-signoff.md"),
            "SYNTHETIC TEST; NOT A BOOK APPROVAL",
        )?;
        fs::write(
            root.join("review/test-citations.json"),
            "{\"test_only\":true}",
        )?;
        fs::write(dir.join("index.md"), intro)?;
        fs::write(dir.join("second.md"), sib)?;
        fs::write(&manifest, json(&record(intro, sib))?)?;
        Ok(Self {
            _root: t,
            dir,
            out,
            manifest,
        })
    }
}
fn parse_sel(s: &str) -> Selector {
    Selector::parse(s).unwrap()
}
#[test]
fn tables_are_locally_scrollable_even_before_reader_scripts() -> Result<()> {
    let src = "# Table\n\n| `width` & \"units\" | Result |\n|---|---|\n| 1 | 2 |\n";
    let (body, _) = render::render(src, 0, "00-introduction/index", &Default::default())?;
    let dom = Html::parse_fragment(&body);
    let region = dom
        .select(&parse_sel("div.table-box[role=region][tabindex='0']"))
        .next()
        .unwrap();
    assert_eq!(region.attr("aria-label"), Some("Table: width & \"units\""));
    assert_eq!(region.select(&parse_sel("table th")).count(), 2);
    assert_eq!(region.select(&parse_sel("table td")).count(), 2);
    Ok(())
}
#[test]
fn full_cli_fixture_and_metadata() -> Result<()> {
    let f = Fixture::new(INTRO, SIB)?;
    run(&f.manifest, &f.out, false)?;
    run(&f.manifest, &f.out, true)?;
    let meta: Value = serde_json::from_slice(&fs::read(f.out.join("chapter.json"))?)?;
    assert_eq!(
        meta,
        json!({"chapter":0,"id":"00-introduction","pages":[{"slug":"second","title":"Read the OtherPage — literally","sha256":sha(SIB.as_bytes()),"figures":[]},{"slug":"index","title":"Calling Expr.app — not the filename","sha256":sha(INTRO.as_bytes()),"figures":[{"id":"0.1","title":"What x denotes"}]}]})
    );
    let body = fs::read_to_string(f.out.join("index.body.html"))?;
    let doc = Html::parse_fragment(&body);
    for (selector, num) in [
        ("a[data-citation=true][target=_blank][rel=noopener]", 4),
        ("a[target=_blank]:not([data-citation])", 2),
        ("figure.plate#fig-0-1", 1),
        ("blockquote > pre > code.language-lean", 1),
        ("ol[start='3']", 1),
        ("figure header.fig-title", 1),
        ("figure figcaption.fig-caption", 1),
        (
            "figure [data-readout],figure li,figure details,figure p,figure summary",
            0,
        ),
    ] {
        assert_eq!(doc.select(&parse_sel(selector)).count(), num, "{selector}");
    }
    assert_eq!(
        doc.select(&parse_sel(
            "a[data-book-page='00-introduction/second'] code"
        ))
        .next()
        .unwrap()
        .text()
        .collect::<String>(),
        "page"
    );
    for key in [
        "07-execution/index",
        "08-storage/tables",
        "09-workbench/index",
        "00-introduction/second",
    ] {
        let a = doc
            .select(&parse_sel(&format!("a[data-book-page='{key}']")))
            .next()
            .unwrap();
        assert!(
            a.attr("href")
                .unwrap()
                .starts_with(&format!("__BOOK_ROOT__{key}.html"))
        );
    }
    assert_eq!(
        doc.select(&parse_sel("a[title='Ref & title']"))
            .next()
            .unwrap()
            .attr("href"),
        Some("https://example.org/source?x=1&b=2")
    );
    for node in doc.root_element().descendants() {
        if let Some(t) = node.value().as_text() {
            assert!(!t.contains(link::ROOT_TOKEN));
        }
        if let Some(e) = node.value().as_element() {
            for (key, value) in e.attrs() {
                if key != "href" {
                    assert!(!value.contains(link::ROOT_TOKEN));
                }
            }
        }
    }
    let oracle = oracle::expected("test", "", INTRO, "00-introduction", &Default::default())?;
    let plate = doc.select(&parse_sel("figure")).next().unwrap();
    assert_eq!(
        plate
            .select(&parse_sel("header"))
            .next()
            .unwrap()
            .text()
            .collect::<String>(),
        "What x denotes"
    );
    assert_eq!(
        plate
            .select(&parse_sel("figcaption"))
            .next()
            .unwrap()
            .text()
            .collect::<String>(),
        "the printed value is 1."
    );
    for absent in [
        "By hand:",
        "(interactive)",
        "Measured annotation:",
        "Concept:",
        "Initial state:",
        "Caption:",
        "Readouts:",
        "Reader controls:",
        "compare these values",
        "not part of the model",
    ] {
        assert!(!plate.html().contains(absent), "leaked {absent}");
    }
    assert_eq!(
        oracle.figure_specs[0].by_hand.as_deref(),
        Some("compare these values.")
    );
    assert_eq!(
        oracle.figure_specs[0].private_links[0].destination,
        "#sources"
    );
    let toc = fs::read_to_string(f.out.join("index.toc.html"))?;
    for (good, bad) in [
        ("What x denotes", "What x denotes (interactive)"),
        (
            "the printed value is 1.",
            "Caption: the printed value is 1.",
        ),
        ("</figcaption>", "</figcaption><div data-readout></div>"),
        ("</header>", "</header><details>By hand: private.</details>"),
        ("  have a  :=  10", " have a := 10"),
        ("data-citation=\"true\"", "data-citation=\"false\""),
        (
            "data-book-page=\"07-execution/index\"",
            "data-book-page=\"07-compiler/index\"",
        ),
        (
            "__BOOK_ROOT__08-storage/tables.html",
            "__BOOK_ROOT__08-formats/tables.html",
        ),
        ("<code>linked</code>", "linked"),
        ("<ol start=\"3\">", "<ol>"),
        ("target=\"_blank\"", "target=\"_self\""),
        ("title=\"Ref &amp; title\"", "title=\"wrong\""),
        ("<p>Quoted ending.</p>", ""),
        ("— not the filename", "— double"),
        (
            "href=\"https://example.org/paper\"",
            "href=\"https://example.com/other\"",
        ),
    ] {
        assert!(body.contains(good), "{good}");
        assert!(
            verify::verify(&body.replace(good, bad), &toc, &oracle, &["0.1"]).is_err(),
            "{good}"
        );
    }
    fs::write(f.out.join("chapter.json"), b"stale")?;
    assert!(run(&f.manifest, &f.out, true).is_err());
    Ok(())
}
#[test]
fn actual_approved_preview_as_inert_regression() -> Result<()> {
    let baseline = Path::new(env!("CARGO_MANIFEST_DIR")).join("../baseline/01-objects");
    let m: Manifest =
        serde_json::from_str(include_str!("../fixtures/historical-preview-only.json"))?;
    let descriptors: visual::Descriptors =
        serde_json::from_str(include_str!("../fixtures/historical-reader-captions.json"))?;
    let r = generate(&baseline, &m, &descriptors, &Default::default())?;
    let mut n_nonfigure = 0;
    let mut n_qa = 0;
    assert_eq!(r.files.len(), 16);
    let mut counts = (0, 0, 0);
    for p in &r.chapter.pages {
        let g: Value = serde_json::from_slice(&r.files[&format!("{}.expected.json", p.slug)])?;
        let prior: Value = serde_json::from_slice(&fs::read(
            baseline.join(format!("{}.expected.json", p.slug)),
        )?)?;
        assert_eq!(g["source_sha256"], prior["source_sha256"]);
        assert_eq!(g["table_widths_by_row"], prior["table_widths_by_row"]);
        let mut before = prior["blocks"].clone();
        for block in before.as_array_mut().unwrap() {
            if let Some(marks) = block.get_mut("marks").and_then(Value::as_array_mut) {
                for a in marks {
                    if let Some(href) = a["href"].as_str().map(str::to_owned) {
                        a["href"] = json!(format!("__BOOK_ROOT__01-objects/{href}"));
                        a["book_page"] = json!(format!(
                            "01-objects/{}",
                            href.strip_suffix(".html").unwrap()
                        ));
                    }
                }
            }
        }
        let original: Vec<_> = before
            .as_array()
            .unwrap()
            .iter()
            .filter(|b| b.get("figure").is_none())
            .collect();
        let now: Vec<_> = g["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|b| b.get("figure").is_none())
            .collect();
        assert_eq!(now.len(), original.len());
        for (a, b) in now.iter().zip(&original) {
            assert_eq!(a, b, "{} at {:?}", p.slug, b["source_lines"]);
        }
        n_nonfigure += now.len();
        let source = fs::read_to_string(baseline.join(format!("{}.md", p.slug)))?;
        let lines = source.split_inclusive('\n').collect::<Vec<_>>();
        for spec in g["figure_specs"].as_array().unwrap() {
            let id = spec["id"].as_str().unwrap();
            let [start, end] = serde_json::from_value::<[usize; 2]>(spec["source_lines"].clone())?;
            assert_eq!(spec["source_markdown"], lines[start - 1..end].concat());
            let rows = spec["rows"].as_array().unwrap();
            for b in before
                .as_array()
                .unwrap()
                .iter()
                .filter(|b| b["figure"] == id)
            {
                if b["path"] == "figure/figcaption" {
                    assert_eq!(spec["original_title"], b["text"]);
                } else {
                    let row = rows
                        .iter()
                        .find(|r| r["source_lines"] == b["source_lines"])
                        .unwrap();
                    assert_eq!(row["text"], b["text"]);
                    assert_eq!(row["marks"], b["marks"]);
                }
                n_qa += 1;
            }
            assert_eq!(spec["visible"]["caption"], descriptors[id].caption);
            assert_eq!(spec["visible"]["title"], descriptors[id].title);
            assert_eq!(
                spec["visible"]["direct_manipulation"],
                descriptors[id].direct_manipulation
            );
            assert!(spec["by_hand"].is_string());
        }
        for b in g["blocks"].as_array().unwrap() {
            if b["path"].as_str().unwrap().ends_with("pre") {
                counts.0 += 1;
            }
            if b["path"] == "h2" || b["path"] == "h3" {
                counts.1 += 1;
            }
        }
        counts.2 += p.figures.len();
    }
    assert_eq!(counts, (55, 54, 11));
    assert_eq!(
        r.chapter.pages[0].figures[0].title,
        "Tagged values and list cells"
    );
    assert_eq!((n_nonfigure, n_qa), (655, 78));
    assert_eq!(r.blocks, 677);
    println!(
        "Ch1 snapshot: {n_nonfigure} verbatim nonfigure blocks; {n_qa} original title/spec blocks retained privately; 22 reader figure blocks, 55 fences, 54 section headings."
    );
    Ok(())
}
#[test]
fn rejects_malformed_links_and_unapproved_input() -> Result<()> {
    for bad in [
        "javascript:alert(1)",
        "JaVaScRiPt:alert(1)",
        "file:///etc/passwd",
        "/abs/path.md",
        "//example.com/a.md",
        "../../outside.md",
        "../outside.md",
        "%2e%2e/%2e%2e/evil.md",
        "..%2Foutside.md",
        "https:\\evil.test",
        "C:\\docs\\x.md",
        "http://example.com",
        "../07-compiler/index.txt",
        "#a\nb",
        "https://user:pass@example.com",
        "__BOOK_ROOT__p.md",
    ] {
        assert!(
            link::resolve(bad, None, "00-introduction", false).is_err(),
            "{bad}"
        );
    }
    for raw in [
        "[x](JaVaScRiPt:alert)",
        "[x](&#x6a;avascript:alert)",
        "[x](file:///p)",
        "[x](/abs.md)",
        "[x](../../escape.md)",
        "[x](data:text/plain,no)",
        "<a href='/unverified'>raw</a>",
        "![img](img.png)",
    ] {
        assert!(
            render::render(raw, 0, "00-introduction", &Default::default()).is_err(),
            "{raw}"
        );
    }
    for (a, b) in [
        (
            INTRO.replace("second.md#try-it", "second.md#not-found"),
            SIB.to_owned(),
        ),
        (INTRO.replace("second.html", "absent.html"), SIB.to_owned()),
        (INTRO.replace("0.1 —", "1.1 —"), SIB.to_owned()),
        (INTRO.to_owned(), format!("{SIB}\n# A second title\n")),
        (INTRO.to_owned(), INTRO.to_owned()),
        (
            INTRO.replace("**By hand:**", "**Another:**"),
            SIB.to_owned(),
        ),
    ] {
        let f = Fixture::new(&a, &b)?;
        assert!(run(&f.manifest, &f.out, false).is_err());
        assert!(!f.out.exists());
    }
    let f = Fixture::new(INTRO, SIB)?;
    fs::write(f.dir.join("index.md"), "# replaced")?;
    assert!(run(&f.manifest, &f.out, false).is_err());
    fs::write(f.dir.join("index.md"), INTRO)?;
    let mut m = record(INTRO, SIB);
    m["verdict"] = json!("DRAFT");
    fs::write(&f.manifest, json(&m)?)?;
    assert!(run(&f.manifest, &f.out, false).is_err());
    for (k, v) in [
        ("source_dir", "../draft"),
        ("review", "review/../stolen.md"),
        ("sources_receipt", "review/missing.json"),
    ] {
        let mut m = record(INTRO, SIB);
        m[k] = json!(v);
        fs::write(&f.manifest, json(&m)?)?;
        assert!(run(&f.manifest, &f.out, false).is_err());
    }
    assert!(!f.out.exists());
    Ok(())
}
#[test]
fn heading_collisions() {
    let (b, t) = render::render(
        "# T\n\n## A `section`\n\n### A section\n\n## A section 2\n\n## A section\n",
        0,
        "00-introduction",
        &Default::default(),
    )
    .unwrap();
    for id in ["a-section", "a-section-2", "a-section-2-2", "a-section-3"] {
        assert!(b.contains(&format!("id=\"{id}\"")));
        assert!(t.contains(&format!("href=\"#{id}\"")));
    }
}
