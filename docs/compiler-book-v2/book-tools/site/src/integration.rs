//! A deliberately synthetic temporary book. It exercises the real serializer, full Markdown/DOM oracle and site assembler, but never the real approvals folder, book-site or artifact service.
use super::*;
use anyhow::Result;
use base64::{Engine, engine::general_purpose::STANDARD};
use scraper::{Html, Selector};
use serde_json::json;
use std::io::Read;
fn fixture_file(root: &Path, p: &str, text: &str) -> Result<()> {
    let to = root.join(model::rel(p)?);
    fs::create_dir_all(to.parent().unwrap())?;
    fs::write(to, text)?;
    Ok(())
}
#[cfg(unix)]
#[test]
fn chapter_aliases_nav_citations_and_offline_container_agree_end_to_end() -> Result<()> {
    let real = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let root = std::env::temp_dir().join(format!(
        "slean-generic-book-fixture-{}-{}",
        std::process::id(),
        SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos()
    ));
    let t = root.join("book-tools");
    fs::create_dir_all(t.join("site"))?;
    for n in ["astryx", "markdown"] {
        std::os::unix::fs::symlink(real.join(n), t.join(n))?;
    }
    std::os::unix::fs::symlink(real.join("site/ui"), t.join("site/ui"))?;
    fs::copy(real.join("catalog.json"), t.join("catalog.json"))?;
    let inputs = [
        (
            0,
            "00-introduction",
            "Compiler inputs",
            Some("../01-objects/index.md#example"),
        ),
        (1, "01-objects", "Object layout and ownership", None),
    ];
    for (n, id, title, other) in inputs {
        let source = format!(
            "# {title}\n\n## Example\n\nA small input. {}\n\n> **Figure {n}.1 — Input representation** *(interactive)*\n>\n> - **Concept:** Show the input.\n> - **Initial state:** A box.\n> - **Reader controls:** None.\n> - **Readouts:** None.\n> - **Caption:** An input occupies a slot.\n> - **By hand:** One slot.\n\n## Sources\n\n- [A source](https://example.org/book-fixture).\n",
            other
                .map(|v| format!("[Object layout]({v})"))
                .unwrap_or_default()
        );
        let hs = sha(&source);
        fixture_file(&root, &format!("chapters/{id}/index.md"), &source)?;
        let review = format!(
            "Synthetic fixture only, never a publication approval. {hs}\n\n**Verdict: PASS**\n"
        );
        let sourcepin = "c".repeat(40);
        let rr = serde_json::to_string(
            &json!({"schema":1,"chapter":id,"status":"pass","source_hashes":{"index":hs},"occurrences":1,"unique_urls":1,"slean_pin":sourcepin,"lean_pin":"d".repeat(40),"fixture":true}),
        )?;
        fixture_file(&root, &format!("review/{id}.md"), &review)?;
        fixture_file(&root, &format!("review/{id}-links.json"), &rr)?;
        let ap = json!({"chapter":n,"id":id,"source_dir":id,"source_revision":sourcepin,"verdict":"PASS","literal_headings":"PASS","timeless_prose":"PASS","paragraph_review":"PASS","engineering_endings":"PASS","technical_prose":"PASS","review":format!("review/{id}.md"),"sources_receipt":format!("review/{id}-links.json"),"review_sha256":sha(&review),"link_receipt_sha256":sha(&rr),"pages":[{"slug":"index","sha256":hs}]});
        fixture_file(
            &root,
            &format!("book-tools/approved/{id}.json"),
            &ap.to_string(),
        )?;
        let num = format!("{n}.1");
        fixture_file(
            &root,
            &format!("book-tools/figures/{id}/figures.json"),
            &json!({"ids":[num],"modules":["draw.js"],"styles":[],"frames":"first-frames"})
                .to_string(),
        )?;
        fixture_file(&root,&format!("book-tools/figures/{id}/captions.json"),&json!({num.as_str():{"format":"static","max_controls":0,"title":"Input representation","caption":"An input occupies a slot."}}).to_string())?;
        fixture_file(
            &root,
            &format!("book-tools/figures/{id}/draw.js"),
            &format!(
                "/* Test-only module: production requires independently verified actual figures. */ window.BookFigures['{num}']=function(ctx){{ctx.stage.textContent='fixture';}};"
            ),
        )?;
    }
    let c = Content::load(&root, false)?;
    let fixture_gloss = crate::gloss::Glossary {
        terms: json!([{"term":"Object","slug":"object","definition":"Stored data.","aliases":[]}]),
        body: "<h1>Glossary</h1><dl><dt id=\"object\">Object</dt><dd>Stored data.</dd></dl>".into(),
        toc: String::new(),
        digest: "f".repeat(64),
    };
    let (files, m) = render::build_with_glossary(&t, &c, false, &fixture_gloss)?;
    assert_eq!(m["entry"], "00-introduction/index");
    assert_eq!(files.len(), 4);
    assert!(files.contains_key("glossary.html"));
    assert!(
        Content::load(&root, true).is_err(),
        "unstamped static frames cannot be published"
    );
    let select = |s| Selector::parse(s).unwrap();
    let html = |k: &str| Html::parse_document(std::str::from_utf8(&files[k]).unwrap());
    let root_doc = html("index.html");
    let nested = html("00-introduction/index.html");
    assert_eq!(root_doc.select(&select("#chapter-nav a")).count(), 2);
    assert_eq!(
        root_doc
            .select(&select("#chapter-nav .chapter-unavailable"))
            .count(),
        8
    );
    for (doc, prefix) in [(&root_doc, ""), (&nested, "../")] {
        let link = doc.select(&select("#pager .next")).next().unwrap();
        assert_eq!(
            link.attr("href"),
            Some(format!("{prefix}01-objects/index.html").as_str())
        );
        assert_eq!(
            link.select(&select("span"))
                .next()
                .unwrap()
                .text()
                .collect::<String>(),
            "Object layout and ownership"
        );
        let a = doc
            .select(&select("#reader-article a[data-citation]"))
            .next()
            .unwrap();
        assert_eq!(a.attr("target"), Some("_blank"));
        assert_eq!(a.attr("rel"), Some("noopener"));
        assert_eq!(a.text().collect::<String>(), "A source");
        let f = doc
            .select(&select("#reader-article figure"))
            .next()
            .unwrap();
        assert_eq!(f.select(&select("figcaption")).count(), 1);
        assert!(f.select(&select("details,[data-readout]")).next().is_none());
        assert!(!f.text().collect::<String>().contains("By hand"));
        let lib: Value = serde_json::from_str(
            &doc.select(&select("#folio-library"))
                .next()
                .unwrap()
                .text()
                .collect::<String>(),
        )?;
        let bytes = STANDARD.decode(lib["pages"]["01-objects/index"]["data"].as_str().unwrap())?;
        let mut z = String::new();
        flate2::read::GzDecoder::new(bytes.as_slice()).read_to_string(&mut z)?;
        let p: Value = serde_json::from_str(&z)?;
        assert!(
            p["article"]
                .as_str()
                .unwrap()
                .contains("<h1>Object layout and ownership</h1>")
        );
    }
    // Modifying a manuscript after sign-off must invalidate the release before touching its tree.
    fixture_file(&root, "chapters/01-objects/index.md", "# Different words\n")?;
    assert!(Content::load(&root, false).is_err());
    fs::remove_dir_all(root)?;
    Ok(())
}
#[test]
fn frozen_rejected_paragraph_is_detected() {
    let t = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let p = t.join("baseline/01-objects/04-aba-ptrmap.md");
    let old = model::file(&p).unwrap();
    let r = prose::inspect(&old, "04-aba-ptrmap.md").unwrap();
    let bad = r
        .iter()
        .find(|r| {
            r.text
                .starts_with("Some of Lean's algorithms read counts on purpose")
        })
        .unwrap();
    assert!(
        bad.words >= 130,
        "known oversized paragraph: {} words",
        bad.words
    );
    assert!(prose::enforce(&old, "old snapshot").is_err());
}
