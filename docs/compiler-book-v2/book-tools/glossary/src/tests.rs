// All definitions and registries here are synthetic, confined to a fresh tempdir.
use super::*;
fn sources(a: &str, b: Option<&str>) -> tempfile::TempDir {
    let d = tempfile::tempdir().unwrap();
    fs::write(d.path().join(INPUTS[0]), a).unwrap();
    if let Some(s) = b {
        fs::write(d.path().join(INPUTS[1]), s).unwrap()
    }
    fs::create_dir_all(d.path().join("book-tools/glossary")).unwrap();
    d
}
fn pin(path: &Path, es: &[&Entry]) {
    let terms: Vec<_> = es
        .iter()
        .map(|e| json!({"source":e.source,"slug":e.term.slug,"sha256":e.sha256}))
        .collect();
    fs::write(
        path.join("book-tools/glossary/approved.json"),
        dump(&json!({"schema":1,"terms":terms})).unwrap(),
    )
    .unwrap()
}
fn approved(path: &Path) -> Result<BTreeMap<String, Vec<u8>>> {
    outputs(path, &inspect(path)?)
}
#[test]
fn three_forms_spans_aliases_unicode_and_punctuation() {
    let a = "# Synthetic glossary\n\nIntro only.\n\n## `Node.seek?`\n\nAliases: seek, query\n\nFirst **thing** &amp; next.\n\nSecond `a_b` paragraph.\n\n## Items\n\n- **`Node.seek!`** — Item with [label](https://example.org).\n- **Node**: A complete term.\n\n| Term | Aliases | Definition |\n| --- | --- | --- |\n| α | alpha | uses `L\\|R` |\n";
    let d = sources(a, None);
    let i = inspect(d.path()).unwrap();
    assert_eq!(i.terms.len(), 4);
    assert_eq!(i.missing_sources, vec![INPUTS[1]]);
    assert_eq!(i.sources[INPUTS[0]], sha(a.as_bytes()));
    let e = &i.terms[0];
    assert_eq!((e.line_start, e.line_end), (5, 11));
    assert_eq!(e.term.term, "Node.seek?");
    assert_eq!(e.term.aliases, ["seek", "query"]);
    assert_eq!(
        e.term.definition,
        "First thing & next.\n\nSecond a_b paragraph."
    );
    assert_eq!(i.terms[1].term.definition, "Item with label.");
    assert_ne!(i.terms[1].term.slug, e.term.slug);
    assert_eq!(i.terms[3].term.definition, "uses L|R");
    assert_eq!(i.terms[3].term.slug, "~3b1~");
}
#[test]
fn pins_are_entry_bound_not_document_bound() {
    let d = sources("## A (aliases: first, uno)\n\nSame α.\n", None);
    let p = d.path();
    let i = inspect(p).unwrap();
    pin(p, &[&i.terms[0]]);
    let orig = approved(p).unwrap();
    let update = |s: &str| fs::write(p.join(INPUTS[0]), s).unwrap();
    update("# New title\n\n## A (aliases: first, uno)\n\nSame α.\n\n## AB\n\nUnapproved.\n");
    let now = approved(p).unwrap();
    assert_eq!(orig["glossary.json"], now["glossary.json"]);
    assert_ne!(orig["receipt.json"], now["receipt.json"]);
    for s in [
        "## A (aliases: first, unu)\n\nSame α.",
        "## A (aliases: first, uno)\n\nSame β.",
        "## a (aliases: first, uno)\n\nSame α.",
        "## AB\n\nSame α.",
    ] {
        update(s);
        assert!(approved(p).is_err(), "{s}");
    }
}
#[test]
fn source_is_part_of_the_pin() {
    let d = sources("## Ax\n\nOne.", Some("## Ax\n\nOne."));
    let p = d.path();
    let i = inspect(p).unwrap();
    pin(p, &[&i.terms[0], &i.terms[1]]);
    let out = approved(p).unwrap();
    let receipt: Value = serde_json::from_slice(&out["receipt.json"]).unwrap();
    assert_eq!(receipt["term_count"], 1);
    assert_eq!(receipt["terms"].as_array().unwrap().len(), 2);
    fs::remove_file(p.join(INPUTS[0])).unwrap();
    assert!(approved(p).is_err());
}
#[test]
fn ambiguity_rejected_even_before_approval() {
    for b in [
        "## Ax\n\nTwo.",
        "## Ax\n\nAliases: A\n\nOne.",
        "## Another (alias: AX)\n\nTwo.",
    ] {
        let d = sources("## Ax\n\nOne.", Some(b));
        assert!(inspect(d.path()).is_err())
    }
    let d = sources("## x.y\n\nA.\n\n## x-y\n\nB.", None);
    assert!(inspect(d.path()).is_err());
}
#[test]
fn identifier_boundaries_and_semantic_digest() {
    let d = sources(
        "- **`Term`** — base\n- **`Term.field`** — dotted\n- **`Term_field`** — under\n- **`Term'`** — prime\n- **`Term!`** — bang\n- **`Term?`** — query\n",
        None,
    );
    let i = inspect(d.path()).unwrap();
    assert_eq!(
        i.terms
            .iter()
            .map(|e| e.term.slug.as_str())
            .collect::<BTreeSet<_>>()
            .len(),
        6
    );
    assert_ne!(
        sha(&serde_json::to_vec(&("ab", "c")).unwrap()),
        sha(&serde_json::to_vec(&("a", "bc")).unwrap())
    );
    let p = d.path();
    let sig = |s: &str| {
        fs::write(p.join(INPUTS[0]), s).unwrap();
        inspect(p).unwrap().terms[0].sha256.clone()
    };
    assert_ne!(sig("## ab\n\nc"), sig("## a\n\nbc"));
    assert_ne!(sig("## A (alias: b)\n\nc"), sig("## A\n\nbc"));
}
#[test]
fn injection_is_inert_or_refused() {
    let d = sources(
        "## `x<y` (aliases: a&b)\n\n`<script>x</script>` &amp; \"q\".",
        None,
    );
    let p = d.path();
    let i = inspect(p).unwrap();
    pin(p, &[&i.terms[0]]);
    let out = approved(p).unwrap();
    let html = std::str::from_utf8(&out["body.html"]).unwrap();
    assert!(
        html.contains("<h1>Glossary</h1>")
            && html.contains("&lt;script&gt;")
            && html.contains("x&lt;y")
            && html.contains("a&amp;b")
    );
    assert!(!html.contains("<script>"));
    let decoded: Vec<Term> = serde_json::from_slice(&out["glossary.json"]).unwrap();
    assert_eq!(decoded[0].definition, "<script>x</script> & \"q\".");
    for bad in [
        "<i>raw</i>",
        "[bad](javascript:alert)",
        "![image](https://example.org/a)",
    ] {
        fs::write(p.join(INPUTS[0]), format!("## X\n\n{bad}")).unwrap();
        assert!(inspect(p).is_err())
    }
}
#[test]
fn registry_required_and_verify_rejects_tamper() {
    let d = sources("## Ax\n\nOne.", None);
    let p = d.path();
    assert!(approved(p).is_err());
    let i = inspect(p).unwrap();
    pin(p, &[]);
    assert!(approved(p).is_err());
    pin(p, &[&i.terms[0], &i.terms[0]]);
    assert!(approved(p).is_err());
    pin(p, &[&i.terms[0]]);
    let a = approved(p).unwrap();
    let dir = p.join("out");
    emit(&dir, &a).unwrap();
    verify(&dir, &a).unwrap();
    emit(&dir, &a).unwrap();
    fs::write(dir.join("body.html"), "edited").unwrap();
    assert!(verify(&dir, &a).is_err());
    assert!(emit(&dir, &a).is_err());
}
#[test]
fn both_absent_means_no_publication() {
    let d = tempfile::tempdir().unwrap();
    let i = inspect(d.path()).unwrap();
    assert!(i.terms.is_empty());
    assert_eq!(i.missing_sources.len(), 2);
    assert!(outputs(d.path(), &i).is_err());
}
