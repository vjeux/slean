use super::*;
use crate::tests::Fixture;
use scraper::{Html, Selector};
use serde_json::{Value, json};

#[test]
fn callout_forms_are_opt_in_native_attribute_only() -> Result<()> {
    let src = "# Callouts\n\n> **Core invariant:** A `word` is unchanged.\n>\n> Another paragraph with *markup*.\n\n> Key trade-off:\n> the second line.\n\n> **Edge case**: Exactly zero.\n\n> Core invariant\n>\n> A distinct paragraph.\n\n> **Key trade-off** No colon is needed after the bold label.\n\n> Edge case\n> At zero.\n\n> Edge cases: plural is not a label.\n\n> Edge case detection is not a label.\n\n> `Edge case:` in code.\n\n> [Core invariant:](https://example.org) in a link.\n\n> **Core `invariant`:** is not a real label.\n\n> Unrelated first paragraph.\n>\n> **Core invariant:** later.\n\n- > Edge case: nested in a list.\n\n> ```lean\n> -- src/Lean/Parser/Types.lean\n>   def x :=  1\n> ```\n>\n> **Edge case:** a fenced block came first.\n";
    let (b, t) = render::render(src, 2, "02-syntax", &Default::default())?;
    let g = oracle::expected("test", "", src, "02-syntax", &Default::default())?;
    verify::verify(&b, &t, &g, &[])?;
    let doc = Html::parse_fragment(&b);
    let kinds = doc
        .select(&Selector::parse("blockquote[data-callout]").unwrap())
        .map(|e| e.attr("data-callout").unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        kinds,
        [
            "invariant",
            "tradeoff",
            "edge",
            "invariant",
            "tradeoff",
            "edge"
        ]
    );
    assert!(b.contains("<blockquote data-callout=\"invariant\">\n<p><strong>Core invariant:</strong> A <code>word</code> is unchanged.</p>"));
    assert!(!b.contains("<aside"));
    assert!(
        verify::verify(
            &b.replacen("data-callout=\"edge\"", "data-callout=\"invariant\"", 1),
            &t,
            &g,
            &[]
        )
        .is_err()
    );
    Ok(())
}
#[test]
fn reviewed_paragraph_digest_must_match_once() -> Result<()> {
    const P: &str = "A *unique* `x` &amp; [label](https://example.org) with a hard break.  \nCafé.";
    let src = format!("# A\n\n{P}\n\n> {P}\n\n- Only in a list.\n");
    let f = Fixture::new(&src, "# B\n")?;
    let d = f
        .manifest
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("figures/00-introduction");
    fs::create_dir_all(&d)?;
    let path = d.join("callouts.json");
    let digest = sha("A unique x & label with a hard break.\nCafé.".as_bytes());
    let rule = json!({"kind":"tradeoff","text_sha256":digest});
    let rules = json!({"index":[rule]});
    run(&f.manifest, &f.out, false)?;
    let old = fs::read_to_string(f.out.join("index.body.html"))?;
    fs::write(&path, json(&rules)?)?;
    assert!(run(&f.manifest, &f.out, true).is_err());
    run(&f.manifest, &f.out, false)?;
    run(&f.manifest, &f.out, true)?;
    let new = fs::read_to_string(f.out.join("index.body.html"))?;
    assert_eq!(new, old.replacen("<p>", "<p data-callout=\"tradeoff\">", 1));
    let g: Value = serde_json::from_slice(&fs::read(f.out.join("index.expected.json"))?)?;
    assert_eq!(
        g["annotations"],
        json!([{"block_index":1,"element":"p","attribute":"data-callout","value":"tradeoff"}])
    );
    for bad in [
        json!({"nonmanifest":[]}),
        json!({"index":[rule,rule]}),
        json!({"index":[{"kind":"hint","text_sha256":digest}]}),
        json!({"index":[{"kind":"edge","text_sha256":"bad"}]}),
        json!({"index":[{"kind":"edge","text_sha256":sha(b"Only in a list.")}]}),
        json!({"second":[rule]}),
    ] {
        fs::write(&path, json(&bad)?)?;
        assert!(run(&f.manifest, &f.out, false).is_err());
        assert_eq!(fs::read_to_string(f.out.join("index.body.html"))?, new);
    }
    let amb = Fixture::new(&format!("{src}\n{P}\n"), "# B\n")?;
    let d = amb
        .manifest
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("figures/00-introduction");
    fs::create_dir_all(&d)?;
    fs::write(d.join("callouts.json"), json(&rules)?)?;
    assert!(
        format!("{:#}", run(&amb.manifest, &amb.out, false).err().unwrap()).contains("ambiguous")
    );
    assert!(!amb.out.exists());
    Ok(())
}
#[test]
fn listing_provenance_and_code_bytes() -> Result<()> {
    let cases = [
        (
            "rust",
            "// crates/slean-example/src/lib.rs",
            Some("slean Rust"),
        ),
        ("rust", "// a library with no provenance", None),
        (
            "rs",
            "// crates/lean-obj/src/obj.rs, abridged",
            Some("slean Rust"),
        ),
        (
            "cpp",
            "// src/runtime/object.cpp (abridged)",
            Some("Stock Lean runtime"),
        ),
        (
            "c",
            "// src/include/lean/lean.h",
            Some("Stock Lean runtime"),
        ),
        (
            "lean",
            "-- Lean 4 (stock): src/Lean/Parser/Types.lean",
            Some("Lean 4 (stock)"),
        ),
        ("lean", "-- Illustrative: a miniature", Some("Illustrative")),
        (
            "rust",
            "// Illustrative: not an upstream quote",
            Some("Illustrative"),
        ),
        (
            "rust",
            "// slean (Rust): crates/lean-obj/src/obj.rs",
            Some("slean (Rust)"),
        ),
        (
            "",
            "-- Compiled IR (stock Lean v4.36.0, saveImpure)",
            Some("Compiled IR"),
        ),
        ("lean", "-- src/Lean/CoreM.lean", Some("Stock Lean source")),
        ("lean", "-- tests/lean/x.lean", Some("Lean source")),
        ("c", "// Generated C: example", Some("Compiled C")),
        ("c", "// illustrative", None),
        ("ir", "def t : tobj :=", Some("Compiled IR")),
        ("", "-- Compiled IR: simplifier", Some("Compiled IR")),
        ("layout", "cell A", Some("Layout")),
        ("text", "# Memory layout: two cells", Some("Layout")),
        ("text", "test failed", None),
        ("compiled-c", "void f(void) {", Some("Compiled C")),
        ("", "normal diagnostic", None),
    ];
    let mut src = String::from("# Listings\n\n");
    for (lang, first, _) in cases {
        src.push_str(&format!("```{lang}\n{first}\n  a  < &  b  \n\n```\n\n"));
    }
    let (b, t) = render::render(&src, 2, "02-syntax", &Default::default())?;
    let g = oracle::expected("test", "", &src, "02-syntax", &Default::default())?;
    verify::verify(&b, &t, &g, &[])?;
    let doc = Html::parse_fragment(&b);
    let pre = doc
        .select(&Selector::parse("pre").unwrap())
        .collect::<Vec<_>>();
    assert_eq!(pre.len(), cases.len());
    for (e, (_, first, label)) in pre.into_iter().zip(cases) {
        assert_eq!(e.attr("data-code-label"), label);
        assert_eq!(
            e.text().collect::<String>(),
            format!("{first}\n  a  < &  b  \n\n")
        );
    }
    assert!(
        verify::verify(
            &b.replace(
                "data-code-label=\"Stock Lean runtime\"",
                "data-code-label=\"Compiled C\""
            ),
            &t,
            &g,
            &[]
        )
        .is_err()
    );
    Ok(())
}
