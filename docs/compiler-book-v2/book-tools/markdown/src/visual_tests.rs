//! Reader-facing plate contract. These tests do not modify any real descriptor.
use super::*;
use crate::tests::{Fixture, INTRO, SIB};
use serde_json::{Value, json};
fn spec(intro: &str) -> Result<(Fixture, PathBuf)> {
    let f = Fixture::new(intro, SIB)?;
    let d = f
        .manifest
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("figures/00-introduction");
    fs::create_dir_all(&d)?;
    Ok((f, d.join("captions.json")))
}
#[test]
fn descriptor_read_from_book_root_only_changes_plate_and_metadata() -> Result<()> {
    let (f, desc) = spec(INTRO)?;
    run(&f.manifest, &f.out, false)?;
    let src = fs::read_to_string(f.out.join("index.body.html"))?;
    let original_toc = fs::read(f.out.join("index.toc.html"))?;
    let choice = json!({"title":"Tagged <values> & counts","caption":"Two cells occupy 48 bytes.","format":"interactive","max_controls":0,"direct_manipulation":true});
    fs::write(&desc, json(&json!({"0.1":choice}))?)?;
    assert!(run(&f.manifest, &f.out, true).is_err());
    run(&f.manifest, &f.out, false)?;
    run(&f.manifest, &f.out, true)?;
    let new = fs::read_to_string(f.out.join("index.body.html"))?;
    assert_eq!(
        new,
        src.replace(
            "<header class=\"fig-title\">What x denotes</header>",
            "<header class=\"fig-title\">Tagged &lt;values&gt; &amp; counts</header>"
        )
        .replace(
            "<figcaption class=\"fig-caption\">the printed value is 1.</figcaption>",
            "<figcaption class=\"fig-caption\">Two cells occupy 48 bytes.</figcaption>"
        )
    );
    assert_eq!(fs::read(f.out.join("index.toc.html"))?, original_toc);
    let g: Value = serde_json::from_slice(&fs::read(f.out.join("index.expected.json"))?)?;
    let q = &g["figure_specs"][0];
    assert_eq!(q["visible"]["direct_manipulation"], true);
    assert_eq!(q["visible"]["origin"], "descriptor");
    assert_eq!(q["visible"]["max_controls"], 0);
    assert!(INTRO.contains(q["source_markdown"].as_str().unwrap()));
    assert!(
        q["source_markdown"]
            .as_str()
            .unwrap()
            .contains("**By hand:** compare [these values](#sources).")
    );
    assert_eq!(
        g["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|b| b["figure"] == "0.1")
            .count(),
        2
    );
    let inventory: Value = serde_json::from_slice(&fs::read(f.out.join("chapter.json"))?)?;
    assert_eq!(
        inventory["pages"][1]["figures"][0]["title"],
        choice["title"]
    );
    for (field, value) in [
        ("caption", json!("Two sentences. A second one.")),
        ("caption", json!(format!("{}words.", "many ".repeat(60)))),
        ("caption", json!("Caption: Never prefix the label.")),
        ("format", json!("unknown")),
        ("format", json!("static")),
        ("direct_manipulation", json!(false)),
        ("max_controls", json!(3)),
    ] {
        let mut bad = choice.clone();
        bad[field] = value;
        fs::write(&desc, json(&json!({"0.1":bad}))?)?;
        assert!(run(&f.manifest, &f.out, false).is_err(), "{field}");
        assert_eq!(new, fs::read_to_string(f.out.join("index.body.html"))?);
    }
    fs::write(&desc, json(&json!({"9.1":choice}))?)?;
    assert!(run(&f.manifest, &f.out, false).is_err());
    Ok(())
}
#[test]
fn singular_control_requires_a_concept_and_a_private_check() -> Result<()> {
    let src = "# K\n\n> **Figure 6.7 — Bound variable support** *(interactive)*\n>\n> - **Concept:** Binding shifts a support.\n> - **Initial state:** Three bits set.\n> - **Control:** One slider.\n> - **Caption:** Binding shifts the mask by one bit.\n> - **By hand:** 37 shifts to 18.\n";
    let d = Default::default();
    let (body, toc) = render::render(src, 6, "06-kernel", &d)?;
    let g = oracle::expected("test", "", src, "06-kernel", &d)?;
    verify::verify(&body, &toc, &g, &["6.7"])?;
    assert!(!body.contains("37 shifts to 18"));
    assert_eq!(
        g.figure_specs[0].by_hand.as_deref(),
        Some("37 shifts to 18.")
    );
    for key in ["**Concept:**", "**By hand:**"] {
        assert!(
            oracle::expected(
                "test",
                "",
                &src.replace(key, "**Unexpected:**"),
                "06-kernel",
                &d
            )
            .is_err()
        );
    }
    Ok(())
}
#[test]
fn legacy_prose_is_never_chopped_and_future_static_specs_are_native() -> Result<()> {
    let long = INTRO.replace(
        "the printed value is `1`.",
        "A first sentence. A second sentence.",
    );
    let (f, desc) = spec(&long)?;
    assert!(run(&f.manifest, &f.out, false).is_err());
    assert!(!f.out.exists());
    fs::write(
        &desc,
        json(
            &json!({"0.1":{"format":"static","max_controls":0,"title":"Value storage","caption":"The cell stores one word."}}),
        )?,
    )?;
    run(&f.manifest, &f.out, false)?;
    let src = "# Chart\n\n> **Figure 0.2 — Compiler v4.36.0 (layout)** *(static)*\n>\n> **Format:** static\n>\n> **Caption:** Version 4.36.0 stores two words.\n>\n> **Intervention:** None; a labeled comparison suffices.\n>\n> **By hand:** 16 bytes.\n\nBy hand: this nonfigure prose must remain.\n";
    let d = Default::default();
    let (b, t) = render::render(src, 0, "00-introduction", &d)?;
    let g = oracle::expected("fixture", "", src, "00-introduction", &d)?;
    verify::verify(&b, &t, &g, &["0.2"])?;
    assert_eq!(g.figure_specs[0].visible.title, "Compiler v4.36.0 (layout)");
    assert_eq!(
        g.figure_specs[0].visible.caption,
        "Version 4.36.0 stores two words."
    );
    assert_eq!(g.figure_specs[0].visible.max_controls, Some(0));
    assert!(b.contains("By hand: this nonfigure prose must remain."));
    assert!(!b.contains("labeled comparison suffices"));
    Ok(())
}
