//! Encode the four author-confirmed title-only changes after proving the previous approved bytes by reversing that single change. Ch3 has one independently reviewed split of an existing paragraph. No general manuscript approvals here.
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{env, fs, path::Path};
type R<T> = Result<T, Box<dyn std::error::Error>>;
fn h(x: &[u8]) -> String {
    format!("{:x}", Sha256::digest(x))
}
fn raw(p: impl AsRef<Path>) -> R<Value> {
    Ok(serde_json::from_slice(&fs::read(p)?)?)
}
fn main() -> R<()> {
    let id = env::args().nth(1).ok_or("chapter id")?;
    let (short, old, wanted) = match id.as_str() {
        "01-objects" => (
            "8a8d9793",
            "Chapter 1 — Objects in memory",
            "8a8d9793d26cf0aa0abca4a5581e9c4e01b4111694299744cee2644e8dce8704",
        ),
        "02-syntax" => (
            "8648c2b3",
            "Chapter 2 — Parsing and macro expansion",
            "8648c2b3138340fd0adc0756828547da77c7958d655d63dc9e718e533cfafc8b",
        ),
        "03-environment" => (
            "d909554c",
            "Chapter 3 — Imports and the environment",
            "d909554cd2c81246c73cf57b896a3a87a8341e0e449aec339787b4082cfb1307",
        ),
        "04-elaboration" => (
            "61c37f74",
            "Chapter 4 — Elaboration",
            "61c37f74abe30cd6ede98516dc85e1289a308c4bee77016e7c98ad321e026e3c",
        ),
        _ => return Err("not part of the four approved title handoffs".into()),
    };
    let ap = format!("book-tools/approved/{id}.json");
    let mut a = raw(&ap)?;
    let prior = a["review"].as_str().ok_or("old report")?.to_owned();
    let old_report = fs::read_to_string(&prior)?;
    assert!(old_report.trim_end().ends_with("**Verdict: PASS**"));
    assert_eq!(a["review_sha256"], h(old_report.as_bytes()));
    let rp = format!("review/{id}-verified-{short}.json");
    let rb = fs::read(&rp)?;
    let r: Value = serde_json::from_slice(&rb)?;
    assert_eq!(r["status"], "pass");
    assert_eq!(r["chapter"], id);
    assert_eq!(r["slean_pin"], a["source_revision"]);
    let ch = a["chapter"].as_u64().unwrap();
    let cat = raw("book-tools/catalog.json")?;
    let title = format!(
        "Chapter {ch} — {}",
        cat[ch as usize]["topic"].as_str().unwrap()
    );
    let mut rows = vec![];
    for p in a["pages"].as_array_mut().unwrap() {
        let slug = p["slug"].as_str().unwrap().to_owned();
        let src = fs::read_to_string(format!("chapters/{id}/{slug}.md"))?;
        let digest = h(src.as_bytes());
        assert_eq!(r["source_hashes"][&slug], digest);
        let restored = if slug == "index" {
            assert_eq!(digest, wanted);
            let (head, tail) = src.split_once('\n').unwrap();
            assert_eq!(head, format!("# {title}"));
            format!("# {old}\n{tail}")
        } else if id == "03-environment" && slug == "02-import-images" {
            assert_eq!(
                digest,
                "5d2b254344259fa30bf29dbdab29da68760c4d2e91322597a6f279b8a1d21227"
            );
            let before = "2.5 G hit.\n\nA failed save is recorded";
            assert_eq!(src.matches(before).count(), 1);
            src.replace(
                before,
                "2.5 G hit, with no error anywhere. A failed save is recorded",
            )
        } else {
            src
        };
        assert_eq!(
            p["sha256"],
            h(restored.as_bytes()),
            "additional change in {id}/{slug}"
        );
        assert!(old_report.contains(p["sha256"].as_str().unwrap()));
        p["sha256"] = json!(digest);
        rows.push(format!("- `{slug}` `{digest}`"));
    }
    let report = format!("review/{id}-unified-PASS-{short}.md");
    let change = if ch == 3 {
        " The import-image refusal paragraph was split at its second claim and a redundant error qualifier omitted; I read it, and restoring those two exact edits reproduces the previous signed file hash."
    } else {
        ""
    };
    let txt = format!(
        "# {title} — final coordinated heading\n\nThe author reported that the backbone now uses the book's literal catalog topic. I checked its exact H1, then reversed only that heading and recovered the preceding SHA-256; every unchanged page reproduced its previous hash.{change} All source, quotation, compiler, technical, literal-heading, paragraph, timeless-prose and decision-rule judgments in `{prior}` stand. This is a source sign-off, not browser QA. `{} ` verifies all {} distinct links and {} occurrences on these actual bytes, technical slean {}, stock {}; public served commits remain separately recorded in that receipt.\n\n{}\n\n**Verdict: PASS**\n",
        rp,
        r["unique_urls"],
        r["occurrences"],
        r["slean_pin"],
        r["lean_pin"],
        rows.join("\n")
    );
    fs::write(&report, &txt)?;
    a["review"] = json!(report);
    a["review_sha256"] = json!(h(txt.as_bytes()));
    a["sources_receipt"] = json!(rp);
    a["link_receipt_sha256"] = json!(h(&rb));
    let temp = format!("{ap}.writing");
    fs::write(&temp, serde_json::to_vec_pretty(&a)?)?;
    fs::rename(temp, ap)?;
    println!("Exact retitle + fresh link evidence: {id}, {short}");
    Ok(())
}
