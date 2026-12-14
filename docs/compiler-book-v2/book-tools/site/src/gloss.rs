use super::model::{file, json, sha};
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{collections::BTreeSet, path::Path, process::Command};
#[derive(Debug)]
pub struct Glossary {
    pub terms: Value,
    pub body: String,
    pub toc: String,
    pub digest: String,
}
impl Glossary {
    pub fn load(tools: &Path, release: bool) -> Result<Self> {
        let root = tools.parent().context("book root")?;
        // A candidate can be rendered while a browser matrix reads the independent
        // release glossary oracle. Never replace that oracle with unshipped terms.
        let out = tools.join(if release {
            ".build/glossary"
        } else {
            ".build/glossary-candidate"
        });
        let status = Command::new("cargo")
            .args(["run", "--quiet", "--locked", "--offline", "--manifest-path"])
            .arg(tools.join("glossary/Cargo.toml"))
            .args(["--", "--root"])
            .arg(root)
            .arg("--out")
            .arg(&out)
            .env("CARGO_INCREMENTAL", "0")
            .status()?;
        ensure!(
            status.success(),
            "no approved, verified glossary for this build"
        );
        let raw = file(&out.join("glossary.json"))?;
        let terms: Value = serde_json::from_str(&raw)?;
        let entries = terms.as_array().context("glossary must be an array")?;
        ensure!(!entries.is_empty(), "the glossary has no reviewed terms");
        let body = file(&out.join("body.html"))?;
        let toc = file(&out.join("toc.html"))?;
        let receipt: Value = json(&out.join("receipt.json"))?;
        ensure!(
            receipt["schema"] == 1 && receipt["term_count"].as_u64() == Some(entries.len() as u64),
            "glossary receipt disagrees with terms"
        );
        let h = scraper::Html::parse_fragment(&body);
        let sel = |s| scraper::Selector::parse(s).expect("static selector");
        ensure!(
            h.select(&sel("h1"))
                .map(|e| e.text().collect::<String>())
                .collect::<Vec<_>>()
                == ["Glossary"],
            "glossary heading mismatch"
        );
        let ids: BTreeSet<_> = h
            .select(&sel("[id]"))
            .filter_map(|e| e.attr("id").map(str::to_string))
            .collect();
        for t in entries {
            let key = t["slug"].as_str().context("missing glossary anchor")?;
            ensure!(
                ids.contains(key)
                    && t["term"].as_str().is_some_and(|s| !s.is_empty())
                    && t["definition"].as_str().is_some_and(|s| !s.is_empty()),
                "invalid glossary term {key}"
            );
        }
        // Unreviewed additions or moving an entry in an author file change the private
        // receipt but not the reader-facing glossary. Keep public snapshots reproducible.
        let digest = sha(serde_json::to_vec(&(
            sha(&raw),
            sha(&body),
            sha(&toc),
            receipt["registry_sha256"]
                .as_str()
                .context("missing glossary registry digest")?,
        ))?);
        Ok(Self {
            terms,
            body,
            toc,
            digest,
        })
    }
}
