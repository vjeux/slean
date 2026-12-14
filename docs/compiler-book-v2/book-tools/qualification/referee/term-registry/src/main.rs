//! Encode the referee's *explicit*, file-digest-bound selection into individual author/source pins. Never chooses terms or approves a chapter. Fails if the source changes, the reviewer asks for an unknown slug, or previously approved terms disappear. Keeps other source files' pins unchanged.
use anyhow::{Result, anyhow, ensure};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeSet, fs, path::Path, process::Command};
fn data(path: &Path) -> Result<Value> {
    Ok(serde_json::from_slice(&fs::read(path)?)?)
}
fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    ensure!(args.len() == 2, "<book root> <reviewer selection>");
    let root = Path::new(&args[0]);
    let select = data(Path::new(&args[1]))?;
    ensure!(select["schema"] == 1, "bad selection");
    let source = select["source"]
        .as_str()
        .ok_or_else(|| anyhow!("missing source"))?;
    ensure!(
        matches!(source, "GLOSSARY.md" | "GLOSSARY-B.md"),
        "unknown source"
    );
    let check = || -> Result<()> {
        ensure!(
            select["source_sha256"]
                == format!("{:x}", Sha256::digest(fs::read(root.join(source))?)),
            "author changed reviewed bytes"
        );
        Ok(())
    };
    check()?;
    let inp = Command::new(root.join("book-tools/glossary/target/debug/book-glossary"))
        .args(["--root"])
        .arg(root)
        .arg("--inspect")
        .output()?;
    ensure!(
        inp.status.success(),
        "inspection failed: {}",
        String::from_utf8_lossy(&inp.stderr)
    );
    let inspected: Value = serde_json::from_slice(&inp.stdout)?;
    ensure!(
        inspected["sources"][source] == select["source_sha256"],
        "inspected different source"
    );
    let file = root.join("book-tools/glossary/approved.json");
    let prev = data(&file)?;
    let mut terms = prev["terms"]
        .as_array()
        .ok_or_else(|| anyhow!("old registry"))?
        .iter()
        .filter(|t| t["source"] != source)
        .cloned()
        .collect::<Vec<_>>();
    let requested = select["slugs"]
        .as_array()
        .ok_or_else(|| anyhow!("explicit slugs required"))?;
    let mut picked = BTreeSet::new();
    for name in requested {
        let n = name.as_str().ok_or_else(|| anyhow!("invalid slug"))?;
        ensure!(picked.insert(n), "duplicate slug {n}");
        let matches = inspected["terms"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|r| r["source"] == source && r["slug"] == n)
            .collect::<Vec<_>>();
        ensure!(matches.len() == 1, "unmatched term {n}");
        terms.push(json!({"source":source,"slug":n,"sha256":matches[0]["sha256"]}));
    }
    for old in prev["terms"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|t| t["source"] == source)
    {
        ensure!(
            picked.contains(old["slug"].as_str().unwrap()),
            "would drop an existing signed term"
        );
    }
    ensure!(!picked.is_empty(), "empty selection");
    check()?;
    let next = file.with_extension("pending.json");
    let mut bytes = serde_json::to_vec_pretty(&json!({"schema":1,"terms":terms}))?;
    bytes.push(b'\n');
    fs::write(&next, &bytes)?;
    fs::rename(next, file)?;
    println!(
        "Encoded {} individually selected pins from unchanged {source} under {:?}; no chapter signed",
        picked.len(),
        select["source_sha256"]
    );
    Ok(())
}
