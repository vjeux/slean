//! Report credited source excerpts that cannot be traced to a pinned text, in order.
//! This is a *diagnostic*, not an approval of code or proof of meaning. We allow reindentation;
//! an inline ellipsis marks an omission. No remote or untrusted shell command is executed.
use anyhow::{Context, Result, ensure};
use markdown::{ParseOptions, mdast::Node};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Component, Path},
    process::Command,
};
const STOCK: &str = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9";
const SLEAN: &str = "2eeb24446a0d3c615e3f5a52de9c7bfd017ff85b";
fn deindent(s: &str) -> String {
    s.lines()
        .map(str::trim)
        .filter(|r| !r.is_empty())
        .collect::<Vec<_>>()
        .join("\n")
}
fn probe(header: &str) -> Option<(&'static str, String)> {
    let h = header
        .trim_start()
        .trim_start_matches(['/', '-', '#', '*', ' ']);
    let stock = h.starts_with("Lean 4 (stock)");
    let own =
        h.starts_with("slean (Rust)") || h.starts_with("Lean source:") && h.contains("(slean)");
    if !stock && !own {
        return None;
    }
    let p = h
        .split(|c: char| c.is_whitespace() || [',', ':', ';', '(', ')', '`'].contains(&c))
        .find(|w| {
            ["src/", "crates/", "tests/", "xtask/"]
                .iter()
                .any(|p| w.starts_with(p))
                && [".lean", ".rs", ".cpp", ".h"]
                    .iter()
                    .any(|ext| w.ends_with(ext))
        })?;
    Some((if stock { STOCK } else { SLEAN }, p.to_string()))
}
fn lookup(rev: &str, path: &str, cache: &mut BTreeMap<String, String>) -> Result<String> {
    let k = format!("{rev}:{path}");
    if let Some(v) = cache.get(&k) {
        return Ok(v.clone());
    }
    ensure!(
        Path::new(path)
            .components()
            .all(|p| matches!(p, Component::Normal(_))),
        "unsafe local path"
    );
    let home = std::env::var("HOME")?;
    let repo = Path::new(&home).join(if rev == STOCK {
        ".cache/slean-oracle/src/lean4"
    } else {
        "slean-nightly"
    });
    let o = Command::new("git")
        .env("GIT_NO_LAZY_FETCH", "1")
        .env("GIT_ALLOW_PROTOCOL", "")
        .args(["--no-replace-objects", "-C"])
        .arg(repo)
        .args(["show", &k])
        .output()?;
    ensure!(o.status.success(), "unavailable {k}");
    let t = deindent(&String::from_utf8(o.stdout)?);
    cache.insert(k, t.clone());
    Ok(t)
}
fn check(
    n: &Node,
    file: &str,
    slean_pin: &str,
    out: &mut Vec<Value>,
    cache: &mut BTreeMap<String, String>,
) -> Result<()> {
    if let Node::Code(c) = n {
        let first = n.position().context("code span")?.start.line;
        let mut lines = c.value.lines().enumerate().peekable();
        let Some((_, label)) = lines.next() else {
            return Ok(());
        };
        let mut lab = label;
        let mut start = first + 1;
        loop {
            let mut body = vec![];
            while let Some((_, l)) = lines.peek() {
                if probe(l).is_some() {
                    break;
                }
                body.push(lines.next().unwrap().1);
            }
            let content = body.join("\n");
            match probe(lab) {
                None => {
                    out.push(json!({"file":file,"first":start,"type":"unmapped","label":lab,"lines":body.len()}));
                }
                Some((rev, path)) => {
                    let rev = if rev == STOCK { STOCK } else { slean_pin };
                    let source = lookup(rev, &path, cache)?;
                    let mut tail = source.as_str();
                    let mut diff = Vec::<String>::new();
                    for part in content.split('…').map(deindent).filter(|s| !s.is_empty()) {
                        if let Some((_, after)) = tail.split_once(&part) {
                            tail = after;
                        } else {
                            let suspects = part
                                .lines()
                                .filter(|l| !source.contains(l))
                                .take(4)
                                .collect::<Vec<_>>();
                            diff.push(if suspects.is_empty() {
                                format!(
                                    "noncontiguous/reordered excerpt beginning: {}",
                                    part.lines().next().unwrap_or("")
                                )
                            } else {
                                suspects.join(" | ")
                            });
                        }
                    }
                    out.push(json!({"file":file,"first":start,"type":if diff.is_empty(){"traced"}else{"inspect"},"path":path,"revision":rev,"lines":body.len(),"notes":diff}));
                }
            }
            if let Some((j, l)) = lines.next() {
                lab = l;
                start = first + 1 + j;
            } else {
                break;
            }
        }
    } else if let Some(k) = n.children() {
        for c in k {
            check(c, file, slean_pin, out, cache)?
        }
    }
    Ok(())
}
fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    ensure!(
        args.len() == 2 || args.len() == 4 && args[2] == "--slean-pin",
        "book-quote-audit <chapter directory> <private JSON output> [--slean-pin FULL40]"
    );
    let slean_pin = args.get(3).map_or(SLEAN, String::as_str);
    ensure!(
        slean_pin.len() == 40 && slean_pin.bytes().all(|b| b.is_ascii_hexdigit()),
        "full immutable technical pin required"
    );
    let mut files = fs::read_dir(&args[0])?
        .filter_map(|e| e.ok().map(|x| x.path()))
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("md"))
        .collect::<Vec<_>>();
    files.sort();
    ensure!(!files.is_empty(), "empty chapter");
    let mut out = vec![];
    let mut cache = BTreeMap::new();
    for p in files {
        let name = p.file_name().unwrap().to_string_lossy();
        let src = fs::read_to_string(&p)?;
        let tree = markdown::to_mdast(&src, &ParseOptions::gfm())
            .map_err(|e| anyhow::anyhow!("{name}: {e}"))?;
        check(&tree, &name, slean_pin, &mut out, &mut cache)?
    }
    let issues = out.iter().filter(|v| v["type"] == "inspect").count();
    fs::write(&args[1], serde_json::to_vec_pretty(&out)?)?;
    println!(
        "{} listing groups, {issues} need a human source comparison; no release issued",
        out.len()
    );
    Ok(())
}
