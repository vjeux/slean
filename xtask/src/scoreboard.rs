//! The scoreboard's repository sections (perf/README.md): spec coverage (`spec-check --json`)
//! and unsafe code per crate against its budget (`unsafe-report --json`, SAFETY.md, spec 003).
//! `cargo xtask perf` appends them to the page it writes; `cargo xtask scoreboard` rewrites the
//! page from the committed results without measuring anything.

use crate::util::repo_root;
use std::collections::BTreeMap;

pub const USAGE: &str = "  scoreboard [--print]
      Rewrite perf/README.md from the committed results in perf/results with the current spec
      coverage (spec-check) and unsafe code per crate against its budget (unsafe-report), without
      measuring; --print prints the page instead.
";

/// Runs this xtask binary with `args` in the repository root and returns its stdout.
fn xtask_stdout(args: &[&str]) -> Result<String, String> {
    let exe = slean_oracle::process::self_exe().map_err(|e| e.to_string())?;
    let out = std::process::Command::new(exe)
        .args(args)
        .current_dir(repo_root())
        .output()
        .map_err(|e| format!("xtask {}: {e}", args.join(" ")))?;
    // spec-check exits non-zero on errors but still prints its JSON.
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    if text.trim().is_empty() {
        return Err(format!(
            "xtask {}: no output ({}): {}",
            args.join(" "),
            out.status,
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(text)
}

/// The spec coverage table.
pub fn specs_section() -> Result<String, String> {
    let v: serde_json::Value = serde_json::from_str(&xtask_stdout(&["spec-check", "--json"])?)
        .map_err(|e| format!("spec-check --json: {e}"))?;
    let mut s = String::from(
        "## Specs\n\n`cargo xtask spec-check` (specs/README.md): requirements per spec, how many a test, command, corpus or CI step verifies, how many only a review covers, how many are still open, and the code's `spec NNN FR<n>` citations.\n\n| spec | status | owner | requirements | verified | review only | open | citations |\n|---|---|---|--:|--:|--:|--:|--:|\n",
    );
    let (mut live, mut verified, mut review, mut open, mut cites) = (0, 0, 0, 0, 0);
    for x in v["specs"].as_array().into_iter().flatten() {
        let n = |k: &str| x[k].as_u64().unwrap_or(0);
        live += n("requirements");
        verified += n("verified");
        review += n("review_only");
        open += n("open");
        cites += n("citations");
        s += &format!(
            "| {} | {} | {} | {} | {} | {} | {} | {} |\n",
            x["id"].as_str().unwrap_or(""),
            x["status"].as_str().unwrap_or(""),
            x["owner"].as_str().unwrap_or(""),
            n("requirements"),
            n("verified"),
            n("review_only"),
            n("open"),
            n("citations")
        );
    }
    s += &format!(
        "| **all** | | | **{live}** | **{verified}** | **{review}** | **{open}** | **{cites}** |\n"
    );
    let errors = v["errors"].as_array().map(|a| a.len()).unwrap_or(0);
    if errors > 0 {
        s += &format!("\nspec-check reports {errors} error(s).\n");
    }
    Ok(s)
}

/// The unsafe-code table: every crate's `unsafe` blocks and functions against its tier and
/// budget.
pub fn unsafe_section() -> Result<String, String> {
    let mut crates: Vec<String> = std::fs::read_dir(repo_root().join("crates"))
        .map_err(|e| e.to_string())?
        .flatten()
        .filter(|e| e.path().join("src").is_dir())
        .map(|e| e.file_name().to_string_lossy().to_string())
        .collect();
    crates.sort();
    let mut args = vec!["unsafe-report", "--json"];
    args.extend(crates.iter().map(|c| c.as_str()));
    let v: serde_json::Value = serde_json::from_str(&xtask_stdout(&args)?)
        .map_err(|e| format!("unsafe-report --json: {e}"))?;
    let tier1: BTreeMap<&str, usize> = crate::unsafe_report::TIER1_BUDGETS
        .iter()
        .copied()
        .collect();
    let pending: BTreeMap<&str, usize> = crate::unsafe_report::PENDING_BUDGETS
        .iter()
        .copied()
        .collect();
    let mut s = String::from(
        "## Unsafe code\n\n`cargo xtask unsafe-report` per crate (SAFETY.md, spec 003): `unsafe` blocks against the crate's budget (the blocks it may hold), and its `unsafe fn`s. Tier 1 holds hand-written `unsafe` with a SAFETY comment on each block; a pending budget may only go down (to tier 1 once audited, or to `forbid` at zero); tier 3 is `#![forbid(unsafe_code)]`. `cargo xtask unsafe-report --check` enforces the budgets in CI and pre-push.\n\n| crate | tier | unsafe blocks | unsafe fns | budget | under budget by |\n|---|---|--:|--:|--:|--:|\n",
    );
    let (mut total_blocks, mut total_fns) = (0u64, 0u64);
    for c in &crates {
        let parts = &v[c.as_str()];
        let (mut blocks, mut fns) = (0u64, 0u64);
        for (_, p) in parts.as_object().into_iter().flatten() {
            blocks += p["blocks"].as_u64().unwrap_or(0);
            fns += p["unsafe_fns"].as_u64().unwrap_or(0);
        }
        total_blocks += blocks;
        total_fns += fns;
        let forbid = crate::unsafe_report::FORBID.contains(&c.as_str())
            || std::fs::read_to_string(repo_root().join("crates").join(c).join("src/lib.rs"))
                .is_ok_and(|t| t.contains("#![forbid(unsafe_code)]"));
        let (tier, budget) = if let Some(b) = tier1.get(c.as_str()) {
            ("1", Some(*b as u64))
        } else if let Some(b) = pending.get(c.as_str()) {
            ("pending", Some(*b as u64))
        } else if crate::unsafe_report::GLUE.contains(&c.as_str()) {
            ("2 (glue)", None)
        } else if forbid {
            ("3 (forbid)", Some(0))
        } else {
            ("—", None)
        };
        if blocks + fns == 0 && tier == "—" {
            continue;
        }
        let headroom = budget
            .map(|b| format!("{}", b as i64 - blocks as i64))
            .unwrap_or_else(|| "—".to_string());
        s += &format!(
            "| {c} | {tier} | {blocks} | {fns} | {} | {headroom} |\n",
            budget.map(|b| b.to_string()).unwrap_or_else(|| "—".into())
        );
    }
    s += &format!("| **all** | | **{total_blocks}** | **{total_fns}** | | |\n");
    Ok(s)
}

/// Both sections, for the end of the page.
pub fn sections() -> Result<String, String> {
    Ok(format!(
        "\n{}\n{}\n{}",
        pilots_section()?,
        specs_section()?,
        unsafe_section()?
    ))
}

/// `unsafe` blocks, functions, impls and extern blocks in Rust source (comments skipped).
pub fn unsafe_count(text: &str) -> usize {
    let mut n = 0;
    for line in text.lines() {
        let code = line.split("//").next().unwrap_or("");
        let mut rest = code;
        while let Some(at) = rest.find("unsafe") {
            let before_ok = at == 0 || {
                let c = rest.as_bytes()[at - 1];
                !c.is_ascii_alphanumeric() && c != b'_'
            };
            let after = rest[at + 6..].trim_start();
            if before_ok
                && (after.starts_with('{')
                    || after.starts_with("fn ")
                    || after.starts_with("impl")
                    || after.starts_with("extern"))
            {
                n += 1;
            }
            rest = &rest[at + 6..];
        }
    }
    n
}

/// The Rust files under crates/*/src whose header (first five lines) names `Lean/<path>.lean`
/// for a module (generated ABI bindings and the oracle left out).
fn rust_files_of(module: &str, files: &[(String, String)]) -> Vec<String> {
    let path = format!(
        "Lean/{}.lean",
        module.trim_start_matches("Lean.").replace('.', "/")
    );
    let path = if module == "Lean" {
        "Lean.lean".to_string()
    } else {
        path
    };
    files
        .iter()
        .filter(|(_, head)| {
            head.match_indices(&path).any(|(i, _)| {
                // `Lean/` begins the path or follows `src/`, a backtick, a space or a quote.
                i == 0 || matches!(head.as_bytes()[i - 1], b'/' | b'`' | b' ' | b'"' | b'(')
            })
        })
        .map(|(f, _)| f.clone())
        .collect()
}

/// The pilots table (porting/pilots.tsv).
pub fn pilots_section() -> Result<String, String> {
    let root = repo_root();
    let text = std::fs::read_to_string(root.join("porting/pilots.tsv")).unwrap_or_default();
    // `kind<TAB>module[<TAB>rust files, comma-separated]`: without files, the Rust files whose
    // header names the module's Lean source.
    let pilots: Vec<(String, String, Vec<String>)> = text
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty() && !l.starts_with("kind\t"))
        .filter_map(|l| {
            let mut cols = l.split('\t');
            let (k, m) = (cols.next()?, cols.next()?);
            let files = cols
                .next()
                .map(|f| {
                    f.split(',')
                        .map(|x| x.trim().to_string())
                        .filter(|x| !x.is_empty())
                        .collect()
                })
                .unwrap_or_default();
            Some((k.trim().to_string(), m.trim().to_string(), files))
        })
        .collect();
    if pilots.is_empty() {
        return Ok(String::new());
    }
    // Every crate's Rust files with their first five lines.
    let mut files: Vec<(String, String)> = vec![];
    for e in std::fs::read_dir(root.join("crates"))
        .map_err(|e| e.to_string())?
        .flatten()
    {
        let name = e.file_name().to_string_lossy().to_string();
        if name == "lean-abi" || name == "slean-oracle" {
            continue;
        }
        let mut found = vec![];
        crate::util::walk(&e.path().join("src"), &mut found);
        for f in found {
            if f.extension().is_some_and(|x| x == "rs")
                && let Ok(t) = std::fs::read_to_string(&f)
            {
                let head: String = t.lines().take(5).collect::<Vec<_>>().join("\n");
                let rel = f.strip_prefix(&root).unwrap_or(&f).display().to_string();
                files.push((rel, head));
            }
        }
    }
    files.sort();
    let batches = slean_oracle::porting::read_batches(&root).unwrap_or_default();
    let mut s = String::from(
        "## Pilots\n\nThe pilots of PORT-DESIGN.md section 6 and spec 002 DEC-7, ported on the safe API (spec 003) before porting at scale (`porting/pilots.tsv`): the Rust files whose header names the Lean source, their `unsafe` count (0 on the safe API), and the rate from `porting/batches.tsv`.\n\n| pilot | Lean module | owner | on main | Rust files | unsafe | Lean lines | hours | Lean lines per hour |\n|---|---|---|---|---|--:|--:|--:|--:|\n",
    );
    for (kind, module, explicit) in &pilots {
        let rs = if explicit.is_empty() {
            rust_files_of(module, &files)
        } else {
            explicit
                .iter()
                .filter(|f| root.join(f).is_file())
                .cloned()
                .collect()
        };
        let unsafe_n: usize = rs
            .iter()
            .map(|f| unsafe_count(&std::fs::read_to_string(root.join(f)).unwrap_or_default()))
            .sum();
        let (mut lines, mut hours) = (0u64, 0.0f64);
        for b in &batches {
            if b.modules.split(',').any(|m| m.trim() == module) {
                // Lines: the largest batch naming the module (a rewrite repeats its lines); a
                // batch of several modules counts all its lines and hours for each of them.
                lines = lines.max(b.lean_lines);
                hours += b.writing_h + b.verifying_h + b.debugging_porting_h + b.debugging_infra_h;
            }
        }
        s += &format!(
            "| {kind} | {module} | {} | {} | {} | {} | {} | {} | {} |\n",
            crate::porting::owner(module),
            if rs.is_empty() { "no" } else { "yes" },
            if rs.is_empty() {
                "—".to_string()
            } else {
                rs.iter()
                    .map(|f| format!("`{f}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            },
            if rs.is_empty() {
                "—".to_string()
            } else {
                unsafe_n.to_string()
            },
            if lines > 0 {
                lines.to_string()
            } else {
                "—".into()
            },
            if hours > 0.0 {
                format!("{hours:.1}")
            } else {
                "—".into()
            },
            if hours > 0.0 {
                format!("{:.0}", lines as f64 / hours)
            } else {
                "—".into()
            }
        );
    }
    Ok(s)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unsafe_is_counted_outside_comments() {
        let src = "unsafe fn a() {}\nlet x = unsafe { f() }; // unsafe { no }\n/// unsafe fn doc\nunsafe impl Send for X {}\nfn not_unsafe_named() {}\nunsafe extern \"C\" { }\n";
        assert_eq!(unsafe_count(src), 4);
        let files = vec![
            (
                "a.rs".to_string(),
                "//! Port of `src/Lean/Meta/SynthInstance.lean`".to_string(),
            ),
            (
                "b.rs".to_string(),
                "//! Lean/ScopedEnvExtension.lean".to_string(),
            ),
            (
                "c.rs".to_string(),
                "//! see Lean/Meta/SynthInstanceExtra.lean".to_string(),
            ),
        ];
        assert_eq!(
            rust_files_of("Lean.Meta.SynthInstance", &files),
            vec!["a.rs"]
        );
        assert_eq!(
            rust_files_of("Lean.ScopedEnvExtension", &files),
            vec!["b.rs"]
        );
    }
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let print = args.iter().any(|a| a == "--print");
    if let Some(bad) = args.iter().find(|a| *a != "--print") {
        return Err(format!("scoreboard: unknown argument {bad}\n{USAGE}"));
    }
    let page = crate::perf::page(None)?;
    if print {
        println!("{page}");
        return Ok(());
    }
    let path = repo_root().join("perf").join("README.md");
    slean_oracle::cache::write_atomic(&path, page.as_bytes())?;
    println!("wrote {}", path.display());
    Ok(())
}
