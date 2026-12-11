//! `cargo xtask lint-exceptions [--report] [CRATE...]`: ported code catches Lean exceptions only
//! through Lean's own combinators (spec 003 FR11, spec 021 FR5).
//!
//! A computation in a Lean monad returns `Result<T, Exception>`. Matching `Err(_)` on it, or
//! swallowing the error (`.ok()`, `.is_err()`, `.unwrap_or(..)`, ...), also catches interrupts
//! and heartbeat or recursion-depth errors, which Lean's `tryCatch` lets through; ported code
//! uses `lean_obj::except::{try_catch, try_catch_runtime, catch_internal_id, try_finally}`
//! instead. This lint finds the error-matching and error-swallowing forms in the elaborator's
//! crates. It is textual: a line whose `Result` is not a Lean computation's says so with the
//! comment `// not a Lean exception` (on the line or the line before), and is skipped.
//! Generated code (`src/gen/`) and the first attempt's files (`src/legacy/`) are not checked.
//! `--report` lists the findings without failing.

use std::path::{Path, PathBuf};

pub const USAGE: &str = "  lint-exceptions [--report] [CRATE...]
      Ported code catches Lean exceptions only through Lean's combinators (spec 021 FR5): list
      `Err(..)` matches and `.ok()`, `.err()`, `.is_err()`, `.is_ok()` in the elaborator's crates (default: slean-core,
      slean-meta, slean-meta-match, slean-simp, slean-elab, slean-tactic, slean-grind, slean-sym); fails if any.
      A line marked `// not a Lean exception` is skipped. --report: list without failing.
";

/// The crates whose code runs in Lean's monads.
const CRATES: &[&str] = &[
    "slean-core",
    "slean-meta",
    "slean-meta-match",
    "slean-simp",
    "slean-elab",
    "slean-tactic",
    "slean-tactic-do",
    "slean-grind",
    "slean-sym",
    "slean-grind-elab",
    "slean-doc",
    "slean-elab-decl",
];

const MARK: &str = "not a Lean exception";

/// The calls that swallow an error and exist on `Result` only (`unwrap_or` and the like exist on
/// `Option` too, which would drown the findings).
const SWALLOWING: &[&str] = &[".ok()", ".err()", ".is_err()", ".is_ok()"];

/// Whether `code` (a line without its comment) matches an `Err` pattern: a match arm, an `if let`
/// / `let ... else` / `while let`, or a `matches!`.
fn matches_err(code: &str) -> bool {
    let t = code.trim_start();
    let arm = (t.starts_with("Err(") || t.starts_with("| Err(") || t.contains("| Err("))
        && code.contains("=>");
    arm || code.contains("let Err(") || code.contains("matches!(") && code.contains("Err(")
}

fn rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let p = e.path();
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if p.is_dir() {
            if name != "gen" && name != "legacy" {
                rs_files(&p, out);
            }
        } else if name.ends_with(".rs") {
            out.push(p);
        }
    }
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut report = false;
    let mut crates = vec![];
    for a in args {
        match a.as_str() {
            "--report" => report = true,
            s if s.starts_with('-') => return Err(format!("lint-exceptions: unknown flag {s}")),
            s => crates.push(s.to_string()),
        }
    }
    if crates.is_empty() {
        crates = CRATES.iter().map(|s| s.to_string()).collect();
    }
    let root = crate::util::repo_root();
    let mut total = 0;
    for krate in &crates {
        let mut files = vec![];
        rs_files(&root.join("crates").join(krate).join("src"), &mut files);
        files.sort();
        let mut n = 0;
        for f in &files {
            let Ok(text) = std::fs::read_to_string(f) else {
                continue;
            };
            let mut prev_marked = false;
            for (i, line) in text.lines().enumerate() {
                let marked = line.contains(MARK);
                let code = line.split("//").next().unwrap_or("");
                let hit = matches_err(code) || SWALLOWING.iter().any(|s| code.contains(s));
                if hit && !marked && !prev_marked {
                    n += 1;
                    let rel = f.strip_prefix(&root).unwrap_or(f);
                    println!("{}:{}: {}", rel.display(), i + 1, line.trim());
                }
                // A marking comment on a line of its own covers the next line.
                prev_marked = marked && code.trim().is_empty();
            }
        }
        if n > 0 {
            println!("{krate}: {n} finding(s)");
        }
        total += n;
    }
    println!(
        "lint-exceptions: {total} finding(s) in {} crate(s)",
        crates.len()
    );
    if total > 0 && !report {
        return Err(format!(
            "lint-exceptions: catch Lean exceptions through lean_obj::except's combinators, or mark a non-Lean Result with `// {MARK}`"
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 021 FR5: the lint recognizes the forms that catch every error.
    #[test]
    fn lint_exceptions_recognizes_error_matches() {
        assert!(matches_err("        Err(e) => h(e),"));
        assert!(matches_err("    Ok(v) | Err(v) => v,"));
        assert!(matches_err("    if let Err(e) = x(m) {"));
        assert!(matches_err("    let Err(e) = r else { return };"));
        assert!(!matches_err("    Err(e)?;"));
        assert!(!matches_err("    return Err(throw_error(m, msg));"));
        assert!(
            SWALLOWING
                .iter()
                .any(|s| "    let v = f(m).ok();".contains(s))
        );
    }
}
