//! `cargo xtask stage5-ratchet` (spec 004 FR65): Stage 4–5's one-way line ratchet. Stage 4–5
//! empties slean-lean's hand-written elaborator, and unlike the startup instructions, the unsafe
//! budgets and ThreadSanitizer it had no automated ratchet, so it stalled (vjeux, Dec 21).
//!
//! `perf/stage5-loc.tsv` holds a ceiling for the lines of the `.rs` files under
//! `ports/slean-lean/src` and under each of its directories the table names. A count over its
//! ceiling fails; `--write` lowers each ceiling to its count and never raises one. Pre-push
//! refuses a push that grows one of those counts against its base, or raises or drops a ceiling:
//! a directory may grow, and its ceiling rise, only by code moved from another one (a commit
//! message's `Stage5-move:` line), and a path no other row contains (the total) never grows. So a
//! deletion that lands lowers what every later push may hold at once, and `--write` writes it
//! down; a count over its ceiling that a push did not grow is main's, which pre-push reports.

use crate::util::{Args, repo_root};
use std::path::Path;
use std::process::Command;

pub const USAGE: &str = "  stage5-ratchet [--write]
      Stage 4–5's one-way line ratchet (spec 004 FR65): counts the lines of the .rs files under
      ports/slean-lean/src and under each directory perf/stage5-loc.tsv names, and fails when one
      is over its ceiling there. --write lowers each ceiling to its count (never raises one).
      Pre-push refuses a push that grows a count against origin/main, or raises or drops a
      ceiling; a directory grows (and its ceiling rises) only by code moved from another (a
      `Stage5-move:` line in a commit message), the total never; a correctness fix (a
      `Soundness-Fix:` or `Correctness-Fix:` line, spec 006 FR16) may grow any count.
";

/// The ceilings' table.
pub const TSV: &str = "perf/stage5-loc.tsv";

/// A commit message's line that declares a move of code between the table's directories: the
/// only growth a directory may have (the total still may not grow).
const MOVE_LINE: &str = "Stage5-move:";

/// A commit message's lines that declare a correctness fix (spec 006 FR16: correctness first): a
/// push carrying one may grow any count and raise any ceiling, so that a soundness fix never has to
/// delete unrelated code to land.
const CORRECTNESS_LINES: &[&str] = &["Soundness-Fix:", "Correctness-Fix:"];

/// What a push may loosen.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Allow {
    /// No growth and no raised ceiling.
    Nothing,
    /// A declared move: a directory may grow and its ceiling rise, a total may not.
    Moves,
    /// A declared correctness fix: any count may grow and any ceiling rise.
    Everything,
}

/// What the commit messages `log` let their push loosen. (A line that says `none` declares nothing: nearly every commit has such ones. Until Dec 30, 2026 they
/// let slean-lean grow by any number of lines: 21 of 200 commits did, by 680 together.)
fn allowed(log: &str) -> Allow {
    let declares = |mark: &&str| crate::rebuilds::says(log, mark).is_some();
    if CORRECTNESS_LINES.iter().any(declares) {
        Allow::Everything
    } else if declares(&MOVE_LINE) {
        Allow::Moves
    } else {
        Allow::Nothing
    }
}

/// The table's rows: each path and its ceiling, in the table's order.
fn parse(text: &str) -> Result<Vec<(String, u64)>, String> {
    let mut rows = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let line = line.trim_end();
        if line.is_empty() || line.starts_with('#') || line == "path\tceiling" {
            continue;
        }
        let (path, n) = line
            .split_once('\t')
            .ok_or_else(|| format!("{TSV}:{}: expected `path<TAB>ceiling`", i + 1))?;
        let n = n
            .trim()
            .parse::<u64>()
            .map_err(|_| format!("{TSV}:{}: `{n}` is not a line count", i + 1))?;
        rows.push((path.to_string(), n));
    }
    if rows.is_empty() {
        return Err(format!("{TSV}: no ceiling in the table"));
    }
    Ok(rows)
}

/// The table with each row's ceiling replaced by `rows`' (comments and order kept).
fn rewrite(text: &str, rows: &[(String, u64)]) -> String {
    let mut out = String::new();
    for line in text.lines() {
        let row = line
            .split_once('\t')
            .and_then(|(p, _)| rows.iter().find(|(q, _)| q == p));
        match row {
            Some((p, c)) if !line.starts_with('#') => out.push_str(&format!("{p}\t{c}")),
            _ => out.push_str(line),
        }
        out.push('\n');
    }
    out
}

/// Whether the repository path `file` is under the directory `dir`.
fn under(file: &str, dir: &str) -> bool {
    file.strip_prefix(dir)
        .is_some_and(|rest| rest.starts_with('/'))
}

/// Whether `path` is a total: no other row's directory contains it.
fn is_total(rows: &[(String, u64)], path: &str) -> bool {
    !rows.iter().any(|(q, _)| under(path, q))
}

/// Each row's lines: the sum over the `.rs` files (repository path, lines) under its path.
fn counts<'a>(files: impl IntoIterator<Item = (&'a str, u64)>, rows: &[(String, u64)]) -> Vec<u64> {
    let mut n = vec![0u64; rows.len()];
    for (file, lines) in files {
        if !file.ends_with(".rs") {
            continue;
        }
        for (k, (dir, _)) in rows.iter().enumerate() {
            if under(file, dir) {
                n[k] += lines;
            }
        }
    }
    n
}

/// The `.rs` files under `dir` in the working tree, each by its repository path with its lines
/// (its newline characters, as `wc -l` counts them).
fn tree_files(root: &Path, dir: &str) -> Result<Vec<(String, u64)>, String> {
    let mut out = Vec::new();
    let mut stack = vec![root.join(dir)];
    while let Some(d) = stack.pop() {
        let entries = std::fs::read_dir(&d).map_err(|e| format!("{}: {e}", d.display()))?;
        for e in entries {
            let e = e.map_err(|e| format!("{}: {e}", d.display()))?;
            let p = e.path();
            let kind = e.file_type().map_err(|e| format!("{}: {e}", p.display()))?;
            if kind.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "rs") {
                let bytes = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
                let lines = bytes.iter().filter(|&&b| b == b'\n').count() as u64;
                let rel = p.strip_prefix(root).unwrap_or(&p);
                out.push((rel.to_string_lossy().replace('\\', "/"), lines));
            }
        }
    }
    Ok(out)
}

/// Each row's lines in the working tree under `root`.
fn measure(root: &Path, rows: &[(String, u64)]) -> Result<Vec<u64>, String> {
    let mut files = Vec::new();
    for (path, _) in rows.iter().filter(|(p, _)| is_total(rows, p)) {
        files.extend(tree_files(root, path)?);
    }
    Ok(counts(files.iter().map(|(p, l)| (p.as_str(), *l)), rows))
}

/// Each count over its ceiling, as a sentence.
fn over(rows: &[(String, u64)], n: &[u64]) -> Vec<String> {
    rows.iter()
        .zip(n)
        .filter(|((_, c), n)| *n > c)
        .map(|((p, c), n)| format!("{p}: {n} lines, {} over its ceiling of {c}", n - c))
        .collect()
}

/// Each row's growth in `numstat` (`git diff --numstat --no-renames`: lines added, lines
/// deleted and the path, tab-separated; `-` for a binary file), counting `.rs` files only.
fn growth(numstat: &str, rows: &[(String, u64)]) -> Vec<i64> {
    let mut g = vec![0i64; rows.len()];
    for line in numstat.lines() {
        let mut f = line.splitn(3, '\t');
        let (Some(a), Some(d), Some(path)) = (f.next(), f.next(), f.next()) else {
            continue;
        };
        let (Ok(a), Ok(d)) = (a.parse::<i64>(), d.parse::<i64>()) else {
            continue;
        };
        if !path.ends_with(".rs") {
            continue;
        }
        for (k, (dir, _)) in rows.iter().enumerate() {
            if under(path, dir) {
                g[k] += a - d;
            }
        }
    }
    g
}

/// The growth a push may not have (spec 004 FR65): a total's, unless the push declares a
/// correctness fix; a directory's, unless it declares a move between directories or a correctness
/// fix.
fn refused_growth(rows: &[(String, u64)], g: &[i64], allow: Allow) -> Vec<String> {
    let mut out = Vec::new();
    if allow == Allow::Everything {
        return out;
    }
    for ((p, _), &grew) in rows.iter().zip(g) {
        if grew <= 0 {
            continue;
        }
        if is_total(rows, p) {
            out.push(format!(
                "{p}: {grew} more lines than its base (Stage 4–5's total never grows. If this fixes a wrong answer, do not trim it to fit: add a `Correctness-Fix: <short key>` or `Soundness-Fix: <id>` line to its commit message)"
            ));
        } else if allow == Allow::Nothing {
            out.push(format!(
                "{p}: {grew} more lines than its base (code moved here from another directory says so on a `{MOVE_LINE}` line of its commit message)"
            ));
        }
    }
    out
}

/// The table's loosenings from `base` to `head`: a ceiling dropped, ever; or raised: a total's
/// unless the push declares a correctness fix, a directory's unless it declares a move between
/// directories (whose destination's ceiling may rise by what it receives) or a correctness fix.
fn raised(base: &[(String, u64)], head: &[(String, u64)], allow: Allow) -> Vec<String> {
    let mut out = Vec::new();
    for (p, b) in base {
        let refused_raise = match allow {
            Allow::Nothing => true,
            Allow::Moves => is_total(head, p),
            Allow::Everything => false,
        };
        match head.iter().find(|(q, _)| q == p) {
            Some((_, c)) if c > b && refused_raise => {
                out.push(format!("{TSV}: {p}'s ceiling raised from {b} to {c}"))
            }
            None => out.push(format!("{TSV}: {p}'s ceiling ({b}) dropped")),
            _ => {}
        }
    }
    out
}

/// Each ceiling lowered to its count, never raised.
fn lowered(rows: &[(String, u64)], n: &[u64]) -> Vec<(String, u64)> {
    rows.iter()
        .zip(n)
        .map(|((p, c), n)| (p.clone(), (*c).min(*n)))
        .collect()
}

/// One line per row: its lines, its ceiling and their difference.
fn table(rows: &[(String, u64)], n: &[u64]) -> String {
    rows.iter()
        .zip(n)
        .map(|((p, c), n)| {
            format!(
                "stage5-ratchet: {p}: {n} lines, ceiling {c} ({:+})",
                *n as i64 - *c as i64
            )
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn git(root: &Path, args: &[&str]) -> Result<String, String> {
    let o = Command::new("git")
        .args(args)
        .current_dir(root)
        .output()
        .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
    if !o.status.success() {
        return Err(format!(
            "git {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).into_owned())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &[])?;
    let root = repo_root();
    let text = std::fs::read_to_string(root.join(TSV)).map_err(|e| format!("{TSV}: {e}"))?;
    let rows = parse(&text)?;
    let n = measure(&root, &rows)?;
    println!("{}", table(&rows, &n));
    if args.has("write") {
        let low = lowered(&rows, &n);
        if low != rows {
            std::fs::write(root.join(TSV), rewrite(&text, &low))
                .map_err(|e| format!("{TSV}: {e}"))?;
            println!("stage5-ratchet: lowered the ceilings in {TSV} to the counts");
        }
    }
    let bad = over(&rows, &n);
    if !bad.is_empty() {
        return Err(format!(
            "stage5-ratchet: over the ceilings in {TSV} (spec 004 FR65; they never rise):\n{}",
            bad.join("\n")
        ));
    }
    Ok(())
}

/// Pre-push's part (spec 004 FR65): no growth against `base` but a declared move or correctness
/// fix, and no ceiling raised or dropped against it. A count over its ceiling that the push did
/// not grow is main's own (a table written while main moved, or a move's destination): reported,
/// not refused.
pub fn pre_push(base: &str) -> Result<(), String> {
    let root = repo_root();
    let text = std::fs::read_to_string(root.join(TSV)).map_err(|e| format!("{TSV}: {e}"))?;
    let rows = parse(&text)?;
    let n = measure(&root, &rows)?;
    let log = git(&root, &["log", "--format=%B", &format!("{base}..HEAD")])?;
    let allow = allowed(&log);
    let mut bad = Vec::new();
    // The commit that adds the table has no base table to compare with.
    if let Ok(base_text) = git(&root, &["show", &format!("{base}:{TSV}")]) {
        bad.extend(raised(&parse(&base_text)?, &rows, allow));
    }
    let mut diff = vec!["diff", "--numstat", "--no-renames", base, "HEAD", "--"];
    diff.extend(
        rows.iter()
            .filter(|(p, _)| is_total(&rows, p))
            .map(|(p, _)| p.as_str()),
    );
    let g = growth(&git(&root, &diff)?, &rows);
    bad.extend(refused_growth(&rows, &g, allow));
    if !bad.is_empty() {
        return Err(format!(
            "pre-push: Stage 4–5's line ratchet (spec 004 FR65) refuses this push:\n{}\n(a deletion lowers the ceilings with `cargo xtask stage5-ratchet --write`)",
            bad.join("\n")
        ));
    }
    if allow == Allow::Everything && g.iter().any(|&grew| grew > 0) {
        eprintln!(
            "pre-push: stage5-ratchet: a correctness fix (a `Soundness-Fix:` or `Correctness-Fix:` line) may grow the counts (spec 006 FR16)"
        );
    }
    for line in over(&rows, &n) {
        eprintln!("pre-push: stage5-ratchet: {line} on main already (not this push's growth)");
    }
    let total = rows
        .iter()
        .position(|(p, _)| is_total(&rows, p))
        .unwrap_or(0);
    eprintln!(
        "pre-push: stage5-ratchet: {} {} lines ({:+} against the base)",
        rows[total].0, n[total], g[total]
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rows() -> Vec<(String, u64)> {
        parse(
            "# a comment\npath\tceiling\nports/slean-lean/src\t100\nports/slean-lean/src/elab\t40\nports/slean-lean/src/meta\t30\n",
        )
        .unwrap()
    }

    /// spec 004 FR65: a count over its ceiling fails; at its ceiling it passes (the positive
    /// control), and only `.rs` files count.
    #[test]
    fn a_count_over_its_ceiling_fails() {
        let r = rows();
        let files = [
            ("ports/slean-lean/src/elab/a.rs", 41),
            ("ports/slean-lean/src/lib.rs", 10),
            ("ports/slean-lean/src/meta/b.rs", 30),
            ("ports/slean-lean/src/elab/notes.md", 500),
            ("ports/slean-lean/srcx/c.rs", 7),
        ];
        let n = counts(files, &r);
        assert_eq!(n, vec![81, 41, 30]);
        let o = over(&r, &n);
        assert_eq!(o.len(), 1, "{o:?}");
        assert!(
            o[0].starts_with("ports/slean-lean/src/elab: 41 lines, 1 over"),
            "{o:?}"
        );
        assert!(over(&r, &counts([("ports/slean-lean/src/elab/a.rs", 40)], &r)).is_empty());
    }

    /// spec 004 FR65: a commit that says `none` declares neither a fix nor a move, whatever else it says; one that names a fix may grow any count, and one that names a move a
    /// directory's.
    #[test]
    fn a_line_that_says_none_allows_nothing() {
        let of = |lines: &str| allowed(&format!("slean-lean: a change\n\nWhy.\n\n{lines}\n"));
        let nothing = [
            "Read by md-block.",
            "Soundness-Fix: none\nCorrectness-Fix: none",
            "Stage5-move: none\nCorrectness-Fix:",
        ];
        for lines in nothing {
            assert_eq!(of(lines), Allow::Nothing, "{lines}");
        }
        let fix = "Correctness-Fix: `ulimit -n`";
        for lines in [
            fix,
            "Soundness-Fix: #123",
            &format!("Soundness-Fix: none\n{fix}"),
        ] {
            assert_eq!(of(lines), Allow::Everything, "{lines}");
        }
        let moved = "Soundness-Fix: none\nStage5-move: elab to meta";
        assert_eq!(of(moved), Allow::Moves);
        // (a push of several commits: one that names a fix is enough)
        assert_eq!(
            of(&format!("Soundness-Fix: none\n\nanother\n\n{fix}")),
            Allow::Everything
        );
    }

    /// spec 004 FR65: a push that grows the total or a directory against its base fails; a
    /// directory grows by a declared move, and anything by a declared correctness fix (spec 006
    /// FR16); a deletion passes.
    #[test]
    fn a_push_that_grows_slean_lean_fails() {
        let r = rows();
        let deletion = growth("0\t12\tports/slean-lean/src/elab/a.rs\n", &r);
        assert_eq!(deletion, vec![-12, -12, 0]);
        assert!(refused_growth(&r, &deletion, Allow::Nothing).is_empty());
        let grows = growth("5\t0\tports/slean-lean/src/meta/b.rs\n", &r);
        assert_eq!(refused_growth(&r, &grows, Allow::Nothing).len(), 2);
        assert_eq!(refused_growth(&r, &grows, Allow::Moves).len(), 1);
        assert!(refused_growth(&r, &grows, Allow::Everything).is_empty());
        let moves = "0\t5\tports/slean-lean/src/elab/a.rs\n5\t0\tports/slean-lean/src/meta/b.rs\n";
        let g = growth(moves, &r);
        assert!(refused_growth(&r, &g, Allow::Moves).is_empty());
        let undeclared = refused_growth(&r, &g, Allow::Nothing);
        assert_eq!(undeclared.len(), 1);
        assert!(undeclared[0].starts_with("ports/slean-lean/src/meta: 5 more lines"));
        let moves_and_grows =
            "0\t5\tports/slean-lean/src/elab/a.rs\n9\t0\tports/slean-lean/src/meta/b.rs\n";
        let g = growth(moves_and_grows, &r);
        let refused = refused_growth(&r, &g, Allow::Moves);
        assert_eq!(refused.len(), 1);
        assert!(refused[0].starts_with("ports/slean-lean/src: 4 more lines"));
        let not_rust = "-\t-\tports/slean-lean/src/x.bin\n7\t0\tports/slean-lean/src/README.md\n";
        assert_eq!(growth(not_rust, &r), vec![0, 0, 0]);
    }

    /// spec 004 FR65: the ceilings only go down: `--write` lowers each to its count and never
    /// raises one (keeping the table's comments); a raised or dropped ceiling is refused, but for
    /// a declared move's destination directory (the total's ceiling never rises).
    #[test]
    fn the_ceilings_only_go_down() {
        let r = rows();
        let low = lowered(&r, &[90, 45, 10]);
        assert_eq!(
            low,
            vec![
                ("ports/slean-lean/src".to_string(), 90),
                ("ports/slean-lean/src/elab".to_string(), 40),
                ("ports/slean-lean/src/meta".to_string(), 10),
            ]
        );
        assert!(raised(&r, &low, Allow::Nothing).is_empty());
        let text = "# a comment\npath\tceiling\nports/slean-lean/src\t100\nports/slean-lean/src/elab\t40\nports/slean-lean/src/meta\t30\n";
        let written = rewrite(text, &low);
        assert!(
            written.starts_with("# a comment\npath\tceiling\n"),
            "{written}"
        );
        assert_eq!(parse(&written).unwrap(), low);
        let mut up = r.clone();
        up[1].1 = 41;
        assert_eq!(raised(&r, &up, Allow::Nothing).len(), 1);
        assert!(raised(&r, &up, Allow::Moves).is_empty());
        let mut total_up = r.clone();
        total_up[0].1 = 101;
        assert_eq!(raised(&r, &total_up, Allow::Moves).len(), 1);
        assert!(raised(&r, &total_up, Allow::Everything).is_empty());
        assert_eq!(raised(&r, &r[..2], Allow::Everything).len(), 1);
    }
}
