//! `cargo xtask merge-lines BASE OURS THEIRS PATH`: git's merge driver (`merge=slean-lines` in
//! .gitattributes) for the line-keyed files every batch edits: `ports.txt`, `calls.txt`,
//! `calls-aux.txt`, `porting/batches.tsv`, the Mathlib canary. A three-way merge by key: a
//! declaration's name for an entry, on or pending (`Lean.Name = path`, `# pending (why): …`), the
//! module and declaration for a calls-aux line, the date, agent and commits for a batches.tsv row,
//! the line itself otherwise. A side's deletion or edit of a key the other side left alone wins;
//! both sides changing one key differently is a conflict (spec 004 FR13; grind-elab, Dec 10:
//! `merge=union` kept deleted lines and both versions of an edited one, ~60 duplicate entries).
//!
//! `cargo xtask merge-lines --dedupe FILE...`: removes the exact duplicate lines of a key (the
//! union merge's leftovers) and lists the keys whose duplicates differ, for their owners.

use std::collections::HashMap;
use std::path::Path;

pub const USAGE: &str = "  merge-lines BASE OURS THEIRS PATH | merge-lines --dedupe FILE...
      git's merge driver for ports.txt, calls*.txt, batches.tsv and the canary list (registered
      by `cargo xtask push`): a three-way merge keyed by declaration (or row); deletions and
      edits survive, both sides changing one key conflicts. --dedupe: drop exact duplicate lines
      of a key, list the keys whose duplicates differ.
";

/// The git config the push tool registers (spec 004 FR13).
pub const DRIVER: &str = "slean-lines";

/// The entry of a ports-style line, on or pending (`read_ports`' syntax): None for a comment.
fn entry_of(line: &str) -> Option<&str> {
    let l = line.trim();
    if l.is_empty() {
        return None;
    }
    let Some(comment) = l.strip_prefix('#') else {
        return Some(l);
    };
    let rest = comment.trim_start().strip_prefix("pending")?;
    let entry = match rest.trim_start().strip_prefix('(') {
        Some(r) => r.split_once("):")?.1,
        None => rest.trim_start().strip_prefix(':')?,
    };
    Some(entry.trim())
}

/// The key of a line of the file at `path`.
pub fn key_of(path: &str, line: &str) -> String {
    let t = line.trim_end();
    // A batches.tsv row is its own key (rows of one agent and day often share their columns).
    if path.ends_with("batches.tsv") && !t.starts_with('#') && !t.trim().is_empty() {
        return format!("row\t{t}");
    }
    if let Some(e) = entry_of(t)
        && let Some((k, _)) = e.split_once('=')
    {
        return format!("decl\t{}", k.trim());
    }
    format!("line\t{t}")
}

/// The lines of `text`, each with its key and the key's occurrence number (blank lines and
/// repeated comments stay distinct by position).
fn index(path: &str, text: &str) -> Vec<(String, String)> {
    let mut seen: HashMap<String, usize> = HashMap::new();
    text.lines()
        .map(|l| {
            let k = key_of(path, l);
            let n = seen.entry(k.clone()).or_default();
            *n += 1;
            (format!("{k}\t#{n}"), l.to_string())
        })
        .collect()
}

/// The three-way merge of `ours` and `theirs` from `base`: the merged text and the number of
/// conflicting keys (written with conflict markers).
pub fn merge(path: &str, base: &str, ours: &str, theirs: &str) -> (String, usize) {
    let (o, a, b) = (index(path, base), index(path, ours), index(path, theirs));
    let map = |v: &[(String, String)]| -> HashMap<String, String> { v.iter().cloned().collect() };
    let (om, am, bm) = (map(&o), map(&a), map(&b));
    // Ours' order, then each key only theirs has after its nearest predecessor in theirs.
    let mut order: Vec<String> = a.iter().map(|(k, _)| k.clone()).collect();
    for (i, (k, _)) in b.iter().enumerate() {
        if am.contains_key(k) {
            continue;
        }
        let mut pos = b[..i]
            .iter()
            .rev()
            .find_map(|(pk, _)| order.iter().position(|x| x == pk))
            .map_or(0, |p| p + 1);
        // After the lines only ours added there (both sides appending to one place: ours first).
        while pos < order.len() && !bm.contains_key(&order[pos]) && !om.contains_key(&order[pos]) {
            pos += 1;
        }
        order.insert(pos, k.clone());
    }
    let mut out = String::new();
    let mut conflicts = 0;
    for k in &order {
        let (ov, av, bv) = (om.get(k), am.get(k), bm.get(k));
        let pick = if av == bv {
            Some(av)
        } else if av == ov {
            Some(bv)
        } else if bv == ov {
            Some(av)
        } else {
            None
        };
        match pick {
            Some(Some(v)) => {
                out.push_str(v);
                out.push('\n');
            }
            Some(None) => {}
            None => {
                conflicts += 1;
                out.push_str("<<<<<<< ours\n");
                if let Some(v) = av {
                    out.push_str(v);
                    out.push('\n');
                }
                out.push_str("=======\n");
                if let Some(v) = bv {
                    out.push_str(v);
                    out.push('\n');
                }
                out.push_str(">>>>>>> theirs\n");
            }
        }
    }
    (out, conflicts)
}

/// What [`dedupe`] did to a file.
#[derive(Debug, Default, PartialEq)]
pub struct Dedupe {
    /// Exact duplicate lines dropped.
    pub exact: usize,
    /// Stale pending lines dropped: a key with an on entry and an identical pending one older
    /// than it (the union merge kept the pre-switch-on line).
    pub stale_pending: usize,
    /// Keys whose pending entry is newer than their on entry by both author and committer time
    /// (a switch-off a merge undid), for their owners.
    pub undone_switch_offs: Vec<String>,
    /// Keys whose pending and on entries the two times order differently (a rebase rewrote one),
    /// for their owners.
    pub ambiguous: Vec<String>,
    /// Other keys whose duplicates differ, for their owners.
    pub differing: Vec<String>,
}

/// `text` without the union merge's leftovers: exact duplicate lines of a key (the first stays),
/// and pending duplicates of an on entry older than it (`times[i]`: line i's last change, unix
/// seconds, from `git blame`; none: every pending duplicate counts as older).
pub fn dedupe(path: &str, text: &str, times: &[(u64, u64)]) -> (String, Dedupe) {
    let lines: Vec<&str> = text.lines().collect();
    let keyed = |k: &str| k.starts_with("decl\t") || k.starts_with("row\t");
    let mut by_key: HashMap<String, Vec<usize>> = HashMap::new();
    for (i, l) in lines.iter().enumerate() {
        let k = key_of(path, l);
        if keyed(&k) {
            by_key.entry(k).or_default().push(i);
        }
    }
    let mut drop = vec![false; lines.len()];
    let mut report = Dedupe::default();
    let mut keys: Vec<&String> = by_key.keys().collect();
    keys.sort();
    for k in keys {
        let idx = &by_key[k];
        if idx.len() < 2 {
            continue;
        }
        // Exact duplicates.
        let mut seen: Vec<&str> = vec![];
        for &i in idx {
            if seen.contains(&lines[i]) {
                drop[i] = true;
                report.exact += 1;
            } else {
                seen.push(lines[i]);
            }
        }
        let left: Vec<usize> = idx.iter().copied().filter(|&i| !drop[i]).collect();
        if left.len() < 2 {
            continue;
        }
        let name = k.split('\t').nth(1).unwrap_or("").to_string();
        let on: Vec<usize> = left
            .iter()
            .copied()
            .filter(|&i| !lines[i].trim_start().starts_with('#'))
            .collect();
        let pending: Vec<usize> = left
            .iter()
            .copied()
            .filter(|&i| lines[i].trim_start().starts_with('#'))
            .collect();
        let same = |i: usize, j: usize| entry_of(lines[i]) == entry_of(lines[j]);
        if on.len() == 1 && !pending.is_empty() && pending.iter().all(|&p| same(p, on[0])) {
            let t = |i: usize| times.get(i).copied().unwrap_or((0, 0));
            let (on_a, on_c) = t(on[0]);
            if pending.iter().all(|&p| t(p).0 <= on_a && t(p).1 <= on_c) {
                for p in pending {
                    drop[p] = true;
                    report.stale_pending += 1;
                }
            } else if pending.iter().all(|&p| t(p).0 > on_a && t(p).1 > on_c) {
                report.undone_switch_offs.push(name);
            } else {
                report.ambiguous.push(name);
            }
        } else {
            report.differing.push(name);
        }
    }
    let mut out = String::new();
    for (i, l) in lines.iter().enumerate() {
        if !drop[i] {
            out.push_str(l);
            out.push('\n');
        }
    }
    (out, report)
}

/// Each line's last change in `git blame` (its author time, unix seconds: a rebase rewrites the
/// committer time, not the author's), for [`dedupe`]: run in the file's own
/// directory, so the blame is of the checkout the file is in.
fn blame_times(_root: &Path, file: &str) -> Vec<(u64, u64)> {
    let p = Path::new(file);
    let dir = p
        .parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let name = p
        .file_name()
        .map(|n| n.to_string_lossy().to_string())
        .unwrap_or_default();
    let Ok(o) = std::process::Command::new("git")
        .args(["blame", "--line-porcelain", "--", &name])
        .current_dir(dir)
        .output()
    else {
        return vec![];
    };
    let text = String::from_utf8_lossy(&o.stdout);
    let field = |k: &str| -> Vec<u64> {
        text.lines()
            .filter_map(|l| l.strip_prefix(k))
            .filter_map(|t| t.trim().parse().ok())
            .collect()
    };
    field("author-time ")
        .into_iter()
        .zip(field("committer-time "))
        .collect()
}

/// Registers the driver in the repository's git config (`cargo xtask push` calls it).
pub fn register(root: &Path) -> Result<(), String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let driver = format!("{} merge-lines %O %A %B %P", exe.display());
    for (k, v) in [
        (
            format!("merge.{DRIVER}.name"),
            "slean line-keyed three-way merge".to_string(),
        ),
        (format!("merge.{DRIVER}.driver"), driver),
    ] {
        let o = std::process::Command::new("git")
            .args(["config", "--local", &k, &v])
            .current_dir(root)
            .output()
            .map_err(|e| e.to_string())?;
        if !o.status.success() {
            return Err(format!(
                "git config {k}: {}",
                String::from_utf8_lossy(&o.stderr)
            ));
        }
    }
    Ok(())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    if args.first().map(String::as_str) == Some("--dedupe") {
        let root = crate::util::repo_root();
        let mut total = 0;
        for f in &args[1..] {
            let text = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
            let times = blame_times(&root, f);
            let (out, r) = dedupe(f, &text, &times);
            let removed = r.exact + r.stale_pending;
            total += removed;
            if removed > 0 {
                std::fs::write(f, &out).map_err(|e| format!("{f}: {e}"))?;
            }
            if removed > 0
                || !r.undone_switch_offs.is_empty()
                || !r.ambiguous.is_empty()
                || !r.differing.is_empty()
            {
                println!(
                    "{f}: {} exact and {} stale pending duplicate(s) removed; {} switch-off(s) a merge undid: {}; {} ambiguous (the times disagree): {}; {} other differing key(s): {}",
                    r.exact,
                    r.stale_pending,
                    r.undone_switch_offs.len(),
                    r.undone_switch_offs.join(", "),
                    r.ambiguous.len(),
                    r.ambiguous.join(", "),
                    r.differing.len(),
                    r.differing.join(", ")
                );
            }
            // Each reported key's lines with their author and committer times, for its owner.
            for k in r
                .undone_switch_offs
                .iter()
                .chain(&r.ambiguous)
                .chain(&r.differing)
            {
                println!("  {k}:");
                for (i, l) in text.lines().enumerate() {
                    if key_of(f, l).split('\t').nth(1) == Some(k.as_str()) {
                        let (a, c) = times.get(i).copied().unwrap_or((0, 0));
                        println!("    line {} (authored {a}, committed {c}): {l}", i + 1);
                    }
                }
            }
        }
        println!("merge-lines --dedupe: {total} line(s) removed");
        return Ok(());
    }
    let [base, ours, theirs, path] = args.as_slice() else {
        return Err("usage: merge-lines BASE OURS THEIRS PATH".into());
    };
    let read = |p: &str| std::fs::read_to_string(p).map_err(|e| format!("{p}: {e}"));
    let (merged, conflicts) = merge(path, &read(base)?, &read(ours)?, &read(theirs)?);
    std::fs::write(ours, merged).map_err(|e| format!("{ours}: {e}"))?;
    if conflicts > 0 {
        return Err(format!(
            "merge-lines: {path}: {conflicts} key(s) changed on both sides"
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR13: a deletion and an edit on one side survive a merge with additions on the
    /// other (with `merge=union` the deleted line came back and both versions of the edited line
    /// stayed); both sides changing one key conflict.
    #[test]
    fn deletions_and_edits_survive_the_merge() {
        let p = "crates/slean-grind/ports.txt";
        let base = "# header\nLean.A.f = a::f\n# pending: Lean.A.g = a::g\nLean.A.h = a::h\n";
        // Ours: deletes h, switches g on.
        let ours = "# header\nLean.A.f = a::f\nLean.A.g = a::g\n";
        // Theirs: adds i after f.
        let theirs = "# header\nLean.A.f = a::f\nLean.A.i = a::i\n# pending: Lean.A.g = a::g\nLean.A.h = a::h\n";
        let (m, c) = merge(p, base, ours, theirs);
        assert_eq!(c, 0);
        assert_eq!(
            m,
            "# header\nLean.A.f = a::f\nLean.A.i = a::i\nLean.A.g = a::g\n"
        );
        // Both sides change g differently: a conflict.
        let theirs2 =
            "# header\nLean.A.f = a::f\n# pending (perf): Lean.A.g = a::g\nLean.A.h = a::h\n";
        let (m2, c2) = merge(p, base, ours, theirs2);
        assert_eq!(c2, 1);
        assert!(m2.contains("<<<<<<< ours\nLean.A.g = a::g\n=======\n# pending (perf): Lean.A.g = a::g\n>>>>>>> theirs\n"));
        // batches.tsv: rows keyed by date, agent and commits; both sides' new rows stay.
        let t = "porting/batches.tsv";
        let (m3, c3) = merge(
            t,
            "h\n",
            "h\n2026-12-10\ta\tc1\t1\n",
            "h\n2026-12-10\tb\tc2\t2\n",
        );
        assert_eq!(
            (m3.as_str(), c3),
            ("h\n2026-12-10\ta\tc1\t1\n2026-12-10\tb\tc2\t2\n", 0)
        );
    }

    /// spec 004 FR13: --dedupe drops exact duplicates of a key and lists differing ones.
    #[test]
    fn exact_duplicates_are_dropped_and_differing_ones_listed() {
        let p = "crates/x/ports.txt";
        // f: an exact duplicate; g: a stale pending (older) of an on entry; h: a pending newer
        // than its on entry (a switch-off a merge undid); k: two on entries with different paths.
        let text = "# a\nLean.A.f = a::f\nLean.A.f = a::f\n# pending: Lean.A.g = a::g\nLean.A.g = a::g\nLean.A.h = a::h\n# pending (perf): Lean.A.h = a::h\nLean.A.k = a::k\nLean.A.k = b::k\n# a\n";
        let times = [
            (1, 1),
            (1, 1),
            (1, 1),
            (1, 1),
            (2, 2),
            (1, 1),
            (3, 3),
            (1, 1),
            (1, 1),
            (1, 1),
        ];
        let (out, r) = dedupe(p, text, &times);
        assert_eq!(
            out,
            "# a\nLean.A.f = a::f\nLean.A.g = a::g\nLean.A.h = a::h\n# pending (perf): Lean.A.h = a::h\nLean.A.k = a::k\nLean.A.k = b::k\n# a\n"
        );
        assert_eq!((r.exact, r.stale_pending), (1, 1));
        assert_eq!(r.undone_switch_offs, vec!["Lean.A.h".to_string()]);
        assert_eq!(r.differing, vec!["Lean.A.k".to_string()]);
    }
}
