//! `cargo xtask merge-lines BASE OURS THEIRS PATH`: git's merge driver (`merge=slean-lines` in
//! .gitattributes) for the line-keyed files every batch edits: `updates.txt`, the Mathlib
//! canary, a crate's lib.rs. A three-way merge by key: a declaration's name for an
//! entry, on or pending (`Lean.Name = path`, `# pending (why): …`), the line itself otherwise. A side's deletion or edit of a key the other side left alone wins;
//! both sides changing one key differently is a conflict; and for specs, DIFFERENCES.md and other lists
//! whose lines each stand for themselves, by line (`merge_rows`) (spec 004 FR13; grind-elab, Dec 10:
//! `merge=union` kept deleted lines and both versions of an edited one, ~60 duplicate entries).
//!
//! `cargo xtask merge-lines --dedupe FILE...`: removes the exact duplicate lines of a key (the
//! union merge's leftovers) and lists the keys whose duplicates differ, for their owners.

use std::collections::HashMap;
use std::ops::Range;
use std::path::Path;

pub const USAGE: &str = "  merge-lines BASE OURS THEIRS PATH | merge-lines --dedupe FILE...
      git's merge driver for the line-keyed lists of .gitattributes (registered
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

/// The key of a line.
pub fn key_of(line: &str) -> String {
    let t = line.trim_end();
    if let Some(e) = entry_of(t)
        && let Some((k, _)) = e.split_once('=')
    {
        return format!("decl\t{}", k.trim());
    }
    format!("line\t{t}")
}

/// The lines of `text`, each with its key and the key's occurrence number (blank lines and
/// repeated comments stay distinct by position).
fn index(text: &str) -> Vec<(String, String)> {
    let mut seen: HashMap<String, usize> = HashMap::new();
    text.lines()
        .map(|l| {
            let k = key_of(l);
            let n = seen.entry(k.clone()).or_default();
            *n += 1;
            (format!("{k}\t#{n}"), l.to_string())
        })
        .collect()
}

/// The three-way merge of `ours` and `theirs` from `base`: the merged text and the number of
/// conflicting keys (written with conflict markers).
pub fn merge(base: &str, ours: &str, theirs: &str) -> (String, usize) {
    let (o, a, b) = (index(base), index(ours), index(theirs));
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
        } else if let (None, Some(a), Some(b)) = (ov, av, bv)
            && entry_of(a) == entry_of(b)
            && a.trim_start().starts_with('#') != b.trim_start().starts_with('#')
        {
            // The same entry added on by one side and pending by the other (both added it; a change
            // of an existing entry on both sides stays a conflict): on wins, the state one side landed through its gate (Dec 10: runtime
            // switched ConstantFold's entries on while elab-decl, its new owner, added them pending).
            Some(if a.trim_start().starts_with('#') {
                bv
            } else {
                av
            })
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

/// One change of a text: the lines of the base it takes out (none: an addition before the line at the
/// range's start) and what stands there instead.
type Change<'a> = (Range<usize>, Vec<&'a str>);

/// The changes that turn the lines `from` into `to`.
fn changes<'a>(from: &[&str], to: &[&'a str]) -> Vec<Change<'a>> {
    let same = |a: &[&str], b: &[&str]| a.iter().zip(b).take_while(|(x, y)| x == y).count();
    let head = same(from, to);
    let (from, to) = (&from[head..], &to[head..]);
    // The longest common subsequence of what is left.
    let mut common = vec![vec![0u32; to.len() + 1]; from.len() + 1];
    for i in (0..from.len()).rev() {
        for j in (0..to.len()).rev() {
            common[i][j] = if from[i] == to[j] {
                common[i + 1][j + 1] + 1
            } else {
                common[i + 1][j].max(common[i][j + 1])
            };
        }
    }
    let mut out = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < from.len() || j < to.len() {
        let same = same(&from[i..], &to[j..]);
        (i, j) = (i + same, j + same);
        let (start, mut new) = (i, Vec::new());
        // Up to the next line of both, or the end.
        while (i, j) != (from.len(), to.len()) && (common[i][j] == 0 || from[i] != to[j]) {
            if j == to.len() || i < from.len() && common[i + 1][j] >= common[i][j + 1] {
                i += 1;
            } else {
                new.push(to[j]);
                j += 1;
            }
        }
        // Several units edited in a row: one change each, what is added after them with the last.
        let mut at = head + start;
        while head + i > at + 1 && new.len() >= head + i - at {
            let more = new.split_off(1);
            out.push((at..at + 1, std::mem::replace(&mut new, more)));
            at += 1;
        }
        if head + i > at || !new.is_empty() {
            out.push((at..head + i, new));
        }
    }
    out
}

/// The three-way merge of lists of `units`, lines or parts of one: both sides' changes, ours first where
/// both add at one place, what both add there once. A unit both change, each its own way, is `both`'s to
/// merge, from the base's and what stands first in its place on each side; `None` when it can't, or when
/// two changes overlap otherwise.
fn merge_units(
    [base, ours, theirs]: [&[&str]; 3],
    both: impl Fn(&str, &str, &str) -> Option<String>,
) -> Option<Vec<String>> {
    let (mine, mut other) = (changes(base, ours), changes(base, theirs));
    let mut kept = vec![true; base.len()];
    // What stands before each unit of the base, and after the last: units added, then those in the place of
    // units from there on.
    let mut added = vec![Vec::new(); base.len() + 1];
    let mut instead = vec![Vec::new(); base.len() + 1];
    let mut put = |lines: Range<usize>, new: Vec<String>| {
        kept[lines.clone()].fill(false);
        let there = match lines.is_empty() {
            true => &mut added[lines.start],
            false => &mut instead[lines.start],
        };
        for l in new {
            if l.trim().is_empty() || !there.contains(&l) {
                there.push(l);
            }
        }
    };
    let owned = |new: &[&str]| new.iter().map(|l| l.to_string()).collect::<Vec<_>>();
    for m in mine {
        let shared = |t: &Change| m.0.start.max(t.0.start) < m.0.end.min(t.0.end);
        let mut new = owned(&m.1);
        while let Some(k) = other.iter().position(|t| shared(t)) {
            let t = other.remove(k);
            match (&m.1[..], &t.1[..]) {
                _ if t == m => {}
                ([], []) => put(t.0, vec![]),
                ([a, ..], [b, more @ ..]) if m.0 == t.0 && m.0.len() == 1 => {
                    new[0] = both(base[m.0.start], a, b)?;
                    new.extend(owned(more));
                }
                _ => return None,
            }
        }
        put(m.0, new);
    }
    for t in other {
        put(t.0, owned(&t.1));
    }
    let mut out = Vec::new();
    for i in 0..=base.len() {
        out.append(&mut added[i]);
        out.append(&mut instead[i]);
        if i < base.len() && kept[i] {
            out.push(base[i].to_string());
        }
    }
    Some(out)
}

/// The parts of a line, each with the `; ` or `. ` that ends it.
fn parts(line: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut rest = line;
    while let Some(end) = rest.find("; ").into_iter().chain(rest.find(". ")).min() {
        let (part, more) = rest.split_at(end + 2);
        out.push(part);
        rest = more;
    }
    out.push(rest);
    out
}

/// The three-way merge of texts whose lines each stand for themselves (a requirement of a spec, a row of
/// a table, a paragraph), and of a line both change by its sentences. `None` when both change one of those,
/// each its own way. git's own merge finds a conflict wherever two changes touch, as when two branches each
/// add a row (on the night of Dec 21, in a third of the landings).
pub fn merge_rows(base: &str, ours: &str, theirs: &str) -> Option<String> {
    let [o, a, b] = [base, ours, theirs].map(|t| t.lines().collect::<Vec<_>>());
    let line = |o: &str, a: &str, b: &str| {
        let [o, a, b] = [o, a, b].map(parts);
        merge_units([&o, &a, &b], |_, _, _| None).map(|parts| parts.concat())
    };
    let lines = merge_units([&o, &a, &b], line)?;
    let mut text = lines.join("\n");
    text.extend((!text.is_empty()).then_some('\n'));
    Some(text)
}

/// What [`dedupe`] did to a file.
#[derive(Debug, Default, PartialEq)]
pub struct Dedupe {
    /// Exact duplicate lines dropped.
    pub exact: usize,
    /// Stale pending lines dropped: a key with an on entry and an identical pending one older
    /// than it (the union merge kept the pre-switch-on line).
    pub stale_pending: usize,
    /// Keys whose pending entry is a deliberate switch-off (its commit removed the on entry) that a
    /// merge undid by keeping the on entry too, for their owners.
    pub undone_switch_offs: Vec<String>,
    /// Other keys whose duplicates differ, for their owners.
    pub differing: Vec<String>,
}

/// `text` without the union merge's leftovers: exact duplicate lines of a key (the first stays),
/// and pending copies of an on entry that are not deliberate switch-offs (`deliberate(i)`: the
/// commit that last touched pending line i removed the on entry in the same diff).
pub fn dedupe(text: &str, deliberate: &dyn Fn(usize) -> bool) -> (String, Dedupe) {
    let lines: Vec<&str> = text.lines().collect();
    let keyed = |k: &str| k.starts_with("decl\t");
    let mut by_key: HashMap<String, Vec<usize>> = HashMap::new();
    for (i, l) in lines.iter().enumerate() {
        let k = key_of(l);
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
            // A pending line is a deliberate switch-off only when the commit that last touched
            // it also removed the on entry in the same diff; any other pending copy of an on
            // entry is one a merge or a rebase brought back (elab-decl, elaborator core,
            // runtime, build, Dec 10: every pair judged by times was a resurrection).
            if pending.iter().any(|&p| deliberate(p)) {
                report.undone_switch_offs.push(name);
            } else {
                for p in pending {
                    drop[p] = true;
                    report.stale_pending += 1;
                }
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

/// Which lines of `file` are deliberate switch-offs: for each line, whether the commit that last
/// touched it (`git blame`, in the file's own checkout) removed an on entry of the same key in its
/// diff of the file. Lines that are not pending entries are never deliberate.
fn switch_off_evidence(file: &str) -> Vec<bool> {
    let p = Path::new(file);
    let dir = p
        .parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let name = p
        .file_name()
        .map(|n| n.to_string_lossy().to_string())
        .unwrap_or_default();
    let git = |args: &[&str]| -> String {
        std::process::Command::new("git")
            .args(args)
            .current_dir(dir)
            .output()
            .map(|o| String::from_utf8_lossy(&o.stdout).to_string())
            .unwrap_or_default()
    };
    let blame = git(&["blame", "--porcelain", "--", &name]);
    // `--porcelain`: each line's block starts `<sha> <orig> <final> [<n>]`, its content after a tab.
    let mut shas: Vec<String> = vec![];
    for l in blame.lines() {
        let mut it = l.split(' ');
        if let (Some(sha), Some(_), Some(fin)) = (it.next(), it.next(), it.next())
            && sha.len() == 40
            && sha.bytes().all(|b| b.is_ascii_hexdigit())
            && let Ok(n) = fin.parse::<usize>()
        {
            if shas.len() < n {
                shas.resize(n, String::new());
            }
            shas[n - 1] = sha.to_string();
        }
    }
    let text = std::fs::read_to_string(file).unwrap_or_default();
    let mut diffs: HashMap<String, String> = HashMap::new();
    text.lines()
        .enumerate()
        .map(|(i, l)| {
            let Some(sha) = shas.get(i) else {
                return false;
            };
            if !l.trim_start().starts_with('#') || sha.is_empty() {
                return false;
            }
            let key = key_of(l);
            let diff = diffs
                .entry(sha.clone())
                .or_insert_with(|| git(&["show", "--format=", "-U0", sha, "--", &name]));
            diff.lines().any(|d| {
                d.strip_prefix('-').is_some_and(|r| {
                    !r.starts_with("--") && !r.trim_start().starts_with('#') && key_of(r) == key
                })
            })
        })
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
        let mut total = 0;
        for f in &args[1..] {
            let text = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
            let evidence = switch_off_evidence(f);
            let (out, r) = dedupe(&text, &|i| evidence.get(i).copied().unwrap_or(false));
            let removed = r.exact + r.stale_pending;
            total += removed;
            if removed > 0 {
                std::fs::write(f, &out).map_err(|e| format!("{f}: {e}"))?;
            }
            if removed > 0 || !r.undone_switch_offs.is_empty() || !r.differing.is_empty() {
                println!(
                    "{f}: {} exact and {} stale pending duplicate(s) removed; {} deliberate switch-off(s) a merge undid: {}; {} other differing key(s): {}",
                    r.exact,
                    r.stale_pending,
                    r.undone_switch_offs.len(),
                    r.undone_switch_offs.join(", "),
                    r.differing.len(),
                    r.differing.join(", ")
                );
            }
            // Each reported key's lines, for its owner.
            for k in r.undone_switch_offs.iter().chain(&r.differing) {
                println!("  {k}:");
                for (i, l) in text.lines().enumerate() {
                    if key_of(l).split('\t').nth(1) == Some(k.as_str()) {
                        println!("    line {}: {l}", i + 1);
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
    let (b, o, t) = (read(base)?, read(ours)?, read(theirs)?);
    let (merged, conflicts) = if path.ends_with("/src/lib.rs") {
        merge_module_lists(&b, &o, &t)?
    } else if path.ends_with(".md") || path.ends_with(".tsv") {
        match merge_rows(&b, &o, &t) {
            Some(merged) => (merged, 0),
            None => (gits_merge(&b, &o, &t)?, 1),
        }
    } else {
        merge(&b, &o, &t)
    };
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
    /// spec 004 FR13: the same entry added on by one side and pending by the other merges to on
    /// (positive control: two different paths still conflict).
    #[test]
    fn on_wins_over_the_same_entry_pending() {
        let (m, c) = merge(
            "# a\n",
            "# a\nLean.A.f = a::f\n",
            "# a\n# pending (batch off until the landing gate): Lean.A.f = a::f\n",
        );
        assert_eq!((m.as_str(), c), ("# a\nLean.A.f = a::f\n", 0));
        let (_, c) = merge(
            "# a\n",
            "# a\nLean.A.f = a::f\n",
            "# a\n# pending: Lean.A.f = b::f\n",
        );
        assert_eq!(c, 1);
    }

    /// stayed); both sides changing one key conflict.
    #[test]
    fn deletions_and_edits_survive_the_merge() {
        let base = "# header\nLean.A.f = a::f\n# pending: Lean.A.g = a::g\nLean.A.h = a::h\n";
        // Ours: deletes h, switches g on.
        let ours = "# header\nLean.A.f = a::f\nLean.A.g = a::g\n";
        // Theirs: adds i after f.
        let theirs = "# header\nLean.A.f = a::f\nLean.A.i = a::i\n# pending: Lean.A.g = a::g\nLean.A.h = a::h\n";
        let (m, c) = merge(base, ours, theirs);
        assert_eq!(c, 0);
        assert_eq!(
            m,
            "# header\nLean.A.f = a::f\nLean.A.i = a::i\nLean.A.g = a::g\n"
        );
        // Both sides change g differently: a conflict.
        let theirs2 =
            "# header\nLean.A.f = a::f\n# pending (perf): Lean.A.g = a::g\nLean.A.h = a::h\n";
        let (m2, c2) = merge(base, ours, theirs2);
        assert_eq!(c2, 1);
        assert!(m2.contains("<<<<<<< ours\nLean.A.g = a::g\n=======\n# pending (perf): Lean.A.g = a::g\n>>>>>>> theirs\n"));
    }

    /// spec 004 FR13: rows and requirements that two branches add at one place, or beside one the other
    /// edits, are both kept; a line both edit is a conflict (positive control), and what both do is done once.
    #[test]
    fn rows_from_both_sides_merge() {
        let base = "# spec\n\n- FR35 a\n\n| FR34 | x |\n| FR35 | y |\n\nend\n";
        // Ours edits FR35 and adds a row for it; theirs adds FR36 and its row, and takes FR34's row away.
        let ours = "# spec\n\n- FR35 a, b\n\n| FR34 | x |\n| FR35 | y |\n| FR35 | z |\n\nend\n";
        let theirs = "# spec\n\n- FR35 a\n- FR36 c\n\n| FR35 | y |\n| FR36 | w |\n\nend\n";
        let both =
            "# spec\n\n- FR35 a, b\n- FR36 c\n\n| FR35 | y |\n| FR35 | z |\n| FR36 | w |\n\nend\n";
        assert_eq!(merge_rows(base, ours, theirs).as_deref(), Some(both));
        for (a, b) in [(base, theirs), (theirs, base), (theirs, theirs)] {
            assert_eq!(merge_rows(base, a, b).as_deref(), Some(theirs));
        }
        // One row that both add to, in two places of it, and the same place of it changed twice.
        let row = |tests: &str| format!("| FR17 | {tests} | unit |\n");
        let base_row = row("a.lean (one); b.lean (two); c.lean");
        let (one, two) = (
            row("z.lean; a.lean (one); b.lean (two); c.lean"),
            row("a.lean (one); b.lean (three); c.lean; d.lean"),
        );
        let all = row("z.lean; a.lean (one); b.lean (three); c.lean; d.lean");
        assert_eq!(merge_rows(&base_row, &one, &two), Some(all));
        let three = row("a.lean (one); b.lean (four); c.lean");
        assert_eq!(merge_rows(&base_row, &two, &three), None);
        // One side edits two rows in a row, the other the second of them, elsewhere in it.
        let rows = |a: &str, b: &str| format!("- FR41 {a}\n- FR42 {b}\n");
        let (base2, one2) = (rows("a", "b. c. d"), rows("A", "B. c. d"));
        assert_eq!(
            merge_rows(&base2, &one2, &rows("a", "b. c. D")),
            Some(rows("A", "B. c. D"))
        );
        assert_eq!(merge_rows(&base2, &one2, &rows("a", "bb. c. d")), None);
        let other = base.replace("FR35 a", "FR35 q");
        assert_eq!(merge_rows(base, ours, &other), None);
        assert_eq!(
            merge_rows(base, &other, &base.replace("- FR35 a\n", "")),
            None
        );
        // Both take one line away, one of them its neighbour too.
        let (one, two) = (
            base.replace("| FR34 | x |\n", ""),
            base.replace("| FR34 | x |\n| FR35 | y |\n", ""),
        );
        assert_eq!(merge_rows(base, &one, &two).as_deref(), Some(two.as_str()));
        assert_eq!(merge_rows("", "a\n", "b\n").as_deref(), Some("a\nb\n"));
        assert_eq!(merge_rows("a\n", "", "a\n").as_deref(), Some(""));
    }

    /// spec 004 FR13: --dedupe drops exact duplicates of a key and lists differing ones.
    #[test]
    fn exact_duplicates_are_dropped_and_differing_ones_listed() {
        // f: an exact duplicate; g: a pending copy of an on entry (a resurrection); h: a pending
        // switch-off a merge undid; k: two on entries with different paths.
        let text = "# a\nLean.A.f = a::f\nLean.A.f = a::f\n# pending: Lean.A.g = a::g\nLean.A.g = a::g\nLean.A.h = a::h\n# pending (perf): Lean.A.h = a::h\nLean.A.k = a::k\nLean.A.k = b::k\n# a\n";
        // Line 6 (h's pending line) is a deliberate switch-off: its commit removed the on entry.
        let (out, r) = dedupe(text, &|i| i == 6);
        assert_eq!(
            out,
            "# a\nLean.A.f = a::f\nLean.A.g = a::g\nLean.A.h = a::h\n# pending (perf): Lean.A.h = a::h\nLean.A.k = a::k\nLean.A.k = b::k\n# a\n"
        );
        assert_eq!((r.exact, r.stale_pending), (1, 1));
        assert_eq!(r.undone_switch_offs, vec!["Lean.A.h".to_string()]);
        assert_eq!(r.differing, vec!["Lean.A.k".to_string()]);
    }
}

/// Whether a line declares a module (`mod x;`, `pub mod x;`, `pub(crate) mod x;`, with an
/// optional attribute line before it) or is blank: what a crate's lib.rs module list holds.
fn module_line(l: &str) -> bool {
    let t = l.trim();
    if t.is_empty() || (t.starts_with("#[") && t.ends_with(']')) {
        return true;
    }
    let rest = t
        .strip_prefix("pub(crate) ")
        .or_else(|| t.strip_prefix("pub "))
        .unwrap_or(t);
    rest.strip_prefix("mod ").is_some_and(|m| {
        m.ends_with(';')
            && m[..m.len() - 1]
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_')
    })
}

/// git's own three-way merge, each conflict with its markers and the base's lines.
fn gits_merge(base: &str, ours: &str, theirs: &str) -> Result<String, String> {
    let dir = std::env::temp_dir().join(format!("slean-merge-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let (b, o, t) = (dir.join("base"), dir.join("ours"), dir.join("theirs"));
    for (p, s) in [(&b, base), (&o, ours), (&t, theirs)] {
        std::fs::write(p, s).map_err(|e| e.to_string())?;
    }
    let out = std::process::Command::new("git")
        .args(["merge-file", "-p", "--diff3"])
        .args([&o, &b, &t])
        .output()
        .map_err(|e| format!("git merge-file: {e}"))?;
    let _ = std::fs::remove_dir_all(&dir);
    Ok(String::from_utf8_lossy(&out.stdout).to_string())
}

/// A crate's `src/lib.rs`: git's own three-way merge, then each conflict whose two sides only
/// declare modules (both added a `pub mod …;` at one spot: tactics' and tactic-meta's startup
/// modules, Dec 11) resolved as ours then theirs' new lines; any other conflict stays, with
/// its markers. The merged text and the number of conflicts left (spec 004 FR13).
pub fn merge_module_lists(base: &str, ours: &str, theirs: &str) -> Result<(String, usize), String> {
    let merged = gits_merge(base, ours, theirs)?;
    let mut res = String::with_capacity(merged.len());
    let mut left = 0;
    let lines: Vec<&str> = merged.split_inclusive('\n').collect();
    let mut i = 0;
    while i < lines.len() {
        if !lines[i].starts_with("<<<<<<< ") {
            res.push_str(lines[i]);
            i += 1;
            continue;
        }
        // <<<<<<< ours | ||||||| base | ======= theirs | >>>>>>>
        let start = i;
        let (mut mine, mut base_part, mut other) = (vec![], vec![], vec![]);
        let mut part = 0;
        i += 1;
        while i < lines.len() && !lines[i].starts_with(">>>>>>> ") {
            if lines[i].starts_with("||||||| ") {
                part = 1;
            } else if lines[i].starts_with("=======") {
                part = 2;
            } else {
                match part {
                    0 => mine.push(lines[i]),
                    1 => base_part.push(lines[i]),
                    _ => other.push(lines[i]),
                }
            }
            i += 1;
        }
        let end = i.min(lines.len().saturating_sub(1));
        i += 1;
        if mine
            .iter()
            .chain(&other)
            .chain(&base_part)
            .all(|l| module_line(l))
        {
            // Ours, then theirs' lines ours lacks; a line base had that one side dropped stays
            // dropped.
            for l in &mine {
                res.push_str(l);
            }
            for l in &other {
                if !mine.contains(l) && !base_part.contains(l) {
                    res.push_str(l);
                }
            }
        } else {
            left += 1;
            for l in &lines[start..=end] {
                res.push_str(l);
            }
        }
    }
    Ok((res, left))
}

#[cfg(test)]
mod module_list_tests {
    /// spec 004 FR13: two sides adding different `pub mod …;` lines at one spot of a crate's lib.rs
    /// merge into both; a conflict in code stays a conflict (positive control).
    #[test]
    fn lib_rs_module_lines_from_both_sides_merge() {
        let base = "//! crate\npub mod a;\npub mod z;\n\nfn f() -> u8 {\n    1\n}\n";
        let ours = "//! crate\npub mod a;\npub mod cbv_try_startup;\npub mod z;\n\nfn f() -> u8 {\n    1\n}\n";
        let theirs = "//! crate\npub mod a;\npub mod deriving_type_name;\npub mod z;\n\nfn f() -> u8 {\n    1\n}\n";
        let (out, left) = super::merge_module_lists(base, ours, theirs).unwrap();
        assert_eq!(left, 0, "{out}");
        assert!(
            out.contains("pub mod cbv_try_startup;\npub mod deriving_type_name;\n"),
            "{out}"
        );
        assert!(!out.contains("<<<<<<<"));
        let ours2 = ours.replace("    1\n", "    2\n");
        let theirs2 = theirs.replace("    1\n", "    3\n");
        let (out2, left2) = super::merge_module_lists(base, &ours2, &theirs2).unwrap();
        assert_eq!(left2, 1, "{out2}");
        assert!(out2.contains("<<<<<<<"));
    }
}
