//! `cargo xtask perf-ports [--on [--only FILE]] [--root DIR]`: the ports.txt entries that are off only for
//! performance (fully ported, but their compiled callers reach them through C exports that cost
//! more than the body), counted per crate; `--on` switches them on in place, for the all-Rust
//! finish-line build, where no compiled caller remains (the coordinator, Dec 10).

use std::collections::BTreeMap;

pub const USAGE: &str = "  perf-ports [--on [--all-held]] [--root DIR]
      The ports.txt entries off only for performance: commented with a measured reason
      (`# compiled (hot accessor ...): `, `# pending (net loss while callers are compiled ...): `,
      or a pending reason quoting an instruction count such as `+19.6 G instructions`), counted
      per crate beside the pending entries not gated yet and the drafts. --on rewrites them to
      active entries in place (for the all-Rust finish-line build; regenerate the exports after
      it with `cargo xtask abi-gen --exports`); --all-held also switches the pending ones on (the
      finish line links no originals, so a held entry's original is a stub anyway). --root: the
      checkout (default this one).
";

/// How a commented ports.txt line stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Off {
    /// Off only for performance (its entry is ported and gated).
    Perf,
    /// Pending, not switched on yet for another reason (not gated, a regression).
    Pending,
    /// A draft whose glue does not type-check.
    Draft,
}

/// A commented entry line's reason and entry (`# pending (why): Lean.X = path`), or None for a
/// plain comment.
pub fn classify(line: &str) -> Option<(Off, &str)> {
    let rest = line.trim().strip_prefix("# ")?;
    let (head, entry) = rest.split_once("): ")?;
    if !entry.contains(" = ") {
        return None;
    }
    if head.starts_with("draft") {
        return Some((Off::Draft, entry));
    }
    // Kept compiled because it is hot (an accessor, start-up): off for performance. Any other
    // `compiled (…)` reason is held like a pending entry (elaborator core, Dec 11: Parser.Basic's
    // `# compiled (hot at start-up: …)` lambdas were never switched on by --all-held).
    if head.starts_with("compiled (hot") {
        return Some((Off::Perf, entry));
    }
    if head.starts_with("compiled (") {
        return Some((Off::Pending, entry));
    }
    if let Some(why) = head.strip_prefix("pending (") {
        // A measured cost, not a correctness reason (a Mathlib regression stays off).
        let measured = why.contains("net loss")
            || why.contains("instructions")
            || why.starts_with("mathlib/startup")
            || why.split_whitespace().any(|w| {
                let w = w.trim_start_matches(['+', '−', '-']);
                let num: String = w
                    .chars()
                    .take_while(|c| c.is_ascii_digit() || *c == '.')
                    .collect();
                !num.is_empty() && matches!(&w[num.len()..], "G" | "M" | "G," | "M,")
            });
        let regression = why.contains("regression");
        return Some((
            if measured && !regression {
                Off::Perf
            } else {
                Off::Pending
            },
            entry,
        ));
    }
    if head.starts_with("pending") {
        return Some((Off::Pending, entry));
    }
    None
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let on = args.iter().any(|a| a == "--on");
    // --all-held: with --on, the pending entries (not gated yet, held for Mathlib, init!, …) too:
    // the all-Rust finish line links no originals, so a held entry's original is a stub anyway
    // (elaborator core's instBEqNamePart globals, pending, kept the startup stub, Dec 11).
    let all_held = args.iter().any(|a| a == "--all-held");
    let root = args
        .iter()
        .position(|a| a == "--root")
        .and_then(|i| args.get(i + 1))
        .map_or_else(crate::util::repo_root, std::path::PathBuf::from);
    // --only FILE: with --on, only the performance entries whose declaration FILE lists (one per
    // line), e.g. the modules a `perf --ports-off-each` sweep cleared (the coordinator, Dec 11:
    // switch on the eight modules that passed, hold Lean.Declaration's).
    let only: Option<std::collections::HashSet<String>> = match args
        .iter()
        .position(|a| a == "--only")
        .and_then(|i| args.get(i + 1))
    {
        Some(f) => Some(
            std::fs::read_to_string(f)
                .map_err(|e| format!("{f}: {e}"))?
                .lines()
                .map(str::trim)
                .filter(|l| !l.is_empty() && !l.starts_with('#'))
                .map(String::from)
                .collect(),
        ),
        None => None,
    };
    // The declarations an active entry already names, in any crate: a performance comment for
    // one of them is stale (switching it on would define the entry twice).
    // Active entries only: a `# unreferenced` mark does not define the declaration, and a
    // module's glue may still need it (elaborator core, Dec 11: PersistentHashMap's marked
    // instToStringStats kept its generated constant pending, so the finish line aborted on it).
    let active = active_entry_names(&root);
    let mut stale = 0;
    let mut perf_names: Vec<String> = vec![];
    // Pending names switched on so far (one entry per declaration: copies in two crates).
    let mut switched: std::collections::HashSet<String> = Default::default();
    // crate -> (perf, pending, draft)
    let mut counts: BTreeMap<String, (usize, usize, usize)> = BTreeMap::new();
    let dirs = std::fs::read_dir(root.join("crates")).map_err(|e| e.to_string())?;
    for d in dirs.flatten() {
        let path = d.path().join("ports.txt");
        // spec 016 FR67: an attributed crate's port list is its attributes and table.
        let Ok(text) = crate::lean_export::ports_text_raw(&d.path()) else {
            continue;
        };
        let name = d.file_name().to_string_lossy().to_string();
        let mut out = String::with_capacity(text.len());
        let mut changed = false;
        for line in text.split_inclusive('\n') {
            match classify(line) {
                Some((Off::Perf, entry))
                    if entry.split_once('=').is_some_and(|(l, _)| {
                        active.contains(crate::port_context::display_name(l.trim()))
                    }) =>
                {
                    stale += 1;
                }
                Some((Off::Perf, entry)) => {
                    counts.entry(name.clone()).or_default().0 += 1;
                    if let Some((l, _)) = entry.split_once('=') {
                        perf_names.push(crate::port_context::display_name(l.trim()).to_string());
                        switched.insert(crate::port_context::display_name(l.trim()).to_string());
                    }
                    let selected = only.as_ref().is_none_or(|o| {
                        entry.split_once('=').is_some_and(|(l, _)| {
                            o.contains(crate::port_context::display_name(l.trim()))
                        })
                    });
                    if on && selected {
                        out.push_str(entry.trim_end());
                        out.push('\n');
                        changed = true;
                        continue;
                    }
                }
                Some((Off::Pending, entry)) => {
                    counts.entry(name.clone()).or_default().1 += 1;
                    let named_active = entry.split_once('=').is_some_and(|(l, _)| {
                        active.contains(crate::port_context::display_name(l.trim()))
                    });
                    let first = entry.split_once('=').is_some_and(|(l, _)| {
                        switched.insert(crate::port_context::display_name(l.trim()).to_string())
                    });
                    if on && all_held && !named_active && first {
                        out.push_str(entry.trim_end());
                        out.push('\n');
                        changed = true;
                        continue;
                    }
                }
                Some((Off::Draft, _)) => counts.entry(name.clone()).or_default().2 += 1,
                None => {}
            }
            out.push_str(line);
        }
        if changed {
            if crate::lean_export::is_attributed(&d.path()) {
                crate::lean_export::apply_port_list(&d.path(), &out)?;
            } else {
                std::fs::write(&path, out).map_err(|e| format!("{}: {e}", path.display()))?;
            }
        }
    }
    let (mut p, mut q, mut r) = (0, 0, 0);
    println!(
        "ports.txt entries off{}: | crate | off for performance | pending (not gated) | draft |",
        if on {
            " (performance ones now switched on)"
        } else {
            ""
        }
    );
    for (c, (a, b, d)) in &counts {
        println!("| {c} | {a} | {b} | {d} |");
        p += a;
        q += b;
        r += d;
    }
    println!("| **all** | {p} | {q} | {r} |");
    // --lines --lean-src DIR: the Lean code lines of the performance entries, beside every
    // declaration an active entry ports.
    if args.iter().any(|a| a == "--lines") {
        let src = args
            .iter()
            .position(|a| a == "--lean-src")
            .and_then(|i| args.get(i + 1))
            .map_or_else(|| root.join("target/lean4/src"), std::path::PathBuf::from);
        let index = crate::remaining::decl_index(&src)?;
        let lines_of = |names: &mut dyn Iterator<Item = &String>| -> (usize, usize) {
            let mut seen = std::collections::BTreeSet::new();
            let (mut n, mut l) = (0, 0);
            for x in names {
                if seen.insert(x.clone())
                    && let Some((_, k)) = index.get(x)
                {
                    n += 1;
                    l += k;
                }
            }
            (n, l)
        };
        let (pn, pl) = lines_of(&mut perf_names.iter());
        let (an, al) = lines_of(&mut active.iter());
        println!(
            "off for performance: {} entries, {pn} with a source declaration, {pl} Lean code lines; on: {an} declarations, {al} lines; the performance entries are {:.1}% of the {} lines on or off for performance",
            perf_names.len(),
            100.0 * pl as f64 / (pl + al).max(1) as f64,
            pl + al
        );
    }
    if stale > 0 {
        println!(
            "{stale} performance comment(s) name a declaration an active entry already ports (stale, left as they are)"
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR30: an entry off for a measured cost is a performance one; a pending entry not
    /// gated yet, a regression and a draft are not.
    #[test]
    fn performance_offs_are_told_apart() {
        let perf = [
            "# compiled (hot accessor: the export wrapper costs more than its body, oracle Dec 9): Lean.Level.Data.hash = vocab::level::data_hash",
            "# pending (net loss while callers are compiled: +695 M core/simp, Dec 9): Lean.X = a::b",
            "# pending (+19.6 G instructions on lean-bench core/structural, Dec 9, oracle bisect): Lean.Y = a::c",
            "# pending (mathlib/startup: +2.03 G before the in-place updates): Lean.Z = a::d",
        ];
        for l in perf {
            assert_eq!(classify(l).map(|c| c.0), Some(Off::Perf), "{l}");
        }
        assert_eq!(
            classify(perf[0]).unwrap().1,
            "Lean.Level.Data.hash = vocab::level::data_hash"
        );
        let pending = [
            "# pending (batch off until the landing gate): Lean.A = a::a",
            "# pending (ToLCNF batch 5, written, not yet gated; switched on at the next 2,000-line gate): Lean.B = a::b",
            "# pending (Mathlib regression: \"aliases can only be registered during initialization\" at import, kernel-perf canary 9 of 84, Dec 9): Lean.C = a::c",
        ];
        for l in pending {
            assert_eq!(classify(l).map(|c| c.0), Some(Off::Pending), "{l}");
        }
        assert_eq!(
            classify("# draft (its glue does not type-check yet, spec 016 FR27): Lean.D = a::d")
                .map(|c| c.0),
            Some(Off::Draft)
        );
        assert_eq!(
            classify("# Ported Lean declarations and their Rust functions."),
            None
        );
    }
}

/// The declarations an active (uncommented) ports.txt entry names, in every crate.
fn active_entry_names(root: &std::path::Path) -> std::collections::BTreeSet<String> {
    let mut out = std::collections::BTreeSet::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(text) = crate::lean_export::ports_text(&d.path()) else {
            continue;
        };
        for l in text.lines() {
            let t = l.trim();
            if t.starts_with('#') {
                continue;
            }
            if let Some((lhs, _)) = t.split_once(" = ") {
                out.insert(crate::port_context::display_name(lhs.trim()).to_string());
            }
        }
    }
    out
}

#[cfg(test)]
mod all_held_tests {
    /// spec 040 FR30: `--on --all-held` switches a pending entry on even when its declaration
    /// carries an `# unreferenced` mark (positive control: one an active entry already ports
    /// stays off, so nothing is defined twice).
    #[test]
    fn all_held_switches_entries_of_marked_declarations() {
        let dir = std::env::temp_dir().join(format!("perf-ports-held-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("crates/c")).unwrap();
        std::fs::write(
            dir.join("crates/c/ports.txt"),
            "Lean.A = a::f\n\
             # unreferenced (oracle refscan x: no reference): Lean.B\n\
             # pending (generated constants, off until their landing gate): Lean.B = gen_constants::c_b\n\
             # pending (not gated): Lean.A = a::g\n",
        )
        .unwrap();
        super::run(
            ["--on", "--all-held", "--root", &dir.to_string_lossy()]
                .iter()
                .map(|s| s.to_string()),
        )
        .unwrap();
        let out = std::fs::read_to_string(dir.join("crates/c/ports.txt")).unwrap();
        assert!(
            out.lines().any(|l| l == "Lean.B = gen_constants::c_b"),
            "{out}"
        );
        assert!(
            out.contains("# pending (not gated): Lean.A = a::g"),
            "{out}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}

#[cfg(test)]
mod compiled_tests {
    use super::{Off, classify};

    /// spec 040 FR30: every `compiled (hot …)` reason is off for performance, and any other
    /// `compiled (…)` reason is held (both switched on by `--on --all-held`); a plain comment is
    /// no entry (positive control).
    #[test]
    fn compiled_markers_are_classified() {
        let hot = "# compiled (hot at start-up: 0.02 G): Lean.Parser.nodeInfo._lam_0 = basic::node_info_lam_0";
        assert_eq!(classify(hot).map(|c| c.0), Some(Off::Perf));
        let acc = "# compiled (hot accessor: the export wrapper costs more than its body, oracle Dec 9): Lean.Level.data = level::data";
        assert_eq!(classify(acc).map(|c| c.0), Some(Off::Perf));
        let other = "# compiled (kept for now): Lean.X.f = x::f";
        assert_eq!(classify(other).map(|c| c.0), Some(Off::Pending));
        assert_eq!(classify("# a comment: no entry"), None);
    }
}
