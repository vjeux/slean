//! `cargo xtask ports-check`: the ports' consistency check `xtask slean` runs while building
//! (spec 004 FR20), without compiling: every Lean module Rust swaps in must define all its
//! required symbols (stdlib's "only partly defined in Rust" error). The Rust side is read from
//! the generated glue (port functions, boxed and `_redArg` forms, extern boxed forms, globals,
//! swapped modules' initializers) and the hand-written `#[no_mangle]` items instead of compiled
//! libraries, so the lander's check-only push runs it in seconds (the coordinator, Dec 12: main
//! landed a state at 500cbc39 that `xtask slean` refused to build).

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  ports-check [--check-objects [--lean-c DIR]]
      Check every crate's `ports.txt` for contradictions (`# compiled` holds or `# unreferenced`
      marks beside an active entry). With `--check-objects`, also run the legacy hybrid-binary
      check against compiled Lean objects in `target/slean/obj`.
";

/// The `#[no_mangle]` functions and statics of hand-written Rust (outside gen/).
fn no_mangle_items(root: &Path) -> BTreeSet<String> {
    let mut files = vec![];
    crate::util::walk(&root.join("crates"), &mut files);
    let mut out = BTreeSet::new();
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|e| e == "rs"))
    {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        out.extend(no_mangle_names(&text));
    }
    out
}

/// The item names a `#[no_mangle]` (or `#[unsafe(no_mangle)]`) attribute marks in `text`.
fn no_mangle_names(text: &str) -> Vec<String> {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = vec![];
    for (i, l) in lines.iter().enumerate() {
        if !l.contains("no_mangle") || !l.trim_start().starts_with("#[") {
            continue;
        }
        for next in lines.iter().skip(i + 1).take(4) {
            let t = next.trim_start();
            if t.starts_with("#[") || t.starts_with("///") || t.starts_with("//") {
                continue;
            }
            let after = t
                .split_once(" fn ")
                .map(|(_, r)| r)
                .or_else(|| t.split_once("static mut ").map(|(_, r)| r))
                .or_else(|| t.split_once("static ").map(|(_, r)| r));
            if let Some(r) = after {
                let name: String = r
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                if !name.is_empty() {
                    out.push(name);
                }
            }
            break;
        }
    }
    out
}

/// spec 004 FR20: the declarations a ports.txt marks `# unreferenced` while an active entry
/// provides them (stale by construction), with the mark's and the entry's line numbers.
pub fn stale_marks(text: &str) -> Vec<(String, usize, usize)> {
    let mut marks: std::collections::BTreeMap<String, usize> = Default::default();
    let mut active: Vec<(String, usize)> = vec![];
    for (i, l) in text.lines().enumerate() {
        let t = l.trim();
        if let Some(name) = t
            .strip_prefix("# unreferenced (")
            .and_then(|r| r.split_once("): "))
            .and_then(|(_, n)| n.split_whitespace().next())
        {
            marks.entry(name.to_string()).or_insert(i + 1);
        } else if !t.starts_with('#')
            && let Some((d, _)) = t.split_once(" = ")
        {
            active.push((d.trim().to_string(), i + 1));
        }
    }
    active
        .into_iter()
        .filter_map(|(d, a)| marks.get(&d).map(|&m| (d, m, a)))
        .collect()
}

/// spec 004 FR20: the declarations a ports.txt both holds off for performance (`# compiled
/// (reason): D = path`) and switches on (`D = path`): the active line overrides the hold. Each
/// with the hold's and the active line's numbers (1-based).
pub fn held_and_active(text: &str) -> Vec<(String, usize, usize)> {
    let mut held: std::collections::BTreeMap<String, usize> = Default::default();
    let mut active: Vec<(String, usize)> = vec![];
    for (i, l) in text.lines().enumerate() {
        let t = l.trim();
        if let Some(rest) = t.strip_prefix("# compiled") {
            if let Some((_, entry)) = rest.split_once("): ")
                && let Some((d, _)) = entry.split_once(" = ")
            {
                held.entry(d.trim().to_string()).or_insert(i + 1);
            }
        } else if !t.starts_with('#')
            && let Some((d, _)) = t.split_once(" = ")
        {
            active.push((d.trim().to_string(), i + 1));
        }
    }
    active
        .into_iter()
        .filter_map(|(d, a)| held.get(&d).map(|&h| (d, h, a)))
        .collect()
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let root = crate::util::repo_root();
    // spec 004 FR20: a perf hold (`# compiled`) and an active line for one declaration: the
    // active line wins, silently undoing the hold (compiler-ir's 7edc7bca: five start-up-hot
    // Parser.Basic lambdas went active through generated constants, +356 M instructions).
    let mut overridden = vec![];
    if let Ok(dirs) = std::fs::read_dir(root.join("crates")) {
        let mut dirs: Vec<PathBuf> = dirs.flatten().map(|d| d.path()).collect();
        dirs.sort();
        for d in dirs {
            let Ok(text) = crate::lean_export::ports_text(&d) else {
                continue;
            };
            let krate = d
                .file_name()
                .unwrap_or_default()
                .to_string_lossy()
                .to_string();
            for (decl, h, a) in held_and_active(&text) {
                overridden.push(format!(
                    "crates/{krate}/ports.txt: {decl} is held `# compiled` at line {h} but active at line {a} (the active line undoes the performance hold: drop it, or drop the hold with a measurement)"
                ));
            }
            for (decl, m, a) in stale_marks(&text) {
                overridden.push(format!(
                    "crates/{krate}/ports.txt: {decl} is marked `# unreferenced` at line {m} but provided by the active entry at line {a} (a stale mark: delete the `# unreferenced` line)"
                ));
            }
        }
    }
    if !overridden.is_empty() {
        return Err(format!(
            "ports-check: {} ports.txt line(s) contradict an active entry:\n{}",
            overridden.len(),
            overridden.join("\n")
        ));
    }
    // spec 016 FR66: a move keeps its declarations' version rules and generated states.
    let mut ports = std::collections::BTreeMap::new();
    let mut compat = std::collections::BTreeMap::new();
    if let Ok(dirs) = std::fs::read_dir(root.join("crates")) {
        for d in dirs.flatten().map(|d| d.path()) {
            let krate = d
                .file_name()
                .unwrap_or_default()
                .to_string_lossy()
                .to_string();
            if let Ok(t) = crate::lean_export::ports_text(&d) {
                ports.insert(krate.clone(), t);
            }
            if let Ok(t) = std::fs::read_to_string(d.join("ports-compat.txt")) {
                compat.insert(krate, t);
            }
        }
    }
    // The base is where the pushed commits fork from origin/main: a newer main's own changes
    // are not the push's.
    let base_ref = std::process::Command::new("git")
        .args(["merge-base", "HEAD", "origin/main"])
        .current_dir(&root)
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    let has_base = !base_ref.is_empty();
    let mut moved = vec![];
    if has_base {
        // The crates at the head and those only at the base: a crate merged into a new one (the
        // Lean.* ports into slean-lean, spec 002 FR32) carries its states into a crate the base
        // did not have, and its own ports.txt exists at the base alone.
        let at_base = std::process::Command::new("git")
            .args(["ls-tree", "--name-only", &format!("{base_ref}:crates")])
            .current_dir(&root)
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).to_string())
            .unwrap_or_default();
        let base: std::collections::BTreeMap<String, String> = base_crates(ports.keys(), &at_base)
            .into_iter()
            .filter_map(|k| {
                let o = std::process::Command::new("git")
                    .args(["show", &format!("{base_ref}:crates/{k}/ports.txt")])
                    .current_dir(&root)
                    .output()
                    .ok()?;
                o.status
                    .success()
                    .then(|| (k.clone(), String::from_utf8_lossy(&o.stdout).to_string()))
            })
            .collect();
        moved.extend(compat_rules_left_behind(&ports, &compat, Some(&base)));
        moved.extend(generated_states_lost(&base, &ports));
    }
    if !moved.is_empty() {
        return Err(format!(
            "ports-check: {} declaration(s) lost what their move should have carried (spec 016 FR66):\n{}",
            moved.len(),
            moved.join("\n")
        ));
    }
    let head = std::process::Command::new("git")
        .args(["rev-parse", "--short=8", "HEAD"])
        .current_dir(&root)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    if !args.iter().any(|a| a == "--check-objects") {
        // Default all-Rust builds link no compiled Lean/Lake/LeanExport objects; checking stale
        // `target/slean/obj/*.o` files (e.g. from earlier patched Phase-1 builds) is opt-in.
        println!("ports-check at {head}: ports.txt clean");
        return Ok(());
    }
    // The C the stock toolchain's `lean --c` generated (spec 004 FR30), as `xtask slean` leaves it.
    let temp = args
        .iter()
        .position(|a| a == "--lean-c")
        .and_then(|i| args.get(i + 1))
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/slean/lean-c"));
    let obj = root.join("target/slean/obj");
    if !obj.is_dir() || !temp.is_dir() {
        return Err(format!(
            "ports-check needs Lean's C ({}) and its objects ({}): run `cargo xtask slean --c-init-std` first",
            temp.display(),
            obj.display()
        ));
    }
    let mut files = vec![];
    crate::util::walk(&temp, &mut files);
    let mut units: Vec<(String, PathBuf)> = vec![];
    for c in files
        .iter()
        .filter(|c| c.extension().is_some_and(|e| e == "c"))
    {
        let Ok(rel) = c.strip_prefix(&temp) else {
            continue;
        };
        let pkg = rel
            .components()
            .next()
            .map(|p| {
                p.as_os_str()
                    .to_string_lossy()
                    .trim_end_matches(".c")
                    .to_string()
            })
            .unwrap_or_default();
        if !["Lean", "Lake", "LeanExport"].contains(&pkg.as_str()) {
            continue;
        }
        let o = obj.join(rel).with_extension("o");
        if o.exists() {
            units.push((
                rel.with_extension("").to_string_lossy().replace('/', "."),
                o,
            ));
        }
    }
    units.sort();
    let mut replaced = crate::glue_symbols::rust_provided(&root);
    replaced.extend(no_mangle_items(&root));
    replaced.extend(glue_forwards_and_initializers(&root));
    let dead = marked_symbols(&root);
    let mut referenced: BTreeSet<String> = BTreeSet::new();
    let mut defs_of = vec![];
    for (m, o) in &units {
        referenced.extend(crate::symbols::object_undefined(o)?);
        defs_of.push((m, crate::symbols::object_definitions(o)?));
    }
    let mut partly = vec![];
    let mut swapped = 0;
    for (m, defs) in &defs_of {
        if !defs.iter().any(|s| replaced.contains(s)) {
            continue;
        }
        swapped += 1;
        let (missing, _) = crate::stdlib::missing_required(m, defs, &replaced, &referenced, &dead);
        if !missing.is_empty() {
            partly.push(format!(
                "module {m} is only partly defined in Rust; missing: {}",
                missing.join(" ")
            ));
        }
    }
    if partly.is_empty() {
        println!("ports-check at {head}: {swapped} swapped modules, each wholly defined in Rust");
        Ok(())
    } else {
        Err(format!(
            "ports-check at {head}: {} of {swapped} swapped modules only partly defined in Rust (`xtask slean` refuses them):\n{}",
            partly.len(),
            partly.join("\n")
        ))
    }
}

/// The declarations a `ports.txt` text names on any entry line: active, `# pending (…)`, hand
/// or generated (the left side of ` = `).
pub fn named_decls(text: &str) -> BTreeSet<String> {
    text.lines()
        .filter_map(|l| {
            let l = match l.strip_prefix("# pending (") {
                Some(r) => r.split_once("): ")?.1,
                None if l.starts_with('#') => return None,
                None => l,
            };
            Some(l.split_once(" = ")?.0.trim().to_string())
        })
        .filter(|d| !d.is_empty())
        .collect()
}

/// The declarations of a `ports.txt` text's active hand-written entries (before its first
/// generated section).
pub fn active_hand_decls(text: &str) -> BTreeSet<String> {
    text.lines()
        .take_while(|l| !l.starts_with("# ---- "))
        .filter(|l| !l.starts_with('#'))
        .filter_map(|l| Some(l.split_once(" = ")?.0.trim().to_string()))
        .filter(|d| !d.is_empty())
        .collect()
}

/// The version rules of a `ports-compat.txt` text (`<=4.35 D = …`, `>=4.37 D = …`, `==4.34 D =
/// …`): (line number, declaration).
pub fn compat_rule_decls(text: &str) -> Vec<(usize, String)> {
    text.lines()
        .enumerate()
        .filter_map(|(i, l)| {
            let rest = ["<=", ">=", "=="].iter().find_map(|p| l.strip_prefix(p))?;
            let (_version, rule) = rest.split_once(' ')?;
            let decl = rule.split_once(" = ")?.0.trim();
            (!decl.is_empty()).then(|| (i + 1, decl.to_string()))
        })
        .collect()
}

/// spec 016 FR66: a crate's version rules hold its own ports. A rule whose declaration this
/// crate's `ports.txt` does not name but another crate's ports (actively, by hand) was left
/// behind by a move: the rule never applies there, and on that version the port's crate exports
/// the v4.36 form (the Meta.Tactic move's throwApplyError on v4.35, Dec 15). `ports` maps each
/// crate to its `ports.txt` text, `compat` to its `ports-compat.txt` text.
pub fn compat_rules_left_behind(
    ports: &std::collections::BTreeMap<String, String>,
    compat: &std::collections::BTreeMap<String, String>,
    base: Option<&std::collections::BTreeMap<String, String>>,
) -> Vec<String> {
    let named_at_base: std::collections::BTreeMap<&String, BTreeSet<String>> = base
        .map(|b| b.iter().map(|(c, t)| (c, named_decls(t))).collect())
        .unwrap_or_default();
    let named: std::collections::BTreeMap<&String, BTreeSet<String>> =
        ports.iter().map(|(c, t)| (c, named_decls(t))).collect();
    let hand: std::collections::BTreeMap<&String, BTreeSet<String>> = ports
        .iter()
        .map(|(c, t)| (c, active_hand_decls(t)))
        .collect();
    let mut out = vec![];
    for (krate, text) in compat {
        for (line, decl) in compat_rule_decls(text) {
            if named.get(krate).is_some_and(|s| s.contains(&decl)) {
                continue;
            }
            // With a base, only a port that left this crate since (a move): an older mismatch is
            // the version track's to settle, not every pusher's.
            if base.is_some() && !named_at_base.get(krate).is_some_and(|s| s.contains(&decl)) {
                continue;
            }
            if let Some((owner, _)) = hand.iter().find(|(c, s)| *c != &krate && s.contains(&decl)) {
                out.push(format!(
                    "crates/{krate}/ports-compat.txt:{line}: the rule for {decl}, whose port is crates/{owner}'s (move the rule, and any compat_entries function it names, with the port)"
                ));
            }
        }
    }
    out
}

/// The entries the generator turned off by itself (`# pending (derived instances, off until
/// their landing gate)`, `(generated constants, …)`, `(init! would interpret)`) in a `ports.txt`
/// text's generated sections, and the ones active there: (off, active).
pub fn generated_states(text: &str) -> (BTreeSet<String>, BTreeSet<String>) {
    let (mut off, mut on) = (BTreeSet::new(), BTreeSet::new());
    let mut inside = false;
    for l in text.lines() {
        if l.starts_with("# ---- derived instances: generated")
            || l.starts_with("# ---- generated constants:")
        {
            inside = true;
            continue;
        }
        if l.starts_with("# ---- end of derived instances")
            || l.starts_with("# ---- end of generated constants")
        {
            inside = false;
            continue;
        }
        if !inside {
            continue;
        }
        let generator_off = [
            "# pending (derived instances, off until their landing gate): ",
            "# pending (generated constants, off until their landing gate): ",
            "# pending (init! would interpret): ",
        ]
        .iter()
        .find_map(|p| l.strip_prefix(p));
        if let Some(e) = generator_off {
            if let Some((d, _)) = e.split_once(" = ") {
                off.insert(d.trim().to_string());
            }
        } else if !l.starts_with('#') {
            if let Some((d, _)) = l.split_once(" = ") {
                on.insert(d.trim().to_string());
            }
        }
    }
    (off, on)
}

/// spec 016 FR66: moving a module keeps its generated entries' on/off state. The generator
/// carries an entry's state only within one crate's section: an entry active at `base` (any
/// crate) that the generator turned off at the head (any crate) lost it in a move, and its
/// derived instance or constant runs compiled again (the Html and Meta.Tactic moves, Dec 15: 94
/// entries). Carry the active line into the new crate's section.
/// spec 016 FR66: the crates whose base ports.txt the move checks read: the head's, and every
/// crate directory `git ls-tree --name-only <base>:crates` lists (one a merge deleted included).
pub fn base_crates<'a>(head: impl Iterator<Item = &'a String>, ls_tree: &str) -> BTreeSet<String> {
    head.cloned()
        .chain(
            ls_tree
                .lines()
                .map(str::trim)
                .filter(|l| !l.is_empty())
                .map(str::to_string),
        )
        .collect()
}

pub fn generated_states_lost(
    base: &std::collections::BTreeMap<String, String>,
    head: &std::collections::BTreeMap<String, String>,
) -> Vec<String> {
    let was_on: BTreeSet<String> = base.values().flat_map(|t| generated_states(t).1).collect();
    let mut out = vec![];
    for (krate, text) in head {
        for d in generated_states(text).0 {
            if was_on.contains(&d) {
                out.push(format!(
                    "crates/{krate}/ports.txt: {d} is off (the generator's default) but was active at the base: its state did not move with its module (activate its line)"
                ));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    /// spec 004 FR20: a declaration both held `# compiled` and active is found with both line
    /// numbers (compiler-ir's 7edc7bca); a held line alone and an active line alone are not
    /// (positive controls).
    #[test]
    fn a_perf_hold_overridden_by_an_active_line_is_found() {
        let text = "# compiled (hot at start-up): Lean.Parser.andthenInfo._lam_0 = safe::lams::andthen_info_lam_0\n# compiled (hot): Lean.Parser.nodeInfo._lam_0 = safe::lams::node_info_lam_0\nLean.Parser.chFn._lam_0 = safe::lams::ch_fn_lam_0\n# ---- generated constants ----\nLean.Parser.andthenInfo._lam_0 = gen_constants::d_l_lean_parser_andtheninfo_lam_0\n";
        assert_eq!(
            super::held_and_active(text),
            vec![("Lean.Parser.andthenInfo._lam_0".to_string(), 1, 5)]
        );
    }

    /// spec 004 FR20: an `# unreferenced` mark beside an active entry for the same declaration
    /// is stale and found; a mark alone is not (positive control).
    #[test]
    fn a_mark_beside_an_active_entry_is_stale() {
        let text = "# unreferenced (oracle refscan c4: no reference): Lake.A.f\n# unreferenced (oracle refscan c4: no reference): Lake.A.g\nLake.A.f = util::f\n";
        assert_eq!(
            super::stale_marks(text),
            vec![("Lake.A.f".to_string(), 1, 3)]
        );
    }

    /// spec 004 FR20: `#[no_mangle]` and `#[unsafe(no_mangle)]` items are Rust definitions,
    /// functions and statics alike (positive control: an unmarked function is not one).
    #[test]
    fn no_mangle_items_are_read() {
        let text = "#[unsafe(no_mangle)]\npub extern \"C\" fn lean_foo(x: u8) -> u8 { x }\n#[no_mangle]\n/// doc\npub static mut l_Lean_g: usize = 0;\npub fn not_exported() {}\n";
        assert_eq!(super::no_mangle_names(text), ["lean_foo", "l_Lean_g"]);
    }
}

/// What the glue defines besides its ports, in the hybrid binary `xtask slean` builds: each
/// `forward [...]` entry's forwarder (it calls the original under `slean_lean_<symbol>`) and each
/// swapped module's three initializers (`initialize_`, `runtime_initialize_`, `meta_initialize_`).
fn glue_forwards_and_initializers(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(d.path().join("src/gen/exports.rs")) else {
            continue;
        };
        out.extend(forwards_and_initializers(&text));
    }
    out
}

fn forwards_and_initializers(text: &str) -> Vec<String> {
    let mut out = vec![];
    let mut open = false;
    for line in text.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("module ")
            && let Some((_, r)) = rest.split_once('"')
            && let Some((m, _)) = r.split_once('"')
        {
            let init = m.replace('.', "_");
            for p in ["initialize_", "runtime_initialize_", "meta_initialize_"] {
                out.push(format!("{p}{init}"));
            }
            continue;
        }
        // `native fn lean_x(…) = … boxed l_X___boxed;`: a native entry and its boxed form.
        if let Some(r) = t.strip_prefix("native fn ") {
            let name: String = r
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            out.push(name);
            if let Some((_, b)) = r.split_once(" boxed ") {
                let boxed: String = b
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                out.push(boxed);
            }
            continue;
        }
        // `aliases [l_X, …]`: statics the glue defines over the original's.
        if let Some(r) = t.strip_prefix("aliases [") {
            out.extend(
                r.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .filter(|s| s.starts_with("l_"))
                    .map(str::to_string),
            );
            continue;
        }
        let body = if let Some(r) = t.strip_prefix("forward [") {
            open = !r.trim_end().ends_with("];");
            Some(r)
        } else if open {
            if t.starts_with("];") || t.ends_with("];") {
                open = false;
            }
            Some(t)
        } else {
            None
        };
        if let Some(b) = body
            && b.contains('(')
            && b.contains("->")
        {
            let sym = b.split('(').next().unwrap_or("").trim();
            if sym.starts_with("l_") || sym.starts_with("lean_") {
                out.push(sym.to_string());
            }
        }
    }
    out
}

#[cfg(test)]
mod glue_tests {
    /// spec 004 FR20: a forward entry's forwarder and a swapped module's initializers are glue
    /// definitions (positive control: a symbol only named in a comment is not).
    #[test]
    fn forwards_and_initializers_are_glue_definitions() {
        let text = "export! {\n    module m = \"Lean.M\";\n    native fn lean_m_n(x0: O) -> O = crate::n boxed l_Lean_M_n___boxed;\n    aliases [l_Lean_M_a];\n    forward [\n        l_Lean_M_f(O) -> O; // Lean.M.f def\n    ];\n}\n// l_Lean_M_not\n";
        let d = super::forwards_and_initializers(text);
        for s in [
            "l_Lean_M_f",
            "initialize_Lean_M",
            "runtime_initialize_Lean_M",
            "meta_initialize_Lean_M",
        ] {
            assert!(d.contains(&s.to_string()), "{s}: {d:?}");
        }
        assert!(!d.contains(&"l_Lean_M_not".to_string()));
    }
}

#[cfg(test)]
mod move_tests {
    use super::*;
    use std::collections::BTreeMap;

    fn map(items: &[(&str, &str)]) -> BTreeMap<String, String> {
        items
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    }

    /// spec 016 FR66: a version rule left in the crate a port moved out of is reported, naming
    /// the port's crate (positive control: a rule for a port of its own crate, and a rule for a
    /// declaration no crate ports, a v4.37 addition, are not).
    #[test]
    fn a_compat_rule_left_behind_is_reported() {
        let ports = map(&[
            (
                "slean-lean",
                "Lean.Meta.throwApplyError = meta_tactic::apply::exports::throw_apply_error\n",
            ),
            (
                "slean-lake",
                "Lean.MVarId.applyRfl = meta::tactic::rfl::apply_rfl\n",
            ),
        ]);
        let compat = map(&[(
            "slean-lake",
            "# rules\n<=4.35 Lean.Meta.throwApplyError = compat_entries::throw_apply_error\n<=4.35 Lean.MVarId.applyRfl = hold\n>=4.37 Lean.Meta.newIn437 = meta::x\n",
        )]);
        let out = compat_rules_left_behind(&ports, &compat, None);
        assert_eq!(out.len(), 1, "{out:?}");
        assert!(out[0].starts_with("crates/slean-lake/ports-compat.txt:2: the rule for Lean.Meta.throwApplyError, whose port is crates/slean-lean's"));
        // Against a base where slean-lake already did not port it, the mismatch predates the
        // push and is not this push's to fix.
        let base = map(&[(
            "slean-lake",
            "Lean.MVarId.applyRfl = meta::tactic::rfl::apply_rfl\n",
        )]);
        assert!(compat_rules_left_behind(&ports, &compat, Some(&base)).is_empty());
        let base = map(&[(
            "slean-lake",
            "Lean.Meta.throwApplyError = meta::tactic::apply::exports::throw_apply_error\n",
        )]);
        assert_eq!(
            compat_rules_left_behind(&ports, &compat, Some(&base)).len(),
            1
        );
    }

    /// spec 016 FR66: a crate merged into a new one (slean-server into slean-lean, spec 002 FR32)
    /// is read at the base though the head has no such crate: its active RPC encoder, off in
    /// the new crate's section, is reported (cycle 244's six link traps; positive control: the
    /// head's own crates are kept, blank lines skipped).
    #[test]
    fn a_state_lost_in_a_crate_merge_is_reported() {
        let head_keys = ["slean-lean".to_string(), "slean-init".to_string()];
        let keys = super::base_crates(head_keys.iter(), "slean-init\nslean-server\n\n");
        assert_eq!(
            keys.into_iter().collect::<Vec<_>>(),
            ["slean-init", "slean-lean", "slean-server"]
        );
        let section = |body: &str| {
            format!(
                "# ---- derived instances: generated by `cargo xtask abi-gen --safe` (spec 002 FR17); do not edit ----\n{body}# ---- end of derived instances ----\n"
            )
        };
        let base = map(&[(
            "slean-server",
            &section("Lean.Widget.instRpcEncodableWidgetInstance.enc = derived::enc\n"),
        )]);
        let head = map(&[(
            "slean-lean",
            &section(
                "# pending (derived instances, off until their landing gate): Lean.Widget.instRpcEncodableWidgetInstance.enc = derived::enc\n",
            ),
        )]);
        let out = super::generated_states_lost(&base, &head);
        assert_eq!(out.len(), 1, "{out:?}");
        assert!(out[0].starts_with(
            "crates/slean-lean/ports.txt: Lean.Widget.instRpcEncodableWidgetInstance.enc is off"
        ));
    }

    /// spec 016 FR66: an entry active at the base that the generator turned off at the head is
    /// reported (positive control: one switched off for a reason of its own, and one that was
    /// already off at the base, are not).
    #[test]
    fn a_generated_state_lost_in_a_move_is_reported() {
        let section = |body: &str| {
            format!(
                "Lean.X.f = x::f\n# ---- derived instances: generated by `cargo xtask abi-gen --safe` (spec 002 FR17); do not edit ----\n{body}# ---- end of derived instances ----\n"
            )
        };
        let base = map(&[(
            "slean-init",
            &section(
                "Lean.Html.Syntax.instBEqInterpView = derived::a\nLean.Html.Syntax.instReprView = derived::b\n# pending (derived instances, off until their landing gate): Lean.Html.Syntax.instC = derived::c\n",
            ),
        )]);
        let head = map(&[(
            "slean-lean",
            &section(
                "# pending (derived instances, off until their landing gate): Lean.Html.Syntax.instBEqInterpView = derived::a\n# pending (perf: +2%): Lean.Html.Syntax.instReprView = derived::b\n# pending (derived instances, off until their landing gate): Lean.Html.Syntax.instC = derived::c\n",
            ),
        )]);
        let out = generated_states_lost(&base, &head);
        assert_eq!(out.len(), 1, "{out:?}");
        assert!(out[0].contains("Lean.Html.Syntax.instBEqInterpView is off"));
    }
}

/// A Lean name's C symbol (`_private.M.0.f` → `l___private_M_0__f`).
pub fn c_symbol(name: &str) -> String {
    slean_ir::name::Name::parse_escaped(name).mangle("l_")
}

/// The C symbols of the declarations a `# unreferenced (…): NAME` line marks dead: their code is
/// dead by that claim, so its references keep nothing alive in other modules (kernel, Dec 11:
/// DenoteExpr's dead denoteIneq kept Linear.Util's getLeFn live).
pub(crate) fn marked_symbols(root: &Path) -> std::collections::HashSet<String> {
    let mut out = std::collections::HashSet::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(text) = crate::lean_export::ports_text(&d.path()) else {
            continue;
        };
        for l in text.lines().map(str::trim) {
            if let Some(rest) = l.strip_prefix("# unreferenced (")
                && let Some((_, name)) = rest.split_once("): ")
            {
                out.insert(c_symbol(name.trim()));
            }
        }
    }
    out
}

#[cfg(test)]
mod marked_tests {
    /// spec 040 FR33: the code of a declaration a `# unreferenced` line marks dead keeps nothing
    /// alive in other modules: its symbol is in the marked set, an active entry's is not
    /// (positive control: an unmarked root has none).
    #[test]
    fn marked_declarations_are_read_from_unreferenced_lines() {
        use super::marked_symbols;
        let root = std::env::temp_dir().join(format!("refscan-marked-{}", std::process::id()));
        let f = "pub mod a {\n    #[lean_obj::lean_export(\"Lean.A.f\")]\n    pub fn f() -> Obj { todo!() }\n}\n";
        crate::lean_export::attributed_crate_for_test(
            &root.join("crates/x"),
            &format!(
                "lean_obj::lean_ports! {{\n    unreferenced \"_private.Lean.M.0.Lean.g\" = \"oracle refscan abc: no reference\";\n}}\n{f}"
            ),
        );
        let marked = marked_symbols(&root);
        assert!(marked.contains("l___private_Lean_M_0__Lean_g"));
        assert!(!marked.contains("l_Lean_A_f"));
        std::fs::write(root.join("crates/x/src/lib.rs"), f).unwrap();
        assert!(marked_symbols(&root).is_empty());
        let _ = std::fs::remove_dir_all(&root);
    }
}
