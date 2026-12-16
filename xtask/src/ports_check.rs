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
            let Ok(text) = std::fs::read_to_string(d.join("ports.txt")) else {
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
                    "crates/{krate}/ports.txt: {decl} is marked `# unreferenced` at line {m} but provided by the active entry at line {a} (a stale mark: `cargo xtask refscan --drop-stale-marks` drops it)"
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
    let mut replaced = crate::link_check::rust_provided(&root);
    replaced.extend(no_mangle_items(&root));
    replaced.extend(glue_forwards_and_initializers(&root));
    let dead = crate::refscan::marked_symbols(&root);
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
