//! `cargo xtask refscan [--lean-c DIR] [--mathlib DIR] NAME...`: whether anything references a
//! Lean declaration's compiled code, the evidence the coordinator's Dec 10 ruling asks for before
//! a private declaration the Rust engine replaced counts as done (spec 040 FR33): its C symbol
//! (`Name.mangle "l_"`) is searched in Lean's own compiled C (the stage1 build's `lib/temp`), in
//! Mathlib's and its dependencies' compiled C (`.lake/build/ir` of every package), and in slean's
//! hand-written Rust (generated `src/gen/` files are the generator's own forwards, not uses).
//! References from the declaration's own parts (`l_X___boxed`, `l_X___closed_N`, `l_X___lam_N`,
//! its definition and declarations) don't count. Prints each name's references; exits non-zero
//! when one has any. `--module M [--all] [--mark]` judges a module's forwarded (with `--all`, every)
//! declarations; `--owner NAME` does so for each module of an owner that still forwards an unported
//! declaration; `--mark` appends a `# unreferenced (…)` line for each newly unreferenced one to
//! the ports.txt of the crate exporting M.

use std::path::{Path, PathBuf};

const USAGE: &str = "usage: cargo xtask refscan [--lean-c DIR] [--mathlib DIR] NAME...";

/// A Lean name's C symbol (`_private.M.0.f` → `l___private_M_0__f`).
pub fn c_symbol(name: &str) -> String {
    slean_ir::name::Name::parse_escaped(name).mangle("l_")
}

/// The functions of a C file that reference `sym` other than through `sym`'s own parts: for each
/// reference, the name of the function containing it (`<top level>` outside any).
pub fn references_in_c(text: &str, sym: &str) -> Vec<String> {
    let own = |f: &str| {
        f == sym
            || f.strip_prefix(sym).is_some_and(|r| {
                r.starts_with("___boxed")
                    || r.starts_with("___closed")
                    || r.starts_with("___lam")
                    || r.starts_with("___redArg")
                    || r.starts_with("___elam")
            })
    };
    let mut out = vec![];
    let mut current = String::from("<top level>");
    for l in text.lines() {
        // A definition starts at column 0 (`LEAN_EXPORT lean_object* l_f(…) {`, `static … l_f(…) {`).
        let top = !l.starts_with(' ') && !l.starts_with('\t') && !l.starts_with('}');
        if top && l.trim_end().ends_with('{') {
            if let Some(i) = l.find("l_").or_else(|| l.find("_init_l_")) {
                let rest = &l[i..];
                let end = rest.find('(').unwrap_or(rest.len());
                current = rest[..end].to_string();
            }
        }
        let mut from = 0;
        while let Some(p) = l[from..].find(sym) {
            let at = from + p;
            from = at + sym.len();
            // A whole symbol, or one of its parts (`l_f___boxed`), not a longer name.
            let after = &l[from..];
            let whole = !after.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
                || ["___boxed", "___closed", "___lam", "___redArg", "___elam"]
                    .iter()
                    .any(|s| after.starts_with(s));
            let before_ok =
                at == 0 || !l[..at].ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_');
            if !whole || !before_ok {
                continue;
            }
            // Declarations and definitions of the symbol itself.
            let decl = top && l[..at].trim_end().ends_with('*') && !l.contains('=');
            if decl || own(current.trim_start_matches("_init_")) {
                continue;
            }
            out.push(current.clone());
        }
    }
    out
}

fn c_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            c_files(&p, out);
        } else if p.extension().is_some_and(|x| x == "c") {
            out.push(p);
        }
    }
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            // Generated sources (`src/gen/`, lean-calls' bindings) declare symbols without using them.
            if p.file_name()
                .is_some_and(|n| n == "gen" || n == "target" || n == "lean-calls")
            {
                continue;
            }
            rust_files(&p, out);
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let value = |flag: &str| {
        args.iter()
            .position(|a| a == flag)
            .and_then(|i| args.get(i + 1))
            .map(PathBuf::from)
    };
    // --root DIR: the slean tree whose ports.txt, forward lists and Rust are read.
    let root = value("--root").unwrap_or_else(crate::util::repo_root);
    let lean_c = value("--lean-c")
        .unwrap_or_else(|| root.join("target/lean4/build/release/stage1/lib/temp"));
    // --lean-src DIR: Lean's sources (`@[export]` and the inline family read from them); else
    // $LEAN_SRC or the toolchain's.
    if let Some(src) = value("--lean-src") {
        let _ = LEAN_SRC_FLAG.set(src);
    }
    let mathlib = value("--mathlib")
        .unwrap_or_else(|| crate::oracle::work_dir(None).join("lean-bench/mathlib/.lake/packages"));
    let names: Vec<String> = args
        .iter()
        .enumerate()
        .filter(|(i, a)| {
            !a.starts_with("--")
                && !(*i > 0
                    && matches!(
                        args[i - 1].as_str(),
                        "--lean-c" | "--lean-src" | "--mathlib" | "--module" | "--owner"
                    ))
        })
        .map(|(_, a)| a.clone())
        .collect();
    // --module M: every declaration still in M's forward lists (its compiled code is linked),
    // judged by M's own call graph (module_live).
    let module = args
        .iter()
        .position(|a| a == "--module")
        .and_then(|i| args.get(i + 1))
        .cloned();
    // --paps: every hand-written pap whose arity differs from its compiled symbol's.
    if args.iter().any(|a| a == "--paps") {
        return pap_arities(&root, &lean_c);
    }
    // --owners FILE: the owner and module of each C symbol in FILE.
    if let Some(f) = value("--owners") {
        return owners_of(&lean_c, &f);
    }
    // --drop-stale-marks: delete every `# unreferenced` mark whose declaration has an active
    // entry in the same ports.txt (stale by construction: the port provides it; IR and runtime,
    // Dec 12: 13 of IR's 14 "live" marks were such).
    if args.iter().any(|a| a == "--drop-stale-marks") {
        let mut total = 0;
        let mut dirs: Vec<PathBuf> = std::fs::read_dir(root.join("crates"))
            .map_err(|e| e.to_string())?
            .flatten()
            .map(|d| d.path())
            .collect();
        dirs.sort();
        for d in dirs {
            let p = d.join("ports.txt");
            // spec 016 FR67: an attributed crate's port list is its attributes and table.
            let Ok(text) = crate::lean_export::ports_text_raw(&d) else {
                continue;
            };
            let (kept, n) = drop_stale_marks(&text);
            if n > 0 {
                if crate::lean_export::is_attributed(&d) {
                    crate::lean_export::apply_port_list(&d, &kept)?;
                } else {
                    std::fs::write(&p, kept).map_err(|e| format!("{}: {e}", p.display()))?;
                }
                println!("{}: {n} stale mark(s) dropped", d.display());
                total += n;
            }
        }
        println!("refscan --drop-stale-marks: {total} mark(s) dropped");
        return Ok(());
    }
    // --calls [--list]: compiled Lean code hand-written Rust calls through lean-calls.
    if args.iter().any(|a| a == "--calls") {
        return calls(&root, &lean_c, args.iter().any(|a| a == "--list"));
    }
    // --verify: every `# unreferenced (…)` line in the crates' ports.txt re-judged now.
    if args.iter().any(|a| a == "--verify") {
        return verify(&root, &lean_c, &mathlib);
    }
    if let Some(m) = &module {
        // --all: also every source declaration with compiled code (Lean sources from --lean-src,
        // default target/lean4/src).
        let src = value("--lean-src").unwrap_or_else(|| root.join("target/lean4/src"));
        let all = args.iter().any(|a| a == "--all");
        // --mark: record each newly unreferenced name in its crate's ports.txt.
        let mark = args.iter().any(|a| a == "--mark");
        return run_module(
            &root,
            &lean_c,
            &mathlib,
            m,
            all.then_some(src.as_path()),
            mark,
        );
    }
    // --owner NAME [--mark]: `--module` for each module of an owner that still forwards an
    // unported declaration (`xtask originals --forwards`' modules), one after another.
    if let Some(owner) = value("--owner") {
        let owner = owner.display().to_string();
        let mark = args.iter().any(|a| a == "--mark");
        let (ported, _) = crate::remaining::port_entries(&root);
        let mut modules = std::collections::BTreeSet::new();
        if let Ok(dirs) = std::fs::read_dir(root.join("crates")) {
            for d in dirs.flatten() {
                if let Ok(t) = std::fs::read_to_string(d.path().join("src/gen/exports.rs")) {
                    for (m, _) in crate::originals::unported_forwards(&t, &ported) {
                        if crate::porting::owner(&m) == owner {
                            modules.insert(m);
                        }
                    }
                }
            }
        }
        for m in &modules {
            run_module(&root, &lean_c, &mathlib, m, None, mark)?;
        }
        println!("refscan --owner {owner}: {} module(s)", modules.len());
        return Ok(());
    }
    if names.is_empty() {
        return Err(USAGE.into());
    }
    let mut files = vec![];
    c_files(&lean_c, &mut files);
    let lean_n = files.len();
    if let Ok(rd) = std::fs::read_dir(&mathlib) {
        for e in rd.flatten() {
            c_files(&e.path().join(".lake/build/ir"), &mut files);
        }
    }
    if lean_n == 0 || files.len() == lean_n {
        return Err(format!(
            "refscan: no compiled C under {} ({lean_n} file(s)) or {} ({} file(s)): build Lean and the lean-bench Mathlib first",
            lean_c.display(),
            mathlib.display(),
            files.len() - lean_n
        ));
    }
    let mut rs = vec![];
    rust_files(&root.join("crates"), &mut rs);
    let syms: Vec<(String, String)> = names.iter().map(|n| (n.to_string(), c_symbol(n))).collect();
    // C references (file, function) and Rust references (always live), per name.
    let mut c_refs: Vec<Vec<(PathBuf, String)>> = vec![vec![]; syms.len()];
    let mut rust_refs: Vec<Vec<String>> = vec![vec![]; syms.len()];
    let mut def_file: Vec<Option<PathBuf>> = vec![None; syms.len()];
    for f in &files {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        for (i, (_, sym)) in syms.iter().enumerate() {
            if text.contains(sym.as_str()) {
                if defines(&text, sym) {
                    def_file[i] = Some(f.clone());
                }
                for func in references_in_c(&text, sym) {
                    c_refs[i].push((f.clone(), func));
                }
            }
        }
    }
    for f in &rs {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        for (i, (name, sym)) in syms.iter().enumerate() {
            if text.contains(sym.as_str()) || text.contains(&format!("\"{name}\"")) {
                rust_refs[i].push(format!("{}", f.display()));
            }
        }
    }
    // The coordinator's rule (Dec 10, 17:52): a reference from a declaration of the same module
    // that is itself On (ported) or replaced (a scanned name with no live reference) does not
    // count; live names make the names they reference live, to a fixpoint.
    let on_syms = on_symbols(&root);
    let mut live = vec![false; syms.len()];
    loop {
        let dead: std::collections::HashSet<&str> = syms
            .iter()
            .zip(&live)
            .filter(|(_, l)| !**l)
            .map(|((_, s), _)| s.as_str())
            .collect();
        let next: Vec<bool> = (0..syms.len())
            .map(|i| {
                !rust_refs[i].is_empty()
                    || c_refs[i].iter().any(|(f, func)| {
                        let same_module = def_file[i].as_ref() == Some(f);
                        let replaced = owner_symbols(func)
                            .iter()
                            .any(|o| on_syms.contains(o) || dead.contains(o.as_str()));
                        !(same_module && replaced)
                    })
            })
            .collect();
        if next == live {
            break;
        }
        live = next;
    }
    let refs: Vec<Vec<String>> = (0..syms.len())
        .map(|i| {
            if !live[i] {
                return vec![];
            }
            let mut v: Vec<String> = c_refs[i]
                .iter()
                .map(|(f, func)| format!("{} ({func})", f.display()))
                .collect();
            v.extend(rust_refs[i].iter().cloned());
            v
        })
        .collect();
    let head = std::process::Command::new("git")
        .args(["rev-parse", "--short=8", "HEAD"])
        .current_dir(&root)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    println!(
        "refscan at {head}: {lean_n} Lean C file(s), {} Mathlib-package C file(s), {} Rust file(s)",
        files.len() - lean_n,
        rs.len()
    );
    let mut referenced = 0;
    for ((name, sym), r) in syms.iter().zip(&refs) {
        if r.is_empty() {
            println!("{name} ({sym}): unreferenced");
        } else {
            referenced += 1;
            println!("{name} ({sym}): {} reference(s)", r.len());
            for x in r.iter().take(10) {
                println!("    {x}");
            }
        }
    }
    if referenced > 0 {
        return Err(format!(
            "refscan: {referenced} of {} name(s) referenced",
            syms.len()
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{c_symbol, references_in_c};

    /// spec 040 FR33 (the coordinator's 17:52 rule): in a module's call graph, code reached only
    /// through an On declaration is dead; an outside reference makes its chain live (positive
    /// spec 040 FR33: Lean's C leaves bodies unindented (a reference after an inner block still
    /// counts), a live constant reaches its static closure's `m_fun`, and `extern "C" {` opens no
    /// function (positive control: without the constant's outside reference nothing is live).
    #[test]
    fn module_nodes_follow_inner_blocks_and_static_closures() {
        let c = "#ifdef __cplusplus\nextern \"C\" {\n#endif\nLEAN_EXPORT lean_object* l_M_f(lean_object* x_1) {\n_start:\n{\nif (x_1 == 0)\n{\nreturn x_1;\n}\nx_2 = l_M_g(x_1);\n}\n}\nLEAN_EXPORT lean_object* l_M_g(lean_object* x_1) {\nreturn x_1;\n}\nstatic const lean_closure_object l_M_pass___closed__0_value = {.m_header = {.m_rc = 0}, .m_fun = (void*)l_M_f, .m_arity = 1};\nLEAN_EXPORT const lean_object* l_M_pass = (const lean_object*)&l_M_pass___closed__0_value;\n#ifdef __cplusplus\n}\n#endif\n";
        let none = std::collections::HashSet::new();
        assert!(super::module_live(c, &std::collections::HashMap::new(), &none).is_empty());
        let out: std::collections::HashMap<String, String> =
            [("l_M_pass".to_string(), "x.c".to_string())].into();
        let live = super::module_live(c, &out, &none);
        assert!(
            live.contains_key("l_M_f") && live.contains_key("l_M_g"),
            "{live:?}"
        );
    }

    /// control).
    #[test]
    fn module_liveness_stops_at_on_declarations() {
        use std::collections::HashSet;
        let c = "LEAN_EXPORT lean_object* l_M_entry(lean_object* x_1) {\nx_2 = l_M_a(x_1);\n}\nLEAN_EXPORT lean_object* l_M_a(lean_object* x_1) {\nx_2 = l_M_b(x_1);\n}\nLEAN_EXPORT lean_object* l_M_b(lean_object* x_1) {\nreturn x_1;\n}\n";
        let on: HashSet<String> = ["l_M_entry".to_string()].into();
        let none: std::collections::HashMap<String, String> = std::collections::HashMap::new();
        assert!(super::module_live(c, &none, &on).is_empty());
        let out: std::collections::HashMap<String, String> =
            [("l_M_a".to_string(), "x.c (l_N_f)".to_string())].into();
        let live = super::module_live(c, &out, &on);
        assert!(
            live.contains_key("l_M_a")
                && live.contains_key("l_M_b")
                && !live.contains_key("l_M_entry")
        );
        assert_eq!(live["l_M_b"], "called by l_M_a");
    }

    /// spec 040 FR33: a builtin registration (`_regBuiltin…`, run at startup by its init entry) keeps
    /// the elaborator it registers live (positive control: the same elaborator without the
    /// registration is dead).
    #[test]
    fn builtin_registrations_keep_what_they_register_live() {
        let reg = "LEAN_EXPORT lean_object* l_M_elab(lean_object* x_1) {\nreturn x_1;\n}\nLEAN_EXPORT lean_object* l___private_M_0__M_elab___regBuiltin_M_elab__1(lean_object* w) {\nx_1 = l_M_elab___boxed;\n}\n";
        let none = std::collections::HashSet::new();
        let nobody = std::collections::HashMap::new();
        let live = super::module_live(reg, &nobody, &none);
        assert!(live.contains_key("l_M_elab"), "{live:?}");
        let alone = "LEAN_EXPORT lean_object* l_M_elab(lean_object* x_1) {\nreturn x_1;\n}\n";
        assert!(super::module_live(alone, &nobody, &none).is_empty());
    }

    /// spec 040 FR33: the code of a declaration a `# unreferenced` line marks dead keeps nothing
    /// alive in other modules: its symbol is in the marked set, an active entry's is not
    /// (positive control: an unmarked root has none).
    #[test]
    fn marked_declarations_are_read_from_unreferenced_lines() {
        use super::marked_symbols;
        let root = std::env::temp_dir().join(format!("refscan-marked-{}", std::process::id()));
        std::fs::create_dir_all(root.join("crates/x")).unwrap();
        std::fs::write(
            root.join("crates/x/ports.txt"),
            "Lean.A.f = a::f\n# unreferenced (oracle refscan abc: no reference): _private.Lean.M.0.Lean.g\n",
        )
        .unwrap();
        let marked = marked_symbols(&root);
        assert!(marked.contains("l___private_Lean_M_0__Lean_g"));
        assert!(!marked.contains("l_Lean_A_f"));
        std::fs::write(root.join("crates/x/ports.txt"), "Lean.A.f = a::f\n").unwrap();
        assert!(marked_symbols(&root).is_empty());
        let _ = std::fs::remove_dir_all(&root);
    }

    /// spec 040 FR33: a declaration's own parts and declarations are no references; a call from
    /// another function is (positive control: removing the caller leaves none).
    #[test]
    fn refscan_counts_only_other_functions() {
        let sym = c_symbol("_private.Lean.M.0.Lean.f");
        assert_eq!(sym, "l___private_Lean_M_0__Lean_f");
        let own = format!(
            "LEAN_EXPORT lean_object* {sym}(lean_object*);\nLEAN_EXPORT lean_object* {sym}(lean_object* x_1) {{\n_start:\nreturn x_1;\n}}\nLEAN_EXPORT lean_object* {sym}___boxed(lean_object* x_1) {{\n_start:\n{{\nlean_object* x_2; x_2 = {sym}(x_1);\nreturn x_2;\n}}\n}}\n"
        );
        assert!(references_in_c(&own, &sym).is_empty());
        let caller = format!(
            "{own}LEAN_EXPORT lean_object* l_Lean_g(lean_object* x_1) {{\n_start:\n{{\nlean_object* x_2; x_2 = {sym}(x_1);\nreturn x_2;\n}}\n}}\n"
        );
        assert_eq!(references_in_c(&caller, &sym), vec!["l_Lean_g".to_string()]);
        // A longer name sharing the prefix is not a reference.
        let longer = format!(
            "{own}LEAN_EXPORT lean_object* l_Lean_h(lean_object* x_1) {{\nx_2 = {sym}x(x_1);\n}}\n"
        );
        assert!(references_in_c(&longer, &sym).is_empty());
    }
}

/// Whether a C file defines `sym` (a column-0 line naming it and opening a body).
fn defines(text: &str, sym: &str) -> bool {
    text.lines().any(|l| {
        !l.starts_with(' ')
            && l.trim_end().ends_with('{')
            && l.find(sym)
                .is_some_and(|p| l[p + sym.len()..].starts_with('('))
    })
}

/// The declarations a compiled function belongs to: its own symbol before a part suffix
/// (`___boxed`, `___closed`, `___lam`, `___redArg`, `___elam`), and for a specialization
/// `l_A___at___00B_spec__N` also the declaration B it was specialized into.
pub fn owner_symbols(func: &str) -> Vec<String> {
    let f = func.trim_start_matches("_init_");
    let mut out = vec![];
    let cut = [
        "___boxed",
        "___closed",
        "___lam",
        "___redArg",
        "___elam",
        "___at___",
    ]
    .iter()
    .filter_map(|m| f.find(m))
    .min()
    .unwrap_or(f.len());
    out.push(f[..cut].to_string());
    // The innermost owner: `A___at___B_spec_N` where B may itself be `C___at___D_spec_M`.
    if let Some(p) = f.rfind("___at___") {
        let b = f[p + "___at___".len()..].trim_start_matches("00");
        let end = b.find("_spec").unwrap_or(b.len());
        out.push(format!("l_{}", &b[..end]));
    }
    out
}

/// The C symbols of every On entry in the crates' ports.txt files.
/// The C symbols of the declarations a `# unreferenced (…): NAME` line marks dead: their code is
/// dead by that claim (which `--verify` re-judges), so its references keep nothing alive in other
/// modules (kernel, Dec 11: DenoteExpr's dead denoteIneq kept Linear.Util's getLeFn live).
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

fn on_symbols(root: &Path) -> std::collections::HashSet<String> {
    let mut out = std::collections::HashSet::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(text) = crate::lean_export::ports_text(&d.path()) else {
            continue;
        };
        for l in text.lines().map(str::trim) {
            if l.is_empty() || l.starts_with('#') {
                continue;
            }
            if let Some((lean, _)) = l.split_once('=') {
                out.insert(c_symbol(lean.trim()));
            }
        }
    }
    out
}

/// The full Lean names in module `module`'s `forward [...]` lists (each entry's trailing
/// `// <name>` comment) across the crates' generated export blocks.
fn forwarded_full_names(root: &Path, module: &str) -> Vec<String> {
    let mut out = vec![];
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(d.path().join("src/gen/exports.rs")) else {
            continue;
        };
        let (mut current, mut in_forward) = (String::new(), false);
        for l in text.lines().map(str::trim) {
            if let Some(m) = l
                .strip_prefix("module ")
                .and_then(|r| r.split_once('"'))
                .and_then(|(_, r)| r.split_once('"'))
            {
                current = m.0.to_string();
            } else if l.starts_with("forward [") {
                in_forward = !l.ends_with("];");
            } else if in_forward && l.starts_with(']') {
                in_forward = false;
            } else if in_forward
                && current == module
                && let Some((_, c)) = l.split_once("// ")
                && let Some(name) = c.split_whitespace().next()
            {
                out.push(name.to_string());
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

/// The `l_…` symbols a text names (whole tokens).
fn l_tokens(text: &str) -> impl Iterator<Item = &str> {
    let b = text.as_bytes();
    let mut i = 0;
    std::iter::from_fn(move || {
        while i + 2 <= b.len() {
            let start = i;
            if b[i] == b'l'
                && b[i + 1] == b'_'
                && (i == 0 || !(b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_'))
            {
                let mut j = i + 2;
                while j < b.len() && (b[j].is_ascii_alphanumeric() || b[j] == b'_') {
                    j += 1;
                }
                i = j;
                return Some(&text[start..j]);
            }
            i += 1;
        }
        None
    })
}

/// The declaration a compiled function's code belongs to: for a specialization
/// `l_A___at___00B_spec__N`, B (the code is B's); otherwise its symbol before a part suffix.
fn code_owner(func: &str) -> String {
    // A closed term (`l_X___closed__N`, its `_value` and its `_init_` function) is data with its
    // own node: using X's constant (a trace class name, a literal) is not a call of X (elaborator
    // core, Dec 10: SynthInstance's trace-class initFn made generate and resume look live).
    let f = func.trim_start_matches("_init_");
    if let Some(p) = f.find("___closed__") {
        let digits = f[p + "___closed__".len()..]
            .chars()
            .take_while(|c| c.is_ascii_digit())
            .count();
        return f[..p + "___closed__".len() + digits].to_string();
    }
    // A specialization (`A___at___B_spec_N`, maybe nested) is its own node: B's code calls it, but
    // other code can share it, and a reference to it is a use of neither A nor B (build, Dec 10:
    // addMessageContextFull's spec named after varToExpr, called from bvAcNormalizePass). Its
    // wrappers and lambdas are its own.
    if f.contains("___at___") {
        let mut base = f;
        loop {
            let before = base.len();
            for s in ["___boxed", "___redArg"] {
                base = base.strip_suffix(s).unwrap_or(base);
            }
            for m in ["___lam__", "___elam__"] {
                if let Some(p) = base.rfind(m)
                    && base[p + m.len()..].chars().all(|c| c.is_ascii_digit())
                {
                    base = &base[..p];
                }
            }
            if base.len() == before {
                break;
            }
        }
        return base.to_string();
    }
    let o = owner_symbols(func);
    o.last().cloned().unwrap_or_default()
}

/// spec 040 FR33 (the coordinator's Dec 10 17:52 rule): the declarations of a module's compiled C
/// whose code is live: referenced from outside the module (`outside`) or run at startup (an
/// `initFn`), and everything their code references in the module, never through an On (ported)
/// declaration, whose compiled body slean replaces.
pub fn module_nodes(text: &str) -> Vec<(String, Vec<String>)> {
    // Functions: name and the l_ symbols its body names. Static data (closed terms: closure, ctor
    // and string objects, `l_X = (const lean_object*)&l_X___closed__0_value`) are nodes too, whose
    // references are their initializer's: a live constant reaches its closure's `m_fun` (build,
    // Dec 10: enumsPass's `run` and an initFn's registered action were dropped).
    let mut funcs: Vec<(String, Vec<String>)> = vec![];
    let mut current: Option<(String, Vec<String>)> = None;
    let mut data: Option<(String, Vec<String>)> = None;
    // Lean's C leaves function bodies unindented, inner blocks included: a function ends where
    // its braces balance, not at the first `}` in column 0 (Dec 10: every reference after a
    // function's first inner block was dropped).
    let mut depth: i64 = 0;
    let braces = |l: &str| -> i64 {
        l.bytes()
            .map(|b| match b {
                b'{' => 1,
                b'}' => -1,
                _ => 0,
            })
            .sum()
    };
    for l in text.lines() {
        if let Some((_, refs)) = current.as_mut() {
            refs.extend(l_tokens(l).map(str::to_string));
            depth += braces(l);
            if depth <= 0 {
                funcs.extend(current.take());
                depth = 0;
            }
            continue;
        }
        if let Some((_, refs)) = data.as_mut() {
            refs.extend(l_tokens(l).map(str::to_string));
            if l.trim_end().ends_with(';') {
                funcs.extend(data.take());
            }
            continue;
        }
        let top = !l.starts_with(' ') && !l.starts_with('\t');
        // `extern "C" {` (C++ guards) and preprocessor lines open no function.
        if !top || l.starts_with('#') || l.starts_with("extern \"C\"") {
            continue;
        }
        if l.trim_end().ends_with('{') {
            // A function: named by its first l_ symbol (`_init_l_X` keeps its prefix); the module
            // initializer (`initialize_<Module>`) and other non-l_ functions are skipped whole.
            // Any symbol names a function: package code is `lp_<pkg>_…` (Mathlib's own functions:
            // their references to Lean were all dropped before, compiler-ir, Dec 12) and `@[export]`
            // functions are `lean_…`; the module initializer stays skipped whole.
            let name = l
                .find('(')
                .map(|p| &l[..p])
                .and_then(|h| {
                    h.rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                        .next()
                })
                .filter(|n| !n.is_empty() && !n.starts_with("initialize_"))
                .map(str::to_string);
            let named = name.filter(|n| l.contains(&format!("{n}(")));
            current = Some((named.unwrap_or_default(), vec![]));
            depth = braces(l);
            continue;
        }
        if let Some((lhs, rhs)) = l.split_once(" = ")
            && let Some(name) = lhs
                .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .find(|t| t.starts_with("l_") || t.starts_with("lp_") || t.starts_with("_init_"))
        {
            let entry = (
                name.to_string(),
                l_tokens(rhs).map(str::to_string).collect(),
            );
            if l.trim_end().ends_with(';') {
                funcs.push(entry);
            } else {
                data = Some(entry);
            }
        }
    }
    funcs.retain(|(n, _)| !n.is_empty());
    funcs
}

/// spec 040 FR33: the live declarations of a module's compiled C (module_nodes), from the
/// outside references and startup initializers, never through an On declaration.
pub fn module_live(
    text: &str,
    outside: &std::collections::HashMap<String, String>,
    on: &std::collections::HashSet<String>,
) -> std::collections::HashMap<String, String> {
    module_live_nodes(module_nodes(text), outside, on)
}

/// [`module_live`] over already parsed nodes.
pub fn module_live_nodes(
    funcs: Vec<(String, Vec<String>)>,
    outside: &std::collections::HashMap<String, String>,
    on: &std::collections::HashSet<String>,
) -> std::collections::HashMap<String, String> {
    use std::collections::{HashMap, HashSet};
    let decls: HashSet<String> = funcs.iter().map(|(f, _)| code_owner(f)).collect();
    let mut by_owner: HashMap<String, Vec<usize>> = HashMap::new();
    for (i, (f, _)) in funcs.iter().enumerate() {
        by_owner.entry(code_owner(f)).or_default().push(i);
    }
    // Each live declaration with why: the outside reference or initializer that roots it, or the
    // live declaration whose code calls it. A call to a specialization `A___at___B_spec_N` is
    // B's own code (code_owner), not a use of A.
    let mut live: HashMap<String, String> = HashMap::new();
    let mut stack: Vec<(String, String)> = decls
        .iter()
        .filter(|d| !on.contains(*d))
        .filter_map(|d| {
            if let Some(r) = outside.get(d) {
                Some((d.clone(), format!("referenced outside the module by {r}")))
            } else if d.contains("_initFn") {
                Some((d.clone(), "a startup initializer".to_string()))
            } else if d.contains("_regBuiltin") {
                // A builtin registration (`@[builtin_term_elab]`, `@[builtin_tactic]`, an attribute
                // or handler) runs at startup and keeps what it registers live: its init entry
                // points at it (the coordinator, Dec 12: tactics' ef92beac3 marked 32 registered
                // elaborators unreferenced, leaving the all-Rust registrations nothing to point at).
                Some((
                    d.clone(),
                    "a builtin registration run at startup".to_string(),
                ))
            } else {
                None
            }
        })
        .collect();
    while let Some((d, why)) = stack.pop() {
        if live.contains_key(&d) {
            continue;
        }
        live.insert(d.clone(), why);
        for &i in by_owner.get(&d).map(Vec::as_slice).unwrap_or(&[]) {
            for t in &funcs[i].1 {
                let o = code_owner(t);
                if decls.contains(&o) && !on.contains(&o) && !live.contains_key(&o) {
                    stack.push((o, format!("called by {d}")));
                }
            }
        }
    }
    live
}

/// `refscan --module M`: each declaration in M's forward lists, unreferenced when M's compiled
/// code is dead for it (module_live) and no hand-written Rust names it.
fn run_module(
    root: &Path,
    lean_c: &Path,
    mathlib: &Path,
    module: &str,
    all_src: Option<&Path>,
    mark: bool,
) -> Result<(), String> {
    use std::collections::HashSet;
    let file = lean_c.join(module.replace('.', "/") + ".c");
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    // The same nodes module_live judges (functions and static data).
    let decls: HashSet<String> = module_nodes(&text)
        .iter()
        .map(|(n, _)| code_owner(n))
        .collect();
    let mut files = vec![];
    c_files(lean_c, &mut files);
    if let Ok(rd) = std::fs::read_dir(mathlib) {
        for e in rd.flatten() {
            c_files(&e.path().join(".lake/build/ir"), &mut files);
        }
    }
    let on = on_symbols(root);
    let marked = marked_symbols(root);
    // Outside references, with the referencing function, from code that is not itself dead: a
    // function whose code belongs to an On declaration (its specializations included) is replaced
    // by Rust, so what it calls is not referenced through it (elaborator core, Dec 10:
    // simpHaveTelescope's only outside caller is the On Simp.simpHaveTelescope's specialization).
    let mut outside: std::collections::HashMap<String, String> = std::collections::HashMap::new();
    for f in &files {
        if *f == file {
            continue;
        }
        let Ok(t) = std::fs::read_to_string(f) else {
            continue;
        };
        // Each reference from another file's function or static data, unless that code is On
        // (its symbol or its declaration: an On lambda counts, kernel Dec 10).
        for (current, refs) in module_nodes(&t) {
            if on.contains(&current)
                || on.contains(&code_owner(&current))
                || marked.contains(&code_owner(&current))
            {
                continue;
            }
            for tok in &refs {
                let o = code_owner(tok);
                if decls.contains(&o) && current != *tok {
                    outside
                        .entry(o)
                        .or_insert_with(|| format!("{} ({current})", f.display()));
                }
            }
        }
    }
    add_downstream(root, &decls, &mut outside);
    let names = forwarded_full_names(root, module);
    let mut rs = vec![];
    rust_files(&root.join("crates"), &mut rs);
    let mut rust_named: HashSet<String> = HashSet::new();
    for f in &rs {
        let Ok(t) = std::fs::read_to_string(f) else {
            continue;
        };
        for tok in l_tokens(&t) {
            let o = code_owner(tok);
            if decls.contains(&o) {
                outside
                    .entry(o)
                    .or_insert_with(|| format!("{}", f.display()));
            }
        }
        for n in &names {
            if names_declaration(&t, n, module) {
                rust_named.insert(n.clone());
            }
        }
    }
    let live = module_live(&text, &outside, &on);
    // SLEAN_REFSCAN_DEBUG=1: every compiled declaration with its verdict.
    if std::env::var_os("SLEAN_REFSCAN_DEBUG").is_some() {
        let mut all: Vec<&String> = decls.iter().collect();
        all.sort();
        for d in all {
            println!("debug: {d}: {}", live.get(d).map_or("dead", String::as_str));
        }
    }
    let head = std::process::Command::new("git")
        .args(["rev-parse", "--short=8", "HEAD"])
        .current_dir(root)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    println!(
        "refscan --module {module} at {head}: {} compiled declaration(s), {} live, {} referenced from outside; {} forwarded name(s)",
        decls.len(),
        live.len(),
        outside.len(),
        names.len()
    );
    // The names judged: the forwarded ones, and with --all every source declaration with compiled
    // code in M (its public or private symbol), forwarded or not (elaborator core, Dec 10: Left
    // declarations in no forward list close by the same evidence).
    let mut judged: Vec<String> = names.clone();
    if let Some(src) = all_src {
        let rel = module.replace('.', "/") + ".lean";
        let path = [src.join(&rel), src.join("lake").join(&rel)]
            .into_iter()
            .find(|p| p.exists())
            .ok_or_else(|| format!("{module}: no source under {}", src.display()))?;
        let text = std::fs::read_to_string(&path).map_err(|e| e.to_string())?;
        // An anonymous instance (`<instance at line N>`) resolves to its generated names through the
        // reference .ilean, as `remaining` does; constants and instances are data nodes (closed
        // terms with their `_init_` functions), judged like functions.
        let ilean = crate::remaining::ilean_decls(&rel);
        for c in crate::port_context::chunks(&text) {
            if crate::remaining::no_code(&c) {
                continue;
            }
            let candidates: Vec<String> = match c
                .name
                .split("<instance at line ")
                .nth(1)
                .and_then(|r| r.trim_end_matches('>').parse::<usize>().ok())
            {
                Some(line) => ilean
                    .range(c.start.min(line)..=line)
                    .flat_map(|(_, v)| v.iter().cloned())
                    .collect(),
                None if c.name.contains('<') => vec![],
                None => vec![c.name.clone()],
            };
            for name in candidates {
                let private = format!("_private.{module}.0.{name}");
                let n = if decls.contains(&c_symbol(&name)) {
                    name
                } else if decls.contains(&c_symbol(&private)) {
                    private
                } else {
                    continue;
                };
                if !judged.contains(&n) {
                    judged.push(n);
                }
            }
        }
    }
    let exported = all_src
        .map(|s| exported_declarations(s, module))
        .unwrap_or_default();
    let mut unreferenced = 0;
    let mut newly = vec![];
    for n in &judged {
        let sym = c_symbol(n);
        let o = code_owner(&sym);
        if exported.contains(n) {
            println!("{n} ({sym}): live (@[export]: called by its C name)");
        } else if rust_named.contains(n) {
            println!("{n} ({sym}): live (named by hand-written Rust)");
        } else if live.contains_key(&o) {
            // The chain back to its root (at most 12 steps).
            let mut chain = vec![];
            let mut cur = o.clone();
            for _ in 0..12 {
                let Some(why) = live.get(&cur) else { break };
                chain.push(why.clone());
                match why.strip_prefix("called by ") {
                    Some(p) => cur = p.to_string(),
                    None => break,
                }
            }
            println!("{n} ({sym}): live: {}", chain.join(" <- "));
        } else {
            unreferenced += 1;
            println!("{n} ({sym}): unreferenced");
            if mark && !marked.contains(&sym) {
                newly.push(n.clone());
            }
        }
    }
    println!(
        "refscan --module {module}: {unreferenced} of {} name(s) unreferenced",
        judged.len()
    );
    if mark {
        mark_unreferenced(root, module, &newly)?;
    }
    Ok(())
}

/// `refscan --module M --mark` (spec 040 FR33): a `# unreferenced (oracle refscan <commit>: …):
/// <name>` line for each name in `names` (unreferenced, not marked yet), appended to the
/// ports.txt of the crate whose generated exports carry M.
fn mark_unreferenced(root: &Path, module: &str, names: &[String]) -> Result<(), String> {
    let needle = format!("= \"{module}\";");
    let dir = std::fs::read_dir(root.join("crates"))
        .map_err(|e| e.to_string())?
        .flatten()
        .map(|d| d.path())
        .find(|p| {
            std::fs::read_to_string(p.join("src/gen/exports.rs")).is_ok_and(|t| t.contains(&needle))
        })
        .ok_or_else(|| format!("refscan --mark: no crate's generated exports carry {module}"))?;
    let out = std::process::Command::new("git")
        .args(["rev-parse", "--short=8", "HEAD"])
        .current_dir(root)
        .output()
        .map_err(|e| format!("git rev-parse: {e}"))?;
    let commit = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let path = dir.join("ports.txt");
    // spec 016 FR67: an attributed crate's port list is its attributes and table.
    let text =
        crate::lean_export::ports_text_raw(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    // The lines go above the first generated block (`# ---- …`): the lander's tails guard (spec
    // 004 FR20) bounces a hand line after or inside one, which a regeneration would drop. Marks
    // already below that header are moved up with them.
    let mut head = vec![];
    let mut tail = vec![];
    let mut moved = vec![];
    for l in text.lines() {
        if tail.is_empty() && !l.starts_with("# ---- ") {
            head.push(l.to_string());
        } else if l.starts_with("# unreferenced (") {
            moved.push(l.to_string());
        } else {
            tail.push(l.to_string());
        }
    }
    while head.last().is_some_and(|l| l.trim().is_empty()) {
        head.pop();
    }
    head.extend(moved.iter().cloned());
    for n in names {
        head.push(format!(
            "# unreferenced (oracle refscan {commit}: no reference in slean or Mathlib's compiled code): {n}"
        ));
    }
    let mut out = head.join("\n");
    out.push('\n');
    if !tail.is_empty() {
        out.push('\n');
        out.push_str(&tail.join("\n"));
        out.push('\n');
    }
    if out != text {
        if crate::lean_export::is_attributed(&dir) {
            crate::lean_export::apply_port_list(&dir, &out)?;
        } else {
            std::fs::write(&path, out).map_err(|e| format!("{}: {e}", path.display()))?;
        }
    }
    eprintln!(
        "refscan --mark: {} line(s) added, {} moved above the generated blocks in {}",
        names.len(),
        moved.len(),
        path.display()
    );
    Ok(())
}

/// `refscan --verify` (spec 040 FR33): re-judges every `# unreferenced (…): <name>` line in the
/// crates' ports.txt against the compiled C now (Lean's and Mathlib's, every file parsed once)
/// and slean's hand-written Rust, and lists the ones that are live, with the chain to their
/// root; exits nonzero when any is. Dec 10: the module parser had dropped every reference after a
/// function's first inner block and through static closures, so earlier evidence needs this.
fn verify(root: &Path, lean_c: &Path, mathlib: &Path) -> Result<(), String> {
    use std::collections::{HashMap, HashSet};
    // spec 040 FR33: without Lean's sources the @[export] and inline checks would pass silently.
    sources_or_error(lean_sources())?;
    let mut files = vec![];
    c_files(lean_c, &mut files);
    let lean_n = files.len();
    if let Ok(rd) = std::fs::read_dir(mathlib) {
        for e in rd.flatten() {
            c_files(&e.path().join(".lake/build/ir"), &mut files);
        }
    }
    let parsed: Vec<Vec<(String, Vec<String>)>> = files
        .iter()
        .map(|f| module_nodes(&std::fs::read_to_string(f).unwrap_or_default()))
        .collect();
    // The Lean file defining each declaration.
    let mut defined: HashMap<String, usize> = HashMap::new();
    for (i, nodes) in parsed.iter().enumerate().take(lean_n) {
        for (n, _) in nodes {
            defined.entry(code_owner(n)).or_insert(i);
        }
    }
    let on = on_symbols(root);
    let marked = marked_symbols(root);
    let mut rs = vec![];
    rust_files(&root.join("crates"), &mut rs);
    let rust: HashSet<String> = rs
        .iter()
        .filter_map(|f| std::fs::read_to_string(f).ok())
        .flat_map(|t| l_tokens(&t).map(code_owner).collect::<Vec<_>>())
        .collect();
    // The recorded lines: (crate, name) by defining file.
    let mut by_file: HashMap<usize, Vec<(String, String)>> = HashMap::new();
    let mut unknown = vec![];
    let mut total = 0;
    if let Ok(dirs) = std::fs::read_dir(root.join("crates")) {
        for d in dirs.flatten() {
            let Ok(text) = crate::lean_export::ports_text(&d.path()) else {
                continue;
            };
            let krate = d.file_name().to_string_lossy().to_string();
            for l in text.lines().map(str::trim) {
                let Some(rest) = l.strip_prefix("# unreferenced (") else {
                    continue;
                };
                let Some((_, name)) = rest.split_once("): ") else {
                    continue;
                };
                let name = name.split_whitespace().next().unwrap_or("").to_string();
                total += 1;
                match defined.get(&code_owner(&c_symbol(&name))) {
                    Some(&i) => by_file.entry(i).or_default().push((krate.clone(), name)),
                    None => unknown.push((krate.clone(), name)),
                }
            }
        }
    }
    // Direct references to a marked aux declaration's own symbol (`X._lam_0`, `X._redArg`) or its
    // boxed form, by code that is not On or marked: code_owner folds them into X, but a caller
    // naming the aux symbol needs that symbol itself (compiler-ir, Dec 12: Mathlib calls
    // instMonadCommandElabM._lam_0's ___boxed). Token -> up to two referencing files.
    let downstream: HashSet<String> = downstream_refs(root).into_iter().collect();
    let mut direct: HashMap<&str, Vec<usize>> = HashMap::new();
    for (j, nodes) in parsed.iter().enumerate() {
        for (current, refs) in nodes {
            if on.contains(current)
                || on.contains(&code_owner(current))
                || marked.contains(&code_owner(current))
            {
                continue;
            }
            for tok in refs {
                let e = direct.entry(tok.as_str()).or_default();
                if e.len() < 2 && !e.contains(&j) {
                    e.push(j);
                }
            }
        }
    }
    let mut live_lines = vec![];
    for (&i, names) in &by_file {
        let decls: HashSet<String> = parsed[i].iter().map(|(n, _)| code_owner(n)).collect();
        let mut outside: HashMap<String, String> = HashMap::new();
        for (j, nodes) in parsed.iter().enumerate() {
            if j == i {
                continue;
            }
            for (current, refs) in nodes {
                if on.contains(current)
                    || on.contains(&code_owner(current))
                    || marked.contains(&code_owner(current))
                {
                    continue;
                }
                for tok in refs {
                    let o = code_owner(tok);
                    if decls.contains(&o) && current != tok {
                        outside
                            .entry(o)
                            .or_insert_with(|| format!("{} ({current})", files[j].display()));
                    }
                }
            }
        }
        add_downstream(root, &decls, &mut outside);
        for d in &decls {
            if rust.contains(d) {
                outside
                    .entry(d.clone())
                    .or_insert_with(|| "hand-written Rust".to_string());
            }
        }
        let live = module_live_nodes(parsed[i].clone(), &outside, &on);
        // `@[export]` declarations: called by their C name, never unreferenced (spec 040 FR33).
        let module = files[i]
            .strip_prefix(lean_c)
            .ok()
            .map(|r| r.with_extension("").to_string_lossy().replace('/', "."))
            .unwrap_or_default();
        let exported = lean_sources()
            .map(|s| exported_declarations(&s, &module))
            .unwrap_or_default();
        // spec 040 FR33: code Lean exports for inlining (small functions, the @[inline] family,
        // instances) reaches the user code that inlines it, even when Rust ports it: its calls
        // count (sym_simp_3.lean's IR called evalGroundCore._redArg through evalGround).
        let inline_owners: HashSet<String> = lean_sources()
            .map(|s| inline_declarations(&s, &module))
            .unwrap_or_default()
            .iter()
            .map(|n| code_owner(&c_symbol(n)))
            .collect();
        let small = small_functions(&std::fs::read_to_string(&files[i]).unwrap_or_default());
        for (krate, name) in names {
            let o = code_owner(&c_symbol(name));
            let sym = c_symbol(name);
            let aux = ["._lam_", "._elam_", "._redArg", "._boxed"]
                .iter()
                .any(|m| name.contains(m));
            let direct_ref = aux
                .then(|| {
                    [sym.clone(), format!("{sym}___boxed")]
                        .into_iter()
                        .find_map(|s| {
                            direct
                                .get(s.as_str())
                                .and_then(|fs| fs.iter().find(|&&j| j != i))
                                .map(|&j| (s, j))
                        })
                })
                .flatten();
            let downstream_ref = aux
                .then(|| {
                    [sym.clone(), format!("{sym}___boxed")]
                        .into_iter()
                        .find(|s| downstream.contains(s))
                })
                .flatten();
            let boxed = format!("{sym}___boxed");
            let inline_ref = parsed[i].iter().find_map(|(current, refs)| {
                let co = code_owner(current);
                // Initializers and builtin registrations run once at start-up: no user code
                // inlines them.
                let startup = current.contains("initFn")
                    || current.contains("_regBuiltin")
                    || current.contains("___hygCtx___hyg_");
                if co == o
                    || marked.contains(&co)
                    || startup
                    || !(small.contains(current) || inline_owners.contains(&co))
                {
                    return None;
                }
                refs.iter()
                    .find(|t| **t == sym || **t == boxed || (!aux && code_owner(t) == o))
                    .map(|t| (t.clone(), current.clone()))
            });
            if let Some(s) = downstream_ref {
                live_lines.push(format!(
                    "{krate}: {name}: live: {s} called by downstream compiled code (porting/downstream-refs.tsv)"
                ));
            } else if let Some((s, j)) = direct_ref {
                live_lines.push(format!(
                    "{krate}: {name}: live: {s} referenced directly by {}",
                    files[j].display()
                ));
            } else if let Some((s, by)) = inline_ref {
                live_lines.push(format!(
                    "{krate}: {name}: live: {s} called by {by}, whose code Lean exports for inlining into user code"
                ));
            } else if exported.contains(name) {
                live_lines.push(format!(
                    "{krate}: {name}: live: @[export] (called by its C name)"
                ));
            } else if live.contains_key(&o) {
                let mut chain = vec![];
                let mut cur = o.clone();
                for _ in 0..8 {
                    let Some(why) = live.get(&cur) else { break };
                    chain.push(why.clone());
                    match why.strip_prefix("called by ") {
                        Some(p) => cur = p.to_string(),
                        None => break,
                    }
                }
                live_lines.push(format!("{krate}: {name}: live: {}", chain.join(" <- ")));
            }
        }
    }
    live_lines.sort();
    for l in &live_lines {
        println!("{l}");
    }
    for (k, n) in &unknown {
        println!("{k}: {n}: no compiled code found (check the name)");
    }
    println!(
        "refscan --verify: {total} unreferenced line(s), {} live now, {} without compiled code",
        live_lines.len(),
        unknown.len()
    );
    if live_lines.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "{} unreferenced line(s) are live",
            live_lines.len()
        ))
    }
}

/// `refscan --calls [--list]` (the coordinator, Dec 10): the compiled Lean code (outside Init and
/// Std) that hand-written Rust still calls through lean-calls, per owner of its module: each
/// lean-calls binding used by a crate's Rust (a full `lean_calls::…::f` path, a `use` of it, or a
/// `use`d module alias), whose C symbol no On port provides. In the all-Rust binary those
/// symbols are gone (call-site specializations, `_redArg`, compiled lambdas, unported
/// declarations).
pub fn calls(root: &Path, lean_c: &Path, list: bool) -> Result<(), String> {
    use std::collections::{BTreeMap, BTreeSet, HashMap};
    // The bindings: (module path, name) -> (Lean module, Lean name, C symbol).
    let mut index: HashMap<(String, String), (String, String, String)> = HashMap::new();
    let src = root.join("crates/lean-calls/src");
    let mut files = vec![];
    rust_files(&src, &mut files);
    for f in &files {
        let rel = f.strip_prefix(&src).unwrap_or(f).with_extension("");
        let modpath = rel.to_string_lossy().replace('/', "::");
        if modpath.starts_with("init") || modpath.starts_with("lean_std") {
            continue;
        }
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        let mut module = String::new();
        let mut doc = String::new();
        for l in text.lines() {
            let t = l.trim();
            if let Some(r) = t.strip_prefix("// `")
                && let Some((m, _)) = r.split_once('`')
            {
                module = m.to_string();
            } else if let Some(r) = t.strip_prefix("/// `")
                && let Some((n, _)) = r.split_once('`')
            {
                doc = n.to_string();
            } else if let Some(r) = t
                .strip_prefix("pub fn ")
                .or_else(|| t.strip_prefix("pub static "))
            {
                let name: String = r
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                // `= "SYM";` or, for a monadic binding, `= "SYM"(args…);`.
                let sym = t
                    .rsplit_once("= \"")
                    .and_then(|(_, s)| s.split('"').next())
                    .unwrap_or_default()
                    .to_string();
                if !name.is_empty() && !sym.is_empty() && !module.is_empty() {
                    index.insert((modpath.clone(), name), (module.clone(), doc.clone(), sym));
                }
            }
        }
    }
    // The uses in every other crate's Rust.
    let mut rs = vec![];
    rust_files(&root.join("crates"), &mut rs);
    let mut used: BTreeSet<(String, String)> = BTreeSet::new();
    for f in rs
        .iter()
        .filter(|f| !f.starts_with(root.join("crates/lean-calls")))
    {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        if !text.contains("lean_calls::") {
            continue;
        }
        let mut aliases: Vec<(String, String)> = vec![];
        // `use` statements, joined to their `;`.
        let mut i = 0;
        while let Some(p) = text[i..].find("use lean_calls::") {
            let start = i + p + "use lean_calls::".len();
            let end = text[start..].find(';').map_or(text.len(), |e| start + e);
            let body: String = text[start..end]
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ");
            i = end;
            if let Some((path, items)) = body.split_once("::{") {
                for it in items.trim_end_matches('}').split(',') {
                    let it = it.trim();
                    let (name, alias) = it.split_once(" as ").unwrap_or((it, it));
                    if name.is_empty() {
                        continue;
                    }
                    used.insert((path.replace(' ', ""), name.trim().to_string()));
                    // A module brought in by a brace import (`use lean_calls::lean::{expr}`).
                    aliases.push((
                        alias.trim().to_string(),
                        format!("{}::{}", path.replace(' ', ""), name.trim()),
                    ));
                }
            } else {
                let (path, alias) = body.split_once(" as ").unwrap_or((&body, ""));
                let path = path.replace(' ', "");
                let last = path.rsplit("::").next().unwrap_or(&path).to_string();
                let alias = if alias.is_empty() {
                    last.clone()
                } else {
                    alias.trim().to_string()
                };
                if let Some((m, n)) = path.rsplit_once("::") {
                    used.insert((m.to_string(), n.to_string()));
                }
                aliases.push((alias, path));
            }
        }
        // Full paths.
        let mut j = 0;
        while let Some(p) = text[j..].find("lean_calls::") {
            let start = j + p + "lean_calls::".len();
            let path: String = text[start..]
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == ':')
                .collect();
            j = start;
            if let Some((m, n)) = path.trim_end_matches(':').rsplit_once("::") {
                used.insert((m.to_string(), n.to_string()));
            }
        }
        // `alias::name` through a `use`d module.
        for (alias, path) in &aliases {
            let pat = format!("{alias}::");
            let mut k = 0;
            while let Some(p) = text[k..].find(&pat) {
                let at = k + p;
                k = at + pat.len();
                if at > 0 {
                    let prev = text.as_bytes()[at - 1];
                    if prev.is_ascii_alphanumeric() || prev == b'_' || prev == b':' {
                        continue;
                    }
                }
                let name: String = text[k..]
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                if !name.is_empty() {
                    used.insert((path.clone(), name));
                }
            }
        }
    }
    // A port crate's own `lean_obj::import!` / `global!` bindings (outside lean-calls and the
    // generated forward lists) to compiled Lean symbols count too (kernel perf, Dec 10): each
    // symbol's module from the compiled C that defines it.
    let mut sym_module: HashMap<String, String> = HashMap::new();
    let mut cfiles = vec![];
    c_files(lean_c, &mut cfiles);
    for f in &cfiles {
        let Ok(t) = std::fs::read_to_string(f) else {
            continue;
        };
        let module = f
            .strip_prefix(lean_c)
            .unwrap_or(f)
            .with_extension("")
            .to_string_lossy()
            .replace('/', ".");
        for l in t.lines() {
            if l.starts_with([' ', '\t', '#']) {
                continue;
            }
            let head = if l.trim_end().ends_with('{') {
                l
            } else if let Some((lhs, _)) = l.split_once(" = ") {
                lhs
            } else {
                continue;
            };
            if let Some(s) = l_tokens(head).next() {
                sym_module
                    .entry(s.to_string())
                    .or_insert_with(|| module.clone());
            }
        }
    }
    let mut own: BTreeSet<String> = BTreeSet::new();
    for f in rs
        .iter()
        .filter(|f| !f.starts_with(root.join("crates/lean-calls")))
        .filter(|f| !f.components().any(|c| c.as_os_str() == "gen"))
    {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        let mut depth = 0i64;
        for l in text.lines() {
            let t = l.trim();
            if depth == 0
                && (t.starts_with("lean_obj::import!") || t.starts_with("lean_obj::global!"))
            {
                depth = t.matches('{').count() as i64 - t.matches('}').count() as i64;
                continue;
            }
            if depth > 0 {
                if let Some((_, s)) = t.rsplit_once("= \"") {
                    if let Some(sym) = s.split('"').next() {
                        own.insert(sym.to_string());
                    }
                }
                depth += t.matches('{').count() as i64 - t.matches('}').count() as i64;
            }
        }
    }
    for sym in own {
        if let Some(m) = sym_module.get(&sym)
            && !m.starts_with("Init")
            && !m.starts_with("Std")
        {
            index.insert(
                ("(own)".to_string(), sym.clone()),
                (m.clone(), String::from("(own import)"), sym.clone()),
            );
            used.insert(("(own)".to_string(), sym));
        }
    }
    let on = on_symbols(root);
    // Symbols an On port's glue provides too (`___boxed`, `___redArg`: elaborator core, Dec 10).
    let provided = rust_provided(root);
    let mut per: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut rows = vec![];
    for key in &used {
        let Some((module, lean, sym)) = index.get(key) else {
            continue;
        };
        if on.contains(sym) || provided.contains(sym) {
            continue;
        }
        let owner = crate::porting::owner(module).to_string();
        if per.entry(owner.clone()).or_default().insert(sym.clone()) {
            rows.push(format!("{owner}\t{module}\t{lean}\t{sym}"));
        }
    }
    let head = std::process::Command::new("git")
        .args(["rev-parse", "--short=8", "HEAD"])
        .current_dir(root)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    println!(
        "refscan --calls at {head}: compiled Lean.* code (Init and Std aside) that hand-written Rust calls through lean-calls and no On port provides, per owner of its module (aux: call-site specializations, `_redArg`, compiled lambdas, boxed wrappers):\n\n| owner | symbols | aux | declarations |\n|---|--:|--:|--:|"
    );
    let aux = |s: &String| {
        [
            "___at___",
            "___redArg",
            "___lam",
            "___elam",
            "___boxed",
            "___closed",
        ]
        .iter()
        .any(|m| s.contains(m))
    };
    let mut sorted: Vec<(&String, usize, usize)> = per
        .iter()
        .map(|(o, s)| (o, s.len(), s.iter().filter(|x| aux(x)).count()))
        .collect();
    sorted.sort_by_key(|(_, n, _)| std::cmp::Reverse(*n));
    for (o, n, a) in &sorted {
        println!("| {o} | {n} | {a} | {} |", n - a);
    }
    let (n, a) = sorted
        .iter()
        .fold((0usize, 0usize), |(n, a), (_, x, y)| (n + x, a + y));
    println!("| **all** | {n} | {a} | {} |", n - a);
    if list {
        rows.sort();
        for r in rows {
            println!("{r}");
        }
    }
    Ok(())
}

/// The C symbols slean's Rust provides: every entry of the generated `export!` blocks outside
/// their `forward` and `imports` lists (the On ports' functions with their `___boxed` and
/// `___redArg` glue, aliases and globals).
fn rust_provided(root: &Path) -> std::collections::HashSet<String> {
    let mut out = std::collections::HashSet::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(d.path().join("src/gen/exports.rs")) else {
            continue;
        };
        let mut skip = false;
        for l in text.lines() {
            let t = l.trim();
            if t.starts_with("forward [") || t.starts_with("imports [") {
                skip = !t.ends_with("];");
                continue;
            }
            if skip {
                if t.starts_with("];") {
                    skip = false;
                }
                continue;
            }
            // `l_X(…) -> T;`, `l_X = target(…)`, `boxed l_X___boxed;`, `red_arg …`: the entry's first
            // symbol.
            // A `port "…" = path { fn SYMBOL(…) … }` entry provides SYMBOL (an `@[export]` name
            // such as `lean_assign_mvar` included: meta-match, Dec 10).
            if let Some(r) = t.strip_prefix("fn ") {
                let name: String = r
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                if !name.is_empty() {
                    out.insert(name);
                }
                continue;
            }
            if !t.starts_with("//")
                && let Some(s) = l_tokens(t).next()
            {
                out.insert(s.to_string());
            }
        }
    }
    out
}

/// `refscan --owners FILE`: each C symbol in FILE (one per line, e.g. link-check's unresolved
/// list) with the module whose compiled C defines it and that module's owner, grouped by owner
/// (the coordinator, Dec 10: every owner works its all-Rust unresolved list).
pub fn owners_of(lean_c: &Path, file: &Path) -> Result<(), String> {
    use std::collections::{BTreeMap, HashMap};
    let wanted = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut sym_module: HashMap<String, String> = HashMap::new();
    let mut cfiles = vec![];
    c_files(lean_c, &mut cfiles);
    for f in &cfiles {
        let Ok(t) = std::fs::read_to_string(f) else {
            continue;
        };
        let module = f
            .strip_prefix(lean_c)
            .unwrap_or(f)
            .with_extension("")
            .to_string_lossy()
            .replace('/', ".");
        for l in t.lines() {
            if l.starts_with([' ', '\t', '#']) {
                continue;
            }
            let head = if l.trim_end().ends_with('{') {
                l
            } else if let Some((lhs, _)) = l.split_once(" = ") {
                lhs
            } else {
                continue;
            };
            let first: String = head
                .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .filter(|w| w.starts_with("l_") || w.starts_with("initialize_"))
                .take(1)
                .collect();
            if !first.is_empty() {
                sym_module.entry(first).or_insert_with(|| module.clone());
            }
        }
    }
    let mut by_owner: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    for s in wanted.lines().map(str::trim).filter(|s| !s.is_empty()) {
        let bare = s.strip_prefix("slean_lean_").unwrap_or(s);
        let module = sym_module
            .get(bare)
            .cloned()
            .or_else(|| {
                bare.strip_prefix("initialize_")
                    .map(|m| m.replace('_', "."))
            })
            .unwrap_or_else(|| "(unknown)".into());
        let owner = crate::porting::owner(&module).to_string();
        by_owner
            .entry(owner)
            .or_default()
            .push((module, s.to_string()));
    }
    for (owner, mut rows) in by_owner {
        rows.sort();
        println!("## {owner}: {} symbol(s)", rows.len());
        for (m, s) in rows {
            println!("{owner}\t{m}\t{s}");
        }
    }
    Ok(())
}

/// `refscan --paps`: every hand-written `pap fn … = "SYM" / N` whose N differs from the number of
/// parameters SYM's compiled definition takes (lake-config, Dec 11: formatQuery's `___boxed` paps
/// at 5 where it takes 4, a closure that could never saturate). Symbols Lean's C does not define
/// (Rust-provided glue) are skipped; exits non-zero on a mismatch.
pub fn pap_arities(root: &Path, lean_c: &Path) -> Result<(), String> {
    use std::collections::HashMap;
    let mut arity: HashMap<String, usize> = HashMap::new();
    let mut cfiles = vec![];
    c_files(lean_c, &mut cfiles);
    for f in &cfiles {
        let Ok(t) = std::fs::read_to_string(f) else {
            continue;
        };
        // The `_args` boxed form whose body is being read: its highest `_args[i]`.
        let mut in_args: Option<(String, usize)> = None;
        for l in t.lines() {
            if let Some((s, max)) = in_args.as_mut() {
                if l.starts_with('}') {
                    arity.insert(s.clone(), *max + 1);
                    in_args = None;
                } else {
                    let mut rest = l;
                    while let Some(p) = rest.find("_args[") {
                        rest = &rest[p + 6..];
                        let digits: String =
                            rest.chars().take_while(char::is_ascii_digit).collect();
                        if let Ok(i) = digits.parse::<usize>() {
                            *max = (*max).max(i);
                        }
                    }
                }
                continue;
            }
            if l.starts_with([' ', '\t', '#']) || !l.trim_end().ends_with('{') {
                continue;
            }
            let Some(open) = l.find('(') else {
                continue;
            };
            let head = &l[..open];
            let Some(sym) = head
                .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .rfind(|w| !w.is_empty())
            else {
                continue;
            };
            if !(sym.starts_with("l_") || sym.starts_with("lean_")) {
                continue;
            }
            let Some(close) = l.rfind(')') else {
                continue;
            };
            let params = l[open + 1..close].trim();
            // Over 16 parameters a boxed form takes `lean_object** _args` (Lean's closure ABI): its
            // arity is one past the highest `_args[i]` its body reads, the trailing world included
            // (kernel, Dec 11: the unboxed form erases it).
            if params.contains("**") {
                in_args = Some((sym.to_string(), 0));
                continue;
            }
            let n = if params.is_empty() || params == "void" {
                0
            } else {
                params.split(',').count()
            };
            arity.entry(sym.to_string()).or_insert(n);
        }
    }
    let mut rs = vec![];
    rust_files(&root.join("crates"), &mut rs);
    rs.sort();
    let (mut checked, mut bad) = (0, 0);
    for f in &rs {
        let Ok(t) = std::fs::read_to_string(f) else {
            continue;
        };
        for (i, l) in t.lines().enumerate() {
            let Some(p) = l.find("pap fn ") else {
                continue;
            };
            let rest = &l[p..];
            let Some((_, rhs)) = rest.rsplit_once("= \"") else {
                continue;
            };
            let Some((sym, tail)) = rhs.split_once('"') else {
                continue;
            };
            let Some(n) = tail
                .trim_start()
                .strip_prefix('/')
                .map(|s| s.trim().trim_end_matches([';', ',']).trim())
                .and_then(|s| s.parse::<usize>().ok())
            else {
                continue;
            };
            let Some(&a) = arity.get(sym) else {
                continue;
            };
            checked += 1;
            // A plain monadic form erases the world argument its `___boxed` twin takes, while
            // callers apply IO closures with the world (lake-config, Dec 11): a pap of the plain
            // form is right only when no boxed twin takes more.
            let boxed = (!sym.ends_with("___boxed"))
                .then(|| arity.get(&format!("{sym}___boxed")).copied())
                .flatten();
            let problem = match boxed {
                Some(b) if b != a => Some(format!(
                    "its plain form takes {a} (an erased argument) where {sym}___boxed takes {b}: pap the ___boxed form at {b}"
                )),
                _ if a != n && n == a + 1 && !sym.ends_with("___boxed") => Some(format!(
                    "its compiled definition takes {a}; one more is the erased world: pap the ___boxed form compiled code closes over (lean_alloc_closure sites), at {n}"
                )),
                _ if a != n => Some(format!("its compiled definition takes {a}")),
                _ => None,
            };
            if let Some(p) = problem {
                bad += 1;
                println!(
                    "{}:{}: pap of {sym} at {n}: {p}",
                    f.strip_prefix(root).unwrap_or(f).display(),
                    i + 1
                );
            }
        }
    }
    println!(
        "refscan --paps: {checked} pap(s) of compiled symbols checked, {bad} with a wrong arity"
    );
    if bad > 0 {
        return Err(format!("{bad} pap(s) with a wrong arity"));
    }
    Ok(())
}

#[cfg(test)]
mod pap_tests {
    /// spec 040 FR37: a pap whose `/ N` differs from its compiled symbol's parameter count is
    /// reported (positive control: the same pap at the right arity passes); a boxed form over
    /// 16 parameters (`lean_object** _args`) takes its unboxed form's arity.
    #[test]
    fn paps_are_checked_against_compiled_arities() {
        let root = std::env::temp_dir().join(format!("refscan-paps-{}", std::process::id()));
        let c = root.join("c/Lean");
        std::fs::create_dir_all(&c).unwrap();
        std::fs::create_dir_all(root.join("crates/x/src")).unwrap();
        std::fs::write(
            c.join("M.c"),
            "LEAN_EXPORT lean_object* l_M_f(lean_object* x_1, lean_object* x_2){\n}\nLEAN_EXPORT lean_object* l_M_g(lean_object* a1, lean_object* a2, lean_object* a3){\n}\nLEAN_EXPORT lean_object* l_M_g___boxed(lean_object** _args){\nlean_object* x_1 = _args[0];\nlean_object* x_2 = _args[1];\nlean_object* x_3 = _args[2];\n}\n",
        )
        .unwrap();
        let rs = root.join("crates/x/src/lib.rs");
        std::fs::write(&rs, "pap fn f() -> Closure = \"l_M_f\" / 3;\npap fn g() -> Closure = \"l_M_g___boxed\" / 3;\n").unwrap();
        assert!(super::pap_arities(&root, &root.join("c")).is_err());
        std::fs::write(&rs, "pap fn f() -> Closure = \"l_M_f\" / 2;\npap fn g() -> Closure = \"l_M_g___boxed\" / 3;\n").unwrap();
        assert!(super::pap_arities(&root, &root.join("c")).is_ok());
        let _ = std::fs::remove_dir_all(&root);
    }
}

/// Whether Rust source `t` names declaration `n` as a string literal that something looks up
/// (spec 040 FR33): a `"n"` literal followed by the module's own `"M"` literal is a PANIC
/// message's location (`panic_at(m, "Lean.IR.ToIR.lowerCode", "Lean.Compiler.IR.ToIR", …)`),
/// which names nothing (compiler-ir, Dec 11: it kept ToIR's lowerCode live).
fn names_declaration(t: &str, n: &str, module: &str) -> bool {
    let lit = format!("\"{n}\"");
    let module_lit = format!("\"{module}\"");
    let mut rest = t;
    while let Some(i) = rest.find(&lit) {
        let after = rest[i + lit.len()..].trim_start();
        let location = after
            .strip_prefix(',')
            .is_some_and(|a| a.trim_start().starts_with(&module_lit));
        if !location {
            return true;
        }
        rest = &rest[i + lit.len()..];
    }
    false
}

#[cfg(test)]
mod named_tests {
    /// spec 040 FR33: a PANIC location's declaration literal is not a use; a lookup by name is
    /// (positive control), even in a file that also has the location.
    #[test]
    fn panic_locations_do_not_name_declarations() {
        let n = "Lean.IR.ToIR.lowerCode";
        let m = "Lean.Compiler.IR.ToIR";
        let panic = "crate::panic_at(m, \"Lean.IR.ToIR.lowerCode\",\n    \"Lean.Compiler.IR.ToIR\", 3, 4, msg)";
        assert!(!super::names_declaration(panic, n, m));
        let lookup = "find_decl(env, \"Lean.IR.ToIR.lowerCode\")";
        assert!(super::names_declaration(lookup, n, m));
        assert!(super::names_declaration(
            &format!("{panic}\n{lookup}"),
            n,
            m
        ));
    }
}

/// The declarations of `module` carrying `@[export NAME]` (plain and private forms), from its Lean
/// source under `src` (or `src/lake`): Lean compiles them under NAME, which C (the runtime, an
/// `@[extern]` declaration elsewhere) calls directly, so the scan of `l_` symbols cannot see their
/// uses and they are never judged unreferenced (spec 040 FR33; compiler-ir, Dec 11: InitAttr's
/// runInitAttrs is `lean_run_init_attrs`, called by Environment's extern and slean-env).
pub fn exported_declarations(src: &Path, module: &str) -> std::collections::HashSet<String> {
    let rel = module.replace('.', "/") + ".lean";
    let Some(text) = [src.join(&rel), src.join("lake").join(&rel)]
        .into_iter()
        .find_map(|p| std::fs::read_to_string(p).ok())
    else {
        return Default::default();
    };
    exported_in(&text, module)
}

fn exported_in(text: &str, module: &str) -> std::collections::HashSet<String> {
    let mut out = std::collections::HashSet::new();
    for c in crate::port_context::chunks(text) {
        let exported = c.text.lines().any(|l| {
            let l = l.trim_start();
            l.starts_with("@[")
                && l.split(['[', ',', ']'])
                    .any(|a| a.trim_start().starts_with("export "))
        });
        if exported && !c.name.contains('<') {
            out.insert(c.name.clone());
            out.insert(format!("_private.{module}.0.{}", c.name));
        }
    }
    out
}

/// spec 040 FR33: the declarations of `module` whose code Lean exports for inlining into user
/// code (`@[inline]`, `@[always_inline]`, `@[macro_inline]`, `@[specialize]`, instances): their
/// bodies' calls reach whatever compiles or interprets code that uses them (the coordinator,
/// Dec 12: sym_simp_3.lean's own IR called evalGroundCore._redArg through evalGround).
pub fn inline_declarations(src: &Path, module: &str) -> std::collections::HashSet<String> {
    let rel = module.replace('.', "/") + ".lean";
    let Some(text) = [src.join(&rel), src.join("lake").join(&rel)]
        .into_iter()
        .find_map(|p| std::fs::read_to_string(p).ok())
    else {
        return Default::default();
    };
    inline_in(&text, module)
}

fn inline_in(text: &str, module: &str) -> std::collections::HashSet<String> {
    let mut out = std::collections::HashSet::new();
    for c in crate::port_context::chunks(text) {
        let attributed = c.text.lines().any(|l| {
            let l = l.trim_start();
            l.starts_with("@[")
                && l.split(['[', ',', ']']).any(|a| {
                    matches!(
                        a.trim(),
                        "inline" | "always_inline" | "macro_inline" | "specialize"
                    ) || a.trim_start().starts_with("specialize ")
                })
        });
        if (attributed || c.kind == "instance") && !c.name.contains('<') {
            out.insert(c.name.clone());
            out.insert(format!("_private.{module}.0.{}", c.name));
        }
    }
    out
}

/// spec 040 FR33: the functions of a compiled module small enough for Lean to inline into user
/// code without an attribute (a body of at most [`SMALL_BODY`] statements besides declarations):
/// Lean exports their code, so their calls reach the user code that inlines them.
pub fn small_functions(c: &str) -> std::collections::HashSet<String> {
    let mut out = std::collections::HashSet::new();
    let mut cur: Option<(String, i32, usize)> = None;
    for line in c.lines() {
        let t = line.trim();
        if cur.is_none() {
            if (t.starts_with("LEAN_EXPORT ") || t.starts_with("static ")) && t.ends_with('{') {
                if let Some(open) = t.find('(') {
                    let name = t[..open].rsplit([' ', '*']).next().unwrap_or("");
                    if name.starts_with("l_") || name.starts_with("lp_") {
                        cur = Some((name.to_string(), 1, 0));
                    }
                }
            }
            continue;
        }
        let (name, depth, stmts) = cur.as_mut().expect("in a function");
        // String literals may hold braces: count them outside quotes only.
        let mut in_str = false;
        let mut esc = false;
        for ch in t.chars() {
            match (in_str, esc, ch) {
                (true, true, _) => esc = false,
                (true, false, '\\') => esc = true,
                (true, false, '"') => in_str = false,
                (false, _, '"') => in_str = true,
                (false, _, '{') => *depth += 1,
                (false, _, '}') => *depth -= 1,
                _ => {}
            }
        }
        let declaration = t.ends_with(';')
            && t.split_whitespace().count() == 2
            && t.split_whitespace()
                .nth(1)
                .is_some_and(|v| v.starts_with("x_"));
        if t.ends_with(';') && !declaration {
            *stmts += 1;
        }
        if *depth <= 0 {
            if *stmts <= SMALL_BODY {
                out.insert(name.clone());
            }
            cur = None;
        }
    }
    out
}

/// The statement count (besides variable declarations) up to which a compiled function counts as
/// small enough to inline: one call with its reference counting and boxing.
const SMALL_BODY: usize = 8;

/// spec 040 FR33: `text` (a ports.txt) without its stale `# unreferenced` marks, those whose
/// declaration has an active entry in the same file, and how many went.
pub fn drop_stale_marks(text: &str) -> (String, usize) {
    let active: std::collections::HashSet<&str> = text
        .lines()
        .map(str::trim)
        .filter(|l| !l.starts_with('#'))
        .filter_map(|l| l.split_once(" = ").map(|(d, _)| d.trim()))
        .collect();
    let mut out = String::with_capacity(text.len());
    let mut n = 0;
    for l in text.split_inclusive('\n') {
        let stale = l
            .trim()
            .strip_prefix("# unreferenced (")
            .and_then(|r| r.split_once("): "))
            .and_then(|(_, name)| name.split_whitespace().next())
            .is_some_and(|name| active.contains(name));
        if stale {
            n += 1;
        } else {
            out.push_str(l);
        }
    }
    (out, n)
}

static LEAN_SRC_FLAG: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();

/// spec 040 FR33: `--verify` refuses to run without Lean's sources (its `@[export]` and inline
/// checks read them; a missing directory once turned them off silently).
fn sources_or_error(found: Option<PathBuf>) -> Result<PathBuf, String> {
    found.ok_or_else(|| {
        "refscan --verify needs Lean's sources for its @[export] and inline checks: pass --lean-src DIR or set LEAN_SRC (or LEAN_SYSROOT)".to_string()
    })
}

/// Lean's sources for `--verify`: `$LEAN_SRC`, else the toolchain's (`$LEAN_SYSROOT/src/lean`).
fn lean_sources() -> Option<PathBuf> {
    LEAN_SRC_FLAG
        .get()
        .cloned()
        .or_else(|| std::env::var_os("LEAN_SRC").map(PathBuf::from))
        .or_else(|| std::env::var_os("LEAN_SYSROOT").map(|s| PathBuf::from(s).join("src/lean")))
        .filter(|p| p.is_dir())
}

#[cfg(test)]
mod export_tests {
    /// spec 040 FR33: a mark whose declaration has an active entry is stale and goes; a mark
    /// without one, and the active line itself, stay (positive controls).
    #[test]
    fn stale_marks_beside_active_ports_are_dropped() {
        let text = "# unreferenced (oracle refscan c4: no reference): Lake.A.f\n# unreferenced (oracle refscan c4: no reference): Lake.A.g\nLake.A.f = util::f\n# compiled (hot): Lake.A.h = util::h\n";
        let (kept, n) = super::drop_stale_marks(text);
        assert_eq!(n, 1);
        assert_eq!(
            kept,
            "# unreferenced (oracle refscan c4: no reference): Lake.A.g\nLake.A.f = util::f\n# compiled (hot): Lake.A.h = util::h\n"
        );
    }

    /// spec 040 FR33: `--verify` refuses to run without Lean's sources, which its `@[export]`
    /// and inline checks read (a missing directory once turned both off and every @[export] mark
    /// passed as dead; positive control: a directory found is returned).
    #[test]
    fn verify_needs_the_lean_sources() {
        let e = super::sources_or_error(None).unwrap_err();
        assert!(e.contains("--lean-src"), "{e}");
        assert_eq!(
            super::sources_or_error(Some(std::path::PathBuf::from("/src/lean"))),
            Ok(std::path::PathBuf::from("/src/lean"))
        );
    }

    /// spec 040 FR33: code Lean exports for inlining is found: the @[inline] family and
    /// instances in the source, and compiled functions with a small body (positive controls: a
    /// plain declaration and a large function are not).
    #[test]
    fn code_exported_for_inlining_is_found() {
        let src = "namespace Lean.Meta\n\n@[inline] def fast (x : Nat) : Nat := x\n\n@[specialize] def spec (f : Nat → Nat) : Nat := f 0\n\ninstance instFoo : Inhabited Nat := ⟨0⟩\n\ndef plain : Nat := 2\n\nend Lean.Meta\n";
        let e = super::inline_in(src, "Lean.Meta.X");
        assert!(e.contains("Lean.Meta.fast"), "{e:?}");
        assert!(e.contains("Lean.Meta.spec"), "{e:?}");
        assert!(e.iter().any(|n| n.ends_with("instFoo")), "{e:?}");
        assert!(!e.iter().any(|n| n.ends_with("plain")), "{e:?}");
        let c = "LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_evalGround(lean_object* x_1, lean_object* x_2) {\n_start:\n{\nlean_object* x_3; \nx_3 = l___private_Lean_Meta_Sym_Simp_EvalGround_0__Lean_Meta_Sym_Simp_evalGroundCore___redArg(x_2, x_1);\nreturn x_3;\n}\n}\nLEAN_EXPORT lean_object* l_Lean_big(lean_object* x_1) {\n_start:\n{\nlean_object* x_2; \nx_2 = lean_mk_string_unchecked(\"{\", 1, 1);\nlean_inc(x_1);\nlean_inc(x_1);\nlean_inc(x_1);\nlean_inc(x_1);\nlean_inc(x_1);\nlean_inc(x_1);\nlean_inc(x_1);\nlean_inc(x_1);\nreturn x_2;\n}\n}\n";
        let small = super::small_functions(c);
        assert!(
            small.contains("l_Lean_Meta_Sym_Simp_evalGround"),
            "{small:?}"
        );
        assert!(!small.contains("l_Lean_big"), "{small:?}");
    }

    /// spec 040 FR33: `@[export]` declarations are found, in an attribute list too (positive
    /// control: a plain declaration is not).
    #[test]
    fn exported_declarations_are_found() {
        let src = "namespace Lean\n\n@[export lean_run_init_attrs]\nprivate def runInitAttrs (env : Environment) : IO Unit := pure ()\n\n@[inline, export lean_other] def other : Nat := 1\n\ndef plain : Nat := 2\n\nend Lean\n";
        let e = super::exported_in(src, "Lean.Compiler.InitAttr");
        assert!(e.iter().any(|n| n.ends_with("runInitAttrs")), "{e:?}");
        assert!(e.iter().any(|n| n.ends_with("other")), "{e:?}");
        assert!(!e.iter().any(|n| n.ends_with("plain")), "{e:?}");
    }
}

#[cfg(test)]
mod package_code_tests {
    /// spec 040 FR33: package code (`lp_<pkg>_…`, Mathlib's own functions and closed data) is
    /// parsed like Lean's, so its references to Lean's symbols count (positive control: the
    /// module initializer stays out).
    #[test]
    fn package_functions_and_data_are_nodes() {
        let c = "LEAN_EXPORT lean_object* lp_mathlib_Mathlib_f(lean_object* x_1) {\nx_2 = l_Lean_Core_g___redArg(x_1);\nreturn x_2;\n}\nstatic const lean_closure_object lp_mathlib_Mathlib_h___closed__0_value = {.m_fun = (void*)l_Lean_k, .m_arity = 1};\nLEAN_EXPORT lean_object* initialize_mathlib_Mathlib_F(uint8_t builtin) {\nx = l_Lean_init_only();\n}\n";
        let nodes = super::module_nodes(c);
        let refs_of = |n: &str| nodes.iter().find(|(m, _)| m == n).map(|(_, r)| r.clone());
        assert_eq!(
            refs_of("lp_mathlib_Mathlib_f"),
            Some(vec!["l_Lean_Core_g___redArg".to_string()])
        );
        assert!(
            refs_of("lp_mathlib_Mathlib_h___closed__0_value")
                .is_some_and(|r| r.contains(&"l_Lean_k".to_string())),
            "{nodes:?}"
        );
        assert!(
            nodes.iter().all(|(n, _)| !n.starts_with("initialize_")),
            "{nodes:?}"
        );
    }
}

/// The Lean-core symbols downstream compiled objects call (porting/downstream-refs.tsv, written
/// by `link-check --downstream --refs-out`): refscan counts each as a reference, so it and the
/// downstream check agree by construction (the coordinator, Dec 12).
pub fn downstream_refs(root: &Path) -> Vec<String> {
    std::fs::read_to_string(root.join("porting/downstream-refs.tsv"))
        .map(|t| {
            t.lines()
                .filter(|l| !l.starts_with('#'))
                .filter_map(|l| l.split('\t').nth(1))
                .map(str::to_string)
                .collect()
        })
        .unwrap_or_default()
}

/// Adds the downstream references of `decls` (by their declaration) to `outside`.
fn add_downstream(
    root: &Path,
    decls: &std::collections::HashSet<String>,
    outside: &mut std::collections::HashMap<String, String>,
) {
    for s in downstream_refs(root) {
        let o = code_owner(&s);
        if decls.contains(&o) {
            outside.entry(o).or_insert_with(|| {
                format!("called by downstream compiled code ({s}, porting/downstream-refs.tsv)")
            });
        }
    }
}

#[cfg(test)]
mod downstream_agreement_tests {
    /// spec 040 FR33: a symbol porting/downstream-refs.tsv lists (downstream compiled code calls
    /// it) is an outside reference of its declaration (positive control: an unlisted one is not).
    #[test]
    fn downstream_references_are_references() {
        let root = std::env::temp_dir().join(format!("refscan-downstream-{}", std::process::id()));
        std::fs::create_dir_all(root.join("porting")).unwrap();
        std::fs::write(
            root.join("porting/downstream-refs.tsv"),
            "# header\nLean.M\tl_Lean_M_f___redArg\n",
        )
        .unwrap();
        let decls: std::collections::HashSet<String> =
            ["l_Lean_M_f".to_string(), "l_Lean_M_g".to_string()].into();
        let mut outside = std::collections::HashMap::new();
        super::add_downstream(&root, &decls, &mut outside);
        assert!(outside.contains_key("l_Lean_M_f"), "{outside:?}");
        assert!(!outside.contains_key("l_Lean_M_g"), "{outside:?}");
        std::fs::remove_dir_all(&root).ok();
    }
}
