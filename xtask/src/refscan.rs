//! `cargo xtask refscan [--lean-c DIR] [--mathlib DIR] NAME...`: whether anything references a
//! Lean declaration's compiled code, the evidence the coordinator's Dec 10 ruling asks for before
//! a private declaration the Rust engine replaced counts as done (spec 040 FR33): its C symbol
//! (`Name.mangle "l_"`) is searched in Lean's own compiled C (the stage1 build's `lib/temp`), in
//! Mathlib's and its dependencies' compiled C (`.lake/build/ir` of every package), and in slean's
//! hand-written Rust (generated `src/gen/` files are the generator's own forwards, not uses).
//! References from the declaration's own parts (`l_X___boxed`, `l_X___closed_N`, `l_X___lam_N`,
//! its definition and declarations) don't count. Prints each name's references; exits non-zero
//! when one has any.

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
    let root = crate::util::repo_root();
    let value = |flag: &str| {
        args.iter()
            .position(|a| a == flag)
            .and_then(|i| args.get(i + 1))
            .map(PathBuf::from)
    };
    let lean_c = value("--lean-c")
        .unwrap_or_else(|| root.join("target/lean4/build/release/stage1/lib/temp"));
    let mathlib = value("--mathlib")
        .unwrap_or_else(|| crate::oracle::work_dir(None).join("lean-bench/mathlib/.lake/packages"));
    let names: Vec<String> = args
        .iter()
        .enumerate()
        .filter(|(i, a)| {
            !a.starts_with("--")
                && !(*i > 0
                    && matches!(args[i - 1].as_str(), "--lean-c" | "--mathlib" | "--module"))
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
    if let Some(m) = &module {
        // --all: also every source declaration with compiled code (Lean sources from --lean-src,
        // default target/lean4/src).
        let src = value("--lean-src").unwrap_or_else(|| root.join("target/lean4/src"));
        let all = args.iter().any(|a| a == "--all");
        return run_module(&root, &lean_c, &mathlib, m, all.then_some(src.as_path()));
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
    if let Some(p) = f.find("___at___") {
        let b = f[p + "___at___".len()..].trim_start_matches("00");
        let end = b.find("_spec").unwrap_or(b.len());
        out.push(format!("l_{}", &b[..end]));
    }
    out
}

/// The C symbols of every On entry in the crates' ports.txt files.
fn on_symbols(root: &Path) -> std::collections::HashSet<String> {
    let mut out = std::collections::HashSet::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(d.path().join("ports.txt")) else {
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
    let o = owner_symbols(func);
    o.last().cloned().unwrap_or_default()
}

/// spec 040 FR33 (the coordinator's Dec 10 17:52 rule): the declarations of a module's compiled C
/// whose code is live: referenced from outside the module (`outside`) or run at startup (an
/// `initFn`), and everything their code references in the module, never through an On (ported)
/// declaration, whose compiled body slean replaces.
pub fn module_live(
    text: &str,
    outside: &std::collections::HashMap<String, String>,
    on: &std::collections::HashSet<String>,
) -> std::collections::HashMap<String, String> {
    use std::collections::{HashMap, HashSet};
    // Functions: name and the l_ symbols its body names.
    let mut funcs: Vec<(String, Vec<String>)> = vec![];
    let mut current: Option<(String, Vec<String>)> = None;
    for l in text.lines() {
        let top = !l.starts_with(' ') && !l.starts_with('\t');
        if top && l.trim_end().ends_with('{') && current.is_none() {
            if let Some(i) = l.find("l_") {
                let rest = &l[i..];
                let end = rest.find('(').unwrap_or(rest.len());
                let name = rest[..end].to_string();
                let name = if l[..i].ends_with("_init_") {
                    format!("_init_{name}")
                } else {
                    name
                };
                current = Some((name, vec![]));
                continue;
            }
        }
        if top && l.starts_with('}') {
            if let Some(c) = current.take() {
                funcs.push(c);
            }
            continue;
        }
        if let Some((_, refs)) = current.as_mut() {
            refs.extend(l_tokens(l).map(str::to_string));
        }
    }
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
) -> Result<(), String> {
    use std::collections::HashSet;
    let file = lean_c.join(module.replace('.', "/") + ".c");
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    let decls: HashSet<String> = text
        .lines()
        .filter(|l| !l.starts_with(' ') && l.trim_end().ends_with('{'))
        .filter_map(|l| {
            let i = l.find("l_")?;
            let rest = &l[i..];
            Some(code_owner(&rest[..rest.find('(').unwrap_or(rest.len())]))
        })
        .collect();
    let mut files = vec![];
    c_files(lean_c, &mut files);
    if let Ok(rd) = std::fs::read_dir(mathlib) {
        for e in rd.flatten() {
            c_files(&e.path().join(".lake/build/ir"), &mut files);
        }
    }
    let on = on_symbols(root);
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
        let mut current = String::from("<top level>");
        for l in t.lines() {
            if !l.starts_with(' ')
                && !l.starts_with('\t')
                && l.trim_end().ends_with('{')
                && let Some(i) = l.find("l_")
            {
                let rest = &l[i..];
                current = rest[..rest.find('(').unwrap_or(rest.len())].to_string();
            }
            for tok in l_tokens(l) {
                let o = code_owner(tok);
                if decls.contains(&o) && !on.contains(&code_owner(&current)) && current != tok {
                    outside
                        .entry(o)
                        .or_insert_with(|| format!("{} ({current})", f.display()));
                }
            }
        }
    }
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
            if t.contains(&format!("\"{n}\"")) {
                rust_named.insert(n.clone());
            }
        }
    }
    let live = module_live(&text, &outside, &on);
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
    let mut unreferenced = 0;
    for n in &judged {
        let sym = c_symbol(n);
        let o = code_owner(&sym);
        if rust_named.contains(n) {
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
        }
    }
    println!(
        "refscan --module {module}: {unreferenced} of {} name(s) unreferenced",
        judged.len()
    );
    Ok(())
}
