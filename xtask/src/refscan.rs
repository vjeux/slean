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
    let names: Vec<&String> = args
        .iter()
        .enumerate()
        .filter(|(i, a)| {
            !a.starts_with("--")
                && !(*i > 0 && matches!(args[i - 1].as_str(), "--lean-c" | "--mathlib"))
        })
        .map(|(_, a)| a)
        .collect();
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
    let mut refs: Vec<Vec<String>> = vec![vec![]; syms.len()];
    for f in &files {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        for (i, (_, sym)) in syms.iter().enumerate() {
            if text.contains(sym.as_str()) {
                for func in references_in_c(&text, sym) {
                    refs[i].push(format!("{} ({func})", f.display()));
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
                refs[i].push(format!("{}", f.display()));
            }
        }
    }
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
