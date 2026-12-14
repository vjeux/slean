//! spec 016 FR57: an `import!` `pap` item over a function with a boxed form names that form.
//!
//! Lean applies a closure with owned arguments. A function with borrowed (`@&`) parameters has a
//! `___boxed` form that takes them owned and releases them after the call; its plain `l_X` form
//! only borrows them. A `pap` over the plain form of such a function therefore leaks one reference
//! to each borrowed argument per application. `hygieneInfoNoAntiquot` and `eoi` were built that
//! way, and every `(`, tuple and type ascription leaked its parser context, which holds the
//! environment it was parsed in: the language server kept every edited version alive (Dec 13,
//! `incremental/lsp-proof-edit`).
//!
//! The boxed forms are the `boxed l_X___boxed;` lines of the generated exports.

use std::collections::BTreeSet;
use std::path::Path;

/// The functions with a boxed form, from a generated exports file: `boxed l_X___boxed;` gives
/// `l_X`.
pub fn boxed_bases(exports: &str) -> BTreeSet<String> {
    exports
        .lines()
        .filter_map(|l| l.trim().strip_prefix("boxed "))
        .filter_map(|l| l.trim_end_matches(';').strip_suffix("___boxed"))
        .map(str::to_string)
        .collect()
}

/// The minor version a line's `if_ge_4_<minor>!` gate opens, if any: the block it opens compiles
/// only on that Lean version and later.
fn gate_minor(line: &str) -> Option<usize> {
    let rest = &line[line.find("if_ge_4_")? + "if_ge_4_".len()..];
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    if !rest[digits.len()..].starts_with('!') {
        return None;
    }
    digits.parse().ok()
}

/// The `pap fn` items of a source file that name the plain form of a function in `boxed`: (line,
/// symbol). An item may span lines up to its `;`. Items inside an `if_ge_4_<minor>!` block for a
/// newer Lean than `default_minor` (the version whose generated exports give `boxed`) name that
/// version's symbols, whose boxed forms differ (v4.37's `realizeConst._lam_4` is v4.36's `_lam_6`
/// and has no boxed form), so they are not judged against `boxed`.
pub fn unboxed_paps(
    src: &str,
    boxed: &BTreeSet<String>,
    default_minor: usize,
) -> Vec<(usize, String)> {
    let mut out = vec![];
    let mut depth: i64 = 0;
    // The brace depth outside the innermost newer-version block being skipped.
    let mut skip_outside: Option<i64> = None;
    for (i, line) in src.lines().enumerate() {
        if skip_outside.is_none() && gate_minor(line).is_some_and(|m| m > default_minor) {
            skip_outside = Some(depth);
        }
        let opens = line.matches('{').count() as i64;
        let closes = line.matches('}').count() as i64;
        let skipping = skip_outside.is_some();
        depth += opens - closes;
        if let Some(d) = skip_outside
            && depth <= d
            && (opens > 0 || closes > 0)
        {
            skip_outside = None;
        }
        if skipping || !line.contains("pap fn ") {
            continue;
        }
        let item: String = src.lines().skip(i).take(4).collect::<Vec<_>>().join(" ");
        let item = item.split(';').next().unwrap_or("");
        let Some((_, rhs)) = item.rsplit_once('=') else {
            continue;
        };
        let Some(rhs) = rhs.trim_start().strip_prefix('"') else {
            continue;
        };
        let Some((sym, _)) = rhs.split_once('"') else {
            continue;
        };
        if boxed.contains(sym) {
            out.push((i + 1, sym.to_string()));
        }
    }
    out
}

fn rust_files(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            if p.file_name().is_some_and(|n| n != "target") {
                rust_files(&p, out);
            }
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

/// Every `pap` item under `crates/` naming a plain form that has a boxed one: `path:line: symbol`.
pub fn tree_violations(root: &Path) -> Vec<String> {
    let mut files = vec![];
    rust_files(&root.join("crates"), &mut files);
    files.sort();
    let mut boxed = BTreeSet::new();
    for f in &files {
        if f.ends_with("gen/exports.rs") {
            boxed.extend(boxed_bases(&std::fs::read_to_string(f).unwrap_or_default()));
        }
    }
    let mut out = vec![];
    for f in &files {
        let src = std::fs::read_to_string(f).unwrap_or_default();
        if !src.contains("pap fn ") {
            continue;
        }
        for (line, sym) in unboxed_paps(&src, &boxed, slean_version::TARGET.minor()) {
            let rel = f.strip_prefix(root).unwrap_or(f);
            out.push(format!(
                "{}:{line}: {sym} (use {sym}___boxed)",
                rel.display()
            ));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR57: the check finds a `pap` over a plain form that has a boxed one, on one line or
    /// two, and passes one over the boxed form or over a function without one.
    #[test]
    fn a_pap_over_a_plain_form_with_a_boxed_one_is_found() {
        let boxed = boxed_bases(
            "    port \"A.f\" = crate::f {\n        fn l_A_f(x0: &Obj) -> Obj;\n        boxed l_A_f___boxed;\n    }\n",
        );
        assert_eq!(boxed, BTreeSet::from(["l_A_f".to_string()]));
        let src = "lean_obj::import! {\n    pap fn f_pap() -> Closure = \"l_A_f\" / 1;\n    pap fn g_pap() -> Closure = \"l_A_f___boxed\" / 1;\n    pap fn h_pap() -> Closure = \"l_A_h\" / 1;\n    pap fn long_pap() -> Closure =\n        \"l_A_f\" / 1;\n}\n";
        assert_eq!(
            unboxed_paps(src, &boxed, 36),
            vec![(2, "l_A_f".to_string()), (5, "l_A_f".to_string())]
        );
    }

    /// spec 016 FR57 with spec 036 FR2: a `pap` inside an `if_ge_4_<minor>!` block for a newer Lean
    /// names that version's symbol, so it is not judged by the default version's boxed forms
    /// (v4.37's `realizeConst._lam_4` has none, v4.36's does); one in a block for the default
    /// version or older, or after the newer block closes, still is.
    #[test]
    fn a_pap_gated_to_a_newer_lean_is_not_judged_by_the_default_boxed_forms() {
        let boxed = BTreeSet::from(["l_A_f".to_string()]);
        let src = "slean_version::if_ge_4_37! {\n    lean_obj::import! {\n        pap fn f37_pap(x: Obj) -> Closure = \"l_A_f\" / 2;\n    }\n}\nslean_version::if_ge_4_36! {\n    lean_obj::import! {\n        pap fn f36_pap() -> Closure = \"l_A_f\" / 1;\n    }\n}\nlean_obj::import! {\n    pap fn f_pap() -> Closure =\n        \"l_A_f\" / 1;\n}\nslean_version::if_ge_4_37! { lean_obj::import! { pap fn g_pap() -> Closure = \"l_A_f\" / 1; } }\n";
        assert_eq!(
            unboxed_paps(src, &boxed, 36),
            vec![(8, "l_A_f".to_string()), (12, "l_A_f".to_string())]
        );
        // Built for v4.37, the v4.37 block is the default's and is judged.
        assert_eq!(unboxed_paps(src, &boxed, 37).len(), 4);
        assert_eq!(gate_minor("slean_version::if_ge_4_37! {"), Some(37));
        assert_eq!(gate_minor("if_ge_4_3x! {"), None);
        assert_eq!(gate_minor("let x = 1;"), None);
    }

    /// spec 016 FR57: no `pap` item of the tree names the plain form of a function with a boxed
    /// form.
    #[test]
    fn no_pap_of_the_tree_names_a_plain_form_with_a_boxed_one() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let v = tree_violations(root);
        assert!(
            v.is_empty(),
            "paps over a plain form with a boxed one:\n{}",
            v.join("\n")
        );
    }
}
