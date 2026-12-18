//! spec 016: an `import!` `pap` item over a function with a boxed form names that form.
//!
//! Lean applies a closure with owned arguments. A function with borrowed (`@&`) parameters has a
//! `___boxed` form that takes them owned and releases them after the call; its plain `l_X` form
//! only borrows them. A `pap` over the plain form of such a function therefore leaks one reference
//! to each borrowed argument per application. `hygieneInfoNoAntiquot` and `eoi` were built that
//! way, and every `(`, tuple and type ascription leaked its parser context, which holds the
//! environment it was parsed in: the language server kept every edited version alive (Dec 13,
//! `incremental/lsp-proof-edit`).
//!
//! The boxed forms are those of the ported functions whose `#[lean_export]` says `boxed`
//! (spec 016: abi-verify checks it against the IR).

use std::collections::BTreeSet;
use std::path::Path;

/// The functions with a boxed form: the C symbols of the attributed crates' `#[lean_export(..,
/// boxed)]` functions under `root` (`l_X` for `l_X___boxed`).
pub fn boxed_bases(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for e in crate::util::read_crate_dirs(root)
        .into_iter()
        .flatten()
        .flatten()
    {
        if !crate::lean_export::is_attributed(&e.path()) {
            continue;
        }
        if let Ok(src) = crate::lean_export::scan(&e.path()) {
            out.extend(
                src.exports()
                    .filter(|f| f.args().boxed)
                    .map(|f| f.args().symbol()),
            );
        }
    }
    out
}

/// The `pap fn` items of a source file that name the plain form of a function in `boxed`: (line,
/// symbol). An item may span lines up to its `;`.
pub fn unboxed_paps(src: &str, boxed: &BTreeSet<String>) -> Vec<(usize, String)> {
    let mut out = vec![];
    for (i, line) in src.lines().enumerate() {
        if !line.contains("pap fn ") {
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
    for r in crate::util::crate_roots(root) {
        rust_files(&r, &mut files);
    }
    files.sort();
    let boxed = boxed_bases(root);
    let mut out = vec![];
    for f in &files {
        let src = std::fs::read_to_string(f).unwrap_or_default();
        if !src.contains("pap fn ") {
            continue;
        }
        for (line, sym) in unboxed_paps(&src, &boxed) {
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

    /// spec 016: the check finds a `pap` over a plain form that has a boxed one, on one line or
    /// two, and passes one over the boxed form or over a function without one.
    #[test]
    fn a_pap_over_a_plain_form_with_a_boxed_one_is_found() {
        let root = std::env::temp_dir().join(format!("slean-pap-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        crate::lean_export::attributed_crate_for_test(
            &root.join("crates/c"),
            "#[lean_obj::lean_export(\"A.f\", boxed)]\npub fn f(x: &Obj) -> Obj { x.clone() }\n#[lean_obj::lean_export(\"A.h\")]\npub fn h(x: Obj) -> Obj { x }\n",
        );
        let boxed = boxed_bases(&root);
        let _ = std::fs::remove_dir_all(&root);
        assert_eq!(boxed, BTreeSet::from(["l_A_f".to_string()]));
        let src = "lean_obj::import! {\n    pap fn f_pap() -> Closure = \"l_A_f\" / 1;\n    pap fn g_pap() -> Closure = \"l_A_f___boxed\" / 1;\n    pap fn h_pap() -> Closure = \"l_A_h\" / 1;\n    pap fn long_pap() -> Closure =\n        \"l_A_f\" / 1;\n}\n";
        assert_eq!(
            unboxed_paps(src, &boxed),
            vec![(2, "l_A_f".to_string()), (5, "l_A_f".to_string())]
        );
    }

    /// spec 016: no `pap` item of the tree names the plain form of a function with a boxed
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
