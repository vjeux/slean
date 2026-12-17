//! The Lean symbols slean's Rust names and provides: the C symbols Rust code names (for the
//! constants generator), the generated exports' module blocks and their builtin registrations (for
//! the registration attributes), and what the glue defines (for `ports-check`).

use std::collections::BTreeSet;
use std::path::Path;

/// The C symbols Rust code names (`import!`'s `= "l_x"`, generated constants' imports and globals,
/// lean-calls), outside the export glue's own forwarder, alias and global lists.
pub(crate) fn rust_referenced_symbols(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut stack = vec![root.join("crates")];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                if p.file_name().is_some_and(|n| n != "target" && n != "tests") {
                    stack.push(p);
                }
                continue;
            }
            if p.extension().is_none_or(|x| x != "rs") {
                continue;
            }
            let text = std::fs::read_to_string(&p).unwrap_or_default();
            let glue = p.ends_with("gen/exports.rs");
            symbols_named_in(&text, glue, &mut out);
        }
    }
    out
}

/// Adds the quoted `l_` symbols `text` names; in export glue, not those of its `forward [...]`,
/// `aliases [...]` and `globals [...]` lists (which name what the original provides).
fn symbols_named_in(text: &str, glue: bool, out: &mut BTreeSet<String>) {
    let mut in_forward = false;
    for line in text.lines() {
        let t = line.trim();
        if glue {
            if t == "forward [" {
                in_forward = true;
                continue;
            }
            if in_forward {
                if t.starts_with("];") || t == "]" {
                    in_forward = false;
                }
                continue;
            }
            if t.starts_with("aliases [") || t.starts_with("globals [") {
                continue;
            }
        }
        let mut rest = line;
        while let Some(i) = rest.find("\"l_") {
            let tail = &rest[i + 1..];
            let end = tail
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .unwrap_or(tail.len());
            out.insert(tail[..end].to_string());
            rest = &tail[end..];
        }
        // Hand-written Rust also names a symbol unquoted: an `extern "C" { fn l_x(...); }`
        // declaration, or a call `l_x(...)`.
        if !glue {
            let b = line.as_bytes();
            let mut k = 0;
            while let Some(i) = line[k..].find("l_") {
                let at = k + i;
                let boundary = at == 0
                    || !(b[at - 1].is_ascii_alphanumeric()
                        || b[at - 1] == b'_'
                        || b[at - 1] == b'"');
                let tail = &line[at..];
                let end = tail
                    .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .unwrap_or(tail.len());
                if boundary && end > 2 && tail[end..].starts_with('(') {
                    out.insert(tail[..end].to_string());
                }
                k = at + end.max(2);
            }
        }
    }
}

/// One `lean_obj::export!` block of a crate's generated exports: its module and its builtin
/// registrations.
#[derive(Default, Debug)]
pub(crate) struct GlueModule {
    pub(crate) module: String,
    /// The `builtin <fn> "<decl>" <Kind>` registrations of its init steps: (fn, decl, kind). Each
    /// resolves through `lean_obj::builtin::find(module, decl, kind)` first, by name only when no
    /// registry entry exists.
    pub(crate) builtins: Vec<(String, String, String)>,
}

/// The module blocks of one crate's generated exports (`text`).
pub(crate) fn glue_modules_of(text: &str) -> Vec<GlueModule> {
    let mut out = vec![];
    let mut cur: Option<GlueModule> = None;
    for line in text.lines() {
        let t = line.trim_start();
        if let Some(rest) = t.strip_prefix("module ")
            && let Some((_, m)) = rest.split_once(" = \"")
        {
            out.extend(cur.take());
            cur = Some(GlueModule {
                module: m.trim_end_matches("\";").to_string(),
                ..Default::default()
            });
        } else if let Some(g) = cur.as_mut()
            && t.starts_with("init_steps ")
        {
            // `builtin <fn> "<decl>" <Kind>` registrations resolve through the builtin registry
            // first and by name only without an entry (elaborator core, Dec 12).
            for part in t.split("builtin ").skip(1) {
                let mut w = part.splitn(2, ' ');
                let sym = w.next().unwrap_or("").to_string();
                let rest = w.next().unwrap_or("");
                if let Some((_, r)) = rest.split_once('"')
                    && let Some((decl, r)) = r.split_once('"')
                {
                    let kind: String = r
                        .trim_start()
                        .chars()
                        .take_while(|c| c.is_ascii_alphanumeric())
                        .collect();
                    if !sym.is_empty() && !kind.is_empty() {
                        g.builtins.push((sym, decl.to_string(), kind));
                    }
                }
            }
        }
    }
    out.extend(cur);
    out
}

/// The function symbols the generated exports define (`fn l_…(` in their port blocks).
pub(crate) fn glue_functions(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for dir in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(dir.path().join("src/gen/exports.rs")) else {
            continue;
        };
        out.extend(glue_functions_of(&text));
    }
    out
}

/// The Lean symbols one exports file's port blocks define.
fn glue_functions_of(text: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    // `extern_boxed [l_X___boxed = lean_c(…) -> …; …]` (spec 016 FR35): an extern's boxed form
    // built in Rust over its C symbol (compiler-ir, Dec 12).
    let mut in_extern_boxed = false;
    {
        for line in text.lines() {
            let t = line.trim_start();
            let body = if let Some(r) = t.strip_prefix("extern_boxed [") {
                in_extern_boxed = !r.trim_end().ends_with("];");
                Some(r)
            } else if in_extern_boxed {
                if t.trim_end().ends_with("];") || t.starts_with(']') {
                    in_extern_boxed = false;
                }
                Some(t)
            } else {
                None
            };
            for entry in body.into_iter().flat_map(|b| b.split(';')) {
                if let Some((name, _)) = entry.split_once(" = ") {
                    let n = name.trim().trim_start_matches('[').trim();
                    if n.starts_with("l_") {
                        out.insert(n.to_string());
                    }
                }
            }
            if let Some(rest) = t.strip_prefix("fn ")
                && let Some((name, _)) = rest.split_once('(')
            {
                out.insert(name.to_string());
            }
            // A port block's `boxed X;` and `red_arg X(…) [boxed Y];`: export! defines the boxed
            // wrapper and the `_redArg` form over the port (compiler-ir, Dec 12: 520 of 536
            // "missing" aux symbols were these). Forward entries never start with these words.
            if let Some(rest) = t
                .strip_prefix("boxed ")
                .or_else(|| t.strip_prefix("red_arg "))
            {
                for name in rest
                    .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .filter(|n| n.starts_with("l_") || n.starts_with("lean_"))
                {
                    out.insert(name.to_string());
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    /// spec 002 FR29: only the symbols Rust code names count (a forwarder only originals call has no
    /// caller in an all-Rust binary).
    #[test]
    fn only_rust_s_named_symbols_count() {
        let mut out = std::collections::BTreeSet::new();
        super::symbols_named_in(
            "    forward [\n        l_fwd(O) -> O;\n    ];\n    aliases [l_al];\n    fn f(a: O) -> O = \"l_used\";\n",
            true,
            &mut out,
        );
        super::symbols_named_in("pap fn p() -> Closure = \"l_pap\" / 2;", false, &mut out);
        assert_eq!(
            out.into_iter().collect::<Vec<_>>(),
            vec!["l_pap".to_string(), "l_used".to_string()]
        );
    }
}

#[cfg(test)]
mod builtin_tests {
    /// spec 016 FR44: a module block's builtin registrations are read from its init steps, each
    /// with its declaration and kind (the registry decides); a block without init steps has none
    /// (positive control).
    #[test]
    fn builtin_registrations_are_read_from_init_steps() {
        let text = "export! {\n    module M = \"Lean.A\";\n    init_steps runtime [init l_Lean_A_initFn -> l_Lean_A_x, builtin l_Lean_A_reg_docString__1 \"Lean.A.f\" DocString] meta [];\n    module N = \"Lean.B\";\n    aliases [l_Lean_B_y];\n}\n";
        let g = super::glue_modules_of(text);
        let a = g.iter().find(|m| m.module == "Lean.A").unwrap();
        let b = g.iter().find(|m| m.module == "Lean.B").unwrap();
        assert_eq!(
            a.builtins,
            [(
                "l_Lean_A_reg_docString__1".to_string(),
                "Lean.A.f".to_string(),
                "DocString".to_string()
            )]
        );
        assert!(b.builtins.is_empty(), "{g:?}");
    }
}

/// The `l_…` / `initialize_…` identifiers a C file mentions.
fn references(text: &str) -> BTreeSet<String> {
    text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .filter(|t| t.starts_with("l_") || t.starts_with("initialize_"))
        .map(str::to_string)
        .collect()
}

/// What the all-Rust binary defines for Lean's symbols: port functions, glue globals and the
/// swapped modules' initializers.
pub(crate) fn rust_provided(root: &Path) -> BTreeSet<String> {
    let mut out = glue_functions(root);
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for dir in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(dir.path().join("src/gen/exports.rs")) else {
            continue;
        };
        for line in text.lines() {
            let t = line.trim();
            if t.starts_with("globals [")
                || t.starts_with("scalar_globals [")
                || t.starts_with("global ")
            {
                out.extend(references(t).into_iter().filter(|s| s.starts_with("l_")));
            }
            if let Some(rest) = t.strip_prefix("module ")
                && let Some((_, r)) = rest.split_once('"')
                && let Some((m, _)) = r.split_once('"')
            {
                out.insert(format!("initialize_{}", m.replace('.', "_")));
            }
        }
    }
    out
}

#[cfg(test)]
mod glue_function_tests {
    /// spec 004 FR20: a port block defines its `fn`, its `boxed` wrapper and its `red_arg` forms
    /// (with their own boxed wrappers); a `forward [...]` entry defines nothing (positive control).
    #[test]
    fn boxed_and_red_arg_forms_are_defined_by_the_glue() {
        let text = "export! {\n    module m = \"Lean.M\";\n    port \"Lean.M.f\" = crate::m::f {\n        fn l_Lean_M_f(x: O) -> O;\n        boxed l_Lean_M_f___boxed;\n        red_arg l_Lean_M_f___redArg(x0) [boxed l_Lean_M_f___redArg___boxed];\n    }\n    extern_boxed [\n        l_Lean_M_e___boxed = lean_c(l_Lean_M_e) -> O;\n    ];\n    forward [\n        l_Lean_M_g(O) -> O; // Lean.M.g def\n    ];\n}\n";
        let d = super::glue_functions_of(text);
        for s in [
            "l_Lean_M_f",
            "l_Lean_M_f___boxed",
            "l_Lean_M_f___redArg",
            "l_Lean_M_f___redArg___boxed",
            "l_Lean_M_e___boxed",
        ] {
            assert!(d.contains(s), "{s}: {d:?}");
        }
        assert!(!d.contains("l_Lean_M_g"), "{d:?}");
    }
}
