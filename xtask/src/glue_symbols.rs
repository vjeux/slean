//! The Lean symbols slean's Rust names: the C symbols Rust code names (for the constants
//! generator).

use std::collections::BTreeSet;
use std::path::Path;

/// The C symbols Rust code names (`import!`'s `= "l_x"`, generated constants' imports and globals,
/// an `extern "C"` declaration or a call).
pub(crate) fn rust_referenced_symbols(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut stack = crate::util::crate_roots(&root);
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
            symbols_named_in(&text, &mut out);
        }
    }
    out
}

/// Adds the `l_` symbols `text` names: quoted, or unquoted as an `extern "C" { fn l_x(...); }`
/// declaration or a call `l_x(...)`.
pub(crate) fn symbols_named_in(text: &str, out: &mut BTreeSet<String>) {
    for line in text.lines() {
        let mut rest = line;
        while let Some(i) = rest.find("\"l_") {
            let tail = &rest[i + 1..];
            let end = tail
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .unwrap_or(tail.len());
            out.insert(tail[..end].to_string());
            rest = &tail[end..];
        }
        let b = line.as_bytes();
        let mut k = 0;
        while let Some(i) = line[k..].find("l_") {
            let at = k + i;
            let boundary = at == 0
                || !(b[at - 1].is_ascii_alphanumeric() || b[at - 1] == b'_' || b[at - 1] == b'"');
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

#[cfg(test)]
mod tests {
    /// spec 002 FR29: only the symbols Rust code names count: quoted (`import!`, `pap`), declared
    /// or called; a name in a comment's prose, or an identifier containing `l_`, does not.
    #[test]
    fn only_rust_s_named_symbols_count() {
        let mut out = std::collections::BTreeSet::new();
        super::symbols_named_in(
            "    fn f(a: O) -> O = \"l_used\";\n    unsafe extern \"C\" { fn l_decl(x: O) -> O; }\n    let all_x = 1; // l_prose\n",
            &mut out,
        );
        super::symbols_named_in("pap fn p() -> Closure = \"l_pap\" / 2;", &mut out);
        assert_eq!(
            out.into_iter().collect::<Vec<_>>(),
            vec![
                "l_decl".to_string(),
                "l_pap".to_string(),
                "l_used".to_string()
            ]
        );
    }
}
