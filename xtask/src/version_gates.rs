//! The `slean_version` gates of Rust source (spec 036 FR2): which `if_ge_4_m!`, `if_lt_4_m!` and
//! `if_else_ge_4_m!` blocks enclose a line, and whether a module and its parent modules compile for a
//! Lean minor version, for `port-drift` and `version-diff`.

use std::path::{Path, PathBuf};

/// The `slean_version` gates enclosing byte `pos` of `text`, innermost first: each unmatched `{`
/// before it, walking back, that opens an `if_ge_4_m!`/`if_lt_4_m!` block, or the first or `else`
/// block of an `if_else_ge_4_m!(…)`.
fn gates_at(text: &str, pos: usize) -> Vec<(bool, u32)> {
    let b = text.as_bytes();
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut i = pos;
    while i > 0 {
        i -= 1;
        match b[i] {
            b'}' => depth += 1,
            b'{' if depth > 0 => depth -= 1,
            b'{' => {
                let before = text[..i].trim_end();
                let before = before.strip_suffix('(').unwrap_or(before).trim_end();
                if let Some(g) = gate_macro(before) {
                    out.push(g);
                } else if let Some(rest) = before.strip_suffix("else") {
                    // `if_else_ge_4_m!({ … } else { … })`: the first block's `{` is before the
                    // `}` that ends it.
                    let rest = rest.trim_end();
                    if let Some(close) = rest.strip_suffix('}').map(str::len) {
                        if let Some(open) = matching_open(b, close) {
                            let head = text[..open].trim_end();
                            let head = head.strip_suffix('(').unwrap_or(head).trim_end();
                            if let Some((true, m)) =
                                gate_macro(head).filter(|_| head.contains("if_else_ge_4_"))
                            {
                                out.push((false, m));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// The gate a macro name ending `s` opens: `if_ge_4_m!` and `if_else_ge_4_m!` → `(true, m)`,
/// `if_lt_4_m!` → `(false, m)`.
fn gate_macro(s: &str) -> Option<(bool, u32)> {
    let s = s.strip_suffix('!')?;
    let tail_start = s.rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))? + 1;
    let word = &s[tail_start..];
    let (ge, minor) = if let Some(m) = word
        .strip_prefix("if_else_ge_4_")
        .or_else(|| word.strip_prefix("if_ge_4_"))
    {
        (true, m)
    } else {
        (false, word.strip_prefix("if_lt_4_")?)
    };
    Some((ge, minor.parse().ok()?))
}

/// The `{` matching the `}` at byte `close`.
fn matching_open(b: &[u8], close: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut i = close;
    loop {
        match b[i] {
            b'}' => depth += 1,
            b'{' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i = i.checked_sub(1)?;
    }
}

/// The `slean_version` gates in force at the start of each line of `text` (one forward pass: each
/// `{` that opens an `if_ge_4_m!`/`if_lt_4_m!` block, or the first or `else` block of an
/// `if_else_ge_4_m!(…)`, pushes its gate until its `}`).
pub(crate) fn line_gates(text: &str) -> Vec<Vec<(bool, u32)>> {
    let b = text.as_bytes();
    let mut stack: Vec<Option<(bool, u32)>> = Vec::new();
    let mut out = vec![Vec::new()];
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        // comments, string and char literals hold no braces of the code
        if c == b'/' && b.get(i + 1) == Some(&b'/') {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if c == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' {
                    i += 1;
                } else if b[i] == b'\n' {
                    out.push(stack.iter().flatten().copied().collect());
                }
                i += 1;
            }
            i += 1;
            continue;
        }
        if c == b'\'' {
            // `'x'` or `'\\x'` (a lifetime `'a` has no closing quote right after)
            let end = if b.get(i + 1) == Some(&b'\\') {
                i + 3
            } else {
                i + 2
            };
            if b.get(end) == Some(&b'\'') {
                i = end + 1;
                continue;
            }
        }
        match c {
            b'{' => {
                let before = text[..i].trim_end();
                let before = before.strip_suffix('(').unwrap_or(before).trim_end();
                let gate = gate_macro(before).or_else(|| {
                    let rest = before.strip_suffix("else")?.trim_end();
                    let close = rest.strip_suffix('}').map(str::len)?;
                    let open = matching_open(b, close)?;
                    let head = text[..open].trim_end();
                    let head = head.strip_suffix('(').unwrap_or(head).trim_end();
                    match gate_macro(head).filter(|_| head.contains("if_else_ge_4_")) {
                        Some((true, m)) => Some((false, m)),
                        _ => None,
                    }
                });
                stack.push(gate);
            }
            b'}' => {
                stack.pop();
            }
            b'\n' => out.push(stack.iter().flatten().copied().collect()),
            _ => {}
        }
        i += 1;
    }
    out
}

/// Whether code under `gates` is compiled for Lean 4.`minor`.
/// The `slean_version` gates around the `mod` declarations that bring `file` into its crate, from
/// its own up to the crate root (`src/a/b.rs` is `mod b;` in `src/a.rs` or `src/a/mod.rs`,
/// `src/a.rs` is `mod a;` in `src/lib.rs` or `src/main.rs`): a module left out of a version's
/// build (`if_lt_4_37! { pub mod grind; }`) imports nothing there. A module declared through a
/// `#[path]` is not followed.
pub(crate) fn module_gates(file: &Path, src: &Path) -> Vec<(bool, u32)> {
    let mut gates = Vec::new();
    let mut cur = file.to_path_buf();
    loop {
        let Ok(rel) = cur.strip_prefix(src) else {
            break;
        };
        let stem = cur.file_stem().map(|s| s.to_string_lossy().into_owned());
        let Some(stem) = stem else { break };
        let dir = cur.parent().map(Path::to_path_buf).unwrap_or_default();
        if rel.components().count() == 1 && (stem == "lib" || stem == "main") {
            break;
        }
        // The module's name and the files that may declare it.
        let (name, parents) = if stem == "mod" {
            let Some(name) = dir.file_name().map(|s| s.to_string_lossy().into_owned()) else {
                break;
            };
            let up = dir.parent().map(Path::to_path_buf).unwrap_or_default();
            (name, parent_files(&up, src))
        } else {
            (stem, parent_files(&dir, src))
        };
        let Some((parent, text)) = parents
            .into_iter()
            .find_map(|p| std::fs::read_to_string(&p).ok().map(|t| (p, t)))
        else {
            break;
        };
        if let Some(pos) = mod_decl(&text, &name) {
            gates.extend(gates_at(&text, pos));
        }
        cur = parent;
    }
    gates
}

/// The files that may declare the modules of directory `dir`: `src/lib.rs` and `src/main.rs` for
/// `src` itself, else `dir.rs` and `dir/mod.rs`.
fn parent_files(dir: &Path, src: &Path) -> Vec<PathBuf> {
    if dir == src {
        vec![src.join("lib.rs"), src.join("main.rs")]
    } else {
        vec![dir.with_extension("rs"), dir.join("mod.rs")]
    }
}

/// The byte position of `mod name;` in `text` (`pub mod`, `pub(crate) mod` …), if any.
fn mod_decl(text: &str, name: &str) -> Option<usize> {
    let mut from = 0;
    while let Some(off) = text[from..].find("mod ") {
        let at = from + off;
        from = at + 4;
        let word_start = at == 0
            || !text.as_bytes()[at - 1].is_ascii_alphanumeric() && text.as_bytes()[at - 1] != b'_';
        if !word_start {
            continue;
        }
        let rest = text[at + 4..].trim_start();
        if let Some(after) = rest.strip_prefix(name)
            && after.trim_start().starts_with(';')
        {
            return Some(at);
        }
    }
    None
}

pub(crate) fn compiled_for(gates: &[(bool, u32)], minor: u32) -> bool {
    gates
        .iter()
        .all(|&(ge, m)| if ge { minor >= m } else { minor < m })
}

#[cfg(test)]
mod module_gate_tests {
    use super::*;

    /// spec 036 FR2: a module left out of a version's build (`if_lt_4_37! { pub mod held; }`)
    /// gates every file under it, nested modules and `mod.rs` layouts included.
    #[test]
    fn module_gates_are_found() {
        let dir = std::env::temp_dir().join(format!("import-drift-mods-{}", std::process::id()));
        let src = dir.join("src");
        let write = |p: &str, t: &str| {
            let p = src.join(p);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, t).unwrap();
        };
        write(
            "lib.rs",
            "slean_version::if_lt_4_37! {\n    pub mod held;\n}\npub mod kept;\nslean_version::if_ge_4_37! { mod newer; }\n",
        );
        write("held/mod.rs", "pub mod inner;\n");
        write("held/inner.rs", "");
        write("kept.rs", "pub(crate) mod deep;\n");
        write("kept/deep.rs", "");
        write("newer.rs", "");
        assert_eq!(
            module_gates(&src.join("held/inner.rs"), &src),
            vec![(false, 37)]
        );
        assert_eq!(
            module_gates(&src.join("held/mod.rs"), &src),
            vec![(false, 37)]
        );
        assert_eq!(module_gates(&src.join("kept/deep.rs"), &src), vec![]);
        assert_eq!(module_gates(&src.join("newer.rs"), &src), vec![(true, 37)]);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

#[cfg(test)]
mod line_gate_tests {
    use super::*;

    /// spec 036 FR2: the gates in force on each line, in one forward pass that skips braces in
    /// comments, strings and char literals.
    #[test]
    fn line_gates_follow_blocks() {
        let text = "fn a() {}\nslean_version::if_lt_4_37! {\n    fn held() { let s = \"{\"; let c = '{'; } // {\n}\nfn b<'a>(x: &'a str) {\n    let v = slean_version::if_else_ge_4_37!({\n        new()\n    } else {\n        old()\n    });\n}\n";
        let g = line_gates(text);
        assert_eq!(g[0], vec![]);
        assert_eq!(g[2], vec![(false, 37)], "inside if_lt_4_37");
        assert_eq!(g[3], vec![(false, 37)], "its closing line starts inside");
        assert_eq!(
            g[4],
            vec![],
            "braces in strings, chars and comments are skipped"
        );
        assert_eq!(g[6], vec![(true, 37)], "the first block of if_else_ge_4_37");
        assert_eq!(g[8], vec![(false, 37)], "its else block");
        assert_eq!(g[10], vec![]);
    }
}
