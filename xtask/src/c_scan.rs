//! Finds function definitions in Lean's C and C++ sources (`src/runtime`, `src/kernel`,
//! `src/library`, `src/util`, `src/initialize`, `src/include/lean`): an identifier followed by a
//! balanced parameter list and then `{` (after optional `const`/`noexcept`/`override`), with a
//! type or `*`/`&` before it rather than an operator, so calls are not mistaken for definitions.

use std::collections::BTreeMap;

#[derive(Clone, Debug)]
pub struct CDef {
    /// Path relative to the scanned root, e.g. `src/kernel/instantiate.cpp`.
    pub file: String,
    pub line: usize,
    /// `static inline` (header-only) definition.
    pub inline: bool,
}

/// Blanks out comments, string and character literals (keeping newlines) so the
/// definition finder only sees code.
pub fn strip_comments(src: &str) -> String {
    let b = src.as_bytes();
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            while i < b.len() && b[i] != b'\n' {
                out.push(b' ');
                i += 1;
            }
        } else if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
            out.extend_from_slice(b"  ");
            i += 2;
            while i < b.len() && !(b[i] == b'*' && i + 1 < b.len() && b[i + 1] == b'/') {
                out.push(if b[i] == b'\n' { b'\n' } else { b' ' });
                i += 1;
            }
            out.extend_from_slice(b"  ");
            i = (i + 2).min(b.len());
        } else if b[i] == b'"' || b[i] == b'\'' {
            let q = b[i];
            out.push(q);
            i += 1;
            while i < b.len() && b[i] != q {
                if b[i] == b'\\' && i + 1 < b.len() {
                    out.extend_from_slice(b"  ");
                    i += 2;
                    continue;
                }
                out.push(if b[i] == b'\n' { b'\n' } else { b' ' });
                i += 1;
            }
            if i < b.len() {
                out.push(q);
                i += 1;
            }
        } else {
            out.push(b[i]);
            i += 1;
        }
    }
    String::from_utf8(out).unwrap_or_default()
}

fn is_ident_byte(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}

/// Returns every function definition in a C/C++ file: name -> definitions.
pub fn scan_definitions(file: &str, src: &str) -> Vec<(String, CDef)> {
    let code = strip_comments(src);
    let b = code.as_bytes();
    let mut out = Vec::new();
    let mut line_starts = vec![0usize];
    for (i, &c) in b.iter().enumerate() {
        if c == b'\n' {
            line_starts.push(i + 1);
        }
    }
    let line_of = |pos: usize| line_starts.partition_point(|&s| s <= pos);
    let mut i = 0;
    while i < b.len() {
        if !is_ident_byte(b[i]) || (i > 0 && is_ident_byte(b[i - 1])) {
            i += 1;
            continue;
        }
        let start = i;
        while i < b.len() && is_ident_byte(b[i]) {
            i += 1;
        }
        let name = &code[start..i];
        if name.as_bytes()[0].is_ascii_digit() {
            continue;
        }
        // Next non-space must be `(`.
        let mut j = i;
        while j < b.len() && (b[j] == b' ' || b[j] == b'\t' || b[j] == b'\n' || b[j] == b'\r') {
            j += 1;
        }
        if j >= b.len() || b[j] != b'(' {
            continue;
        }
        // Previous non-space must end a type: an identifier, `*`, `&` or `>`; and the name must
        // not be a keyword or a call through `.`/`->`/`::` member access of an expression.
        let mut k = start;
        while k > 0
            && (b[k - 1] == b' ' || b[k - 1] == b'\t' || b[k - 1] == b'\n' || b[k - 1] == b'\r')
        {
            k -= 1;
        }
        if k == 0 {
            continue;
        }
        let prev = b[k - 1];
        if !(is_ident_byte(prev) || prev == b'*' || prev == b'&' || prev == b'>') {
            continue;
        }
        // The word before must not be `return`, `else`, `new`, ... (a call expression).
        if is_ident_byte(prev) {
            let mut w = k;
            while w > 0 && is_ident_byte(b[w - 1]) {
                w -= 1;
            }
            let word = &code[w..k];
            if matches!(
                word,
                "return"
                    | "else"
                    | "new"
                    | "delete"
                    | "throw"
                    | "case"
                    | "goto"
                    | "sizeof"
                    | "typedef"
            ) {
                continue;
            }
        }
        if matches!(
            name,
            "if" | "while" | "for" | "switch" | "return" | "sizeof" | "catch" | "defined"
        ) {
            continue;
        }
        // Balanced parameter list.
        let mut depth = 0i32;
        let mut p = j;
        while p < b.len() {
            match b[p] {
                b'(' => depth += 1,
                b')' => {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                _ => {}
            }
            p += 1;
        }
        if p >= b.len() {
            continue;
        }
        // After `)`: optional qualifiers, then `{`.
        let mut q = p + 1;
        loop {
            while q < b.len() && (b[q] as char).is_ascii_whitespace() {
                q += 1;
            }
            let rest = &code[q..];
            let mut advanced = false;
            for kw in ["const", "noexcept", "override", "final", "LEAN_NOEXCEPT"] {
                if rest.starts_with(kw)
                    && !rest
                        .as_bytes()
                        .get(kw.len())
                        .is_some_and(|&c| is_ident_byte(c))
                {
                    q += kw.len();
                    advanced = true;
                }
            }
            if !advanced {
                break;
            }
        }
        if q < b.len() && b[q] == b'{' {
            // `static inline` within the 200 bytes before the name, on the same statement.
            let stmt_start = code[..start]
                .rfind([';', '}', '{', '#'])
                .map(|s| s + 1)
                .unwrap_or(0);
            let prefix = &code[stmt_start..start];
            let inline = prefix.contains("inline");
            out.push((
                name.to_string(),
                CDef {
                    file: file.to_string(),
                    line: line_of(start),
                    inline,
                },
            ));
        }
        i = p + 1;
    }
    out
}

/// Scans all C/C++ sources under `root` (a Lean checkout's `src`); keys are function names.
pub fn scan_tree(lean_src: &std::path::Path) -> BTreeMap<String, Vec<CDef>> {
    let mut map: BTreeMap<String, Vec<CDef>> = BTreeMap::new();
    let dirs = [
        "runtime",
        "kernel",
        "library",
        "util",
        "initialize",
        "include/lean",
        "shell",
    ];
    let mut files = Vec::new();
    for d in dirs {
        crate::util::walk(&lean_src.join(d), &mut files);
    }
    files.sort();
    for f in files {
        let ext = f.extension().and_then(|e| e.to_str()).unwrap_or("");
        if !matches!(ext, "c" | "cpp" | "h") {
            continue;
        }
        let Ok(src) = std::fs::read_to_string(&f) else {
            continue;
        };
        let rel = format!("src/{}", f.strip_prefix(lean_src).unwrap().display());
        for (name, def) in scan_definitions(&rel, &src) {
            map.entry(name).or_default().push(def);
        }
    }
    map
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_definitions_not_calls() {
        let src = r#"
// lean_fake(int x) { in a comment }
extern "C" LEAN_EXPORT obj_res lean_expr_instantiate(b_obj_arg e, b_obj_arg subst) {
    return lean_other(e);
}
static inline lean_object * lean_box(size_t n) { return (lean_object*)(n << 1 | 1); }
expr instantiate(expr const & a, unsigned n, expr const * s) const {
    if (foo(a)) return instantiate(a, 0, s);
}
void decl_only(int);
"#;
        let defs = scan_definitions("x.cpp", src);
        let names: Vec<_> = defs
            .iter()
            .map(|(n, d)| (n.as_str(), d.line, d.inline))
            .collect();
        assert_eq!(
            names,
            [
                ("lean_expr_instantiate", 3, false),
                ("lean_box", 6, true),
                ("instantiate", 7, false)
            ]
        );
    }
}
