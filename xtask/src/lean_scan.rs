//! A small scanner for Lean 4 source files. It finds `@[extern ...]` and `@[export ...]`
//! attributes, `attribute [...] names` commands, and the declarations they apply to, tracking
//! `namespace`/`section`/`mutual` blocks so names come out fully qualified.
//!
//! It is not a Lean parser: it tokenizes (comments, doc comments, strings, raw strings,
//! characters, identifiers with `«»`, numbers, symbols) and pattern-matches commands, which
//! is enough for Lean's own sources, where commands start at the beginning of a line.

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Ident(String),
    Str(String),
    Num,
    Doc(String),
    Sym(String),
}

#[derive(Clone, Debug)]
pub struct Token {
    pub tok: Tok,
    pub line: usize,
    pub start: usize,
    pub end: usize,
    /// First token on its line.
    pub line_start: bool,
}

/// One `@[extern]` entry, see `Lean.ExternEntry` in `src/Lean/Compiler/ExternAttr.lean`.
#[derive(Clone, Debug, PartialEq)]
pub enum ExternEntry {
    /// `@[extern]`: implemented with the mangled Lean name.
    Adhoc,
    /// `@[extern "sym"]` or `@[extern backend "sym"]`.
    Standard {
        backend: Option<String>,
        sym: String,
    },
    /// `@[extern c inline "pattern"]`.
    Inline {
        backend: Option<String>,
        pattern: String,
    },
}

#[derive(Clone, Debug)]
pub struct LeanItem {
    /// Path relative to the scanned root.
    pub file: String,
    pub line: usize,
    /// Fully qualified declaration name (`_root_` stripped), as written for `attribute` commands.
    pub decl: String,
    /// `def`, `opaque`, `instance`, ..., or `attribute` for an `attribute [...]` command.
    pub kind: String,
    pub private: bool,
    pub externs: Vec<ExternEntry>,
    pub export: Option<String>,
    pub doc: Option<String>,
    /// The declaration header up to `:=`, `where` or `|`, whitespace collapsed.
    pub signature: String,
}

fn is_id_first(c: char) -> bool {
    c.is_alphabetic() || c == '_' || c == '«' || is_letter_like(c)
}

fn is_id_rest(c: char) -> bool {
    c.is_alphanumeric()
        || c == '_'
        || c == '\''
        || c == '!'
        || c == '?'
        || is_letter_like(c)
        || is_subscript(c)
}

// Mirrors `Lean.isLetterLike` in `src/Init/Meta/Defs.lean`.
fn is_letter_like(c: char) -> bool {
    let u = c as u32;
    ((0x3b1..=0x3c9).contains(&u) && u != 0x3bb)
        || ((0x391..=0x3A9).contains(&u) && u != 0x3A0 && u != 0x3A3)
        || (0x3ca..=0x3fb).contains(&u)
        || (0x1f00..=0x1ffe).contains(&u)
        || (0x2100..=0x214f).contains(&u)
        || (0x1d49c..=0x1d59f).contains(&u)
}

fn is_subscript(c: char) -> bool {
    let u = c as u32;
    (0x2080..=0x2089).contains(&u)
        || (0x2090..=0x209c).contains(&u)
        || (0x1d62..=0x1d6a).contains(&u)
}

/// Tokenizes Lean source. Never fails: unknown characters become one-character symbols.
pub fn tokenize(src: &str) -> Vec<Token> {
    let bytes = src.as_bytes();
    let mut toks = Vec::new();
    let mut i = 0;
    let mut line = 1;
    let mut last_tok_line = 0;
    let n = bytes.len();
    let char_at = |i: usize| src[i..].chars().next().unwrap();
    while i < n {
        let c = char_at(i);
        if c == '\n' {
            line += 1;
            i += 1;
            continue;
        }
        if c.is_whitespace() {
            i += c.len_utf8();
            continue;
        }
        let start = i;
        let start_line = line;
        let mut push = |toks: &mut Vec<Token>, tok: Tok, end: usize| {
            toks.push(Token {
                tok,
                line: start_line,
                start,
                end,
                line_start: last_tok_line != start_line,
            });
            last_tok_line = start_line;
        };
        // Line comment.
        if src[i..].starts_with("--") {
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Block comment, doc comment or module doc; nested.
        if src[i..].starts_with("/-") {
            let is_doc = src[i..].starts_with("/--") && !src[i..].starts_with("/--/");
            let mut depth = 0usize;
            let body_start = i + if is_doc { 3 } else { 2 };
            let mut j = i;
            let mut body_end = n;
            while j < n {
                if src[j..].starts_with("/-") {
                    depth += 1;
                    j += 2;
                } else if src[j..].starts_with("-/") {
                    depth -= 1;
                    j += 2;
                    if depth == 0 {
                        body_end = j - 2;
                        break;
                    }
                } else {
                    if bytes[j] == b'\n' {
                        line += 1;
                    }
                    j += char_at(j).len_utf8();
                }
            }
            if is_doc {
                let body = src[body_start.min(body_end)..body_end].to_string();
                push(&mut toks, Tok::Doc(body), j);
            }
            i = j;
            continue;
        }
        // Raw string r"..." / r#"..."#.
        if c == 'r' && (src[i + 1..].starts_with('"') || src[i + 1..].starts_with("#")) {
            let mut j = i + 1;
            let mut hashes = 0;
            while j < n && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < n && bytes[j] == b'"' {
                let close: String = std::iter::once('"')
                    .chain(std::iter::repeat_n('#', hashes))
                    .collect();
                let body_start = j + 1;
                if let Some(off) = src[body_start..].find(&close) {
                    let body = &src[body_start..body_start + off];
                    line += body.matches('\n').count();
                    let end = body_start + off + close.len();
                    push(&mut toks, Tok::Str(body.to_string()), end);
                    i = end;
                    continue;
                }
            }
        }
        if c == '"' {
            let mut j = i + 1;
            let mut s = String::new();
            while j < n {
                let d = char_at(j);
                if d == '\\' {
                    let e = src[j + 1..].chars().next().unwrap_or(' ');
                    match e {
                        'n' => s.push('\n'),
                        't' => s.push('\t'),
                        '"' => s.push('"'),
                        '\\' => s.push('\\'),
                        '\n' => line += 1,
                        other => {
                            s.push('\\');
                            s.push(other);
                        }
                    }
                    j += 1 + e.len_utf8();
                    continue;
                }
                if d == '"' {
                    j += 1;
                    break;
                }
                if d == '\n' {
                    line += 1;
                }
                s.push(d);
                j += d.len_utf8();
            }
            push(&mut toks, Tok::Str(s), j);
            i = j;
            continue;
        }
        // Character literal: 'x' or '\n' ('\x41', '\u{...}').
        if c == '\'' {
            let rest = &src[i + 1..];
            let mut it = rest.char_indices();
            if let Some((_, d)) = it.next() {
                if d == '\\' {
                    if let Some(close) = rest[1..].find('\'')
                        && close <= 10
                    {
                        let end = i + 1 + 1 + close + 1;
                        push(&mut toks, Tok::Sym("'c'".into()), end);
                        i = end;
                        continue;
                    }
                } else if d != '\n' {
                    let dl = d.len_utf8();
                    if rest[dl..].starts_with('\'') {
                        let end = i + 1 + dl + 1;
                        push(&mut toks, Tok::Sym("'c'".into()), end);
                        i = end;
                        continue;
                    }
                }
            }
            push(&mut toks, Tok::Sym("'".into()), i + 1);
            i += 1;
            continue;
        }
        if is_id_first(c) {
            let mut j = i;
            let mut name = String::new();
            loop {
                // One component.
                if j < n && char_at(j) == '«' {
                    let close = src[j..].find('»').map(|o| j + o).unwrap_or(n);
                    name.push_str(&src[j + '«'.len_utf8()..close]);
                    j = (close + '»'.len_utf8()).min(n);
                } else {
                    let comp_start = j;
                    while j < n && is_id_rest(char_at(j)) {
                        j += char_at(j).len_utf8();
                    }
                    name.push_str(&src[comp_start..j]);
                }
                // Continue through `.` followed by an identifier start.
                if j + 1 < n && bytes[j] == b'.' {
                    let d = char_at(j + 1);
                    if is_id_first(d) {
                        name.push('.');
                        j += 1;
                        continue;
                    }
                }
                break;
            }
            if j == i {
                j = i + c.len_utf8();
            }
            push(&mut toks, Tok::Ident(name), j);
            i = j;
            continue;
        }
        if c.is_ascii_digit() {
            let mut j = i;
            while j < n && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
            push(&mut toks, Tok::Num, j);
            i = j;
            continue;
        }
        if src[i..].starts_with("@[") {
            push(&mut toks, Tok::Sym("@[".into()), i + 2);
            i += 2;
            continue;
        }
        if src[i..].starts_with(":=") {
            push(&mut toks, Tok::Sym(":=".into()), i + 2);
            i += 2;
            continue;
        }
        push(&mut toks, Tok::Sym(c.to_string()), i + c.len_utf8());
        i += c.len_utf8();
    }
    toks
}

fn ident(t: &Token) -> Option<&str> {
    match &t.tok {
        Tok::Ident(s) => Some(s),
        _ => None,
    }
}

fn is_sym(t: &Token, s: &str) -> bool {
    matches!(&t.tok, Tok::Sym(x) if x == s)
}

const MODIFIERS: &[&str] = &[
    "private",
    "protected",
    "noncomputable",
    "unsafe",
    "partial",
    "nonrec",
    "public",
    "meta",
    "scoped",
];

const DECL_KINDS: &[&str] = &[
    "def",
    "opaque",
    "theorem",
    "abbrev",
    "instance",
    "axiom",
    "structure",
    "class",
    "inductive",
    "example",
    "builtin_initialize",
    "initialize",
];

enum Frame {
    Namespace(String),
    Other,
}

fn namespace_of(frames: &[Frame]) -> Vec<String> {
    frames
        .iter()
        .filter_map(|f| match f {
            Frame::Namespace(c) => Some(c.clone()),
            Frame::Other => None,
        })
        .collect()
}

/// Parses the items of an attribute list starting after `@[` or `[` at `toks[i]`; returns the
/// index after the closing `]` and the items, each a token slice range.
fn attr_items(toks: &[Token], mut i: usize) -> (usize, Vec<(usize, usize)>) {
    let mut items = Vec::new();
    let mut depth = 0i32;
    let mut item_start = i;
    while i < toks.len() {
        let t = &toks[i];
        if depth == 0 && is_sym(t, "]") {
            items.push((item_start, i));
            return (i + 1, items);
        }
        if depth == 0 && is_sym(t, ",") {
            items.push((item_start, i));
            item_start = i + 1;
        } else if is_sym(t, "(") || is_sym(t, "[") || is_sym(t, "@[") || is_sym(t, "{") {
            depth += 1;
        } else if is_sym(t, ")") || is_sym(t, "]") || is_sym(t, "}") {
            depth -= 1;
        }
        i += 1;
    }
    (i, items)
}

/// Extern and export data found in one attribute list.
#[derive(Default)]
struct Attrs {
    externs: Option<Vec<ExternEntry>>,
    export: Option<String>,
}

fn parse_attrs(toks: &[Token], items: &[(usize, usize)]) -> Attrs {
    let mut out = Attrs::default();
    for &(s, e) in items {
        let item = &toks[s..e];
        let Some(first) = item.first().and_then(ident) else {
            continue;
        };
        match first {
            "extern" => {
                let mut entries = Vec::new();
                let mut k = 1;
                if item.get(k).is_some_and(|t| t.tok == Tok::Num) {
                    k += 1;
                }
                while k < item.len() {
                    let mut backend = None;
                    let mut inline = false;
                    if let Some(id) = ident(&item[k]) {
                        if id == "inline" {
                            inline = true;
                        } else {
                            backend = Some(id.to_string());
                        }
                        k += 1;
                    }
                    if !inline && item.get(k).and_then(ident) == Some("inline") {
                        inline = true;
                        k += 1;
                    }
                    match item.get(k).map(|t| &t.tok) {
                        Some(Tok::Str(s)) => {
                            entries.push(if inline {
                                ExternEntry::Inline {
                                    backend,
                                    pattern: s.clone(),
                                }
                            } else {
                                ExternEntry::Standard {
                                    backend,
                                    sym: s.clone(),
                                }
                            });
                            k += 1;
                        }
                        _ => {
                            // `adhoc` backends or something we do not understand.
                            k += 1;
                        }
                    }
                }
                if entries.is_empty() {
                    entries.push(ExternEntry::Adhoc);
                }
                out.externs = Some(entries);
            }
            "export" => {
                if let Some(sym) = item.get(1).and_then(ident) {
                    out.export = Some(sym.to_string());
                }
            }
            _ => {}
        }
    }
    out
}

fn qualify(ns: &[String], name: &str) -> String {
    if let Some(rest) = name.strip_prefix("_root_.") {
        return rest.to_string();
    }
    if ns.is_empty() {
        name.to_string()
    } else {
        format!("{}.{}", ns.join("."), name)
    }
}

/// Collapses the declaration header starting at token `k` (the declaration keyword) into one
/// line, up to `:=`, `where`, or a `|` alternative at bracket depth 0.
fn signature(src: &str, toks: &[Token], k: usize) -> String {
    let mut depth = 0i32;
    let mut end = toks.get(k).map(|t| t.end).unwrap_or(0);
    let start = toks.get(k).map(|t| t.start).unwrap_or(0);
    for t in &toks[k..] {
        if depth == 0 && (is_sym(t, ":=") || is_sym(t, "|") || ident(t) == Some("where")) {
            break;
        }
        if t.line_start && t.start > start && depth == 0 {
            // A token in column 0 starts a new command: the header had no body.
            let col0 = t.start == 0 || src.as_bytes()[t.start - 1] == b'\n';
            if col0 {
                break;
            }
        }
        if is_sym(t, "(") || is_sym(t, "[") || is_sym(t, "{") || is_sym(t, "⦃") {
            depth += 1;
        } else if is_sym(t, ")") || is_sym(t, "]") || is_sym(t, "}") || is_sym(t, "⦄") {
            depth -= 1;
        }
        end = t.end;
    }
    src[start..end]
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
}

/// Scans one Lean file.
pub fn scan(file: &str, src: &str) -> (Vec<LeanItem>, Vec<String>) {
    scan_with(file, src, |_| {})
}

/// The names that one Lean file declares.
pub fn declared(src: &str) -> Vec<String> {
    let mut names = Vec::new();
    scan_with("", src, |name| names.push(name));
    names
}

/// [`scan`], with each declaration's name told to `declares`.
fn scan_with(
    file: &str,
    src: &str,
    mut declares: impl FnMut(String),
) -> (Vec<LeanItem>, Vec<String>) {
    let toks = tokenize(src);
    let mut items = Vec::new();
    let mut warnings = Vec::new();
    let mut frames: Vec<Frame> = Vec::new();
    let mut ns: Vec<String> = Vec::new();
    let mut last_doc: Option<(usize, String)> = None; // (token index, text)
    let mut last_inductive: Option<String> = None;
    let mut i = 0;
    while i < toks.len() {
        let t = &toks[i];
        if let Tok::Doc(d) = &t.tok {
            last_doc = Some((i, d.clone()));
            i += 1;
            continue;
        }
        // Block commands start in column 0, possibly after modifiers or an attribute list on the
        // same line; this excludes `mutual ... end` inside syntax quotations.
        let col0 = |pos: usize| pos == 0 || src.as_bytes()[pos - 1] == b'\n';
        let prev_same_line_ok = |i: usize| {
            let mut j = i;
            while j > 0 && toks[j - 1].line == toks[i].line {
                j -= 1;
                let ok = match &toks[j].tok {
                    Tok::Ident(s) => MODIFIERS.contains(&s.as_str()) || s == "expose",
                    Tok::Sym(s) => s == "@[" || s == "]",
                    _ => false,
                };
                if !ok {
                    return false;
                }
            }
            col0(toks[j].start)
        };
        if ident(t).is_some_and(|k| DECL_KINDS.contains(&k))
            && let Some(name) = toks.get(i + 1).and_then(ident)
        {
            declares(qualify(&ns, name));
        }
        match ident(t) {
            Some("inductive") | Some("structure") => {
                if let Some(name) = toks.get(i + 1).and_then(ident) {
                    last_inductive = Some(qualify(&ns, name));
                }
            }
            _ => {}
        }
        match ident(t) {
            Some("namespace") if col0(t.start) => {
                if let Some(name) = toks.get(i + 1).and_then(ident) {
                    // `namespace A.B` opens two scopes; `end B` then `end A` close them.
                    frames.extend(name.split('.').map(|c| Frame::Namespace(c.to_string())));
                    ns = namespace_of(&frames);
                    i += 2;
                    continue;
                }
            }
            Some("section") if prev_same_line_ok(i) => {
                // `section A.B` also opens one scope per component.
                match toks.get(i + 1).filter(|n| n.line == t.line).and_then(ident) {
                    Some(name) => {
                        frames.extend(name.split('.').map(|_| Frame::Other));
                        i += 1;
                    }
                    None => frames.push(Frame::Other),
                }
                i += 1;
                continue;
            }
            Some("mutual") if prev_same_line_ok(i) => {
                frames.push(Frame::Other);
                i += 1;
                continue;
            }
            Some("end") if col0(t.start) => {
                let count = match toks.get(i + 1).filter(|n| n.line == t.line).and_then(ident) {
                    Some(name) => {
                        i += 1;
                        name.split('.').count()
                    }
                    None => 1,
                };
                for _ in 0..count {
                    if frames.pop().is_none() {
                        warnings.push(format!("{file}:{}: `end` without an open block", t.line));
                    }
                }
                ns = namespace_of(&frames);
                i += 1;
                continue;
            }
            Some("attribute")
                if t.line_start && toks.get(i + 1).is_some_and(|n| is_sym(n, "[")) =>
            {
                let (after, its) = attr_items(&toks, i + 2);
                let attrs = parse_attrs(&toks, &its);
                let mut j = after;
                let mut names = Vec::new();
                while j < toks.len() && toks[j].line == toks[after.min(toks.len() - 1)].line {
                    if let Some(id) = ident(&toks[j]) {
                        names.push(id.to_string());
                    }
                    j += 1;
                }
                if attrs.externs.is_some() || attrs.export.is_some() {
                    for name in names {
                        items.push(LeanItem {
                            file: file.to_string(),
                            line: t.line,
                            decl: name.strip_prefix("_root_.").unwrap_or(&name).to_string(),
                            kind: "attribute".into(),
                            private: false,
                            externs: attrs.externs.clone().unwrap_or_default(),
                            export: attrs.export.clone(),
                            doc: None,
                            signature: String::new(),
                        });
                    }
                }
                i = j;
                continue;
            }
            _ => {}
        }
        if is_sym(t, "@[") {
            let attr_start = i;
            let (mut j, its) = attr_items(&toks, i + 1);
            let attrs = parse_attrs(&toks, &its);
            if attrs.externs.is_none() && attrs.export.is_none() {
                i = j;
                continue;
            }
            // Further attribute lists, then modifiers, then the declaration keyword.
            let mut private = false;
            loop {
                match toks.get(j) {
                    Some(n) if is_sym(n, "@[") => j = attr_items(&toks, j + 1).0,
                    Some(n) if ident(n).is_some_and(|s| MODIFIERS.contains(&s)) => {
                        private |= ident(n) == Some("private");
                        j += 1;
                    }
                    _ => break,
                }
            }
            let kind = match toks.get(j).and_then(ident) {
                Some(k) if DECL_KINDS.contains(&k) => k.to_string(),
                // A computed field (`with @[computed_field, extern "..."] data : ...`) of the
                // last inductive type.
                Some(_)
                    if toks.get(j + 1).is_some_and(|n| is_sym(n, ":"))
                        && last_inductive.is_some() =>
                {
                    let field = ident(&toks[j]).unwrap();
                    let name = format!("{}.{field}", last_inductive.as_deref().unwrap());
                    let doc = match &last_doc {
                        Some((di, d)) if *di + 1 == attr_start => Some(d.clone()),
                        _ => None,
                    };
                    items.push(LeanItem {
                        file: file.to_string(),
                        line: t.line,
                        decl: name,
                        kind: "computed_field".into(),
                        private,
                        externs: attrs.externs.unwrap_or_default(),
                        export: attrs.export,
                        doc,
                        signature: signature(src, &toks, j),
                    });
                    i = j + 1;
                    continue;
                }
                _ => {
                    warnings.push(format!(
                        "{file}:{}: extern/export attribute not followed by a declaration",
                        t.line
                    ));
                    i = j;
                    continue;
                }
            };
            let mut k = j + 1;
            // `instance (priority := n)`.
            if kind == "instance"
                && toks.get(k).is_some_and(|n| is_sym(n, "("))
                && toks.get(k + 1).and_then(ident) == Some("priority")
            {
                while k < toks.len() && !is_sym(&toks[k], ")") {
                    k += 1;
                }
                k += 1;
            }
            let name = match toks.get(k).and_then(ident) {
                Some(name) => {
                    declares(qualify(&ns, name));
                    qualify(&ns, name)
                }
                None if kind == "instance" => format!("{}(anonymous instance)", qualify(&ns, "")),
                None => {
                    warnings.push(format!("{file}:{}: declaration without a name", t.line));
                    i = k;
                    continue;
                }
            };
            let doc = match &last_doc {
                Some((di, d)) if *di + 1 == attr_start => Some(d.clone()),
                _ => None,
            };
            items.push(LeanItem {
                file: file.to_string(),
                line: t.line,
                decl: name,
                kind,
                private,
                externs: attrs.externs.unwrap_or_default(),
                export: attrs.export,
                doc,
                signature: signature(src, &toks, j),
            });
            i = k;
            continue;
        }
        i += 1;
    }
    (items, warnings)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_externs_and_exports() {
        let src = r##"
namespace Lean
/-- Instantiate. -/
@[extern "lean_expr_instantiate"]
opaque instantiate (e : @& Expr) (subst : @& Array Expr) : Expr

section
@[export lean_mk_foo, inline] private def mkFoo (x : Nat) : Nat := x
end

namespace Expr.Sub
@[extern c inline "#1 + #2"] def add (a b : Nat) : Nat := a + b
end Expr.Sub
-- @[extern "commented_out"] def no := 1
def s := "@[extern \"in_string\"] def no"
@[simp, extern "lean_nat_gcd", implicit_reducible]
def _root_.Nat.gcd' : Nat → Nat → Nat
  | 0, y => y
  | x, _ => x
end Lean
attribute [extern "lean_mk_thunk"] Thunk.mk
"##;
        let (items, warnings) = scan("T.lean", src);
        assert!(warnings.is_empty(), "{warnings:?}");
        let names: Vec<_> = items.iter().map(|i| i.decl.as_str()).collect();
        assert_eq!(
            names,
            [
                "Lean.instantiate",
                "Lean.mkFoo",
                "Lean.Expr.Sub.add",
                "Nat.gcd'",
                "Thunk.mk"
            ]
        );
        assert_eq!(items[0].doc.as_deref(), Some(" Instantiate. "));
        assert_eq!(
            items[0].externs,
            [ExternEntry::Standard {
                backend: None,
                sym: "lean_expr_instantiate".into()
            }]
        );
        assert_eq!(
            items[0].signature,
            "opaque instantiate (e : @& Expr) (subst : @& Array Expr) : Expr"
        );
        assert_eq!(items[1].export.as_deref(), Some("lean_mk_foo"));
        assert!(items[1].private);
        assert_eq!(
            items[2].externs,
            [ExternEntry::Inline {
                backend: Some("c".into()),
                pattern: "#1 + #2".into()
            }]
        );
        assert_eq!(items[3].signature, "def _root_.Nat.gcd' : Nat → Nat → Nat");
        assert_eq!(items[4].kind, "attribute");
    }

    #[test]
    fn every_declaration_s_name() {
        let src = "namespace A.B\n@[simp] protected theorem c.d (x : N) : x = x := rfl\nprivate def e := `(def $x := 1)\n\
                   end A.B\ninductive T where | u\n-- def no := 1\n@[extern \"f\"] opaque _root_.g : N\n";
        assert_eq!(declared(src), ["A.B.c.d", "A.B.e", "T", "g"]);
    }

    #[test]
    fn identifiers_and_chars() {
        let toks = tokenize("x' 'a' '\\n' «weird name».b get! a.b.c");
        let ids: Vec<_> = toks.iter().filter_map(ident).collect();
        assert_eq!(ids, ["x'", "weird name.b", "get!", "a.b.c"]);
    }
}
