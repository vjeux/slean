//! spec 015 FR21: whether a library Lake would precompile (`precompileModules`,
//! `precompileLibrary`) needs a C compiler, or runs on slean's interpreter and JIT/AOT as it is:
//! the `@[extern]` C functions its modules name that slean cannot call.
//!
//! A library's own C code (`extern_lib`, `moreLinkObjs`) is the build planner's to see; this module
//! answers for the declarations: an extern whose C function stock Lean's process and slean's both have
//! ([`c_types::runs`]) runs as compiled code calls it; any other C function, an `inline` C pattern, or an
//! extern whose C name is its own mangled name needs the library's C, so a C compiler. That compiler also
//! refuses an extern whose types are not its C function's, and a definition exported as a function of
//! `lean.h`: [`crate::library::ModuleAt::refused`].

use std::path::PathBuf;

use crate::c_types;
use crate::fileenv::FileEnv;
use crate::name::Name;
use crate::types::{Callable as _, ExternEntry};

/// The `@[extern]` declarations of the built ones of `modules` (each with its library directory) that
/// slean cannot run without C code: for each, the C function it names when slean does not run that one
/// itself ([`c_types::runs`]), else the declaration and why (an `inline` C pattern; C code by the
/// declaration's mangled name; no C entry). Sorted, once each. Empty: the modules run on slean's
/// interpreter and JIT/AOT without a C compiler. `[init]` and `meta` declarations, which IR stores as
/// opaque externs, are no C code.
pub fn custom_externs(modules: &[(PathBuf, Name)]) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    for (dir, m) in modules {
        for d in FileEnv::externs_and_exports_of(dir, m)?.0 {
            out.extend(needs_c(
                &d.name().to_string(),
                extern_c(d.ext().unwrap_or(&[])),
            ));
        }
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// The names in C under which the built ones of `modules` (each with its library directory) export definitions.
pub fn exports(modules: &[(PathBuf, Name)]) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    for (dir, m) in modules {
        let (_, exports) = FileEnv::externs_and_exports_of(dir, m)?;
        out.extend(exports.into_iter().map(|(name, _)| name));
    }
    Ok(out)
}

/// Whether the source `src` of a module exports a definition by a name in C: an attribute it writes, as
/// [`custom_externs_in_source`] reads them.
pub fn exports_in_source(src: &str) -> bool {
    let has = |ts: Vec<Tok>| attributes(&ts, "export").next().is_some();
    src.contains("export") && has(tokens(src))
}

/// How an extern is implemented for the C backend.
enum CExtern<'a> {
    /// The C function of this name.
    Function(&'a str),
    /// An `inline` C pattern.
    Inline,
    /// C code by the declaration's mangled name (`@[extern]` alone).
    Mangled,
    /// No entry for C (but some for other backends).
    NoEntry,
    /// No C code at all: an opaque extern (`[init]`, `meta`).
    Opaque,
}

fn extern_c(ext: &[ExternEntry]) -> CExtern<'_> {
    match crate::jit::c_extern_entry(ext) {
        Some(ExternEntry::Standard(_, sym)) => CExtern::Function(sym),
        Some(ExternEntry::Inline(..)) => CExtern::Inline,
        Some(ExternEntry::Adhoc(_)) => CExtern::Mangled,
        _ if ext.iter().all(|e| matches!(e, ExternEntry::Opaque)) => CExtern::Opaque,
        _ => CExtern::NoEntry,
    }
}

/// What `decl`'s extern needs from C code that slean lacks, if anything.
fn needs_c(decl: &str, c: CExtern) -> Option<String> {
    match c {
        CExtern::Function(sym) => (!c_types::runs(sym)).then(|| sym.to_string()),
        CExtern::Inline => Some(format!("{decl} (inline C)")),
        CExtern::Mangled => Some(format!("{decl} (C code by its mangled name)")),
        CExtern::NoEntry => Some(format!("{decl} (no C entry)")),
        CExtern::Opaque => None,
    }
}

/// [`custom_externs`] for a module not built yet, from its source `src`: the `@[extern ...]` (and
/// `attribute [extern ...]`) attributes the text writes, outside comments and string literals. An
/// attribute written by a macro of another library is not seen: the built module's IR, once there, is the
/// answer.
pub fn custom_externs_in_source(src: &str) -> Vec<String> {
    if !src.contains("extern") {
        return Vec::new();
    }
    let mut out: Vec<String> = (source_externs(src).iter())
        .filter_map(|(decl, c)| {
            let c = match c {
                SrcExtern::Function(s) => CExtern::Function(s),
                SrcExtern::Inline => CExtern::Inline,
                SrcExtern::Mangled => CExtern::Mangled,
                SrcExtern::NoEntry => CExtern::NoEntry,
            };
            needs_c(decl, c)
        })
        .collect();
    out.sort();
    out.dedup();
    out
}

/// An extern attribute read from source.
#[derive(Debug, PartialEq)]
enum SrcExtern {
    Function(String),
    Inline,
    Mangled,
    NoEntry,
}

#[derive(Debug, PartialEq)]
enum Tok {
    Ident(String),
    Str(String),
    Num,
    Punct(char),
}

/// Lean source as the tokens an attribute is made of: identifiers, string literals, numbers and
/// punctuation, without whitespace, comments (`--`, nested `/- -/`) and character literals.
fn tokens(src: &str) -> Vec<Tok> {
    let cs: Vec<char> = src.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    let ident_start = |c: char| c.is_alphabetic() || c == '_';
    let ident_part = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?' | '.');
    while i < cs.len() {
        let c = cs[i];
        if c.is_whitespace() {
            i += 1;
        } else if c == '-' && cs.get(i + 1) == Some(&'-') {
            while i < cs.len() && cs[i] != '\n' {
                i += 1;
            }
        } else if c == '/' && cs.get(i + 1) == Some(&'-') {
            let mut depth = 0;
            while i < cs.len() {
                if cs[i] == '/' && cs.get(i + 1) == Some(&'-') {
                    depth += 1;
                    i += 2;
                } else if cs[i] == '-' && cs.get(i + 1) == Some(&'/') {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
        } else if c == 'r' && matches!(cs.get(i + 1), Some('"' | '#')) {
            // a raw string: r"…", r#"…"#
            let mut j = i + 1;
            let mut hashes = 0;
            while cs.get(j) == Some(&'#') {
                hashes += 1;
                j += 1;
            }
            if cs.get(j) != Some(&'"') {
                out.push(Tok::Ident("r".into()));
                i += 1;
                continue;
            }
            j += 1;
            let start = j;
            loop {
                if j >= cs.len() {
                    break;
                }
                if cs[j] == '"' && (0..hashes).all(|k| cs.get(j + 1 + k) == Some(&'#')) {
                    break;
                }
                j += 1;
            }
            out.push(Tok::Str(cs[start..j.min(cs.len())].iter().collect()));
            i = (j + 1 + hashes).min(cs.len());
        } else if c == '"' {
            let mut s = String::new();
            i += 1;
            while i < cs.len() && cs[i] != '"' {
                if cs[i] == '\\' && i + 1 < cs.len() {
                    i += 1;
                }
                s.push(cs[i]);
                i += 1;
            }
            i += 1;
            out.push(Tok::Str(s));
        } else if c == '\'' {
            // a character literal ('a', '\n'); a prime inside a name is part of the name
            let end = (i + 1..(i + 12).min(cs.len()))
                .find(|&j| cs[j] == '\'' && cs[j - 1] != '\\' || (cs[j] == '\'' && j == i + 2));
            i = end.map_or(i + 1, |j| j + 1);
        } else if c == '«' {
            let mut s = String::new();
            i += 1;
            while i < cs.len() && cs[i] != '»' {
                s.push(cs[i]);
                i += 1;
            }
            i += 1;
            out.push(Tok::Ident(s));
        } else if ident_start(c) {
            let start = i;
            while i < cs.len() && ident_part(cs[i]) {
                i += 1;
            }
            out.push(Tok::Ident(cs[start..i].iter().collect()));
        } else if c.is_ascii_digit() {
            while i < cs.len() && (cs[i].is_alphanumeric() || cs[i] == '_') {
                i += 1;
            }
            out.push(Tok::Num);
        } else {
            out.push(Tok::Punct(c));
            i += 1;
        }
    }
    out
}

/// The extern attributes of `src`: `(the declaration it names or "?", how its C is given)`. An
/// attribute is `extern` in an attribute list (`@[…]`, `attribute […]`), then an optional arity
/// and entries (an optional backend, an optional `inline`, a string literal); an attribute without
/// entries gives C code by the declaration's mangled name.
fn source_externs(src: &str) -> Vec<(String, SrcExtern)> {
    let ts = tokens(src);
    let of = |i: usize| {
        let (c, next) = extern_entries(&ts, i + 1);
        (attributed_decl(&ts, next), c)
    };
    attributes(&ts, "extern").map(of).collect()
}

/// Where the attribute `name` is in the attribute lists of `ts` (`@[…]`, `attribute […]`).
fn attributes<'a>(ts: &'a [Tok], name: &'a str) -> impl Iterator<Item = usize> + 'a {
    // the open brackets: whether each opens an attribute list
    let mut brackets: Vec<bool> = Vec::new();
    ts.iter().enumerate().filter_map(move |(i, t)| {
        let before = i.checked_sub(1).map(|i| &ts[i]);
        match t {
            Tok::Punct('[') => brackets.push(match before {
                Some(Tok::Punct('@')) => true,
                Some(Tok::Ident(s)) => s == "attribute",
                _ => false,
            }),
            Tok::Punct(']') => {
                brackets.pop();
            }
            Tok::Ident(s) if s == name && brackets.last() == Some(&true) => {
                let is_one = matches!(before, Some(Tok::Punct('[' | ',') | Tok::Ident(_)));
                return is_one.then_some(i);
            }
            _ => {}
        }
        None
    })
}

/// The entries of an extern attribute starting at `ts[i]`, up to the `,` or `]` that ends it:
/// how its C is given, and the index of that token.
fn extern_entries(ts: &[Tok], mut i: usize) -> (SrcExtern, usize) {
    let mut entries: Vec<(Option<String>, bool, String)> = Vec::new();
    let (mut backend, mut inline) = (None, false);
    let mut unreadable = false;
    while i < ts.len() && !matches!(ts[i], Tok::Punct(',' | ']')) {
        match &ts[i] {
            Tok::Num => {}
            Tok::Ident(s) if s == "inline" => inline = true,
            Tok::Ident(s) => backend = Some(s.clone()),
            Tok::Str(s) => {
                entries.push((backend.take(), inline, s.clone()));
                inline = false;
            }
            _ => unreadable = true,
        }
        i += 1;
    }
    let c = if unreadable {
        SrcExtern::NoEntry
    } else if entries.is_empty() {
        SrcExtern::Mangled
    } else {
        match entries
            .iter()
            .find(|(b, _, _)| b.as_deref().is_none_or(|b| b == "c" || b == "all"))
        {
            Some((_, true, _)) => SrcExtern::Inline,
            Some((_, false, s)) => SrcExtern::Function(s.clone()),
            None => SrcExtern::NoEntry,
        }
    };
    (c, i)
}

/// The declaration an attribute list ending after `ts[i]` applies to: the name after the closing
/// `]` and the declaration keyword (or `attribute […] name`), if one is there.
fn attributed_decl(ts: &[Tok], mut i: usize) -> String {
    let mut depth = 0;
    while i < ts.len() {
        match ts[i] {
            Tok::Punct('[') => depth += 1,
            Tok::Punct(']') if depth == 0 => break,
            Tok::Punct(']') => depth -= 1,
            _ => {}
        }
        i += 1;
    }
    const KEYWORDS: &[&str] = &[
        "def",
        "opaque",
        "constant",
        "axiom",
        "theorem",
        "instance",
        "abbrev",
        "private",
        "protected",
        "noncomputable",
        "partial",
        "unsafe",
        "nonrec",
        "public",
    ];
    ts[i + 1..]
        .iter()
        .take(6)
        .find_map(|t| match t {
            Tok::Ident(s) if !KEYWORDS.contains(&s.as_str()) => Some(s.clone()),
            _ => None,
        })
        .unwrap_or_else(|| "?".into())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 015 FR21: extern attributes are read from source in their forms (arity, backends,
    /// `inline`, several entries, `attribute […]`, several attributes in one list), and not from
    /// comments, doc comments or string literals.
    #[test]
    fn source_externs_are_read_in_their_forms_and_not_from_comments_or_strings() {
        let src = r##"
-- @[extern "in_a_comment"] opaque c1 : Nat
/-- doc: @[extern "in_a_doc"] -/
/- nested /- @[extern "nested"] -/ still a comment -/
def s := "@[extern \"in_a_string\"]"
@[extern "lean_plain"] opaque A.plain : Nat → Nat
@[extern 2 "lean_arity"] opaque A.arity : Nat → Nat → Nat
@[simp, extern c inline "#1 + #2"] opaque A.inl : Nat → Nat → Nat
@[extern llvm "llvm_sym" c "c_sym"] opaque A.backends : Nat → Nat
@[extern cpp "cpp_only"] opaque A.cppOnly : Nat → Nat
@[extern] opaque A.adhoc : Nat → Nat
attribute [extern "lean_attr_cmd"] A.later
@[inline] def notExtern (x : Nat) := x
def x' := 'a'
"##;
        assert_eq!(
            source_externs(src),
            vec![
                ("A.plain".into(), SrcExtern::Function("lean_plain".into())),
                ("A.arity".into(), SrcExtern::Function("lean_arity".into())),
                ("A.inl".into(), SrcExtern::Inline),
                ("A.backends".into(), SrcExtern::Function("c_sym".into())),
                ("A.cppOnly".into(), SrcExtern::NoEntry),
                ("A.adhoc".into(), SrcExtern::Mangled),
                (
                    "A.later".into(),
                    SrcExtern::Function("lean_attr_cmd".into())
                ),
            ]
        );
    }

    /// spec 015 FR77: an export is an attribute, not Lean's command of that name nor another word.
    #[test]
    fn source_exports_are_attributes() {
        for has in [
            "@[export my_c] def f := 1",
            "@[noinline, export my_c] def f := 1",
            "def f := 1\nattribute [export my_c] f",
        ] {
            assert!(exports_in_source(has), "{has}");
        }
        for has_none in [
            "export Lean (Name)",
            "-- @[export my_c]\ndef exported := [export]",
            "def s := \"@[export my_c]\"",
        ] {
            assert!(!exports_in_source(has_none), "{has_none}");
        }
    }

    /// spec 015 FR21 (with spec 003 FR14's policy): a source's externs need C code unless slean may call
    /// their C function: one that stock Lean's process has too (`lean.h`'s here). One that slean's program alone
    /// has (registered, as compiled code's are), a C library function, `inline` C and C by mangled
    /// name do.
    #[test]
    fn source_externs_need_c_unless_slean_may_call_them() {
        crate::abi::register_symbol("slean_fr21_defined", 0x1000);
        let pure =
            "@[extern \"lean_nat_add\"] opaque P.g : Nat → Nat → Nat\ndef P.f (x : Nat) := x + 1\n";
        let ffi = "@[extern \"getpid\"] opaque F.pid : UInt32 → UInt32\n\
             @[extern \"slean_fr21_defined\"] opaque F.u : Nat → Nat\n\
             @[extern c inline \"#1\"] opaque F.i : Nat → Nat\n\
             @[extern] opaque F.a : Nat → Nat\n";
        assert!(custom_externs_in_source(pure).is_empty());
        assert_eq!(
            custom_externs_in_source(ffi),
            [
                "F.a (C code by its mangled name)",
                "F.i (inline C)",
                "getpid",
                "slean_fr21_defined",
            ]
        );
    }
}
