//! spec 015 FR21: whether a library Lake would precompile (`precompileModules`,
//! `precompileLibrary`) needs a C compiler, or runs on slean's interpreter and JIT/AOT as it is:
//! the `@[extern]` C functions its modules name that slean cannot call.
//!
//! A library's own C code (`extern_lib`, `moreLinkObjs`) is the build planner's to see; this module
//! answers for the declarations: an extern whose C function slean's executable defines (or one of
//! the math functions Lean's `Float` externs name) runs as compiled code calls it; any other C
//! function, an `inline` C pattern, or an extern whose C name is its own mangled name needs the
//! library's C, so a C compiler. A C function can also be a Lean definition of a library that is loaded
//! with it, which has the name by an `@[export]` ([`exports_in_sources`], spec 015 FR77).

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use slean_olean::{Image, ModuleData};

use crate::abi;
use crate::decode::Decoder;
use crate::fileenv::{entries, open_ir};
use crate::load::FileObj;
use crate::types::{Decl, ExternEntry};

/// What the `@[extern]` declarations of some modules need that slean does not have.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct NeedsC {
    /// The C functions they name that slean may not call (spec 003 FR14's policy, [`abi::lookup_native`]:
    /// one this process does not define, or a C library function).
    pub functions: BTreeSet<String>,
    /// The others that need C code, each with why: an `inline` C pattern; C code by the declaration's
    /// mangled name; no C entry.
    pub code: BTreeSet<String>,
}

/// What the externs of the modules whose IR is in `files` need (a module-system module's `.ir`, another
/// module's `.olean`). Nothing: the modules run on slean's interpreter and JIT/AOT without a C compiler.
/// `[init]` and `meta` declarations, which IR stores as opaque externs, are no C code.
pub fn custom_externs(files: &[PathBuf]) -> Result<NeedsC, String> {
    let mut dec = Decoder::new();
    let mut needs = NeedsC::default();
    for f in files {
        let img = if f.extension().is_some_and(|e| e == "ir") {
            open_ir(f)?
        } else {
            Image::open_chain(&[f]).map_err(|e| format!("{}: {e}", f.display()))?
        };
        let md = ModuleData::read(&img, img.root()).map_err(|e| format!("{}: {e}", f.display()))?;
        for p in entries(&img, &md, "Lean.IR.declMapExt")? {
            let d = dec
                .decl(FileObj { img: &img, ptr: p }, None)
                .map_err(|e| format!("{}: {e}", f.display()))?;
            if let Decl::Extern { name, ext, .. } = &d {
                needs.add(&name.to_string(), extern_c(ext));
            }
        }
    }
    Ok(needs)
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

impl NeedsC {
    /// Adds what `decl`'s extern needs, if anything.
    fn add(&mut self, decl: &str, c: CExtern) {
        let why = match c {
            CExtern::Function(sym) => {
                if abi::lookup_native(sym).is_null() {
                    self.functions.insert(sym.to_string());
                }
                return;
            }
            CExtern::Inline => "inline C",
            CExtern::Mangled => "C code by its mangled name",
            CExtern::NoEntry => "no C entry",
            CExtern::Opaque => return,
        };
        self.code.insert(format!("{decl} ({why})"));
    }
}

/// [`custom_externs`] for modules not built yet, from their source files: the `@[extern ...]`
/// (and `attribute [extern ...]`) attributes the text of `files` writes, outside comments and
/// string literals. An attribute written by a macro of another library is not seen: the built modules'
/// IR, once there, is the answer.
pub fn custom_externs_in_sources(files: &[PathBuf]) -> Result<NeedsC, String> {
    let mut needs = NeedsC::default();
    for f in files {
        let src = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        for (decl, c) in source_externs(&src) {
            let c = match &c {
                SrcExtern::Function(s) => CExtern::Function(s),
                SrcExtern::Inline => CExtern::Inline,
                SrcExtern::Mangled => CExtern::Mangled,
                SrcExtern::NoEntry => CExtern::NoEntry,
            };
            needs.add(&format!("{}: {decl}", display_name(f)), c);
        }
    }
    Ok(needs)
}

/// The C names that the text of `files` gives definitions (`@[export name]`).
pub fn exports_in_sources(files: &[PathBuf]) -> Result<BTreeSet<String>, String> {
    let mut out = BTreeSet::new();
    for f in files {
        let src = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        let ts = tokens(&src);
        for i in attributes(&ts, "export") {
            if let Some(Tok::Ident(name)) = ts.get(i + 1) {
                out.insert(name.clone());
            }
        }
    }
    Ok(out)
}

fn display_name(f: &Path) -> String {
    f.file_name().map_or_else(
        || f.display().to_string(),
        |n| n.to_string_lossy().into_owned(),
    )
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
    let entries = |i| {
        let (c, next) = extern_entries(&ts, i + 1);
        (attributed_decl(&ts, next), c)
    };
    attributes(&ts, "extern").into_iter().map(entries).collect()
}

/// Where the attribute `attr` is in the attribute lists of `ts`.
fn attributes(ts: &[Tok], attr: &str) -> Vec<usize> {
    let mut out = Vec::new();
    // the open brackets: whether each opens an attribute list
    let mut brackets: Vec<bool> = Vec::new();
    for (i, t) in ts.iter().enumerate() {
        let before = i.checked_sub(1).map(|i| &ts[i]);
        match t {
            Tok::Punct('[') => brackets.push(match before {
                Some(Tok::Punct(c)) => *c == '@',
                Some(Tok::Ident(s)) => s == "attribute",
                _ => false,
            }),
            Tok::Punct(']') => {
                brackets.pop();
            }
            Tok::Ident(s)
                if s == attr
                    && brackets.last() == Some(&true)
                    && matches!(before, Some(Tok::Punct('[' | ',') | Tok::Ident(_))) =>
            {
                out.push(i);
            }
            _ => {}
        }
    }
    out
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

    /// spec 015 FR21 (with spec 003 FR14's policy): a source's externs need C code unless slean may
    /// call their C function: one slean defines (registered here, as compiled code's are) may be
    /// called; a C library function, an undefined one, `inline` C and C by mangled name may not.
    #[test]
    fn source_externs_need_c_unless_slean_may_call_them() {
        abi::register_symbol("slean_fr21_defined", 0x1000);
        let dir = std::env::temp_dir().join(format!("slean-ir-fr21-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let pure = dir.join("Pure.lean");
        std::fs::write(
            &pure,
            "@[extern \"slean_fr21_defined\"] opaque P.g : Nat → Nat\ndef P.f (x : Nat) := x + 1\n",
        )
        .unwrap();
        let ffi = dir.join("Ffi.lean");
        std::fs::write(
            &ffi,
            "@[extern \"getpid\"] opaque F.pid : UInt32 → UInt32\n\
             @[extern \"slean_fr21_undefined\"] opaque F.u : Nat → Nat\n\
             @[extern c inline \"#1\"] opaque F.i : Nat → Nat\n\
             @[extern] opaque F.a : Nat → Nat\n",
        )
        .unwrap();
        let needs = |files: &[&PathBuf]| {
            let files: Vec<PathBuf> = files.iter().map(|f| f.to_path_buf()).collect();
            let needs = custom_externs_in_sources(&files).unwrap();
            let all = |of: BTreeSet<String>| of.into_iter().collect::<Vec<_>>();
            (all(needs.functions), all(needs.code))
        };
        assert_eq!(needs(&[&pure]), (vec![], vec![]));
        assert_eq!(
            needs(&[&pure, &ffi]),
            (
                vec!["getpid".into(), "slean_fr21_undefined".into()],
                vec![
                    "Ffi.lean: F.a (C code by its mangled name)".into(),
                    "Ffi.lean: F.i (inline C)".into(),
                ]
            )
        );
        // (spec 015 FR77: a name a Lean definition exports is no C function's)
        let own = dir.join("Own.lean");
        std::fs::write(
            &own,
            "@[noinline, export slean_fr21_undefined] def O.v (x : Nat) := x + 1\n\
             export Nat (succ)\n",
        )
        .unwrap();
        let exported = exports_in_sources(&[own]).unwrap();
        assert_eq!(
            exported.iter().collect::<Vec<_>>(),
            ["slean_fr21_undefined"]
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}
