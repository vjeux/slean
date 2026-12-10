//! Port of Lake's `Lake.Config.Pattern` (`src/lake/Lake/Config/Pattern.lean`): matching values
//! against patterns. The builders that make closures (`Pattern.ofDescr`, `not`, `all`, `any`,
//! `empty`, `star`, the string and path patterns, `StrPat.verLike`, `defaultVersionTags`,
//! `versionTagPresets`) and the instances are the original's. Lake code is not under a heartbeat
//! budget.
//!
//! A `Pattern` is the structure `filter` (a closure), `name`, `descr?`; `PatternDescr`: 0 `not p`,
//! 1 `all ps`, 2 `any ps`, 3 `coe p`; `StrPatDescr`: 0 `mem xs`, 1 `startsWith affix`,
//! 2 `endsWith affix`; `PathPatDescr`: 0 `path p`, 1 `extension p`, 2 `fileName p`.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePath;

lean_obj::import! {
    /// `System.FilePath.normalize`
    fn normalize(p: FilePath) -> FilePath = "l_System_FilePath_normalize";
    /// `System.FilePath.extension` (its path owned)
    fn extension(p: FilePath) -> LOption<LString> = "l_System_FilePath_extension";
    /// `System.FilePath.fileName` (its path owned)
    fn file_name(p: FilePath) -> LOption<LString> = "l_System_FilePath_fileName";
}

/// `Lake.Pattern.matches a self`: the pattern's `filter` applied to the value.
pub fn pattern_matches(a: Obj, p: Obj) -> bool {
    pattern_satisfies(&p, &a)
}

/// A `Bool` a closure returned.
fn bool_of(o: Obj) -> bool {
    o.unbox().is_some_and(|b| b != 0)
}

/// `p =~ val` for a `Pattern`: its `filter` applied to the value.
fn pattern_satisfies(p: &Obj, val: &Obj) -> bool {
    let filter = p.ctor().expect("a Pattern is a structure").field(0).clone();
    bool_of(Closure::from_obj(filter).apply1(val.clone()))
}

/// `Lake.PatternDescr.matches [IsPattern β α] val self`: `IsPattern` has one method, so its
/// instance is `satisfies`'s closure.
pub fn pattern_descr_matches(inst: Obj, val: Obj, d: Obj) -> bool {
    let c = d.ctor().expect("a PatternDescr is a constructor");
    match c.tag() {
        0 => !pattern_satisfies(c.field(0), &val),
        1 => LArray::<Obj>::cast_ref(c.field(0))
            .iter()
            .all(|p| pattern_satisfies(p, &val)),
        2 => LArray::<Obj>::cast_ref(c.field(0))
            .iter()
            .any(|p| pattern_satisfies(p, &val)),
        _ => bool_of(Closure::from_obj(inst).apply2(c.field(0).clone(), val)),
    }
}

/// `Lake.Pattern.ofFn f name`: the predicate as a pattern, without a description.
pub fn pattern_of_fn(f: Obj, name: Name) -> Obj {
    let none = LOption::<Obj>::none().into_obj();
    Obj::new_ctor(0, [f, name.into_obj(), none], 0).finish()
}

/// `Lake.PatternDescr.empty`: `any #[]`, matching nothing.
pub fn pattern_descr_empty() -> Obj {
    Obj::new_ctor(2, [LArray::<Obj>::new().into_obj()], 0).finish()
}

/// `Lake.PatternDescr.star`: `all #[]`, matching everything.
pub fn pattern_descr_star() -> Obj {
    Obj::new_ctor(1, [LArray::<Obj>::new().into_obj()], 0).finish()
}

/// `Lake.StrPatDescr.matches s self`.
pub fn str_pat_descr_matches(s: &LString, d: &Obj) -> bool {
    let c = d.ctor().expect("a StrPatDescr is a constructor");
    let s = s.as_bytes();
    match c.tag() {
        0 => LArray::<Obj>::cast_ref(c.field(0))
            .iter()
            .any(|x| LString::cast_ref(x).as_bytes() == s),
        1 => s.starts_with(LString::cast_ref(c.field(0)).as_bytes()),
        _ => s.ends_with(LString::cast_ref(c.field(0)).as_bytes()),
    }
}

/// `Lake.StrPatDescr.beq s`: `mem #[s]`.
pub fn str_pat_descr_beq(s: LString) -> Obj {
    Obj::new_ctor(0, [LArray::from_vec(vec![s]).into_obj()], 0).finish()
}

/// `Lake.PathPatDescr.matches path self`: the string pattern on the normalized path, its
/// extension or its file name.
pub fn path_pat_descr_matches(path: FilePath, d: Obj) -> bool {
    let c = d.ctor().expect("a PathPatDescr is a constructor");
    let p = c.field(0);
    match c.tag() {
        0 => {
            let s = normalize(path).into_obj();
            // A `FilePath` is its string (a one-field structure).
            pattern_satisfies(p, &s)
        }
        1 => extension(path)
            .get()
            .is_some_and(|e| pattern_satisfies(p, e.as_obj())),
        _ => file_name(path)
            .get()
            .is_some_and(|n| pattern_satisfies(p, n.as_obj())),
    }
}

/// `isVerLike` of a string slice.
fn ver_like(s: &str) -> bool {
    let b = s.as_bytes();
    // After an ASCII `v`, byte 1 starts a character.
    b.len() >= 2 && b[0] == b'v' && s[1..].chars().next().is_some_and(|c| c.is_ascii_digit())
}

/// `Lake.isVerLike s`: a `v` followed by a digit.
pub fn is_ver_like(s: &LString) -> bool {
    ver_like(s.as_str())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `isVerLike` as Lake's: a `v` and a digit start the string.
    #[test]
    fn version_like_strings_are_lakes() {
        for (s, want) in [
            ("v1", true),
            ("v4.36.0", true),
            ("v", false),
            ("va", false),
            ("1.0", false),
            ("", false),
            ("vé", false),
            ("V1", false),
        ] {
            assert_eq!(ver_like(s), want, "{s}");
        }
    }
}

/// `Lake.Pattern.ofFn._redArg f name`: [`pattern_of_fn`] on untyped objects.
pub fn pattern_of_fn_red_arg(f: Obj, name: Obj) -> Obj {
    pattern_of_fn(f, Name::from_obj(name))
}

/// `Lake.Pattern.matches._redArg a p`: [`pattern_matches`] without the erased types.
pub fn pattern_matches_red_arg(a: Obj, p: Obj) -> u8 {
    u8::from(pattern_matches(a, p))
}

/// `Lake.PatternDescr.empty._redArg`: [`pattern_descr_empty`] without the erased types.
pub fn pattern_descr_empty_red_arg() -> Obj {
    pattern_descr_empty()
}

/// `Lake.PatternDescr.star._redArg`: [`pattern_descr_star`] without the erased types.
pub fn pattern_descr_star_red_arg() -> Obj {
    pattern_descr_star()
}
