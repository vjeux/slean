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
use slean_base::names::NameLit;

lean_obj::import! {
    /// `System.FilePath.normalize`
    fn normalize(p: FilePath) -> FilePath = "l_System_FilePath_normalize";
    /// `System.FilePath.extension` (its path owned)
    fn extension(p: FilePath) -> LOption<LString> = "l_System_FilePath_extension";
    /// `System.FilePath.fileName` (its path owned)
    fn file_name(p: FilePath) -> LOption<LString> = "l_System_FilePath_fileName";
}

/// `Lake.Pattern.matches a self`: the pattern's `filter` applied to the value.
#[lean_obj::lean_export("Lake.Pattern.matches", erased = [0, 1], boxed)]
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
    bool_of(Closure::from_obj(filter).into_apply1(val.clone()))
}

/// `Lake.PatternDescr.matches [IsPattern β α] val self`: `IsPattern` has one method, so its
/// instance is `satisfies`'s closure.
#[lean_obj::lean_export("Lake.PatternDescr.matches", erased = [0, 1], boxed, red_arg(x2, x3, x4), red_arg_boxed)]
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
        _ => bool_of(Closure::from_obj(inst).into_apply2(c.field(0).clone(), val)),
    }
}

/// `Lake.Pattern.ofFn f name`: the predicate as a pattern, without a description.
#[lean_obj::lean_export("Lake.Pattern.ofFn", erased = [0, 1])]
pub fn pattern_of_fn(f: Obj, name: Name) -> Obj {
    let none = LOption::<Obj>::none().into_obj();
    Obj::new_ctor(0, [f, name.into_obj(), none], 0).finish()
}

/// `Lake.PatternDescr.empty`: `any #[]`, matching nothing.
#[lean_obj::lean_export("Lake.PatternDescr.empty", erased = [0, 1])]
pub fn pattern_descr_empty() -> Obj {
    Obj::new_ctor(2, [LArray::<Obj>::new().into_obj()], 0).finish()
}

/// `Lake.PatternDescr.star`: `all #[]`, matching everything.
#[lean_obj::lean_export("Lake.PatternDescr.star", erased = [0, 1])]
pub fn pattern_descr_star() -> Obj {
    Obj::new_ctor(1, [LArray::<Obj>::new().into_obj()], 0).finish()
}

/// `Lake.StrPatDescr.matches s self`.
#[lean_obj::lean_export("Lake.StrPatDescr.matches", boxed)]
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
#[lean_obj::lean_export("Lake.StrPatDescr.beq")]
pub fn str_pat_descr_beq(s: LString) -> Obj {
    Obj::new_ctor(0, [LArray::from_vec(vec![s]).into_obj()], 0).finish()
}

/// `Lake.PathPatDescr.matches path self`: the string pattern on the normalized path, its
/// extension or its file name.
#[lean_obj::lean_export("Lake.PathPatDescr.matches", boxed)]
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
#[lean_obj::lean_export("Lake.isVerLike", boxed)]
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
#[lean_obj::lean_export("Lake.Pattern.ofFn._redArg")]
pub fn pattern_of_fn_red_arg(f: Obj, name: Obj) -> Obj {
    pattern_of_fn(f, Name::from_obj(name))
}

/// `Lake.Pattern.matches._redArg a p`: [`pattern_matches`] without the erased types.
#[lean_obj::lean_export("Lake.Pattern.matches._redArg", boxed)]
pub fn pattern_matches_red_arg(a: Obj, p: Obj) -> u8 {
    u8::from(pattern_matches(a, p))
}

/// `Lake.PatternDescr.empty._redArg`: [`pattern_descr_empty`] without the erased types.
#[lean_obj::lean_export("Lake.PatternDescr.empty._redArg", world, boxed)]
pub fn pattern_descr_empty_red_arg() -> Obj {
    pattern_descr_empty()
}

/// `Lake.PatternDescr.star._redArg`: [`pattern_descr_star`] without the erased types.
#[lean_obj::lean_export("Lake.PatternDescr.star._redArg", world, boxed)]
pub fn pattern_descr_star_red_arg() -> Obj {
    pattern_descr_star()
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn is_ver_like_pap() -> lean_obj::closure::Closure = "l_Lake_isVerLike___boxed" / 1;
    pap fn str_pat_mem_pap() -> lean_obj::closure::Closure = "l_Lake_StrPat_mem" / 1;
    pap fn coe_array_string_descr_pap() -> lean_obj::closure::Closure = "l_Lake_instCoeArrayStringStrPatDescr___lam__0" / 1;
    pap fn str_pat_beq_pap() -> lean_obj::closure::Closure = "l_Lake_StrPat_beq" / 1;
    pap fn str_pat_descr_beq_pap() -> lean_obj::closure::Closure = "l_Lake_StrPatDescr_beq" / 1;
    pap fn path_pat_descr_matches_pap() -> lean_obj::closure::Closure = "l_Lake_PathPatDescr_matches___boxed" / 2;
    pap fn str_pat_descr_matches_pap() -> lean_obj::closure::Closure = "l_Lake_StrPatDescr_matches___boxed" / 2;
    pap fn flip_pap(alpha: Obj, beta: Obj, phi: Obj, f: Obj) -> lean_obj::closure::Closure = "l_flip" / 6;
    pap fn default_filter_pap() -> lean_obj::closure::Closure = "l_Lake_instInhabitedPattern_default__1___redArg___lam__0___boxed" / 1;
}

fn name1(s: NameLit) -> Obj {
    slean_lean::data::names::of(s).into_obj()
}

/// `Pattern.mk filter name none`.
fn pattern(filter: Obj, name: Obj) -> Obj {
    Obj::new_ctor(0, [filter, name, Obj::boxed(0)], 0).finish()
}

/// `Lake.StrPat.verLike`: `.ofFn isVerLike `verLike`.
#[lean_obj::lean_export("Lake.StrPat.verLike", module = "Lake.Config.Pattern")]
pub fn str_pat_ver_like() -> Obj {
    pattern(is_ver_like_pap().into_obj(), name1(name!("verLike")))
}

/// `Lake.defaultVersionTags`: `.ofFn isVerLike `default`.
#[lean_obj::lean_export("Lake.defaultVersionTags", module = "Lake.Config.Pattern")]
pub fn default_version_tags() -> Obj {
    pattern(is_ver_like_pap().into_obj(), name1(name!("default")))
}

/// `Lake.versionTagPresets`: `verLike` and `default` by name.
#[lean_obj::lean_export("Lake.versionTagPresets", module = "Lake.Config.Pattern")]
pub fn version_tag_presets() -> Obj {
    let m = slean_lean::data::data::name_map::basic::name_map_insert(
        Obj::boxed(1),
        lean_name!("verLike"),
        str_pat_ver_like(),
    );
    slean_lean::data::data::name_map::basic::name_map_insert(
        m.into_obj(),
        lean_name!("default"),
        default_version_tags(),
    )
    .into_obj()
}

/// `Lake.instCoeArrayStringStrPat`: `⟨.mem⟩`.
#[lean_obj::lean_export("Lake.instCoeArrayStringStrPat", module = "Lake.Config.Pattern")]
pub fn inst_coe_array_string_str_pat() -> Obj {
    str_pat_mem_pap().into_obj()
}

/// `Lake.instCoeArrayStringStrPatDescr`: `⟨.mem⟩`.
#[lean_obj::lean_export("Lake.instCoeArrayStringStrPatDescr", module = "Lake.Config.Pattern")]
pub fn inst_coe_array_string_str_pat_descr() -> Obj {
    coe_array_string_descr_pap().into_obj()
}

/// `Lake.instCoeStringStrPat`: `⟨.beq⟩`.
#[lean_obj::lean_export("Lake.instCoeStringStrPat", module = "Lake.Config.Pattern")]
pub fn inst_coe_string_str_pat() -> Obj {
    str_pat_beq_pap().into_obj()
}

/// `Lake.instCoeStringStrPatDescr`: `⟨.beq⟩`.
#[lean_obj::lean_export("Lake.instCoeStringStrPatDescr", module = "Lake.Config.Pattern")]
pub fn inst_coe_string_str_pat_descr() -> Obj {
    str_pat_descr_beq_pap().into_obj()
}

/// `Lake.instIsPatternPathPatDescrFilePath`: `⟨flip PathPatDescr.matches⟩`.
#[lean_obj::lean_export(
    "Lake.instIsPatternPathPatDescrFilePath",
    module = "Lake.Config.Pattern"
)]
pub fn inst_is_pattern_path_pat_descr_file_path() -> Obj {
    let e = || Obj::boxed(0);
    flip_pap(e(), e(), e(), path_pat_descr_matches_pap().into_obj()).into_obj()
}

/// `Lake.instIsPatternStrPatDescrString`: `⟨flip StrPatDescr.matches⟩`.
#[lean_obj::lean_export("Lake.instIsPatternStrPatDescrString", module = "Lake.Config.Pattern")]
pub fn inst_is_pattern_str_pat_descr_string() -> Obj {
    let e = || Obj::boxed(0);
    flip_pap(e(), e(), e(), str_pat_descr_matches_pap().into_obj()).into_obj()
}

/// `Lake.instInhabitedStrPatDescr.default` and `Lake.instInhabitedStrPatDescr`: the derived
/// `.mem #[]`.
pub fn inst_inhabited_str_pat_descr() -> Obj {
    Obj::new_ctor(0, [lean_obj::LArray::<Obj>::new().into_obj()], 0).finish()
}

/// `Lake.instInhabitedPathPatDescr.default` and `Lake.instInhabitedPathPatDescr`: the derived
/// `.path default`, the default pattern matching nothing.
pub fn inst_inhabited_path_pat_descr() -> Obj {
    Obj::new_ctor(
        0,
        [pattern(default_filter_pap().into_obj(), Obj::boxed(0))],
        0,
    )
    .finish()
}

// ----- The instances' lambdas (the closures' code, exported for the instance paps).

/// `Lake.instCoeArrayStringStrPatDescr._lam_0`: `StrPatDescr.mem`.
#[lean_obj::lean_export("Lake.instCoeArrayStringStrPatDescr._lam_0")]
pub fn inst_coe_array_string_str_pat_descr_lam_0(xs: Obj) -> Obj {
    Obj::new_ctor(0, [xs], 0).finish()
}

/// `Lake.instInhabitedPattern.default_1._redArg._lam_0`: the default filter (`default`:
/// `false`).
#[lean_obj::lean_export("Lake.instInhabitedPattern.default_1._redArg._lam_0", boxed)]
pub fn inst_inhabited_pattern_default_1_lam_0(_a: &Obj) -> u8 {
    0
}

/// `Lake.PathPatDescr.eq p`: `.path p.toString`, the string as the pattern `StrPat.beq` that it's coerced to (a path is its string).
#[lean_obj::lean_export("Lake.PathPatDescr.eq")]
pub fn path_pat_descr_eq(p: lean_types::init::system::file_path::FilePath) -> Obj {
    let p = str_pat_beq(LString::from_obj(p.into_obj()));
    Obj::new_ctor(0, [p], 0).finish()
}

// ----- `StrPat.mem` and `StrPat.beq` (inline definitions, their filters' lambdas included)

lean_obj::import! {
    pap fn str_pat_mem_lam_0_pap(inst: Obj, descr: Obj) -> lean_obj::closure::Closure = "l_Lake_StrPat_mem___lam__0___boxed" / 3;
    pap fn str_pat_beq_lam_0_pap(s: Obj) -> lean_obj::closure::Closure = "l_Lake_StrPat_beq___lam__0___boxed" / 2;
}

/// `Lake.StrPat.mem._lam_0 inst descr s`: the pattern's filter, `descr.matches s`.
#[lean_obj::lean_export("Lake.StrPat.mem._lam_0", boxed)]
pub fn str_pat_mem_lam_0(inst: Obj, descr: Obj, s: Obj) -> u8 {
    pattern_descr_matches(inst, s, descr) as u8
}

/// `Lake.StrPat.mem xs`: `StrPatDescr.mem xs` as an unnamed pattern filtering by it.
#[lean_obj::lean_export("Lake.StrPat.mem")]
pub fn str_pat_mem(xs: LArray<LString>) -> Obj {
    let xs = xs.into_obj();
    // `PatternDescr.coe (StrPatDescr.mem xs)`.
    let descr = Obj::new_ctor(3, [Obj::new_ctor(0, [xs], 0).finish()], 0).finish();
    let filter = str_pat_mem_lam_0_pap(inst_is_pattern_str_pat_descr_string(), descr.clone());
    let some = Obj::new_ctor(1, [descr], 0).finish();
    Obj::new_ctor(0, [filter.into_obj(), Obj::boxed(0), some], 0).finish()
}

/// `Lake.StrPat.beq._lam_0 s x`: the pattern's filter, `x == s`.
#[lean_obj::lean_export("Lake.StrPat.beq._lam_0", boxed)]
pub fn str_pat_beq_lam_0(s: &Obj, x: &Obj) -> u8 {
    (LString::cast_ref(x).as_bytes() == LString::cast_ref(s).as_bytes()) as u8
}

/// `Lake.StrPat.beq s`: the pattern `beq` matching `s` (described as `StrPatDescr.beq s`).
#[lean_obj::lean_export("Lake.StrPat.beq")]
pub fn str_pat_beq(s: LString) -> Obj {
    let filter = str_pat_beq_lam_0_pap(s.clone().into_obj());
    let descr = Obj::new_ctor(3, [str_pat_descr_beq(s)], 0).finish();
    let some = Obj::new_ctor(1, [descr], 0).finish();
    Obj::new_ctor(0, [filter.into_obj(), name1(name!("beq")), some], 0).finish()
}

/// `Lake.Pattern.star._redArg._lam_0`: `star`'s filter, `fun _ => true`.
#[lean_obj::lean_export("Lake.Pattern.star._redArg._lam_0", boxed)]
pub fn pattern_star_lam_0(_a: &Obj) -> u8 {
    1
}

lean_obj::import! {
    pap fn pattern_star_filter() -> Closure = "l_Lake_Pattern_star___redArg___lam__0___boxed" / 1;
}

/// `Lake.Pattern.star`, a closed term built once (spec 002 FR16).
static PATTERN_STAR: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::prelude::NameApi;
    let name = Name::str(Name::anonymous(), LString::new("star"));
    let descr = LOption::some(pattern_descr_star()).into_obj();
    Obj::new_ctor(
        0,
        [pattern_star_filter().into_obj(), name.into_obj(), descr],
        0,
    )
    .finish()
});

/// `Lake.Pattern.star._redArg`: `{filter := fun _ => true, descr? := some .star, name := `star}`.
#[lean_obj::lean_export("Lake.Pattern.star._redArg", world, boxed)]
pub fn pattern_star_red_arg() -> Obj {
    PATTERN_STAR.get().clone()
}

/// `Lake.Pattern.star`: [`pattern_star_red_arg`], whatever the types.
#[lean_obj::lean_export("Lake.Pattern.star", erased = [0, 1])]
pub fn pattern_star() -> Obj {
    pattern_star_red_arg()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::ctor;
    lean_obj::import! {
        fn f_l_lake_instinhabitedpattern_default_1_redarg() -> lean_obj::Obj = "l_Lake_instInhabitedPattern_default__1___redArg";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instInhabitedPathPatDescr", module = "Lake.Config.Pattern")] pub c_l_lake_instinhabitedpathpatdescr "Lake.instInhabitedPathPatDescr" = { c_l_lake_instinhabitedpathpatdescr_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instInhabitedPathPatDescr.default", module = "Lake.Config.Pattern")] pub c_l_lake_instinhabitedpathpatdescr_default "Lake.instInhabitedPathPatDescr.default" = {
        let v248_x_1 = f_l_lake_instinhabitedpattern_default_1_redarg();
        ctor(0, [v248_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "pattern/derived.rs"]
pub mod derived;
