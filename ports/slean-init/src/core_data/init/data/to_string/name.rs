//! Init/Data/ToString/Name.lean (Lean 4, Apache 2.0): `Name.toString` with `«»` escapes
//! (spec 002 FR29). Init/Meta/Defs.lean's private copy (`Name.Internal.Meta.toString`) computes the
//! same strings and calls these.

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::prelude::*;
use slean_base::chars::{self, is_id_rest_ascii};
use slean_base::names::{self, Part};

type LOption<T> = lean_types::Option<T>;

/// `Lean.isIdRest`.
#[lean_obj::lean_export("Lean.isIdRest", boxed)]
pub fn is_id_rest(c: char) -> bool {
    chars::is_id_rest(c)
}

/// `Lean.Name.escapePart s force`: `s` as a round-trippable name component: unchanged when it is
/// an identifier (unless `force`), else between `«»`, or `none` when it contains `»`.
#[lean_obj::lean_export("Lean.Name.escapePart", boxed)]
pub fn escape_part(s: LString, force: bool) -> LOption<LString> {
    LOption::from_option(escape_part_opt(s, force))
}

fn escape_part_opt(s: LString, force: bool) -> Option<LString> {
    use std::borrow::Cow;
    match names::quoted(s.as_bytes(), force)? {
        Cow::Borrowed(_) => Some(s),
        Cow::Owned(quoted) => Some(LString::from_bytes(&quoted)),
    }
}

/// `toStringWithSep sep escape n isToken`.
pub fn to_string_with_sep(
    sep: &str,
    esc: bool,
    n: &Name,
    is_token: &mut dyn FnMut(&[u8]) -> bool,
) -> LString {
    let string = |parts: &[Part<'_>]| names::joined(parts, sep, esc, is_token);
    LString::from_bytes(&lean_types::names::parts(n, string))
}

/// `Lean.Name.toStringWithToken` over a Rust token test.
pub fn to_string_with_token_fn(
    n: &Name,
    esc: bool,
    is_token: &mut dyn FnMut(&[u8]) -> bool,
) -> LString {
    let string = |parts: &[Part<'_>]| names::string(parts, esc, is_token);
    LString::from_bytes(&lean_types::names::parts(n, string))
}

/// `Lean.Name.toStringWithToken n escape isToken`.
#[lean_obj::lean_export("Lean.Name.toStringWithToken", boxed)]
pub fn name_to_string_with_token(n: Name, esc: bool, is_token: lean_obj::Obj) -> LString {
    let f = Closure::cast_ref(&is_token);
    to_string_with_token_fn(&n, esc, &mut |s| {
        f.apply1(LString::from_bytes(s).into_obj()).unbox() == Some(1)
    })
}

/// `Lean.Name.toString n escape`.
#[lean_obj::lean_export("Lean.Name.toString", boxed)]
pub fn name_to_string(n: Name, esc: bool) -> LString {
    to_string_with_token_fn(&n, esc, &mut |_| false)
}

/// `Name.toStringWithSep sep escape n` specialized for `Name.toString`'s `toStringWithToken`
/// (`toStringWithSep._at_.toStringWithToken._at_.toString.spec_0.spec_0`, untyped as
/// compiler-made functions are): no name part is a token.
#[lean_obj::lean_export(
    "Lean.Name.toStringWithSep._at_.Lean.Name.toStringWithToken._at_.Lean.Name.toString.spec_0.spec_0",
    boxed
)]
pub fn to_string_with_sep_no_tokens(
    sep: &lean_obj::Obj,
    escape: u8,
    n: lean_obj::Obj,
) -> lean_obj::Obj {
    let sep = LString::cast_ref(sep);
    to_string_with_sep(sep.as_str(), escape != 0, &Name::from_obj(n), &mut |_| {
        false
    })
    .into_obj()
}

/// `Lean.Name.toStringWithSep sep escape n isToken`.
#[lean_obj::lean_export("Lean.Name.toStringWithSep", boxed)]
pub fn name_to_string_with_sep(
    sep: &LString,
    escape: bool,
    n: Name,
    is_token: lean_obj::Obj,
) -> LString {
    let f = Closure::cast_ref(&is_token);
    to_string_with_sep(sep.as_str(), escape, &n, &mut |s| {
        f.apply1(LString::from_bytes(s).into_obj()).unbox() == Some(1)
    })
}

/// `needsNoEscapeAsciiRest s i` (private): every byte of `s` from `i` on is an ASCII identifier
/// byte (`isIdRestAscii`).
#[lean_obj::lean_export(
    "_private.Init.Data.ToString.Name.0.Lean.Name.needsNoEscapeAsciiRest",
    boxed
)]
pub fn name_needs_no_escape_ascii_rest(s: &LString, i: Nat) -> bool {
    let start = i.to_u64().map_or(usize::MAX, |i| i as usize);
    s.as_bytes()
        .get(start..)
        .is_none_or(|rest| rest.iter().all(|&c| is_id_rest_ascii(c)))
}

/// `toStringWithSep.maybeEscape escape s force` (local): `s` escaped when `escape` (as
/// `escapePart s force`, unchanged when that fails).
#[lean_obj::lean_export(
    "_private.Init.Data.ToString.Name.0.Lean.Name.toStringWithSep.maybeEscape",
    boxed
)]
pub fn name_maybe_escape(escape: bool, s: LString, force: bool) -> LString {
    if !escape {
        return s;
    }
    escape_part_opt(s.clone(), force).unwrap_or(s)
}

/// `toStringWithToken.maybePseudoSyntax n` (local).
#[lean_obj::lean_export(
    "_private.Init.Data.ToString.Name.0.Lean.Name.toStringWithToken.maybePseudoSyntax",
    boxed
)]
pub fn name_maybe_pseudo_syntax(n: &Name) -> bool {
    lean_types::names::parts(n, names::is_pseudo_syntax)
}

/// `Name.toStringWithToken` specialized for `Name.toString` (`_at_.toString.spec_0 n escape`,
/// untyped): no component is a token.
#[lean_obj::lean_export("Lean.Name.toStringWithToken._at_.Lean.Name.toString.spec_0", boxed)]
pub fn name_to_string_with_token_no_tokens(n: lean_obj::Obj, escape: u8) -> lean_obj::Obj {
    name_to_string(Name::from_obj(n), escape != 0).into_obj()
}

/// `Lean.Name.instToString`'s `toString n` (`_lam_0`): `n.toString` (escaped).
#[lean_obj::lean_export("Lean.Name.instToString._lam_0")]
pub fn name_inst_to_string_lam(n: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    name_to_string(Name::from_obj(n), true).into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_name_insttostring_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Name_instToString___lam__0" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Name.instToString", module = "Init.Data.ToString.Name")] pub c_l_lean_name_insttostring "Lean.Name.instToString" = { obj(p_l_lean_name_insttostring_lam_0_0()) } }
}
