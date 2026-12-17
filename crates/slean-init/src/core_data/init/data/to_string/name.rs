//! Init/Data/ToString/Name.lean (Lean 4, Apache 2.0): `Name.toString` with `«»` escapes
//! (spec 002 FR29). Init/Meta/Defs.lean's private copy (`Name.Internal.Meta.toString`) computes the
//! same strings and calls these.

use crate::core_data::init::meta::defs::{is_id_first, is_letter_like, is_sub_script_alnum};
use crate::core_data::init::meta::defs::{name_get_root, name_is_inaccessible_user_name};
use crate::core_data::init::prelude::name_has_macro_scopes;
use lean_obj::closure::Closure;
use lean_obj::{LString, LeanLazy, Nat, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;

static ANONYMOUS: LeanLazy<LString> = LeanLazy::new(|| LString::new("[anonymous]"));

/// `isIdFirstAscii`.
fn is_id_first_ascii(c: u8) -> bool {
    c.is_ascii_alphabetic() || c == b'_'
}

/// `isIdRestAscii`.
fn is_id_rest_ascii(c: u8) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, b'_' | b'\'' | b'!' | b'?')
}

/// `Lean.isIdRest`.
#[lean_obj::lean_export("Lean.isIdRest", boxed)]
pub fn is_id_rest(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || matches!(c, '_' | '\'' | '!' | '?')
        || is_letter_like(c)
        || is_sub_script_alnum(c)
}

/// `needsNoEscape s`: `s` is an identifier as it stands (a non-empty string).
fn needs_no_escape(s: &str) -> bool {
    let b = s.as_bytes();
    if is_id_first_ascii(b[0]) && b[1..].iter().all(|&c| is_id_rest_ascii(c)) {
        return true;
    }
    let mut cs = s.chars();
    // `s.get 0` and `(s.toRawSubstring.drop 1).all isIdRest`
    cs.next().is_some_and(is_id_first) && cs.all(is_id_rest)
}

/// `«s»`.
fn escape(s: &str) -> LString {
    LString::new("«").append(s).append("»")
}

/// `Lean.Name.escapePart s force`: `s` as a round-trippable name component: unchanged when it is
/// an identifier (unless `force`), else between `«»`, or `none` when it contains `»`.
#[lean_obj::lean_export("Lean.Name.escapePart", boxed)]
pub fn escape_part(s: LString, force: bool) -> LOption<LString> {
    LOption::from_option(escape_part_opt(s, force))
}

fn escape_part_opt(s: LString, force: bool) -> Option<LString> {
    let t = s.as_str();
    if !t.is_empty() {
        if !force && needs_no_escape(t) {
            Some(s)
        } else if t.contains('»') {
            None
        } else {
            Some(escape(t))
        }
    } else {
        Some(escape(t))
    }
}

/// `toStringWithSep sep escape n isToken`.
fn to_string_with_sep(
    sep: &str,
    esc: bool,
    n: &Name,
    is_token: &mut dyn FnMut(&LString) -> bool,
) -> LString {
    let maybe_escape = |s: &LString, force: bool| -> LString {
        if esc {
            escape_part_opt(s.clone(), force).unwrap_or_else(|| s.clone())
        } else {
            s.clone()
        }
    };
    match n.view() {
        NameView::Str { pre, str } => {
            if matches!(pre.view(), NameView::Anonymous) {
                let t = is_token(str);
                maybe_escape(str, t)
            } else {
                let r = to_string_with_sep(sep, esc, pre, is_token);
                let r2 = r
                    .clone()
                    .append(sep)
                    .append(maybe_escape(str, false).as_str());
                if esc && is_token(&r2) {
                    r.append(sep).append(maybe_escape(str, true).as_str())
                } else {
                    r2
                }
            }
        }
        NameView::Num { pre, i } => {
            if matches!(pre.view(), NameView::Anonymous) {
                LString::new(&i.to_string())
            } else {
                to_string_with_sep(sep, esc, pre, &mut |_| false)
                    .append(sep)
                    .append(&i.to_string())
            }
        }
        _ => ANONYMOUS.get().clone(),
    }
}

/// `toStringWithToken.maybePseudoSyntax`: `_`, or a root starting with `#` or `?` (loose bound
/// variables and universe metavariables the delaborator prints).
fn maybe_pseudo_syntax(n: &Name) -> bool {
    if let NameView::Str { pre, str } = n.view()
        && matches!(pre.view(), NameView::Anonymous)
        && str.as_str() == "_"
    {
        return true;
    }
    match name_get_root(n).view() {
        NameView::Str { str, .. } => str.as_str().starts_with('#') || str.as_str().starts_with('?'),
        _ => false,
    }
}

/// `Lean.Name.toStringWithToken` over a Rust token test.
pub fn to_string_with_token_fn(
    n: &Name,
    esc: bool,
    is_token: &mut dyn FnMut(&LString) -> bool,
) -> LString {
    let esc = esc
        && !name_is_inaccessible_user_name(n.clone())
        && !name_has_macro_scopes(n)
        && !maybe_pseudo_syntax(n);
    to_string_with_sep(".", esc, n, is_token)
}

/// `Lean.Name.toStringWithToken n escape isToken`.
#[lean_obj::lean_export("Lean.Name.toStringWithToken", boxed)]
pub fn name_to_string_with_token(n: Name, esc: bool, is_token: lean_obj::Obj) -> LString {
    let f = Closure::cast_ref(&is_token);
    to_string_with_token_fn(&n, esc, &mut |s| {
        f.apply1(s.clone().into_obj()).unbox() == Some(1)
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
        f.apply1(s.clone().into_obj()).unbox() == Some(1)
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
    maybe_pseudo_syntax(n)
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

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_name_insttostring_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Name_instToString___lam__0" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Name.instToString", module = "Init.Data.ToString.Name")] pub c_l_lean_name_insttostring "Lean.Name.instToString" = { obj(p_l_lean_name_insttostring_lam_0_0()) } }
}
