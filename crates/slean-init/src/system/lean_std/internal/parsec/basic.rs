//! `Std.Internal.Parsec.Basic` (src/Std/Internal/Parsec/Basic.lean).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};
use lean_types::lean_std::internal::parsec::basic::{
    Input, InputApi as _, ParseResult, ParseResultView,
};

/// `Std.Internal.Parsec.tryCatch p csuccess cerror it`: `p it`, then `csuccess a rem` on success;
/// on failure `cerror () rem` when `p` consumed nothing (`Input.pos it = Input.pos rem`, compared
/// with the position type's `DecidableEq` instance `dec_eq`), else `p`'s error.
#[lean_obj::lean_export("Std.Internal.Parsec.tryCatch", erased = [0, 1, 2, 3, 7], boxed, red_arg(x4, x6, x8, x9, x10, x11))]
pub fn try_catch(
    dec_eq: Obj,
    _inst: &Obj,
    input: Input<Obj>,
    p: Obj,
    csuccess: Obj,
    cerror: Obj,
    it: Obj,
) -> ParseResult<Obj, Obj> {
    let r = ParseResult::<Obj, Obj>::from_obj(Closure::cast_ref(&p).apply1(it.clone()));
    match r.view() {
        ParseResultView::Success { pos, res } => {
            let (rem, a) = (pos.clone(), res.clone());
            ParseResult::from_obj(Closure::cast_ref(&csuccess).apply2(a, rem))
        }
        ParseResultView::Error { pos, .. } => {
            let rem = pos.clone();
            let pos_of = Closure::cast_ref(input.pos());
            let (p0, p1) = (pos_of.apply1(it), pos_of.apply1(rem.clone()));
            if Closure::cast_ref(&dec_eq).apply2(p0, p1).unbox() == Some(1) {
                ParseResult::from_obj(Closure::cast_ref(&cerror).apply2(Obj::boxed(0), rem))
            } else {
                r
            }
        }
    }
}

/// `instance : ToString Error` (Basic.lean)'s `toString` (`instToStringError._lam_0`):
/// `unexpected end of input`, or the message.
#[lean_obj::lean_export("Std.Internal.Parsec.instToStringError._lam_0", boxed)]
pub fn inst_to_string_error_lam_0(e: &Obj) -> Obj {
    use lean_types::lean_std::internal::parsec::basic::Error;
    lean_obj::LString::new(&super::string::error_text(Error::cast_ref(e))).into_obj()
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_std_internal_parsec_insttostringerror_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Internal_Parsec_instToStringError___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Internal.Parsec.instToStringError", module = "Std.Internal.Parsec.Basic")] pub c_l_std_internal_parsec_insttostringerror "Std.Internal.Parsec.instToStringError" = { obj(p_l_std_internal_parsec_insttostringerror_lam_0_boxed_0()) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "basic/derived.rs"]
pub mod derived;
