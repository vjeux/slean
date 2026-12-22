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
    let r = ParseResult::<Obj, Obj>::from_obj(Closure::from_obj(p).into_apply1(it.clone()));
    // (what comes next holds the input and the value alone: `r` is let go of first)
    let (rem, a) = match r.view() {
        ParseResultView::Success { pos, res } => (pos.clone(), Some(res.clone())),
        ParseResultView::Error { pos, .. } => {
            let pos_of = Closure::cast_ref(input.pos());
            let (p0, p1) = (pos_of.apply1(it), pos_of.apply1(pos.clone()));
            if Closure::from_obj(dec_eq).into_apply2(p0, p1).unbox() != Some(1) {
                return r;
            }
            (pos.clone(), None)
        }
    };
    drop(r);
    ParseResult::from_obj(match a {
        Some(a) => Closure::from_obj(csuccess).into_apply2(a, rem),
        None => Closure::from_obj(cerror).into_apply2(Obj::boxed(0), rem),
    })
}

/// `instance : ToString Error` (Basic.lean)'s `toString` (`instToStringError._lam_0`):
/// `unexpected end of input`, or the message.
#[lean_obj::lean_export("Std.Internal.Parsec.instToStringError._lam_0", boxed)]
pub fn inst_to_string_error_lam_0(e: &Obj) -> Obj {
    use lean_types::lean_std::internal::parsec::basic::Error;
    lean_obj::LString::new(&super::string::error_text(Error::cast_ref(e))).into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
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
