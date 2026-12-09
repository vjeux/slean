//! Lean/Data/LOption.lean: `none`, `some a` and `undef`.

use lean_obj::Obj;
use lean_types::lean::data::l_option::{LOption, LOptionApi, LOptionView};
use lean_types::prelude::*;

type LeanOption<T> = lean_types::Option<T>;

/// `LOption.toOption a`: `some a` stays, the others are `none`.
pub fn to_option(a: LOption<Obj>) -> LeanOption<Obj> {
    match a.view() {
        LOptionView::Some { a0 } => LeanOption::from_option(Some(a0.clone())),
        _ => LeanOption::from_option(None),
    }
}
/// `Option.toLOption a`.
pub fn option_to_loption(a: LeanOption<Obj>) -> LOption<Obj> {
    match a.get() {
        Some(x) => LOption::some(x.clone()),
        None => LOption::none(),
    }
}
