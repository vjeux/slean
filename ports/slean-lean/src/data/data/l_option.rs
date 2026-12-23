//! Lean/Data/LOption.lean: `none`, `some a` and `undef`.

use lean_obj::Obj;
use lean_types::lean::data::l_option::{LOption, LOptionApi, LOptionView};
use lean_types::prelude::*;

type LeanOption<T> = lean_types::Option<T>;

/// `LOption.toOption a`: `some a` stays, the others are `none`.
#[lean_obj::lean_export("Lean.LOption.toOption", erased = [0], red_arg(x1))]
pub fn to_option(a: LOption<Obj>) -> LeanOption<Obj> {
    match a.view() {
        LOptionView::Some { a0 } => LeanOption::from_option(Some(a0.clone())),
        _ => LeanOption::from_option(None),
    }
}
/// `Option.toLOption a`.
#[lean_obj::lean_export("Lean.Option.toLOption", erased = [0], red_arg(x1))]
pub fn option_to_loption(a: LeanOption<Obj>) -> LOption<Obj> {
    match a.get() {
        Some(x) => LOption::some(x.clone()),
        None => LOption::none(),
    }
}

/// `toLOptionM x` (src/Lean/Data/LOption.lean): `return (← x).toLOption`.
#[lean_obj::lean_export("Lean.toLOptionM", erased = [0, 1], red_arg(x2, x3))]
pub fn to_loption_m(inst: lean_types::init::prelude::Monad<Obj>, x: Obj) -> Obj {
    let d = crate::data::monad::Dict::new(&inst);
    d.bind_with(x, vec![d.inst()], |c, b| {
        let o = option_to_loption(LeanOption::<Obj>::from_obj(b));
        crate::data::monad::Dict::of(&c[0]).pure(lean_obj::Value::into_obj(o))
    })
}

/// `instance [ToString α] : ToString (LOption α)` (src/Lean/Data/LOption.lean): `none`, `undef`
/// and `(some a)`. A one-field class is its method: the instance is the closure.
#[lean_obj::lean_export("Lean.instToStringLOption", erased = [0], red_arg(x1))]
pub fn inst_to_string_l_option(
    inst: lean_types::init::data::to_string::basic::ToString<Obj>,
) -> lean_types::init::data::to_string::basic::ToString<LOption<Obj>> {
    use lean_obj::Value as _;
    let f = lean_obj::closure::Closure::from_fn_with(vec![inst.into_obj()], 1, |c, mut args| {
        let a = LOption::<Obj>::from_obj(args.remove(0));
        let s = match a.view() {
            LOptionView::None => lean_obj::LString::new("none"),
            LOptionView::Undef => lean_obj::LString::new("undef"),
            LOptionView::Some { a0 } => {
                let t = lean_obj::closure::Closure::from_obj(c[0].take()).into_apply1(a0.clone());
                let t = lean_obj::LString::from_obj(t);
                lean_obj::LString::new(&format!("(some {})", t.as_str()))
            }
        };
        s.into_obj()
    });
    lean_types::init::data::to_string::basic::ToString::from_obj(f.into_obj())
}
