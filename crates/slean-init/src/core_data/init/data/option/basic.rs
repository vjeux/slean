//! Init/Data/Option/Basic.lean (Lean 4, Apache 2.0): `Option.isNone` (spec 002 FR29).

use lean_obj::Obj;
use lean_types::prelude::*;

/// `Option.isNone o`.
#[lean_obj::lean_export("Option.isNone", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn option_is_none(o: &lean_types::Option<Obj>) -> bool {
    o.get().is_none()
}

/// `Option.isSome o`.
#[lean_obj::lean_export("Option.isSome", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn option_is_some(o: &lean_types::Option<Obj>) -> bool {
    o.get().is_some()
}

/// `Option.bind x f`: `f a` for `some a`, `none` for `none`.
#[lean_obj::lean_export("Option.bind", erased = [0, 1], red_arg(x2, x3))]
pub fn option_bind(x: lean_types::Option<Obj>, f: Obj) -> lean_types::Option<Obj> {
    use lean_obj::Value as _;
    match x.get() {
        Some(a) => {
            lean_types::Option::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(a.clone()))
        }
        None => lean_types::Option::none(),
    }
}

/// `Option.tryCatch x handle`: `x` when `some`, else `handle ()`.
#[lean_obj::lean_export("Option.tryCatch", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
pub fn option_try_catch(x: &lean_types::Option<Obj>, handle: Obj) -> lean_types::Option<Obj> {
    use lean_obj::Value as _;
    match x.get() {
        Some(_) => x.clone(),
        None => lean_types::Option::from_obj(
            lean_obj::closure::Closure::cast_ref(&handle).apply1(Obj::boxed(0)),
        ),
    }
}

// ---- The compiled lambdas of `Option`'s instances (Init/Data/Option/Basic.lean), untyped as
// compiled lambdas are (`none` is `box(0)`, `some a` constructor 1). ----

fn some(a: Obj) -> Obj {
    Obj::new_ctor(1, [a], 0).finish()
}

fn is_none(o: &Obj) -> bool {
    o.unbox() == Some(0)
}

/// `f ()` of a thunk-like closure (`Unit → α`).
fn force(f: &Obj) -> Obj {
    use lean_obj::Value as _;
    lean_obj::closure::Closure::cast_ref(f).apply1(Obj::boxed(0))
}

/// `instAlternativeOption`'s `failure` (`_lam_0`): `none`.
#[lean_obj::lean_export("instAlternativeOption._lam_0", erased = [0])]
pub fn inst_alternative_option_failure_lam() -> Obj {
    Obj::boxed(0)
}

/// `instAlternativeOption`'s `orElse x y` (`_lam_1`): `x` when `some`, else `y ()`.
#[lean_obj::lean_export("instAlternativeOption._lam_1", erased = [0], boxed)]
pub fn inst_alternative_option_or_else_lam(x: &Obj, y: Obj) -> Obj {
    if is_none(x) { force(&y) } else { x.clone() }
}

/// `instFunctorOption`'s `mapConst a o` (`_lam_0`): `some a` when `o` is `some`, else `none`.
#[lean_obj::lean_export("instFunctorOption._lam_0", erased = [0, 1])]
pub fn inst_functor_option_map_const_lam(a: Obj, o: Obj) -> Obj {
    if is_none(&o) { o } else { some(a) }
}

/// `instMonadExceptOfUnitOption`'s `throw ()` (`_lam_0`): `none`.
#[lean_obj::lean_export("instMonadExceptOfUnitOption._lam_0", erased = [0])]
pub fn inst_monad_except_of_unit_option_throw_lam(_u: Obj) -> Obj {
    Obj::boxed(0)
}

/// `instMonadOption`'s `pure a` (`_lam_0`): `some a`.
#[lean_obj::lean_export("instMonadOption._lam_0", erased = [0])]
pub fn inst_monad_option_pure_lam(a: Obj) -> Obj {
    some(a)
}

/// `instMonadOption`'s `seq f x` (`_lam_1`): `none` unless `f` is `some g` and `x ()` is
/// `some a`, then `some (g a)`.
#[lean_obj::lean_export("instMonadOption._lam_1", erased = [0, 1])]
pub fn inst_monad_option_seq_lam(f: Obj, x: Obj) -> Obj {
    use lean_obj::Value as _;
    let Some(c) = f.ctor() else {
        return Obj::boxed(0);
    };
    let g = c.field(0).clone();
    let xa = force(&x);
    match xa.ctor() {
        None => Obj::boxed(0),
        Some(a) => some(lean_obj::closure::Closure::cast_ref(&g).apply1(a.field(0).clone())),
    }
}

/// `instMonadOption`'s `seqLeft x y` (`_lam_2`): `x` when it and `y ()` are `some`, else `none`.
#[lean_obj::lean_export("instMonadOption._lam_2", erased = [0, 1], boxed)]
pub fn inst_monad_option_seq_left_lam(x: &Obj, y: Obj) -> Obj {
    if is_none(x) {
        return x.clone();
    }
    if is_none(&force(&y)) {
        Obj::boxed(0)
    } else {
        x.clone()
    }
}

/// `instMonadOption`'s `seqRight x y` (`_lam_3`): `y ()` when `x` is `some`, else `none`.
#[lean_obj::lean_export("instMonadOption._lam_3", erased = [0, 1], boxed)]
pub fn inst_monad_option_seq_right_lam(x: &Obj, y: Obj) -> Obj {
    if is_none(x) { Obj::boxed(0) } else { force(&y) }
}
