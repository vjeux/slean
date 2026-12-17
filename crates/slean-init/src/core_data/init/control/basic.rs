//! `Init.Control.Basic` (`src/Init/Control/Basic.lean`), its monadic functions: `Functor.mapRev`
//! and `discard`, `Bind.bindLeft`/`kleisliLeft`/`kleisliRight`, `ForInStep.value`, `guard`,
//! `optional`, `control`/`controlAt`, and the instances `instForInOfForIn'`,
//! `instMonadControlTOfMonadControl`, `instMonadControlTOfPure`, `instOrElseOfAlternative`,
//! `instToBoolBool` (core_data lane, ported by perf-meta as agreed with frontend; spec 002 FR29).
//! The module's `macro_rules`, unexpanders and syntax constants are not ported: cold code, which
//! forwards to the compiled original (DEC-15's tail).

use super::dict::{app_bind, app_e1, app1, erased, pap, proj, some, unit};
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};
use lean_types::init::control::basic::{Alternative, MonadControl, MonadControlT};
use lean_types::init::core::{ForIn, ForIn_, ForInStep};
use lean_types::init::prelude::{Bind, Functor, Membership, OrElse};

lean_obj::import! {
    pap fn p_for_in_lam_0() -> Closure = "l_instForInOfForIn_x27___redArg___lam__0" / 4;
    pap fn p_for_in_lam_1() -> Closure = "l_instForInOfForIn_x27___redArg___lam__1" / 5;
    pap fn p_control_t_lam_0() -> Closure = "l_instMonadControlTOfMonadControl___redArg___lam__0" / 4;
    pap fn p_control_t_lam_1() -> Closure = "l_instMonadControlTOfMonadControl___redArg___lam__1" / 3;
    pap fn p_control_t_lam_2() -> Closure = "l_instMonadControlTOfMonadControl___redArg___lam__2" / 3;
    pap fn p_control_t_lam_3() -> Closure = "l_instMonadControlTOfMonadControl___redArg___lam__3" / 4;
    pap fn p_control_t_lam_4() -> Closure = "l_instMonadControlTOfMonadControl___redArg___lam__4" / 4;
    pap fn p_control_pure_lam_0_boxed() -> Closure = "l_instMonadControlTOfPure___redArg___lam__0___boxed" / 2;
    pap fn p_control_pure_lam_1() -> Closure = "l_instMonadControlTOfPure___redArg___lam__1" / 3;
    pap fn p_control_pure_lam_2() -> Closure = "l_instMonadControlTOfPure___redArg___lam__2" / 3;
    pap fn p_optional_lam_0() -> Closure = "l_optional___redArg___lam__0" / 1;
    pap fn p_optional_lam_1() -> Closure = "l_optional___redArg___lam__1" / 2;
}

/// `f a b`.
fn app2(f: &Obj, a: Obj, b: Obj) -> Obj {
    Closure::cast_ref(f).apply2(a, b)
}

/// `Functor.mapRev x f := f <$> x` (`<&>`).
#[lean_obj::lean_export("Functor.mapRev", erased = [0, 2, 3], red_arg(x1, x4, x5))]
pub fn functor_map_rev(functor: Functor<Obj>, x: Obj, f: Obj) -> Obj {
    let functor = functor.into_obj();
    Closure::from_obj(proj(&functor, 0)).apply(vec![erased(), erased(), f, x])
}

/// `Functor.discard x := Functor.mapConst PUnit.unit x`.
#[lean_obj::lean_export("Functor.discard", erased = [0, 1], red_arg(x2, x3))]
pub fn functor_discard(functor: Functor<Obj>, x: Obj) -> Obj {
    let functor = functor.into_obj();
    Closure::from_obj(proj(&functor, 1)).apply(vec![erased(), erased(), unit(), x])
}

/// `Bind.bindLeft f x := x >>= f` (`=<<`), over the `Bind` instance (its `bind`).
#[lean_obj::lean_export("Bind.bindLeft", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn bind_bind_left(bind: Bind<Obj>, f: Obj, x: Obj) -> Obj {
    let bind = bind.into_obj();
    app_bind(&bind, x, f)
}

/// `Bind.kleisliRight f g a := f a >>= g` (`>=>`).
#[lean_obj::lean_export("Bind.kleisliRight", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn bind_kleisli_right(bind: Bind<Obj>, f: Obj, g: Obj, a: Obj) -> Obj {
    let bind = bind.into_obj();
    app_bind(&bind, app1(&f, a), g)
}

/// `Bind.kleisliLeft g f a := f a >>= g` (`<=<`).
#[lean_obj::lean_export("Bind.kleisliLeft", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn bind_kleisli_left(bind: Bind<Obj>, g: Obj, f: Obj, a: Obj) -> Obj {
    let bind = bind.into_obj();
    app_bind(&bind, app1(&f, a), g)
}

/// `ForInStep.value`: the value of `.done` or `.yield`.
#[lean_obj::lean_export("ForInStep.value", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn for_in_step_value(step: &ForInStep<Obj>) -> Obj {
    let step = step.obj();
    proj(step, 0)
}

/// `guard p := if p then pure () else failure`, over the `Alternative` instance.
#[lean_obj::lean_export("guard", erased = [0, 2], boxed, red_arg(x1, x3), red_arg_boxed)]
pub fn guard(alternative: Alternative<Obj>, p: bool) -> Obj {
    let alternative = alternative.into_obj();
    if p {
        let pure = proj(&proj(&alternative, 0), 1);
        app_e1(&pure, unit())
    } else {
        Closure::from_obj(proj(&alternative, 1)).apply1(erased())
    }
}

/// `optional x := some <$> x <|> pure none`.
#[lean_obj::lean_export("optional", erased = [0, 2], red_arg(x1, x3))]
pub fn optional(alternative: Alternative<Obj>, x: Obj) -> Obj {
    let alternative = alternative.into_obj();
    let applicative = proj(&alternative, 0);
    let map = proj(&proj(&applicative, 0), 0);
    let or_else = proj(&alternative, 2);
    let k = pap(p_optional_lam_1(), vec![proj(&applicative, 1)]);
    let mapped =
        Closure::from_obj(map).apply(vec![erased(), erased(), p_optional_lam_0().into_obj(), x]);
    Closure::from_obj(or_else).apply(vec![erased(), mapped, k])
}

/// `some` (`optional`'s `_redArg._lam_0`).
#[lean_obj::lean_export("optional._redArg._lam_0")]
pub fn optional_lam_0(a: Obj) -> Obj {
    some(a)
}

/// `fun _ => pure none` (`optional`'s `_redArg._lam_1`).
#[lean_obj::lean_export("optional._redArg._lam_1")]
pub fn optional_lam_1(pure: Obj, _u: Obj) -> Obj {
    app_e1(&pure, Obj::boxed(0))
}

/// `instance [ForIn' m ρ α d] : ForIn m ρ α`: `forIn x b f := forIn' x b fun a _ => f a`.
#[lean_obj::lean_export("instForInOfForIn'", erased = [0, 1, 2], red_arg(x4))]
pub fn inst_for_in_of_for_in2(
    _membership: Membership<Obj>,
    for_in2: ForIn_<Obj, Obj>,
) -> ForIn<Obj, Obj> {
    let for_in2 = for_in2.into_obj();
    ForIn::from_obj({ pap(p_for_in_lam_1(), vec![for_in2]) })
}

/// `fun a _ => f a` (its `_redArg._lam_0`).
#[lean_obj::lean_export("instForInOfForIn'._redArg._lam_0", erased = [2])]
pub fn inst_for_in_lam_0(f: Obj, a: Obj, b: Obj) -> Obj {
    app2(&f, a, b)
}

/// `forIn x b f` (its `_redArg._lam_1`).
#[lean_obj::lean_export("instForInOfForIn'._redArg._lam_1", erased = [1])]
pub fn inst_for_in_lam_1(for_in2: Obj, x: Obj, b: Obj, f: Obj) -> Obj {
    let g = pap(p_for_in_lam_0(), vec![f]);
    Closure::from_obj(for_in2).apply(vec![erased(), x, b, g])
}

/// `instance [MonadControl n o] [MonadControlT m n] : MonadControlT m o`.
#[lean_obj::lean_export("instMonadControlTOfMonadControl", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn inst_monad_control_t_of_monad_control(
    outer: MonadControl<Obj>,
    inner: MonadControlT<Obj, Obj>,
) -> MonadControlT<Obj, Obj> {
    let outer = outer.into_obj();
    let inner = inner.into_obj();
    MonadControlT::from_obj({
        Obj::new_ctor(
            0,
            [
                pap(p_control_t_lam_3(), vec![outer.clone(), inner.clone()]),
                pap(p_control_t_lam_4(), vec![outer, inner]),
            ],
            0,
        )
        .finish()
    })
}

/// `fun x => runInBase₂ (runInBase₁ x)` (its `_redArg._lam_0`).
#[lean_obj::lean_export("instMonadControlTOfMonadControl._redArg._lam_0", erased = [2])]
pub fn inst_monad_control_t_lam_0(run1: Obj, run2: Obj, x: Obj) -> Obj {
    let y = app_e1(&run1, x);
    app_e1(&run2, y)
}

/// The inner `liftWith`'s body (its `_redArg._lam_1`).
#[lean_obj::lean_export("instMonadControlTOfMonadControl._redArg._lam_1")]
pub fn inst_monad_control_t_lam_1(run1: Obj, f: Obj, run2: Obj) -> Obj {
    app1(&f, pap(p_control_t_lam_0(), vec![run1, run2]))
}

/// The outer `liftWith`'s body (its `_redArg._lam_2`).
#[lean_obj::lean_export("instMonadControlTOfMonadControl._redArg._lam_2")]
pub fn inst_monad_control_t_lam_2(inner: Obj, f: Obj, run1: Obj) -> Obj {
    let k = pap(p_control_t_lam_1(), vec![run1, f]);
    app_e1(&proj(&inner, 0), k)
}

/// `liftWith f := MonadControl.liftWith fun x₂ => liftWith fun x₁ => f (x₁ ∘ x₂)` (its
/// `_redArg._lam_3`).
#[lean_obj::lean_export("instMonadControlTOfMonadControl._redArg._lam_3", erased = [2])]
pub fn inst_monad_control_t_lam_3(outer: Obj, inner: Obj, f: Obj) -> Obj {
    let k = pap(p_control_t_lam_2(), vec![inner, f]);
    app_e1(&proj(&outer, 0), k)
}

/// `restoreM := MonadControl.restoreM ∘ restoreM` (its `_redArg._lam_4`).
#[lean_obj::lean_export("instMonadControlTOfMonadControl._redArg._lam_4", erased = [2])]
pub fn inst_monad_control_t_lam_4(outer: Obj, inner: Obj, x: Obj) -> Obj {
    let y = app_e1(&proj(&inner, 1), x);
    app_e1(&proj(&outer, 1), y)
}

/// `instance [Alternative f] : OrElse (f α) := ⟨Alternative.orElse⟩`.
#[lean_obj::lean_export("instOrElseOfAlternative", erased = [0, 1], red_arg(x2))]
pub fn inst_or_else_of_alternative(alternative: Alternative<Obj>) -> OrElse<Obj> {
    let alternative = alternative.into_obj();
    OrElse::from_obj({ Closure::from_obj(proj(&alternative, 2)).apply1(erased()) })
}

/// `instance : ToBool Bool := ⟨id⟩` (its `_lam_0`).
#[lean_obj::lean_export("instToBoolBool._lam_0", boxed)]
pub fn inst_to_bool_bool_lam_0(b: u8) -> u8 {
    b
}

// ---- `instMonadControlTOfPure` (Init/Control/Basic.lean): `stM α := α`, `liftWith f := f fun x
// => x`, `restoreM x := pure x`, its lambdas as compiled (spec 002 FR28). ----

/// `liftWith`'s `runInBase` (`_redArg._lam_0`): `fun x => x`.
#[lean_obj::lean_export("instMonadControlTOfPure._redArg._lam_0", erased = [0], boxed)]
pub fn monad_control_t_of_pure_lam_0(x: &Obj) -> Obj {
    x.clone()
}

/// `liftWith f` (`_redArg._lam_1`, over `runInBase`): `f runInBase`.
#[lean_obj::lean_export("instMonadControlTOfPure._redArg._lam_1", erased = [1])]
pub fn monad_control_t_of_pure_lam_1(run: Obj, f: Obj) -> Obj {
    Closure::cast_ref(&f).apply1(run)
}

/// `restoreM x` (`_redArg._lam_2`, over the `Pure` instance): `pure x`.
#[lean_obj::lean_export("instMonadControlTOfPure._redArg._lam_2", erased = [1])]
pub fn monad_control_t_of_pure_lam_2(pure: Obj, x: Obj) -> Obj {
    Closure::cast_ref(&pure).apply2(Obj::boxed(0), x)
}

/// `instMonadControlTOfPure._redArg pure`: `⟨liftWith, restoreM⟩` (`stM` erased).
#[lean_obj::lean_export("instMonadControlTOfPure._redArg")]
pub fn monad_control_t_of_pure_red_arg(pure: Obj) -> Obj {
    use super::plumbing::pap;
    let run = pap(vec![], 2, |_, mut a| a.pop().expect("x"));
    let lift_with = pap(vec![run], 2, |c, mut a| {
        monad_control_t_of_pure_lam_1(c[0].clone(), a.pop().expect("f"))
    });
    let restore = pap(vec![pure], 2, |c, mut a| {
        monad_control_t_of_pure_lam_2(c[0].clone(), a.pop().expect("x"))
    });
    Obj::new_ctor(0, [lift_with, restore], 0).finish()
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_insttoboolbool_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToBoolBool___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToBoolBool", module = "Init.Control.Basic")] pub c_l_insttoboolbool "instToBoolBool" = { obj(p_l_insttoboolbool_lam_0_boxed_0()) } }
}
