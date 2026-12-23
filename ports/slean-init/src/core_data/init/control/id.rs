//! `Init.Control.Id` (`src/Init/Control/Id.lean`): the identity monad's instances, `Id.run`, and
//! `ForIn.toArray`/`ForIn.toList` over a pure `ForIn` (core_data lane, ported by perf-meta as agreed
//! with frontend; spec 002 FR29). The instances themselves (`Id.instMonad`, `Id.hasBind`,
//! `Id.instMonadAttach`) are generated constants over the lambdas below.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value as _};
use lean_types::init::core::{ForIn, ForInStep, ForInStepApi as _};
use lean_types::init::prelude::{MonadLiftT, OfNat, Pure};
use lean_types::{List, ListApi as _};

/// `PUnit.unit`, the argument `seq` and `seqRight` apply their thunk to.
fn unit() -> Obj {
    Obj::boxed(0)
}

/// An erased argument (`◾`) of a closure application.
fn erased() -> Obj {
    Obj::boxed(0)
}

/// `Id.instMonad`'s `map f x := f x` (its `_lam_0`).
#[lean_obj::lean_export("Id.instMonad._lam_0", erased = [0, 1])]
pub fn inst_monad_lam_0(f: Obj, x: Obj) -> Obj {
    Closure::from_obj(f).into_apply1(x)
}

/// `Id.instMonad`'s `mapConst a _ := a` (its `_lam_1`).
#[lean_obj::lean_export("Id.instMonad._lam_1", erased = [0, 1], boxed)]
pub fn inst_monad_lam_1(a: &Obj, _x: &Obj) -> Obj {
    a.clone()
}

/// `Id.instMonad`'s `pure a := a` (its `_lam_2`).
#[lean_obj::lean_export("Id.instMonad._lam_2", erased = [0], boxed)]
pub fn inst_monad_lam_2(a: &Obj) -> Obj {
    a.clone()
}

/// `Id.instMonad`'s `seq f x := f (x ())` (its `_lam_3`).
#[lean_obj::lean_export("Id.instMonad._lam_3", erased = [0, 1])]
pub fn inst_monad_lam_3(f: Obj, x: Obj) -> Obj {
    let v = Closure::from_obj(x).into_apply1(unit());
    Closure::from_obj(f).into_apply1(v)
}

/// `Id.instMonad`'s `seqLeft a _ := a` (its `_lam_4`).
#[lean_obj::lean_export("Id.instMonad._lam_4", erased = [0, 1], boxed)]
pub fn inst_monad_lam_4(a: &Obj, _x: &Obj) -> Obj {
    a.clone()
}

/// `Id.instMonad`'s `seqRight _ b := b ()` (its `_lam_5`).
#[lean_obj::lean_export("Id.instMonad._lam_5", erased = [0, 1], boxed)]
pub fn inst_monad_lam_5(_a: &Obj, b: Obj) -> Obj {
    Closure::from_obj(b).into_apply1(unit())
}

/// `Id.instMonad`'s `bind x f := f x` (its `_lam_6`).
#[lean_obj::lean_export("Id.instMonad._lam_6", erased = [0, 1])]
pub fn inst_monad_lam_6(x: Obj, f: Obj) -> Obj {
    Closure::from_obj(f).into_apply1(x)
}

/// `Id.instOfNat [OfNat α n] : OfNat (Id α) n`: the given instance.
#[lean_obj::lean_export("Id.instOfNat", erased = [0], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn inst_of_nat(_n: &Nat, inst: &OfNat<Obj>) -> OfNat<Obj> {
    inst.clone()
}

/// `Id.instOfNat._aux_1`, the compiler's copy of the instance's value.
#[lean_obj::lean_export("Id.instOfNat._aux_1", erased = [0], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn inst_of_nat_aux_1(_n: &Nat, inst: &OfNat<Obj>) -> OfNat<Obj> {
    inst.clone()
}

/// `Id.run x := x` (Id.lean:63).
#[lean_obj::lean_export("Id.run", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn run(x: &Obj) -> Obj {
    x.clone()
}

lean_obj::import! {
    /// `Id.instMonadLiftTOfPure._redArg._lam_0` (`monadLift x := pure x`), partially applied.
    pap fn p_inst_monad_lift_t_of_pure_lam_0() -> Closure = "l_Id_instMonadLiftTOfPure___redArg___lam__0" / 3;
    /// `ForIn.toArray._redArg._lam_0` (the loop's step), as a closure.
    pap fn p_for_in_to_array_lam_0() -> Closure = "l_ForIn_toArray___redArg___lam__0" / 2;
}

/// `Id.instMonadLiftTOfPure [Pure m] : MonadLiftT Id m`: `monadLift x := pure x`, a closure over
/// the `Pure` instance (a single-field structure: its `pure`).
#[lean_obj::lean_export("Id.instMonadLiftTOfPure", erased = [0], red_arg(x1))]
pub fn inst_monad_lift_t_of_pure(pure: Pure<Obj>) -> MonadLiftT<Obj, Obj> {
    MonadLiftT::from_obj(p_inst_monad_lift_t_of_pure_lam_0().apply1(pure.into_obj()))
}

/// `Id.instMonadLiftTOfPure`'s `monadLift x := pure x` (its `_redArg._lam_0`).
#[lean_obj::lean_export("Id.instMonadLiftTOfPure._redArg._lam_0", erased = [1])]
pub fn inst_monad_lift_t_of_pure_lam_0(pure: Obj, x: Obj) -> Obj {
    Closure::from_obj(pure).into_apply2(erased(), x)
}

/// `ForIn.toArray xs`: `ForIn.forIn xs #[] (fun a acc => pure (.yield (acc.push a))) |> Id.run`
/// (Id.lean:85), the `ForIn Id` instance being its `forIn`.
#[lean_obj::lean_export("ForIn.toArray", erased = [0, 1], red_arg(x2, x3))]
pub fn for_in_to_array(for_in: ForIn<Obj, Obj>, xs: Obj) -> LArray<Obj> {
    let init = LArray::<Obj>::with_capacity(0);
    let step = p_for_in_to_array_lam_0();
    LArray::from_obj(Closure::from_obj(for_in.into_obj()).into_apply(vec![
        erased(),
        xs,
        init.into_obj(),
        step.into_obj(),
    ]))
}

/// `ForIn.toArray`'s step `fun a acc => pure (.yield (acc.push a))` (its `_redArg._lam_0`).
#[lean_obj::lean_export("ForIn.toArray._redArg._lam_0")]
pub fn for_in_to_array_lam_0(a: Obj, acc: Obj) -> Obj {
    ForInStep::<LArray<Obj>>::r#yield(LArray::<Obj>::from_obj(acc).push(a)).into_obj()
}

/// `ForIn.toList xs := ForIn.toArray xs |>.toList` (Id.lean:89).
#[lean_obj::lean_export("ForIn.toList", erased = [0, 1], red_arg(x2, x3))]
pub fn for_in_to_list(for_in: ForIn<Obj, Obj>, xs: Obj) -> List<Obj> {
    let a = for_in_to_array(for_in, xs);
    List::from_vec(a.iter().cloned().collect())
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_id_instmonad_lam_0_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__0" / 4;
        pap fn p_l_id_instmonad_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__1___boxed" / 4;
        pap fn p_l_id_instmonad_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__2___boxed" / 2;
        pap fn p_l_id_instmonad_lam_3_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__3" / 4;
        pap fn p_l_id_instmonad_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__4___boxed" / 4;
        pap fn p_l_id_instmonad_lam_5_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__5___boxed" / 4;
        pap fn p_l_id_instmonad_lam_6_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__6" / 4;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Id.hasBind", module = "Init.Control.Id")] pub c_l_id_hasbind "Id.hasBind" = { c_l_id_instmonad_closed_6() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Id.instMonad", module = "Init.Control.Id")] pub c_l_id_instmonad "Id.instMonad" = {
        let v312_x_1 = c_l_id_instmonad_closed_6();
        let v311_x_1 = obj(p_l_id_instmonad_lam_5_boxed_0());
        let v311_x_2 = obj(p_l_id_instmonad_lam_4_boxed_0());
        let v311_x_3 = obj(p_l_id_instmonad_lam_3_0());
        let v311_x_4 = c_l_id_instmonad_closed_2();
        let v310_x_1 = obj(p_l_id_instmonad_lam_1_boxed_0());
        let v310_x_2 = obj(p_l_id_instmonad_lam_0_0());
        let v311_x_5 = ctor(0, [v310_x_2.clone(), v310_x_1.clone()], 0).finish();
        let v312_x_2 = ctor(0, [v311_x_5.clone(), v311_x_4.clone(), v311_x_3.clone(), v311_x_2.clone(), v311_x_1.clone()], 0).finish();
        ctor(0, [v312_x_2.clone(), v312_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_id_instmonad_closed_2 "Id.instMonad._closed_2" = { obj(p_l_id_instmonad_lam_2_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_id_instmonad_closed_6 "Id.instMonad._closed_6" = { obj(p_l_id_instmonad_lam_6_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Id.instMonadAttach", module = "Init.Control.Id")] pub c_l_id_instmonadattach "Id.instMonadAttach" = { c_l_id_instmonad_closed_2() } }
}
