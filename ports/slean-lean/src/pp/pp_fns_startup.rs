//! Startup code of `Lean.PrettyPrinter` (`src/Lean/PrettyPrinter.lean`): its `builtin_initialize
//! ppFnsRef.set { … }` (the `initFn` and its five `_lam_N`s, one per `PPFns` field). Ported by
//! compiler-ir (runtime's finish-line init steps).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::pp_context::PPContext;

/// `withoutContext x` (src/Lean/PrettyPrinter.lean:106): `x`, an `Exception.error ref msg` it
/// throws rethrown with `noContext msg` (no environment with registered pretty printers, so that
/// printing a pretty printer's error does not recurse).
fn without_context(r: Result<Obj, Obj>) -> Result<Obj, Obj> {
    use lean_types::lean::exception::{Exception, ExceptionApi as _, ExceptionView};
    r.map_err(|e| {
        let ex = Exception::from_obj(e);
        match ex.view() {
            ExceptionView::Error { r#ref, msg } => {
                Exception::error(r#ref.clone(), crate::pp::pretty_printer::no_context(msg))
                    .into_obj()
            }
            _ => ex.into_obj(),
        }
    })
}

/// `ctx.runMetaM <| withoutContext <| x`, `x` a `MetaM` action closure, as an `IO` result.
fn run_meta_m(ctx: Obj, x: Closure) -> Obj {
    let action = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![x.into_obj()],
        0,
        |m, caps, _| without_context(Closure::from_obj(caps[0].take()).into_call(m, Vec::new())),
    );
    let r = crate::meta::basic_misc::exports::pp_context_run_meta_m(
        &PPContext::from_obj(ctx),
        action.into_obj(),
    );
    lean_obj::closure::est_out(r.map_err(lean_obj::Value::into_obj))
}

/// `ctx.runCoreM <| withoutContext <| x`, `x` a `CoreM` action closure, as an `IO` result.
fn run_core_m(ctx: Obj, x: Closure) -> Obj {
    let action = Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
        vec![x.into_obj()],
        0,
        |m, caps, _| without_context(Closure::from_obj(caps[0].take()).into_call(m, Vec::new())),
    );
    let r = crate::meta::basic_misc::exports::pp_context_run_core_m(
        &PPContext::from_obj(ctx),
        action.into_obj(),
    );
    lean_obj::closure::est_out(r.map_err(lean_obj::Value::into_obj))
}

/// `ppExprWithInfos := fun ctx e => ctx.runMetaM <| withoutContext <| ppExprWithInfos e`
/// (`initFn._lam_0`; `optsPerPos := {}`, `delab := Delaborator.delab`).
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.0.Lean.PrettyPrinter.initFn._lam_0._@.Lean.PrettyPrinter.4173001584._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn pp_fns_lam_0(ctx: &Obj, e: Obj) -> Obj {
    run_meta_m(ctx.clone(), pp_expr_with_infos(e, Obj::boxed(1), delab()))
}

/// `ppConstNameWithInfos := fun ctx n => ctx.runMetaM <| withoutContext <| ppConstNameWithInfos
/// n` (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.0.Lean.PrettyPrinter.initFn._lam_1._@.Lean.PrettyPrinter.4173001584._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn pp_fns_lam_1(ctx: &Obj, n: Obj) -> Obj {
    run_meta_m(ctx.clone(), pp_const_name_with_infos(n))
}

/// `ppLevel := fun ctx l => ctx.runMetaM <| withoutContext <| ppLevel l` (`initFn._lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.0.Lean.PrettyPrinter.initFn._lam_2._@.Lean.PrettyPrinter.4173001584._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn pp_fns_lam_2(ctx: &Obj, l: Obj) -> Obj {
    run_meta_m(ctx.clone(), pp_level(l))
}

/// `ppGoal := fun ctx mvarId => ctx.runMetaM <| withoutContext <| Meta.ppGoal mvarId`
/// (`initFn._lam_3`).
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.0.Lean.PrettyPrinter.initFn._lam_3._@.Lean.PrettyPrinter.4173001584._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn pp_fns_lam_3(ctx: &Obj, g: Obj) -> Obj {
    run_meta_m(ctx.clone(), pp_goal(g))
}

/// `ppTerm := fun ctx stx => ctx.runCoreM <| withoutContext <| ppTerm stx` (`initFn._lam_4`).
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.0.Lean.PrettyPrinter.initFn._lam_4._@.Lean.PrettyPrinter.4173001584._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn pp_fns_lam_4(ctx: &Obj, stx: Obj) -> Obj {
    run_core_m(ctx.clone(), pp_term(stx))
}

/// `builtin_initialize ppFnsRef.set { ppExprWithInfos, ppConstNameWithInfos, ppTerm, ppLevel,
/// ppGoal }` (src/Lean/PrettyPrinter.lean:111): its `initFn`, the fields the paps of the exported
/// lambdas (FR26).
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.4173001584._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_pp_fns_ref() -> Result<Obj, IoError> {
    use lean_types::lean::util::pp_ext::{PPFns, PPFnsApi as _};
    let sh = |c: Closure| lean_obj::Shared::new(c.into_obj()).into_inner();
    let fns = PPFns::mk(
        sh(lam_0()),
        sh(lam_1()),
        sh(lam_4()),
        sh(lam_2()),
        sh(lam_3()),
    );
    let r = lean_obj::monad::LeanRef::<PPFns>::new(
        crate::lean_globals::lean::util::pp_ext::PP_FNS_REF
            .get()
            .clone(),
    )
    .expect("`Lean.ppFnsRef` is an `IO.Ref`");
    r.set(lean_obj::Shared::new(fns).into_inner());
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    pap fn pp_expr_with_infos(e: Obj, opts_per_pos: Obj, delab: Closure) -> Closure = "l_Lean_PrettyPrinter_ppExprWithInfos___boxed" / 8;
    pap fn delab() -> Closure = "l_Lean_PrettyPrinter_Delaborator_delab___boxed" / 7;
    pap fn pp_const_name_with_infos(n: Obj) -> Closure = "l_Lean_PrettyPrinter_ppConstNameWithInfos___boxed" / 6;
    pap fn pp_level(l: Obj) -> Closure = "l_Lean_PrettyPrinter_ppLevel___boxed" / 6;
    pap fn pp_goal(g: Obj) -> Closure = "l_Lean_Meta_ppGoal___boxed" / 6;
    pap fn pp_term(stx: Obj) -> Closure = "l_Lean_PrettyPrinter_ppTerm___boxed" / 4;
    pap fn lam_0() -> Closure = "l___private_Lean_PrettyPrinter_0__Lean_PrettyPrinter_initFn___lam__0_00___x40_Lean_PrettyPrinter_4173001584____hygCtx___hyg_2____boxed" / 3;
    pap fn lam_1() -> Closure = "l___private_Lean_PrettyPrinter_0__Lean_PrettyPrinter_initFn___lam__1_00___x40_Lean_PrettyPrinter_4173001584____hygCtx___hyg_2____boxed" / 3;
    pap fn lam_2() -> Closure = "l___private_Lean_PrettyPrinter_0__Lean_PrettyPrinter_initFn___lam__2_00___x40_Lean_PrettyPrinter_4173001584____hygCtx___hyg_2____boxed" / 3;
    pap fn lam_3() -> Closure = "l___private_Lean_PrettyPrinter_0__Lean_PrettyPrinter_initFn___lam__3_00___x40_Lean_PrettyPrinter_4173001584____hygCtx___hyg_2____boxed" / 3;
    pap fn lam_4() -> Closure = "l___private_Lean_PrettyPrinter_0__Lean_PrettyPrinter_initFn___lam__4_00___x40_Lean_PrettyPrinter_4173001584____hygCtx___hyg_2____boxed" / 3;
}
