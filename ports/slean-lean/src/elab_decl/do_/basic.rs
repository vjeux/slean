//! Port of Lean v4.37.0's `src/Lean/Elab/Do/Basic.lean` (Copyright (c) 2025 Lean FRO LLC,
//! Apache 2.0; authors Leonardo de Moura, Sebastian Graf): the `do` elaborator's monad,
//! continuations, `mut` variables, join points, nested actions and the element driver.
//!
//! Stays compiled: the trace class and option registrations and the `doElem_elab` attribute
//! (initializers), `warnIntrinsicExperimental` (monad-generic), `DoOps.default` (a constant of
//! closures), the derived instances and `MutVar`'s `ToMessageData`, `controlAtTermElabM` and its
//! `map` forms (inlined plumbing), and `expandNestedActionsAux` (built from syntax quotations).
//! `CodeLiveness`'s `ToString`/`ToMessageData` instances and the `RefPointed` witnesses are built
//! here (spec 002 FR16).

use crate::elab_decl::dm::{self, DoElabM, R, do_fn, msg, name_of, text};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::r#do::basic::{
    CodeLiveness, ContInfo, ContInfoApi, Context, ContextApi, DoElemCont, DoElemContApi,
    DoElemContKind, DoOps, DoOpsApi, MonadInfo, MonadInfoApi, MutVar, MutVarApi, ReturnCont,
    ReturnContApi, SavedState, SavedStateApi,
};
use lean_types::lean::elab::r#do::infer_control_info::{ControlInfo, ControlInfoApi};
use lean_types::lean::elab::info_tree::types::{FVarAliasInfo, FVarAliasInfoApi, Info};
use lean_types::lean::exception::{Exception, ExceptionView};
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::level::Level;
use lean_types::lean::local_context::{LocalContext, LocalDecl};
use lean_types::lean::message::MessageData;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi, Prod, ProdApi};
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::hash_set::HashSetExt;

static UNIT: LeanLazy<Expr> = LeanLazy::new(|| mk_const(&["Unit"], vec![]));
static UNIT_UNIT: LeanLazy<Expr> = LeanLazy::new(|| mk_const(&["Unit", "unit"], vec![]));

static ELAB_DO_STEP: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "do", "step"]));

static ELAB_DO: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "do"]));

/// `mkConst n us` of a dotted name.
pub(crate) fn mk_const(parts: &[&str], us: Vec<Level>) -> Expr {
    crate::data::vocab::expr::mk_const(name_of(parts), List::from_vec(us))
}

/// `ident.getId` (`Syntax.getId`).
pub(crate) fn get_id<T: Value>(s: &T) -> Name {
    slean_init::core_data::init::prelude::syntax_get_id(Syntax::cast_ref(s.as_obj()))
}

/// `decl.type`.
pub(crate) fn decl_type(d: &LocalDecl) -> Expr {
    crate::data::vocab::local_context::ty(d)
}

/// `decl.toExpr`.
pub(crate) fn decl_to_expr(d: &LocalDecl) -> Expr {
    crate::data::vocab::local_context::to_expr(d.clone())
}

/// `e.fvarId!`.
pub(crate) fn fvar_id_bang(e: &Expr) -> FVarId {
    crate::data::vocab::expr::fvar_id_bang(e)
}

/// `mkFreshUserName n` (`Core.mkFreshUserName`, lifted).
pub(crate) fn mk_fresh_user_name(m: &mut DoElabM<'_>, n: Name) -> R<Name> {
    crate::env::core_m_ops::mk_fresh_user_name(dm::core(m), n)
}

/// `getFVarFromUserName n` (lifted from `MetaM`).
pub(crate) fn get_fvar_from_user_name(m: &mut DoElabM<'_>, n: Name) -> R<Expr> {
    crate::meta::basic_misc::exports::get_fvar_from_user_name(dm::meta(m), n)
}

/// `getLocalDeclFromUserName n` (lifted from `MetaM`).
pub(crate) fn get_local_decl_from_user_name(m: &mut DoElabM<'_>, n: Name) -> R<LocalDecl> {
    crate::meta::basic_misc::exports::get_local_decl_from_user_name(dm::meta(m), n)
}

/// `inferType e` (lifted from `MetaM`).
pub(crate) fn infer_type(m: &mut DoElabM<'_>, e: Expr) -> R<Expr> {
    crate::meta::infer_type::exports::infer_type_imp(dm::meta(m), e)
}

/// `isDefEq a b` (lifted from `MetaM`).
pub(crate) fn is_def_eq(m: &mut DoElabM<'_>, a: Expr, b: Expr) -> R<bool> {
    crate::meta::basic_misc::exports::is_def_eq(dm::meta(m), a, b)
}

/// `isDefEqGuarded a b` (lifted from `MetaM`).
pub(crate) fn is_def_eq_guarded(m: &mut DoElabM<'_>, a: Expr, b: Expr) -> R<bool> {
    crate::meta::basic_misc::exports::is_def_eq_guarded(dm::meta(m), a, b)
}

/// `mkFreshExprMVar type? kind userName` (lifted from `MetaM`).
pub(crate) fn mk_fresh_expr_mvar(
    m: &mut DoElabM<'_>,
    ty: LOption<Expr>,
    kind: u8,
    user_name: Name,
) -> R<Expr> {
    crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        dm::meta(m),
        ty,
        lean_types::lean::metavar_context::MetavarKind::from_repr(kind),
        user_name,
    )
}

/// `Term.ensureHasType expectedType e` (no error header, no function).
pub(crate) fn ensure_has_type(m: &mut DoElabM<'_>, expected: Expr, e: Expr) -> R<Expr> {
    crate::elab::term::term_elab_m::ensure_has_type(
        dm::term(m),
        LOption::some(expected),
        e,
        LOption::none(),
        LOption::none(),
    )
}

/// `mkLambdaFVars xs e` with its defaults (`usedOnly := false`, `usedLetOnly := true`,
/// `etaReduce := false`, `generalizeNondepLet := true`, `binderInfoForMVars := .implicit`).
pub(crate) fn mk_lambda_fvars(m: &mut DoElabM<'_>, xs: &LArray<Expr>, e: Expr) -> R<Expr> {
    crate::meta::binding::exports::mk_lambda_fvars(
        dm::meta(m),
        xs,
        e,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::from_repr(1),
    )
}

/// `mkLetFVars xs e (usedLetOnly) (generalizeNondepLet)` (`binderInfoForMVars := .implicit`).
pub(crate) fn mk_let_fvars(
    m: &mut DoElabM<'_>,
    xs: &LArray<Expr>,
    e: Expr,
    used_let_only: bool,
    generalize_nondep_let: bool,
) -> R<Expr> {
    crate::meta::binding::exports::mk_let_fvars(
        dm::meta(m),
        xs,
        e,
        used_let_only,
        generalize_nondep_let,
        lean_types::lean::expr::BinderInfo::from_repr(1),
    )
}

/// `mkArrow d b` (lifted from `CoreM`).
pub(crate) fn mk_arrow(m: &mut DoElabM<'_>, d: Expr, b: Expr) -> R<Expr> {
    crate::env::core_m_ops::mk_arrow(dm::core(m), d, b)
}

/// `e.abstractM xs` (lifted from `MetaM`).
pub(crate) fn abstract_m(m: &mut DoElabM<'_>, e: Expr, xs: &LArray<Expr>) -> R<Expr> {
    crate::meta::binding::exports::abstract_m(dm::meta(m), e, xs)
}

/// `Term.addTermInfo' stx e` with its defaults (no expected type or local context, no
/// elaborator, not a binder, a displayable term).
pub(crate) fn add_term_info_prime<S: Value>(m: &mut DoElabM<'_>, stx: S, e: Expr) -> R<()> {
    crate::elab::term::term_elab_m::add_term_info_prime(
        dm::term(m),
        Syntax::from_obj(stx.into_obj()),
        e,
        LOption::none(),
        LOption::none(),
        Name::anonymous(),
        false,
        false,
    )?;
    Ok(())
}

/// `Term.addLocalVarInfo stx fvar`.
pub(crate) fn add_local_var_info<S: Value>(m: &mut DoElabM<'_>, stx: S, fvar: Expr) -> R<()> {
    crate::elab::binders::add_local_var_info(dm::term(m), Syntax::from_obj(stx.into_obj()), fvar)?;
    Ok(())
}

/// `throwErrorAt ref msg` in `DoElabM`: slean-core's (`DoElabM`'s `AddErrorMessageContext` is the
/// default one, its `addMessageContext`: `MetaM`'s `addMessageContextFull`, lifted; no macro
/// stack, unlike `TermElabM`'s).
pub(crate) fn throw_error_at<T, S: Value>(m: &mut DoElabM<'_>, r: &S, msg: MessageData) -> R<T> {
    crate::core::rt::monad_env::throw_error_at(m, Syntax::cast_ref(r.as_obj()), msg)
}

/// `throwError msg` in `DoElabM` (at the current reference): slean-core's.
pub(crate) fn throw_error<T>(m: &mut DoElabM<'_>, msg: MessageData) -> R<T> {
    crate::core::rt::monad_env::throw_error(m, msg)
}

/// `throwError msg` in `TermElabM` (its `AddErrorMessageContext`: the better reference and the
/// macro stack): slean-elab's.
pub(crate) fn term_throw_error<T>(m: &mut TermM<'_>, msg: MessageData) -> R<T> {
    crate::elab::log::term_throw_error(m, msg)
}

/// The `DoOps` of the context (`(← read).ops.toDoOps`).
fn ops(m: &DoElabM<'_>) -> DoOps {
    DoOps::from_obj(dm::ctx(m).ops().clone())
}

/// The `ContInfo` of the context (`(← read).contInfo.toContInfo`).
fn cont_info(m: &DoElabM<'_>) -> ContInfo {
    ContInfo::from_obj(dm::ctx(m).cont_info().clone())
}

/// `CodeLiveness.lub a b`: the least upper bound of two code livenesses.
#[lean_obj::lean_export("Lean.Elab.Do.CodeLiveness.lub", boxed, repr(x0 = u8, x1 = u8), ret_repr = u8)]
pub fn code_liveness_lub(a: CodeLiveness, b: CodeLiveness) -> CodeLiveness {
    match (a, b) {
        (CodeLiveness::Alive, _) => CodeLiveness::Alive,
        (_, CodeLiveness::Alive) => CodeLiveness::Alive,
        (CodeLiveness::DeadSyntactically, _) => b,
        (_, CodeLiveness::DeadSyntactically) => a,
        (_, _) => a,
    }
}

/// `MutVar.getId`: the raw name of a `mut` variable.
#[lean_obj::lean_export("Lean.Elab.Do.MutVar.getId", boxed)]
pub fn mut_var_get_id(mut_var: &MutVar) -> Name {
    get_id(mut_var.ident())
}

/// `MutVar.mkAliasInfo mutVar id`: the reassignment binding `id` aliases `mutVar`'s base.
#[lean_obj::lean_export("Lean.Elab.Do.MutVar.mkAliasInfo", boxed)]
pub fn mut_var_mk_alias_info(mut_var: &MutVar, id: FVarId) -> FVarAliasInfo {
    FVarAliasInfo::mk(mut_var_get_id(mut_var), id, mut_var.base_id().clone())
}

/// `DoOps.toDoOpsRefImpl`: `unsafeCast`.
#[lean_obj::lean_export("Lean.Elab.Do.DoOps.toDoOpsRefImpl", boxed)]
pub fn do_ops_to_do_ops_ref_impl(o: &DoOps) -> Obj {
    o.as_obj().clone()
}

/// `DoOpsRef.toDoOpsImpl`: `unsafeCast`.
#[lean_obj::lean_export("Lean.Elab.Do.DoOpsRef.toDoOpsImpl", boxed)]
pub fn do_ops_ref_to_do_ops_impl(r: &Obj) -> DoOps {
    DoOps::from_obj(r.clone())
}

/// `ContInfo.toContInfoRefImpl`: `unsafeCast`.
#[lean_obj::lean_export("Lean.Elab.Do.ContInfo.toContInfoRefImpl", boxed)]
pub fn cont_info_to_cont_info_ref_impl(m: &ContInfo) -> Obj {
    m.as_obj().clone()
}

/// `ContInfoRef.toContInfoImpl`: `unsafeCast`.
#[lean_obj::lean_export("Lean.Elab.Do.ContInfoRef.toContInfoImpl", boxed)]
pub fn cont_info_ref_to_cont_info_impl(m: &Obj) -> ContInfo {
    ContInfo::from_obj(m.clone())
}

/// `mkMonadApp resultType`: `m resultType`, by the context's `DoOps`.
#[lean_obj::lean_export("Lean.Elab.Do.mkMonadApp", boxed)]
pub fn mk_monad_app(m: &mut DoElabM<'_>, result_type: Expr) -> R<Expr> {
    let ops = ops(m);
    Ok(Expr::from_obj(dm::run(
        m,
        ops.mk_monad_app(),
        vec![result_type.into_obj()],
    )?))
}

/// `mkPUnit`: the cached `PUnit`.
#[lean_obj::lean_export("Lean.Elab.Do.mkPUnit", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn mk_p_unit(m: &mut DoElabM<'_>) -> R<Expr> {
    Ok(dm::ctx(m).monad_info().cached_p_unit().clone())
}

/// `mkPUnitUnit`: the cached `PUnit.unit`.
#[lean_obj::lean_export("Lean.Elab.Do.mkPUnitUnit", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn mk_p_unit_unit(m: &mut DoElabM<'_>) -> R<Expr> {
    Ok(dm::ctx(m).monad_info().cached_p_unit_unit().clone())
}

/// `mkPureApp α e`: `pure (α:=α) e`, by the context's `DoOps`.
#[lean_obj::lean_export("Lean.Elab.Do.mkPureApp", boxed)]
pub fn mk_pure_app(m: &mut DoElabM<'_>, alpha: Expr, e: Expr) -> R<Expr> {
    let ops = ops(m);
    Ok(Expr::from_obj(dm::run(
        m,
        ops.mk_pure_app(),
        vec![alpha.into_obj(), e.into_obj()],
    )?))
}

/// `DoElemCont.mkPure resultType`: a duplicable continuation returning its result with `pure`.
#[lean_obj::lean_export("Lean.Elab.Do.DoElemCont.mkPure", boxed, red_arg(x0, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn do_elem_cont_mk_pure(m: &mut TermM<'_>, result_type: Expr) -> R<DoElemCont> {
    let r = crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut().inner_mut(), name_of(&["r"]))?;
    let r2 = r.clone();
    let k = do_fn(0, move |m, _| {
        let decl = get_local_decl_from_user_name(m, r2.clone())?;
        Ok(mk_pure_app(m, decl_type(&decl), decl_to_expr(&decl))?.into_obj())
    });
    Ok(DoElemCont::mk(
        r,
        result_type,
        k.into_obj(),
        DoElemContKind::Duplicable,
    ))
}

/// `ReturnCont.mkPure resultType`: a return continuation that returns with `pure`.
#[lean_obj::lean_export(
    "Lean.Elab.Do.ReturnCont.mkPure",
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn return_cont_mk_pure(_m: &mut TermM<'_>, result_type: Expr) -> R<ReturnCont> {
    let k = do_fn(1, |m, args| {
        let x = Expr::from_obj(args[0].clone());
        let t = infer_type(m, x.clone())?;
        Ok(mk_pure_app(m, t, x)?.into_obj())
    });
    Ok(ReturnCont::mk(result_type, k.into_obj()))
}

/// `mkBindApp α β e k`: `bind (α:=α) (β:=β) e k`, by the context's `DoOps`.
#[lean_obj::lean_export("Lean.Elab.Do.mkBindApp", boxed)]
pub fn mk_bind_app(m: &mut DoElabM<'_>, alpha: Expr, beta: Expr, e: Expr, k: Expr) -> R<Expr> {
    let ops = ops(m);
    Ok(Expr::from_obj(dm::run(
        m,
        ops.mk_bind_app(),
        vec![
            alpha.into_obj(),
            beta.into_obj(),
            e.into_obj(),
            k.into_obj(),
        ],
    )?))
}

/// `declareMutVar x erased k`: `k` with `x` registered as a `mut` variable.
#[lean_obj::lean_export("Lean.Elab.Do.declareMutVar", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn declare_mut_var(m: &mut DoElabM<'_>, x: TSyntax, erased: bool, k: Obj) -> R<Obj> {
    let fvar = get_fvar_from_user_name(m, get_id(&x))?;
    let mut_var = MutVar::mk(x.clone(), fvar_id_bang(&fvar), erased);
    dm::with_do_ctx_map(
        m,
        |ctx| {
            let mut_vars = ctx.mut_vars().clone().push(mut_var.clone());
            let defs = ctx.mut_var_defs().clone().insert(get_id(&x), mut_var);
            ctx.with_mut_vars(mut_vars).with_mut_var_defs(defs)
        },
        |m| dm::run(m, &k, vec![]),
    )
}

/// `declareMutVars xs erased k`: `k` with `xs` registered as `mut` variables.
#[lean_obj::lean_export("Lean.Elab.Do.declareMutVars", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn declare_mut_vars(m: &mut DoElabM<'_>, xs: LArray<TSyntax>, erased: bool, k: Obj) -> R<Obj> {
    let mut fvars = Vec::with_capacity(xs.len());
    for x in xs.iter() {
        fvars.push(get_fvar_from_user_name(m, get_id(x))?);
    }
    let new_mut_vars: Vec<MutVar> = xs
        .iter()
        .zip(fvars.iter())
        .map(|(x, fvar)| MutVar::mk(x.clone(), fvar_id_bang(fvar), erased))
        .collect();
    dm::with_do_ctx_map(
        m,
        |ctx| {
            let mut mut_vars = ctx.mut_vars().clone();
            for mv in &new_mut_vars {
                mut_vars = mut_vars.push(mv.clone());
            }
            let mut defs = ctx.mut_var_defs().clone();
            for mv in &new_mut_vars {
                defs = defs.insert(mut_var_get_id(mv), mv.clone());
            }
            ctx.with_mut_vars(mut_vars).with_mut_var_defs(defs)
        },
        |m| dm::run(m, &k, vec![]),
    )
}

/// `declareMutVar? mutTk? x erased k`: `declareMutVar` when the `mut` token is present.
#[lean_obj::lean_export("Lean.Elab.Do.declareMutVar?", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn declare_mut_var_q(
    m: &mut DoElabM<'_>,
    mut_tk_q: &LOption<Syntax>,
    x: TSyntax,
    erased: bool,
    k: Obj,
) -> R<Obj> {
    if mut_tk_q.get().is_some() {
        declare_mut_var(m, x, erased, k)
    } else {
        dm::run(m, &k, vec![])
    }
}

/// `declareMutVars? mutTk? xs erased k`: `declareMutVars` when the `mut` token is present.
#[lean_obj::lean_export("Lean.Elab.Do.declareMutVars?", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn declare_mut_vars_q(
    m: &mut DoElabM<'_>,
    mut_tk_q: &LOption<Syntax>,
    xs: LArray<TSyntax>,
    erased: bool,
    k: Obj,
) -> R<Obj> {
    if mut_tk_q.get().is_some() {
        declare_mut_vars(m, xs, erased, k)
    } else {
        dm::run(m, &k, vec![])
    }
}

/// `findMutVar? n`: the declared `mut` variable of raw name `n`.
#[lean_obj::lean_export("Lean.Elab.Do.findMutVar?", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn find_mut_var_q(m: &mut DoElabM<'_>, n: &Name) -> R<LOption<MutVar>> {
    Ok(LOption::from_option(
        dm::ctx(m).mut_var_defs().get(n).cloned(),
    ))
}

/// `throwUnlessMutVarDeclared x`: an error unless `x` is a declared `mut` variable.
#[lean_obj::lean_export("Lean.Elab.Do.throwUnlessMutVarDeclared", boxed)]
pub fn throw_unless_mut_var_declared(m: &mut DoElabM<'_>, x: &TSyntax) -> R<()> {
    if find_mut_var_q(m, &get_id(x))?.get().is_none() {
        let x_msg = of_user_name(m, get_id(x));
        let msg = msg(vec![
            text("Variable `"),
            x_msg.clone(),
            text(
                "` cannot be mutated. Only variables declared using `let mut` can be mutated.\n      If you did not intend to mutate but define `",
            ),
            x_msg.clone(),
            text("`, consider using `let "),
            x_msg,
            text("` instead"),
        ]);
        return throw_error_at(m, x, msg);
    }
    Ok(())
}

/// `throwUnlessMutVarsDeclared xs`.
#[lean_obj::lean_export("Lean.Elab.Do.throwUnlessMutVarsDeclared", boxed)]
pub fn throw_unless_mut_vars_declared(m: &mut DoElabM<'_>, xs: &LArray<TSyntax>) -> R<()> {
    for x in xs.iter() {
        throw_unless_mut_var_declared(m, x)?;
    }
    Ok(())
}

/// `toMessageData mutVar` (the compiled `ToMessageData MutVar` instance).
fn mut_var_to_message_data(mv: &MutVar) -> MessageData {
    let inst = crate::lean_globals::lean::elab::r#do::basic::INST_TO_MESSAGE_DATA_MUT_VAR.get();
    MessageData::from_obj(Closure::cast_ref(inst.as_obj()).apply1(mv.clone().into_obj()))
}

/// `checkMutVarsForShadowingOne x`: an error if declaring `x` would shadow a `mut` variable.
#[lean_obj::lean_export("Lean.Elab.Do.checkMutVarsForShadowingOne", boxed)]
pub fn check_mut_vars_for_shadowing_one(m: &mut DoElabM<'_>, x: &TSyntax) -> R<()> {
    if let Some(mut_var) = find_mut_var_q(m, &get_id(x))?.get() {
        let msg = msg(vec![
            text("mutable variable `"),
            mut_var_to_message_data(mut_var),
            text("` cannot be shadowed"),
        ]);
        return throw_error_at(m, x, msg);
    }
    Ok(())
}

/// `checkMutVarsForShadowing xs`.
#[lean_obj::lean_export("Lean.Elab.Do.checkMutVarsForShadowing", boxed)]
pub fn check_mut_vars_for_shadowing(m: &mut DoElabM<'_>, xs: &LArray<TSyntax>) -> R<()> {
    for x in xs.iter() {
        check_mut_vars_for_shadowing_one(m, x)?;
    }
    Ok(())
}

/// `mkFreshResultType userName kind`: a fresh `α` that fits in `m α`.
#[lean_obj::lean_export("Lean.Elab.Do.mkFreshResultType", boxed, red_arg(x0, x1, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed, repr(x1 = u8))]
pub fn mk_fresh_result_type(
    m: &mut DoElabM<'_>,
    user_name: Name,
    kind: lean_types::lean::metavar_context::MetavarKind,
) -> R<Expr> {
    let u = dm::ctx(m).monad_info().u().clone();
    let ty = crate::data::vocab::expr::mk_sort(crate::data::vocab::level::mk_level_succ(u));
    mk_fresh_expr_mvar(m, LOption::some(ty), kind as u8, user_name)
}

/// `mkFreshResultType userName` with the natural kind.
pub(crate) fn mk_fresh_result_type_n(m: &mut DoElabM<'_>, user_name: Name) -> R<Expr> {
    mk_fresh_result_type(
        m,
        user_name,
        lean_types::lean::metavar_context::MetavarKind::Natural,
    )
}

/// `withDeadCode deadCode k`.
#[lean_obj::lean_export("Lean.Elab.Do.withDeadCode", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed, repr(x1 = u8))]
pub fn with_dead_code(m: &mut DoElabM<'_>, dead_code: CodeLiveness, k: Obj) -> R<Obj> {
    dm::with_do_ctx_map(
        m,
        |ctx| ctx.with_dead_code(dead_code),
        |m| dm::run(m, &k, vec![]),
    )
}

/// `getReassignedMutVars rootCtx mutVars childCtxs`: the `mutVars` some child context
/// reassigned relative to `rootCtx`.
#[lean_obj::lean_export("Lean.Elab.Do.getReassignedMutVars", boxed)]
pub fn get_reassigned_mut_vars(
    root_ctx: &LocalContext,
    mut_vars: HashSet<Name>,
    child_ctxs: &LArray<LocalContext>,
) -> HashSet<Name> {
    let root_ctx = root_ctx.clone();
    let mut reassigned = HashSet::<Name>::with_capacity(mut_vars.size());
    let start = crate::data::vocab::local_context::num_indices(root_ctx);
    let inner =
        HashMap::<Name, lean_types::init::prelude::PUnit>::from_obj(mut_vars.as_obj().clone());
    for child in child_ctxs.iter() {
        let new_defs = crate::data::vocab::local_context::find_from_user_names_entry(
            child.clone(),
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(inner.clone())),
            &start,
        );
        for d in new_defs.iter() {
            reassigned = reassigned.insert(crate::data::vocab::local_context::user_name(d));
        }
    }
    reassigned
}

/// `addReachingDefsAsNonDep rootCtx childCtx tunneledVars`: `rootCtx` with the new reaching
/// definitions in `childCtx` of `tunneledVars`, and what they depend on, as nondependent
/// declarations.
#[lean_obj::lean_export("_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.addReachingDefsAsNonDep", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn add_reaching_defs_as_non_dep(
    m: &mut lean_types::monad::MetaM<'_>,
    root_ctx: LocalContext,
    child_ctx: LocalContext,
    tunneled_vars: HashMap<Name, Obj>,
) -> R<LocalContext> {
    use crate::data::vocab::local_context::index;
    let root_n = crate::data::vocab::local_context::num_indices(root_ctx.clone());
    let tunnel_decls = crate::data::vocab::local_context::find_from_user_names_entry(
        child_ctx,
        tunneled_vars,
        &root_n,
    );
    // We must also tunnel any variables that the tunneled vars depend on; hence the closure.
    let mut st = crate::meta::imports::collect_fvars_state_default();
    for d in tunnel_decls.iter() {
        let t = crate::meta::basic::MetaOps::instantiate_mvars(m, decl_type(d));
        st = crate::data::util::collect_fvars::collect_fvars(st, t);
    }
    let fvars = st.fvar_ids().clone();
    let mut fvar_decls = Vec::with_capacity(fvars.len());
    for f in fvars.iter() {
        fvar_decls.push(crate::meta::meta_basic::exports::fvar_id_get_decl(
            m,
            f.clone(),
        )?);
    }
    // `insertionSort (·.index > ·.index)` (stable), `takeWhile (·.index >= rootCtx.numIndices)`,
    // `reverse`.
    fvar_decls.sort_by(|a, b| crate::data::vocab::local_context::index(b).cmp(&index(a)));
    let mut fvar_decls: Vec<LocalDecl> = fvar_decls
        .into_iter()
        .take_while(|d| crate::data::vocab::local_context::index(d) >= root_n)
        .collect();
    fvar_decls.reverse();
    let tunnel_decls: Vec<LocalDecl> = tunnel_decls
        .iter()
        .filter(|tun| {
            !fvar_decls
                .iter()
                .any(|d| crate::data::vocab::local_context::index(d) == index(tun))
        })
        .cloned()
        .collect();
    let mut root_ctx = root_ctx;
    for decl in fvar_decls.into_iter().chain(tunnel_decls) {
        root_ctx = crate::data::vocab::local_context::add_decl(
            root_ctx,
            crate::data::vocab::local_context::set_nondep(decl, true),
        );
    }
    Ok(root_ctx)
}

/// `withLCtxKeepingMutVarDefs oldLCtx oldCtx resultName k`: `k` in `oldLCtx` extended with the
/// new reaching definitions of the old `mut` variables and of `resultName`, with the old `mut`
/// variables.
#[lean_obj::lean_export("Lean.Elab.Do.withLCtxKeepingMutVarDefs", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn with_lctx_keeping_mut_var_defs(
    m: &mut DoElabM<'_>,
    old_lctx: LocalContext,
    old_ctx: Context,
    result_name: Name,
    k: Obj,
) -> R<Obj> {
    with_lctx_keeping_mut_var_defs_r(m, old_lctx, &old_ctx, result_name, |m| {
        dm::run(m, &k, vec![])
    })
}

pub(crate) fn with_lctx_keeping_mut_var_defs_r<T>(
    m: &mut DoElabM<'_>,
    old_lctx: LocalContext,
    old_ctx: &Context,
    result_name: Name,
    k: impl FnOnce(&mut DoElabM<'_>) -> R<T>,
) -> R<T> {
    let old_mut_vars = old_ctx.mut_vars().clone();
    let old_mut_var_defs = old_ctx.mut_var_defs().clone();
    // tunneledDefs is used as a set, so the value doesn't matter
    let tunneled_defs = old_mut_var_defs.clone().insert(
        result_name,
        crate::lean_globals::lean::elab::r#do::basic::INST_INHABITED_MUT_VAR_DEFAULT
            .get()
            .clone(),
    );
    let tunneled_defs = HashMap::<Name, Obj>::from_obj(tunneled_defs.into_obj());
    let cur = dm::lctx(m);
    let new_ctx = add_reaching_defs_as_non_dep(dm::meta(m), old_lctx, cur, tunneled_defs)?;
    dm::with_lctx_prime(m, new_ctx, |m| {
        dm::with_do_ctx_map(
            m,
            |ctx| {
                ctx.with_mut_vars(old_mut_vars)
                    .with_mut_var_defs(old_mut_var_defs)
            },
            k,
        )
    })
}

/// `mkMonadicResultTypeMismatchError contType elementType`.
#[lean_obj::lean_export("Lean.Elab.Do.mkMonadicResultTypeMismatchError")]
pub fn mk_monadic_result_type_mismatch_error(cont_type: Expr, element_type: Expr) -> MessageData {
    msg(vec![
        text("Type mismatch. The `do` element has monadic result type"),
        crate::data::vocab::message_format::indent_expr_port(element_type),
        text("\nbut the rest of the `do` block has monadic result type"),
        crate::data::vocab::message_format::indent_expr_port(cont_type),
    ])
}

/// `DoElemCont.ensureHasTypeAt dec ref elementType`: `dec` if its result type is `elementType`;
/// otherwise an error at `ref` (logged when errors become `sorry`) and a continuation that runs
/// `dec` on `sorry`.
#[lean_obj::lean_export("Lean.Elab.Do.DoElemCont.ensureHasTypeAt", boxed)]
pub fn do_elem_cont_ensure_has_type_at(
    m: &mut DoElabM<'_>,
    dec: DoElemCont,
    r: &Syntax,
    element_type: Expr,
) -> R<DoElemCont> {
    if is_def_eq_guarded(m, dec.result_type().clone(), element_type.clone())? {
        return Ok(dec);
    }
    let err_message =
        mk_monadic_result_type_mismatch_error(dec.result_type().clone(), element_type.clone());
    if !dm::term_ctx(m).err_to_sorry() {
        return throw_error_at(m, r, err_message);
    }
    crate::core::rt::log::log_error_at(m, Syntax::cast_ref(r.as_obj()), err_message)?;
    let result_name = mk_fresh_user_name(m, name_of(&["__r"]))?;
    let kind = dec.kind();
    let k = do_fn(0, move |m, _| {
        let ty = dec.result_type().clone();
        let s = crate::meta::sorry::exports::mk_sorry(dm::meta(m), ty.clone(), true)?;
        let inner = dec.k().clone();
        // `mapLetDecl … (nondep := true) (kind := .implDetail)`
        Ok(map_let_decl(
            m,
            dec.result_name().clone(),
            ty,
            s,
            true,
            1,
            true,
            |m, _| dm::run(m, &inner, vec![]).map(Expr::from_obj),
        )?
        .into_obj())
    });
    Ok(DoElemCont::mk(
        result_name,
        element_type,
        k.into_obj(),
        kind,
    ))
}

/// `DoElemCont.ensureUnitAt dec ref`: `dec` with result type `PUnit`.
#[lean_obj::lean_export("Lean.Elab.Do.DoElemCont.ensureUnitAt", boxed)]
pub fn do_elem_cont_ensure_unit_at(
    m: &mut DoElabM<'_>,
    dec: DoElemCont,
    r: &Syntax,
) -> R<DoElemCont> {
    let unit = mk_p_unit(m)?;
    do_elem_cont_ensure_has_type_at(m, dec, r, unit)
}

/// `DoElemCont.ensureUnit dec`: at the current reference.
#[lean_obj::lean_export("Lean.Elab.Do.DoElemCont.ensureUnit", boxed)]
pub fn do_elem_cont_ensure_unit(m: &mut DoElabM<'_>, dec: DoElemCont) -> R<DoElemCont> {
    let r = dm::get_ref(m);
    do_elem_cont_ensure_unit_at(m, dec, &r)
}

/// `Option Expr` returned by a `DoOps.isPureApp?` closure.
fn is_pure_app_q(ops: &DoOps, e: Expr) -> Option<Expr> {
    let r = LOption::<Expr>::from_obj(Closure::cast_ref(ops.is_pure_app_q()).apply1(e.into_obj()));
    r.get().cloned()
}

/// `DoElemCont.mkBindUnlessPure dec e`: `e >>= fun x => dec.k`, contracting `e >>= pure` to `e`
/// and `pure e >>= k` (for a duplicable `e : PUnit`) to `k` with `e` in place of `x`
/// (`body.replaceFVarsM #[xFVar] #[eRes]`).
fn let_recs_len(m: &mut DoElabM<'_>) -> usize {
    crate::elab::term::term_elab_m::get_let_recs_to_lift(dm::term(m))
        .map(|l| l.iter().count())
        .unwrap_or(0)
}

fn assign_expr_mvar(m: &mut DoElabM<'_>, mvar_id: lean_types::lean::expr::MVarId, val: Expr) {
    use lean_types::lean::meta::basic::StateApi as _;
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    dm::meta(m).state().update(|s| {
        let mctx = s.mctx().clone();
        let a = mctx.e_assignment().clone().insert(mvar_id, val);
        s.with_mctx(mctx.with_e_assignment(a))
    });
}

/// `Lean.Elab.Do.mkLambdaFVarsLazily` (Lean v4.38 `Lean/Elab/Do/Basic.lean`): uses a delayed
/// assignment when `e` contains metavariables and no `let rec` was declared, avoiding O(d^2)
/// metavariable reversion across nested `do` continuations (`tests/elab/do_scaling.lean`).
fn enclosing_closed_term(x: &Expr, x_id: &FVarId, e: &Expr) -> Expr {
    let children: Vec<Expr> = match e.view() {
        ExprView::App { r#fn, arg } => vec![r#fn.clone(), arg.clone()],
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => vec![binder_type.clone(), body.clone()],
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => vec![r#type.clone(), value.clone(), body.clone()],
        ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
            vec![expr.clone()]
        }
        _ => Vec::new(),
    };
    for c in children {
        if !slean_leanobj::expr_eq::expr_eqv(&c, x)
            && !crate::data::vocab::expr::has_loose_bvars(&c)
            && crate::data::vocab::expr2::contains_fvar(&c, x_id)
        {
            return enclosing_closed_term(x, x_id, &c);
        }
    }
    e.clone()
}

fn find_unscoped_fvar(
    lctx: &lean_types::lean::local_context::LocalContext,
    e: &Expr,
) -> Option<(Expr, FVarId)> {
    let mut stack = vec![e.clone()];
    let mut seen = std::collections::HashSet::new();
    while let Some(cur) = stack.pop() {
        if !crate::data::vocab::expr::has_fvar(&cur) || !seen.insert(cur.as_obj().addr()) {
            continue;
        }
        match cur.view() {
            ExprView::Fvar { fvar_id } => {
                if !crate::data::vocab::local_context::contains(lctx, fvar_id) {
                    return Some((cur.clone(), fvar_id.clone()));
                }
            }
            ExprView::App { r#fn, arg } => {
                stack.push(arg.clone());
                stack.push(r#fn.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                stack.push(body.clone());
                stack.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(body.clone());
                stack.push(value.clone());
                stack.push(r#type.clone());
            }
            ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
                stack.push(expr.clone());
            }
            _ => {}
        }
    }
    None
}

fn mk_lambda_fvars_lazily(
    m: &mut DoElabM<'_>,
    xs: &LArray<Expr>,
    e: Expr,
    ty: Expr,
    declares_let_rec: bool,
) -> R<Expr> {
    let opts = crate::env::core_m_ops::checked_options(dm::core_ctx(m));
    let eager = crate::data::data::options::get_bool(
        &opts,
        &name_of(&["debug", "do", "eagerAbstraction"]),
        false,
    );
    if !crate::data::vocab::expr::has_expr_mvar(&e) || declares_let_rec || eager {
        return mk_lambda_fvars(m, xs, e);
    }
    let body = crate::tactic::meta::tactic::util::exports::mk_fresh_expr_synthetic_opaque_mvar(
        dm::meta(m),
        ty,
        Name::anonymous(),
    )?;
    let lam = mk_lambda_fvars(m, xs, body.clone())?;
    // Lean v4.38 (`Basic.lean` `checkScoped`, issue #12826): verify `e` refers only to fvars in scope.
    let lctx = {
        use lean_types::lean::meta::basic::ContextApi as _;
        dm::meta(m).ctx().lctx().clone()
    };
    if let Some((x, x_id)) = find_unscoped_fvar(&lctx, &e) {
        let encl = enclosing_closed_term(&x, &x_id, &e);
        return throw_error(
            m,
            msg(vec![
                text("Bug in a `do` elaborator. The free variable `"),
                dm::of_expr(&x),
                text("` is not in scope in"),
                crate::data::vocab::message_format::indent_expr_port(encl),
            ]),
        );
    }
    let mvar_id = crate::data::vocab::expr::mvar_id_bang(&body);
    assign_expr_mvar(m, mvar_id, e);
    Ok(lam)
}

/// `Lean.Elab.Do.DoElemCont.mkBindUnlessPure` (Lean v4.38).
#[lean_obj::lean_export("Lean.Elab.Do.DoElemCont.mkBindUnlessPure", boxed)]
pub fn do_elem_cont_mk_bind_unless_pure(m: &mut DoElabM<'_>, dec: DoElemCont, e: Expr) -> R<Expr> {
    {
        let x = dec.result_name().clone();
        let k = dec.k().clone();
        let e_result_ty = dec.result_type().clone();
        // The .ofBinderName below is mainly to interpret `__do_lift` binders as implementation details.
        let decl_kind = crate::data::vocab::local_context::kind_of_binder_name(&x) as u8;
        let k_result_ty = mk_fresh_result_type_n(m, name_of(&["kResultTy"]))?;
        dm::with_local_decl(
            m,
            x.clone(),
            0,
            e_result_ty.clone(),
            decl_kind,
            |m, x_fvar| {
                let n_before = let_recs_len(m);
                let body = Expr::from_obj(dm::run(m, &k, vec![])?);
                let declares_let_rec = let_recs_len(m) != n_before;
                let body_p = crate::data::vocab::expr::consume_mdata(&body);
                let ops = ops(m);
                // First try to contract `e >>= pure` into `e`.
                if let Some(pure_arg) = is_pure_app_q(&ops, body_p.clone()) {
                    if slean_leanobj::expr_eq::expr_eqv(&pure_arg, &x_fvar) {
                        let body_pp = mk_pure_app(m, e_result_ty.clone(), x_fvar.clone())?;
                        if dm::with_new_mctx_depth(m, false, |m| {
                            is_def_eq(m, body_p.clone(), body_pp)
                        })? {
                            return Ok(e.clone());
                        }
                    }
                }
                // Now test whether we can contract `pure e >>= k` into `have xFVar := e; k xFVar`.
                let e_p = crate::data::vocab::expr::consume_mdata(&e);
                if let Some(e_res) = is_pure_app_q(&ops, e_p) {
                    let e_p = mk_pure_app(m, e_result_ty.clone(), e_res.clone())?;
                    let (is_pure, is_duplicable) = dm::with_new_mctx_depth(m, false, |m| {
                        let is_pure = is_def_eq(m, e.clone(), e_p)?;
                        let unit = mk_p_unit(m)?;
                        let is_duplicable = is_def_eq(m, e_result_ty.clone(), unit)?;
                        Ok((is_pure, is_duplicable))
                    })?;
                    if is_pure && is_duplicable {
                        let body = crate::elab::term::term_elab_m::instantiate_mvars_spec(
                            dm::term(m),
                            body,
                        )?;
                        return crate::meta::basic_misc::replace_fvars_m(
                            dm::meta(m),
                            body,
                            &LArray::new().push(x_fvar.clone()),
                            &LArray::new().push(e_res),
                        );
                    }
                }
                let m_k = mk_monad_app(m, k_result_ty.clone())?;
                let body = ensure_has_type(m, m_k.clone(), body)?;
                let body =
                    crate::elab::term::term_elab_m::instantiate_mvars_spec(dm::term(m), body)?;
                let k = mk_lambda_fvars_lazily(
                    m,
                    &LArray::new().push(x_fvar),
                    body,
                    m_k,
                    declares_let_rec,
                )?;
                mk_bind_app(m, e_result_ty.clone(), k_result_ty.clone(), e.clone(), k)
            },
        )
    }
}

/// `DoElemCont.continueWithUnit dec`: `let dec.resultName : PUnit := PUnit.unit; dec.k`,
/// zeta-reduced.
#[lean_obj::lean_export("Lean.Elab.Do.DoElemCont.continueWithUnit", boxed)]
pub fn do_elem_cont_continue_with_unit(m: &mut DoElabM<'_>, dec: DoElemCont) -> R<Expr> {
    let dec = do_elem_cont_ensure_unit(m, dec)?;
    let unit = mk_p_unit(m)?;
    let unit_unit = mk_p_unit_unit(m)?;
    let kind = crate::data::vocab::local_context::kind_of_binder_name(dec.result_name()) as u8;
    let inner = dec.k().clone();
    map_let_decl_zeta(
        m,
        dec.result_name().clone(),
        unit,
        unit_unit,
        true,
        kind,
        |m, _| {
            let e = Expr::from_obj(dm::run(m, &inner, vec![])?);
            crate::elab::term::term_elab_m::instantiate_mvars_spec(dm::term(m), e)
        },
    )
}

/// `DoElemCont.elabAsSyntacticallyDeadCode dec`: `dec` elaborated as dead code for its
/// warnings only.
#[lean_obj::lean_export("Lean.Elab.Do.DoElemCont.elabAsSyntacticallyDeadCode", boxed)]
pub fn do_elem_cont_elab_as_syntactically_dead_code(m: &mut DoElabM<'_>, dec: DoElemCont) -> R<()> {
    dm::with_new_mctx_depth(m, false, |m| {
        dm::with_do_ctx_map(
            m,
            |ctx| ctx.with_dead_code(CodeLiveness::DeadSyntactically),
            |m| {
                let ty = mk_fresh_result_type_n(m, name_of(&["α"]))?;
                dm::with_local_decl(m, dec.result_name().clone(), 0, ty, 1, |m, _| {
                    let s = crate::elab::term::term_elab_m::save_state(dm::term(m))?;
                    let log = crate::env::core_m_ops::get_and_empty_message_log(dm::core(m))?;
                    let k = dec.k().clone();
                    dm::try_catch(m, |m| dm::run(m, &k, vec![]).map(|_| ()), |_, _| Ok(()))?;
                    let warnings = crate::data::vocab::message::get_warning_messages(
                        crate::env::core_m_ops::get_message_log(dm::core(m))?,
                    );
                    crate::elab::term::term_elab_m::saved_state_restore(dm::term(m), s, false)?;
                    crate::env::core_m_ops::set_message_log(
                        dm::core(m),
                        crate::data::vocab::message::message_log_append(log, warnings),
                    )?;
                    Ok(())
                })
            },
        )
    })
}

/// `DoElemCont.withDeadCodeFromInfo dec info`: `dec.k` dead iff `info.noFallthrough`.
#[lean_obj::lean_export("Lean.Elab.Do.DoElemCont.withDeadCodeFromInfo", boxed)]
pub fn do_elem_cont_with_dead_code_from_info(dec: DoElemCont, info: &ControlInfo) -> DoElemCont {
    let liveness = if info.no_fallthrough() {
        CodeLiveness::DeadSemantically
    } else {
        CodeLiveness::Alive
    };
    let inner = dec.k().clone();
    let k = do_fn(0, move |m, _| with_dead_code(m, liveness, inner.clone()));
    dec.with_k(k.into_obj())
}

/// `registerMutVarAlias x`: records that `x`'s current binding aliases its `let mut` binding.
#[lean_obj::lean_export("Lean.Elab.Do.registerMutVarAlias", boxed)]
pub fn register_mut_var_alias(m: &mut DoElabM<'_>, x: Name) -> R<()> {
    if let Some(base_mut_var) = find_mut_var_q(m, &x)?.get().cloned() {
        let id = fvar_id_bang(&get_fvar_from_user_name(m, x)?);
        if !fvar_id_eq(&id, base_mut_var.base_id()) {
            let info = Info::of_f_var_alias_info(mut_var_mk_alias_info(&base_mut_var, id));
            crate::elab::info_tree::main::push_info_leaf(m, info);
        }
    }
    Ok(())
}

/// `a == b` on free variable ids.
pub(crate) fn fvar_id_eq(a: &FVarId, b: &FVarId) -> bool {
    dm::name_eq(a.name(), b.name())
}

static ERASED: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Erased"]));

/// `withErasedProj x k info`: `x` bound to the `.out` of its carried `Erased` binding while `k`
/// runs, then substituted away.
#[lean_obj::lean_export("Lean.Elab.Do.withErasedProj", boxed)]
pub fn with_erased_proj(m: &mut DoElabM<'_>, x: TSyntax, k: Obj, info: bool) -> R<Expr> {
    with_erased_proj_r(m, x, info, |m| Ok(Expr::from_obj(dm::run(m, &k, vec![])?)))
}

pub(crate) fn with_erased_proj_r(
    m: &mut DoElabM<'_>,
    x: TSyntax,
    info: bool,
    k: impl FnOnce(&mut DoElabM<'_>) -> R<Expr>,
) -> R<Expr> {
    let carried = get_local_decl_from_user_name(m, get_id(&x))?;
    let carried_ty = decl_type(&carried);
    // `let_expr c@Erased t ← carried.type | throwError …`
    let ty = crate::meta::scoped::exports::instantiate_mvars_if_mvar_app(
        dm::meta(m),
        carried_ty.clone(),
    )?;
    let d = crate::data::vocab::expr2::cleanup_annotations(ty);
    let matched = match d.view() {
        ExprView::App { r#fn, arg } => {
            let c = crate::data::vocab::expr2::cleanup_annotations(r#fn.clone());
            if crate::data::vocab::expr::is_const_of(&c, ERASED.get()) {
                Some((c, arg.clone()))
            } else {
                None
            }
        }
        _ => None,
    };
    let Some((c, t)) = matched else {
        let msg = msg(vec![
            text("the carried binding of erased variable `"),
            crate::data::vocab::message::message_of_name(get_id(&x)),
            text("` has type"),
            crate::data::vocab::message_format::indent_expr_port(carried_ty),
            text("\ninstead of an `Erased` type"),
        ]);
        return throw_error(m, msg);
    };
    let out_val = crate::data::vocab::expr::mk_app2(
        crate::data::vocab::expr::mk_const(
            name_of(&["Erased", "out"]),
            crate::data::vocab::expr::const_levels_bang(&c),
        ),
        t.clone(),
        decl_to_expr(&carried),
    );
    let out_val2 = out_val.clone();
    dm::with_let_decl(m, get_id(&x), t, out_val, true, 0, move |m, xv| {
        if info {
            add_local_var_info(m, x.clone(), xv.clone())?;
        }
        // Uses of `x` resolve to the projection, so alias it to the variable's base binding for
        // find-references and rename.
        let base_id = match find_mut_var_q(m, &get_id(&x))?.get() {
            Some(mv) => mv.base_id().clone(),
            None => crate::data::vocab::local_context::fvar_id(&carried),
        };
        let alias = FVarAliasInfo::mk(get_id(&x), fvar_id_bang(&xv), base_id);
        crate::elab::info_tree::main::push_info_leaf(m, Info::of_f_var_alias_info(alias));
        let body = k(m)?;
        let abs = abstract_m(m, body, &LArray::new().push(xv))?;
        Ok(slean_leanobj::instantiate::instantiate1(&abs, &out_val2))
    })
}

/// `withErasedProjs mutVars k info`: `withErasedProj` for each erased variable of `mutVars`,
/// the first outermost (`foldr`).
#[lean_obj::lean_export("Lean.Elab.Do.withErasedProjs", boxed)]
pub fn with_erased_projs(
    m: &mut DoElabM<'_>,
    mut_vars: &LArray<MutVar>,
    k: Obj,
    info: bool,
) -> R<Expr> {
    let erased: Vec<MutVar> = mut_vars.iter().filter(|mv| mv.erased()).cloned().collect();
    with_erased_projs_r(m, &erased, info, &|m| {
        Ok(Expr::from_obj(dm::run(m, &k, vec![])?))
    })
}

pub(crate) fn with_erased_projs_r(
    m: &mut DoElabM<'_>,
    erased: &[MutVar],
    info: bool,
    k: &dyn Fn(&mut DoElabM<'_>) -> R<Expr>,
) -> R<Expr> {
    match erased.split_first() {
        None => k(m),
        Some((mv, rest)) => with_erased_proj_r(m, mv.ident().clone(), info, |m| {
            with_erased_projs_r(m, rest, info, k)
        }),
    }
}

/// `mkErasedMkApp e`: `Erased.mk e`.
#[lean_obj::lean_export("Lean.Elab.Do.mkErasedMkApp", boxed)]
pub fn mk_erased_mk_app(m: &mut lean_types::monad::MetaM<'_>, e: Expr) -> R<Expr> {
    let t = crate::meta::infer_type::exports::infer_type_imp(m, e.clone())?;
    let u = crate::meta::infer_type::exports::get_level(m, t.clone())?;
    Ok(crate::data::vocab::expr::mk_app2(
        crate::data::vocab::expr::mk_const(name_of(&["Erased", "mk"]), List::from_vec(vec![u])),
        t,
        e,
    ))
}

/// `MutVar.stateType mv`: the type of `mv`'s slot in runtime state.
#[lean_obj::lean_export("Lean.Elab.Do.MutVar.stateType", boxed)]
pub fn mut_var_state_type(m: &mut lean_types::monad::MetaM<'_>, mv: &MutVar) -> R<Expr> {
    let d = crate::meta::basic_misc::exports::get_local_decl_from_user_name(m, mut_var_get_id(mv))?;
    let t = decl_type(&d);
    if mv.erased() {
        let u = crate::meta::infer_type::exports::get_level(m, t.clone())?;
        Ok(crate::data::vocab::expr::mk_app(
            crate::data::vocab::expr::mk_const(ERASED.get().clone(), List::from_vec(vec![u])),
            t,
        ))
    } else {
        Ok(t)
    }
}

/// `MutVar.stateValue mv`: the current value of `mv` as packed into runtime state.
#[lean_obj::lean_export("Lean.Elab.Do.MutVar.stateValue", boxed)]
pub fn mut_var_state_value(m: &mut lean_types::monad::MetaM<'_>, mv: &MutVar) -> R<Expr> {
    let d = crate::meta::basic_misc::exports::get_local_decl_from_user_name(m, mut_var_get_id(mv))?;
    let v = decl_to_expr(&d);
    if mv.erased() {
        mk_erased_mk_app(m, v)
    } else {
        Ok(v)
    }
}

/// `bindMutVarsFromTuple vars tupleVar k`: `vars` bound to the fields of the tuple `tupleVar`
/// while `k` runs.
#[lean_obj::lean_export("Lean.Elab.Do.bindMutVarsFromTuple", boxed)]
pub fn bind_mut_vars_from_tuple(
    m: &mut DoElabM<'_>,
    vars: List<Name>,
    tuple_var: FVarId,
    k: Obj,
) -> R<Expr> {
    bind_mut_vars_from_tuple_r(
        m,
        vars,
        tuple_var,
        std::rc::Rc::new(move |m: &mut DoElabM<'_>| Ok(Expr::from_obj(dm::run(m, &k, vec![])?))),
    )
}

/// A `DoElabM Expr` continuation that may run more than once.
pub(crate) type ExprK = std::rc::Rc<dyn Fn(&mut DoElabM<'_>) -> R<Expr>>;

/// `bindMutVarsFromTupleExpr vars tuple tupleTy restName k` (Lean v4.38 `Lean/Elab/Do/Basic.lean`).
#[lean_obj::lean_export("Lean.Elab.Do.bindMutVarsFromTupleExpr", boxed)]
pub fn bind_mut_vars_from_tuple_expr(
    m: &mut DoElabM<'_>,
    vars: List<Name>,
    tuple: Expr,
    tuple_ty: Expr,
    rest_name: Name,
    k: Obj,
) -> R<Expr> {
    bind_mut_vars_from_tuple_expr_r(
        m,
        vars,
        tuple,
        tuple_ty,
        rest_name,
        std::rc::Rc::new(move |m: &mut DoElabM<'_>| Ok(Expr::from_obj(dm::run(m, &k, vec![])?))),
    )
}

pub(crate) fn bind_mut_vars_from_tuple_expr_r(
    m: &mut DoElabM<'_>,
    vars: List<Name>,
    tuple: Expr,
    tuple_ty: Expr,
    rest_name: Name,
    k: ExprK,
) -> R<Expr> {
    let erased_vars: Vec<MutVar> = dm::ctx(m)
        .mut_vars()
        .iter()
        .filter(|mv| mv.erased() && vars.iter().any(|v| dm::name_eq(v, &mut_var_get_id(mv))))
        .cloned()
        .collect();
    // Like the erased rebindings themselves, the projections contribute only aliases here.
    let k2 = k.clone();
    let k: ExprK = std::rc::Rc::new(move |m: &mut DoElabM<'_>| {
        with_erased_projs_r(m, &erased_vars, false, &*k2)
    });
    let vars: Vec<Name> = vars.iter().cloned().collect();
    bind_mut_vars_from_tuple_go_r(m, &vars, tuple, tuple_ty, rest_name, Vec::new(), k)
}

pub(crate) fn bind_mut_vars_from_tuple_r(
    m: &mut DoElabM<'_>,
    vars: List<Name>,
    tuple_var: FVarId,
    k: ExprK,
) -> R<Expr> {
    let tuple_ty =
        crate::meta::meta_basic::exports::fvar_id_get_type(dm::meta(m), tuple_var.clone())?;
    let rest_name =
        crate::meta::meta_basic::exports::fvar_id_get_user_name(dm::meta(m), tuple_var.clone())?;
    bind_mut_vars_from_tuple_expr_r(
        m,
        vars,
        crate::data::vocab::expr::mk_fvar(tuple_var),
        tuple_ty,
        rest_name,
        k,
    )
}

/// `bindMutVarsFromTuple.go vars tupleVar tupleTy letFVars k`.
pub fn bind_mut_vars_from_tuple_go(
    m: &mut DoElabM<'_>,
    vars: List<Name>,
    tuple_var: FVarId,
    tuple_ty: Expr,
    let_fvars: LArray<Expr>,
    k: Obj,
) -> R<Expr> {
    let vars: Vec<Name> = vars.iter().cloned().collect();
    let rest_name =
        crate::meta::meta_basic::exports::fvar_id_get_user_name(dm::meta(m), tuple_var.clone())?;
    let k: ExprK =
        std::rc::Rc::new(move |m: &mut DoElabM<'_>| Ok(Expr::from_obj(dm::run(m, &k, vec![])?)));
    bind_mut_vars_from_tuple_go_r(
        m,
        &vars,
        crate::data::vocab::expr::mk_fvar(tuple_var),
        tuple_ty,
        rest_name,
        let_fvars.iter().cloned().collect(),
        k,
    )
}

fn larray(v: Vec<Expr>) -> LArray<Expr> {
    v.into_iter().fold(LArray::new(), |a, x| a.push(x))
}

fn bind_mut_vars_from_tuple_go_r(
    m: &mut DoElabM<'_>,
    vars: &[Name],
    tuple: Expr,
    tuple_ty: Expr,
    rest_name: Name,
    let_fvars: Vec<Expr>,
    k: ExprK,
) -> R<Expr> {
    match vars {
        [] => {
            let body = k(m)?;
            let body = crate::elab::term::term_elab_m::instantiate_mvars_spec(dm::term(m), body)?;
            mk_let_fvars(m, &larray(let_fvars), body, true, true)
        }
        [x] => dm::with_let_decl(m, x.clone(), tuple_ty, tuple, false, 0, |m, xf| {
            register_mut_var_alias(m, x.clone())?;
            let body = k(m)?;
            let body = crate::elab::term::term_elab_m::instantiate_mvars_spec(dm::term(m), body)?;
            let mut fv = let_fvars;
            fv.push(xf);
            mk_let_fvars(m, &larray(fv), body, true, true)
        }),
        [x, y] => {
            let fields =
                crate::meta::prod_n::exports::get_prod_fields(dm::meta(m), tuple, tuple_ty)?;
            let (fst, rest) = fields.view();
            let (fst_ty, rest) = rest.view();
            let (snd, snd_ty) = rest.view();
            let (fst, fst_ty, snd, snd_ty) =
                (fst.clone(), fst_ty.clone(), snd.clone(), snd_ty.clone());
            dm::with_let_decl(m, x.clone(), fst_ty, fst, false, 0, |m, xf| {
                dm::with_let_decl(m, y.clone(), snd_ty, snd, false, 0, |m, yf| {
                    register_mut_var_alias(m, x.clone())?;
                    register_mut_var_alias(m, y.clone())?;
                    let body = k(m)?;
                    let body =
                        crate::elab::term::term_elab_m::instantiate_mvars_spec(dm::term(m), body)?;
                    let mut fv = let_fvars;
                    fv.push(xf);
                    fv.push(yf);
                    mk_let_fvars(m, &larray(fv), body, true, true)
                })
            })
        }
        [x, xs @ ..] => {
            let fields =
                crate::meta::prod_n::exports::get_prod_fields(dm::meta(m), tuple, tuple_ty)?;
            let (fst, rest) = fields.view();
            let (fst_ty, rest) = rest.view();
            let (snd, snd_ty) = rest.view();
            let (fst, fst_ty, snd, snd_ty) =
                (fst.clone(), fst_ty.clone(), snd.clone(), snd_ty.clone());
            dm::with_let_decl(m, x.clone(), fst_ty, fst, false, 0, |m, xf| {
                register_mut_var_alias(m, x.clone())?;
                dm::with_let_decl(
                    m,
                    rest_name.clone(),
                    snd_ty.clone(),
                    snd,
                    false,
                    0,
                    |m, r| {
                        let mut fv = let_fvars;
                        fv.push(xf);
                        fv.push(r.clone());
                        bind_mut_vars_from_tuple_go_r(m, xs, r, snd_ty, rest_name.clone(), fv, k)
                    },
                )
            })
        }
    }
}

/// `SavedState.restore s restoreInfo`.
#[lean_obj::lean_export("Lean.Elab.Do.SavedState.restore", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn saved_state_restore(m: &mut DoElabM<'_>, s: SavedState, restore_info: bool) -> R<()> {
    crate::elab::term::term_elab_m::saved_state_restore(
        dm::term(m),
        s.term().clone(),
        restore_info,
    )?;
    Ok(())
}

/// `DoElabM.saveState`.
#[lean_obj::lean_export("Lean.Elab.Do.DoElabM.saveState", boxed, red_arg(x2 borrowed, x4 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn do_elab_m_save_state(m: &mut DoElabM<'_>) -> R<SavedState> {
    Ok(SavedState::mk(crate::elab::term::term_elab_m::save_state(
        dm::term(m),
    )?))
}

/// `id == postponeExceptionId` and the like.
pub(crate) fn internal_id_is(
    ex: &Exception,
    id: &lean_types::lean::internal_exception_id::InternalExceptionId,
) -> bool {
    use lean_types::lean::internal_exception_id::InternalExceptionIdApi;
    match ex.view() {
        ExceptionView::Internal { id: i, .. } => i.idx() == id.idx(),
        _ => false,
    }
}

pub(crate) fn postpone_id() -> &'static lean_types::lean::internal_exception_id::InternalExceptionId
{
    crate::lean_globals::lean::elab::exception::POSTPONE_EXCEPTION_ID.get()
}

pub(crate) fn unsupported_syntax_id()
-> &'static lean_types::lean::internal_exception_id::InternalExceptionId {
    crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID.get()
}

/// `throwUnsupportedSyntax`.
pub(crate) fn throw_unsupported_syntax<T>() -> R<T> {
    use lean_types::lean::exception::ExceptionApi;
    Err(Exception::internal(
        unsupported_syntax_id().clone(),
        lean_types::lean::data::kv_map::KVMap::from_obj(Obj::boxed(0)),
    ))
}

/// `observingPostpone x`: `some` of `x`'s result, or `none` (and the state restored) when `x`
/// postpones.
#[lean_obj::lean_export("Lean.Elab.Do.observingPostpone", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn observing_postpone(m: &mut DoElabM<'_>, x: Obj) -> R<LOption<Obj>> {
    Ok(LOption::from_option(observing_postpone_r(m, |m| {
        dm::run(m, &x, vec![])
    })?))
}

pub(crate) fn observing_postpone_r<T>(
    m: &mut DoElabM<'_>,
    x: impl FnOnce(&mut DoElabM<'_>) -> R<T>,
) -> R<Option<T>> {
    let s = do_elab_m_save_state(m)?;
    dm::try_catch(
        m,
        |m| x(m).map(Some),
        |m, ex| {
            if internal_id_is(&ex, postpone_id()) {
                saved_state_restore(m, s, false)?;
                Ok(None)
            } else {
                Err(ex)
            }
        },
    )
}

/// `doElabToSyntaxWithExpectedType hint doElab k ref`: `doElab` registered as a fixed term
/// elaborator (`Term.elabToSyntax`), `k` given the syntax standing for it.
#[lean_obj::lean_export("Lean.Elab.Do.doElabToSyntaxWithExpectedType", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn do_elab_to_syntax_with_expected_type(
    m: &mut DoElabM<'_>,
    hint: MessageData,
    do_elab: Obj,
    k: Obj,
    r: &Syntax,
) -> R<Obj> {
    do_elab_to_syntax_with_expected_type_r(
        m,
        hint,
        move |m, ty| Ok(Expr::from_obj(dm::run(m, &do_elab, vec![ty.into_obj()])?)),
        move |m, stx| dm::run(m, &k, vec![stx.into_obj()]),
        r,
    )
}

pub(crate) fn do_elab_to_syntax_with_expected_type_r(
    m: &mut DoElabM<'_>,
    hint: MessageData,
    do_elab: impl Fn(&mut DoElabM<'_>, LOption<Expr>) -> R<Expr> + 'static,
    k: impl Fn(&mut DoElabM<'_>, TSyntax) -> R<Obj> + 'static,
    r: &Syntax,
) -> R<Obj> {
    let ctx = dm::ctx(m).clone();
    let fixed = dm::term_fn(ctx.clone(), 1, move |m, args| {
        Ok(do_elab(m, LOption::from_obj(args[0].clone()))?.into_obj())
    });
    let k = dm::term_fn(ctx, 1, move |m, args| {
        k(m, TSyntax::from_obj(args[0].clone()))
    });
    crate::elab::term::term_elab_m::elab_to_syntax(
        dm::term(m),
        fixed.into_obj(),
        k.into_obj(),
        LOption::some(hint),
        r,
    )
}

/// `doElabToSyntax hint doElab k ref`.
#[lean_obj::lean_export("Lean.Elab.Do.doElabToSyntax", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn do_elab_to_syntax(
    m: &mut DoElabM<'_>,
    hint: MessageData,
    do_elab: Obj,
    k: Obj,
    r: &Syntax,
) -> R<Obj> {
    do_elab_to_syntax_r(
        m,
        hint,
        move |m| Ok(Expr::from_obj(dm::run(m, &do_elab, vec![])?)),
        move |m, stx| dm::run(m, &k, vec![stx.into_obj()]),
        r,
    )
}

pub(crate) fn do_elab_to_syntax_r(
    m: &mut DoElabM<'_>,
    hint: MessageData,
    do_elab: impl Fn(&mut DoElabM<'_>) -> R<Expr> + 'static,
    k: impl Fn(&mut DoElabM<'_>, TSyntax) -> R<Obj> + 'static,
    r: &Syntax,
) -> R<Obj> {
    do_elab_to_syntax_with_expected_type_r(m, hint, move |m, _ty| do_elab(m), k, r)
}

/// `Term.postponeElabTerm stx expectedType` from `DoElabM`.
pub(crate) fn postpone_elab_term(m: &mut DoElabM<'_>, stx: TSyntax, expected: Expr) -> R<Obj> {
    Ok(crate::elab::term::term_elab_m::postpone_elab_term(
        dm::term(m),
        Syntax::from_obj(stx.into_obj()),
        LOption::some(expected),
    )?
    .into_obj())
}

/// `info.reassigns.contains n`.
pub(crate) fn reassigns_contains(info: &ControlInfo, n: &Name) -> bool {
    crate::data::data::name_map::basic::name_set_contains(info.reassigns(), n)
}

/// `DoElemCont.withDuplicableCont nondupDec callerInfo caller`: `caller` on a duplicable proxy
/// of `nondupDec`, through a join point when the proxy may be elaborated more than once.
#[lean_obj::lean_export("Lean.Elab.Do.DoElemCont.withDuplicableCont", boxed)]
pub fn do_elem_cont_with_duplicable_cont(
    m: &mut DoElabM<'_>,
    nondup_dec: DoElemCont,
    caller_info: ControlInfo,
    caller: Obj,
) -> R<Expr> {
    with_duplicable_cont_r(
        m,
        nondup_dec,
        caller_info,
        std::rc::Rc::new(move |m, dec| {
            Ok(Expr::from_obj(dm::run(m, &caller, vec![dec.into_obj()])?))
        }),
    )
}

/// A `DoElemCont → DoElabM Expr` caller that may run more than once.
pub(crate) type Caller = std::rc::Rc<dyn Fn(&mut DoElabM<'_>, DoElemCont) -> R<Expr>>;

pub(crate) fn with_duplicable_cont_r(
    m: &mut DoElabM<'_>,
    nondup_dec: DoElemCont,
    caller_info: ControlInfo,
    caller: Caller,
) -> R<Expr> {
    if nondup_dec.kind() == DoElemContKind::Duplicable {
        return caller(m, nondup_dec);
    }
    let gamma = dm::ctx(m).do_block_result_type().clone();
    let m_gamma = mk_monad_app(m, gamma)?;
    let mut_vars: Vec<MutVar> = dm::ctx(m)
        .mut_vars()
        .iter()
        .filter(|mv| reassigns_contains(&caller_info, &mut_var_get_id(mv)))
        .cloned()
        .collect();
    let join_name = mk_fresh_user_name(m, name_of(&["__do_jp"]))?;
    // An erased variable's join parameter carries the `Erased` value; its projection rebinds below.
    let mut mut_types = Vec::with_capacity(mut_vars.len());
    for mv in &mut_vars {
        mut_types.push(mut_var_state_type(dm::meta(m), mv)?);
    }
    let arrows = crate::env::core_m_ops::mk_arrow_n(
        dm::core(m),
        &larray(mut_types.clone()),
        m_gamma.clone(),
    )?;
    let join_ty = mk_arrow(m, nondup_dec.result_type().clone(), arrows)?;
    let join_rhs_mvar =
        crate::tactic::meta::tactic::util::exports::mk_fresh_expr_synthetic_opaque_mvar(
            dm::meta(m),
            join_ty.clone(),
            Name::anonymous(),
        )?;
    dm::with_let_decl(
        m,
        join_name.clone(),
        join_ty,
        join_rhs_mvar.clone(),
        true,
        1,
        |m, jp| {
            let (jn, rn, mvs) = (
                join_name.clone(),
                nondup_dec.result_name().clone(),
                mut_vars.clone(),
            );
            let mk_jump = do_fn(0, move |m, _| {
                let jp_p = get_fvar_from_user_name(m, jn.clone())?;
                let result = get_fvar_from_user_name(m, rn.clone())?;
                let mut e = crate::data::vocab::expr::mk_app(jp_p, result);
                for x in &mvs {
                    let f = get_fvar_from_user_name(m, mut_var_get_id(x))?;
                    add_term_info_prime(m, Syntax::from_obj(x.ident().clone().into_obj()), f)?;
                    let v = mut_var_state_value(dm::meta(m), x)?;
                    e = crate::data::vocab::expr::mk_app(e, v);
                }
                Ok(e.into_obj())
            });
            let proxy = nondup_dec
                .clone()
                .with_k(mk_jump.into_obj())
                .with_kind(DoElemContKind::Duplicable);
            let caller2 = caller.clone();
            let proxy2 = proxy.clone();
            let elab_body = move |m: &mut DoElabM<'_>| caller2(m, proxy2.clone());
            // We need observingPostpone to decouple elaboration problems from the RHS and the body.
            let body_q = observing_postpone_r(m, &elab_body)?;
            let mvar_id = lean_types::lean::expr::MVarId::from_obj(match join_rhs_mvar.view() {
                ExprView::Mvar { mvar_id } => mvar_id.clone().into_obj(),
                _ => crate::data::vocab::expr::mvar_id_bang(&join_rhs_mvar).into_obj(),
            });
            let join_rhs = dm::mvar_with_context(m, &mvar_id, |m| {
                dm::with_local_decl_d(
                    m,
                    nondup_dec.result_name().clone(),
                    nondup_dec.result_type().clone(),
                    |m, r| {
                        let infos: Vec<(Name, Expr)> = mut_vars
                            .iter()
                            .zip(mut_types.iter())
                            .map(|(mv, t)| (mut_var_get_id(mv), t.clone()))
                            .collect();
                        dm::with_local_decls_dnd(m, infos, |m, muts| {
                            for (x, new_x) in mut_vars.iter().zip(muts.iter()) {
                                add_term_info_prime(
                                    m,
                                    Syntax::from_obj(x.ident().clone().into_obj()),
                                    new_x.clone(),
                                )?;
                            }
                            let dead = do_elem_cont_with_dead_code_from_info(
                                nondup_dec.clone(),
                                &caller_info,
                            );
                            let erased: Vec<MutVar> =
                                mut_vars.iter().filter(|mv| mv.erased()).cloned().collect();
                            let dk = dead.k().clone();
                            let n_before = let_recs_len(m);
                            let e = with_erased_projs_r(m, &erased, true, &move |m| {
                                Ok(Expr::from_obj(dm::run(m, &dk, vec![])?))
                            })?;
                            let declares_let_rec = let_recs_len(m) != n_before;
                            let e = crate::elab::term::term_elab_m::instantiate_mvars_spec(
                                dm::term(m),
                                e,
                            )?;
                            let mut xs = vec![r.clone()];
                            xs.extend(muts.iter().cloned());
                            if caller_info.num_regular_exits() > &Nat::small(1) {
                                mk_lambda_fvars_lazily(
                                    m,
                                    &larray(xs),
                                    e,
                                    m_gamma.clone(),
                                    declares_let_rec,
                                )
                            } else {
                                mk_lambda_fvars(m, &larray(xs), e)
                            }
                        })
                    },
                )
            })?;
            // Lean v4.38 (`Basic.lean`): `joinRhs` is checked as part of the enclosing delayed
            // join point body or whole `do` block (fixes `issue12826.lean` & `do_scaling.lean`).
            assign_expr_mvar(m, mvar_id.clone(), join_rhs.clone());
            let body = match body_q {
                Some(b) => b,
                None => {
                    // Here we unconditionally add a pending MVar.
                    let c = caller.clone();
                    let p = proxy.clone();
                    let mg = m_gamma.clone();
                    Expr::from_obj(do_elab_to_syntax_r(
                        m,
                        text("join point RHS"),
                        move |m| c(m, p.clone()),
                        move |m, stx| postpone_elab_term(m, stx, mg.clone()),
                        &Syntax::missing(),
                    )?)
                }
            };
            let body = crate::elab::term::term_elab_m::instantiate_mvars_spec(dm::term(m), body)?;
            if caller_info.num_regular_exits() > &Nat::small(1) {
                mk_let_fvars(m, &LArray::new().push(jp), body, true, false)
            } else {
                let abs = abstract_m(m, body, &LArray::new().push(jp))?;
                Ok(
                    crate::meta::infer_type::exports::instantiate_beta_rev_range(
                        abs,
                        &Nat::small(0),
                        &Nat::small(1),
                        &LArray::new().push(join_rhs),
                    ),
                )
            }
        },
    )
}

/// `getReturnCont`.
#[lean_obj::lean_export("Lean.Elab.Do.getReturnCont", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_return_cont(m: &mut DoElabM<'_>) -> R<ReturnCont> {
    Ok(cont_info(m).return_cont().clone())
}

/// `getBreakCont`.
#[lean_obj::lean_export("Lean.Elab.Do.getBreakCont", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_break_cont(m: &mut DoElabM<'_>) -> R<LOption<Obj>> {
    Ok(cont_info(m).break_cont().clone())
}

/// `getContinueCont`.
#[lean_obj::lean_export("Lean.Elab.Do.getContinueCont", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_continue_cont(m: &mut DoElabM<'_>) -> R<LOption<Obj>> {
    Ok(cont_info(m).continue_cont().clone())
}

/// `withDoBlockResultType doBlockResultType k`.
#[lean_obj::lean_export("Lean.Elab.Do.withDoBlockResultType", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn with_do_block_result_type(
    m: &mut DoElabM<'_>,
    do_block_result_type: Expr,
    k: Obj,
) -> R<Obj> {
    dm::with_do_ctx_map(
        m,
        |ctx| ctx.with_do_block_result_type(do_block_result_type),
        |m| dm::run(m, &k, vec![]),
    )
}

pub(crate) fn with_do_block_result_type_r<T>(
    m: &mut DoElabM<'_>,
    do_block_result_type: Expr,
    k: impl FnOnce(&mut DoElabM<'_>) -> R<T>,
) -> R<T> {
    dm::with_do_ctx_map(
        m,
        |ctx| ctx.with_do_block_result_type(do_block_result_type),
        k,
    )
}

/// `withRefinedResultType doBlockResultType k`: the block's and the return continuation's
/// result type refined.
#[lean_obj::lean_export("Lean.Elab.Do.withRefinedResultType", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn with_refined_result_type(m: &mut DoElabM<'_>, do_block_result_type: Expr, k: Obj) -> R<Obj> {
    with_refined_result_type_r(m, do_block_result_type, |m| dm::run(m, &k, vec![]))
}

pub(crate) fn with_refined_result_type_r<T>(
    m: &mut DoElabM<'_>,
    do_block_result_type: Expr,
    k: impl FnOnce(&mut DoElabM<'_>) -> R<T>,
) -> R<T> {
    let ci = cont_info(m);
    let rc = ci
        .return_cont()
        .clone()
        .with_result_type(do_block_result_type.clone());
    let ci = ci.with_return_cont(rc);
    dm::with_do_ctx_map(
        m,
        |ctx| {
            ctx.with_do_block_result_type(do_block_result_type)
                .with_cont_info(ci.into_obj())
        },
        k,
    )
}

/// `enterLoopBody breakCont continueCont returnCont body`.
#[lean_obj::lean_export("Lean.Elab.Do.enterLoopBody", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn enter_loop_body(
    m: &mut DoElabM<'_>,
    break_cont: Obj,
    continue_cont: Obj,
    return_cont: ReturnCont,
    body: Obj,
) -> R<Obj> {
    enter_loop_body_r(m, break_cont, continue_cont, return_cont, |m| {
        dm::run(m, &body, vec![])
    })
}

pub(crate) fn enter_loop_body_r<T>(
    m: &mut DoElabM<'_>,
    break_cont: Obj,
    continue_cont: Obj,
    return_cont: ReturnCont,
    body: impl FnOnce(&mut DoElabM<'_>) -> R<T>,
) -> R<T> {
    let ci = cont_info(m)
        .with_return_cont(return_cont)
        .with_break_cont(LOption::some(break_cont))
        .with_continue_cont(LOption::some(continue_cont));
    dm::with_do_ctx_map(m, |ctx| ctx.with_cont_info(ci.into_obj()), body)
}

/// `withoutControl doSeq k`: `break`, `continue`, `return` and reassigning a `mut` variable in
/// scope are errors in `doSeq`, elaborated by `k`.
#[lean_obj::lean_export("Lean.Elab.Do.withoutControl", boxed)]
pub fn without_control(m: &mut DoElabM<'_>, do_seq: TSyntax, k: Obj) -> R<Expr> {
    without_control_r(m, &do_seq, |m| Ok(Expr::from_obj(dm::run(m, &k, vec![])?)))
}

/// `withoutControl`'s block in its messages: a `finally` block at a `finally` token, else this `do` block.
fn without_control_block(is_finally: bool) -> MessageData {
    if is_finally {
        text("A `finally` block")
    } else {
        text("This `do` block")
    }
}

pub(crate) fn without_control_r(
    m: &mut DoElabM<'_>,
    do_seq: &TSyntax,
    k: impl FnOnce(&mut DoElabM<'_>) -> R<Expr>,
) -> R<Expr> {
    use slean_rt::containers::TreeSetExt as _;
    let is_finally = slean_init::core_data::init::meta::defs::syntax_is_token(
        lean_obj::LString::new("finally"),
        dm::get_ref(m),
    );
    let info = crate::elab_decl::do_::infer_control_info::infer_control_info_seq(
        dm::term(m),
        do_seq.clone(),
    )?;
    let reassigned: Vec<MutVar> = dm::ctx(m)
        .mut_vars()
        .iter()
        .filter(|v| {
            info.reassigns()
                .contains(slean_rt::containers::name::quick_cmp, &mut_var_get_id(v))
        })
        .cloned()
        .collect();
    if !reassigned.is_empty() {
        let noun = if reassigned.len() == 1 {
            "variable"
        } else {
            "variables"
        };
        let vars = crate::data::vocab::message::message_and_list(List::from_vec(
            reassigned
                .iter()
                .map(|v| msg(vec![text("`"), mut_var_to_message_data(v), text("`")]))
                .collect(),
        ));
        let m2 = msg(vec![
            without_control_block(is_finally),
            text(" cannot reassign the `mut` "),
            text(noun),
            text(" "),
            vars,
            text("."),
        ]);
        return throw_error(m, m2);
    }
    let error = do_fn(0, move |m, _| {
        throw_error(
            m,
            msg(vec![
                without_control_block(is_finally),
                text(" does not support `break`, `continue` or `return`."),
            ]),
        )
    });
    let rc = get_return_cont(m)?;
    let e2 = error.clone();
    let rk = do_fn(1, move |m, _| dm::run(m, e2.as_obj(), vec![]));
    let ci = ContInfo::mk(
        rc.with_k(rk.into_obj()),
        LOption::some(error.clone().into_obj()),
        LOption::some(error.into_obj()),
    );
    dm::with_do_ctx_map(m, |ctx| ctx.with_cont_info(ci.into_obj()), k)
}

/// `enterFinally finSeq resultType k`: the `finally` block `finSeq`'s body, of result type
/// `resultType`.
#[lean_obj::lean_export("Lean.Elab.Do.enterFinally", boxed)]
pub fn enter_finally(m: &mut DoElabM<'_>, fin_seq: TSyntax, result_type: Expr, k: Obj) -> R<Expr> {
    enter_finally_r(m, &fin_seq, result_type, |m| {
        Ok(Expr::from_obj(dm::run(m, &k, vec![])?))
    })
}

pub(crate) fn enter_finally_r(
    m: &mut DoElabM<'_>,
    fin_seq: &TSyntax,
    result_type: Expr,
    k: impl FnOnce(&mut DoElabM<'_>) -> R<Expr>,
) -> R<Expr> {
    without_control_r(m, fin_seq, |m| {
        dm::with_do_ctx_map(m, |ctx| ctx.with_do_block_result_type(result_type), k)
    })
}

static PUNIT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["PUnit"]));
static PUNIT_UNIT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["PUnit", "unit"]));

/// `{ m, u, v : MonadInfo }` with the default cached `PUnit` and `PUnit.unit`.
pub(crate) fn mk_monad_info(m: Expr, u: Level, v: Level) -> MonadInfo {
    use lean_types::lean::level::LevelView;
    let zero = matches!(u.view(), LevelView::Zero);
    let (pu, puu) = if zero {
        (UNIT.get().clone(), UNIT_UNIT.get().clone())
    } else {
        let s = crate::data::vocab::level::mk_level_succ(u.clone());
        (
            crate::data::vocab::expr::mk_const(
                PUNIT.get().clone(),
                List::from_vec(vec![s.clone()]),
            ),
            crate::data::vocab::expr::mk_const(PUNIT_UNIT.get().clone(), List::from_vec(vec![s])),
        )
    };
    MonadInfo::mk(m, u, v, pu, puu)
}

/// `extractMonadInfo ops expectedType?`: the monad of a `do` block's expected type `m α`, and
/// `α`.
#[lean_obj::lean_export("_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.extractMonadInfo", boxed)]
pub fn extract_monad_info(
    m: &mut TermM<'_>,
    ops: DoOps,
    expected_type_q: LOption<Expr>,
) -> R<Prod<MonadInfo, Expr>> {
    let Some(expected_type) = expected_type_q.get().cloned() else {
        return extract_monad_info_mk_unknown_monad_result(m);
    };
    let expected_type = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, expected_type)?;
    match extract_monad_info_extract_q(m, ops, expected_type.clone())?.get() {
        Some(r) => Ok(r.clone()),
        None => term_throw_error(
            m,
            msg(vec![
                text("invalid `do` notation, expected type is not a monad application"),
                crate::data::vocab::message_format::indent_expr_port(expected_type),
                text(
                    "\nYou can use the `do` notation in pure code by writing `Id.run do` instead of `do`, where `Id` is the identity monad.",
                ),
            ]),
        ),
    }
}

/// `extractMonadInfo.extract? ops type`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.extractMonadInfo.extract?",
    boxed
)]
pub fn extract_monad_info_extract_q(
    m: &mut TermM<'_>,
    ops: DoOps,
    ty: Expr,
) -> R<LOption<Prod<MonadInfo, Expr>>> {
    let mut ty = ty;
    loop {
        let r = Closure::cast_ref(ops.split_monad_app_q())
            .call(m, vec![ty.clone().into_obj()])
            .map_err(Exception::from_obj)?;
        let r = LOption::<Prod<MonadInfo, Expr>>::from_obj(r);
        if r.get().is_some() {
            return Ok(r);
        }
        let type_new = crate::meta::whnf::exports::whnf_core(m.inner_mut(), ty.clone())?;
        if !slean_leanobj::expr_eq::expr_eqv(&type_new, &ty) {
            ty = type_new;
            continue;
        }
        if crate::data::vocab::expr::is_mvar(&crate::data::vocab::expr::get_app_fn(&type_new)) {
            return Ok(LOption::some(extract_monad_info_mk_unknown_monad_result(
                m,
            )?));
        }
        match crate::meta::whnf::exports::unfold_definition_q(m.inner_mut(), type_new, false)?.get()
        {
            Some(t) => ty = t.clone(),
            None => return Ok(LOption::none()),
        }
    }
}

/// `extractMonadInfo.mkUnknownMonadResult`: a fresh monad and result type.
#[lean_obj::lean_export("_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.extractMonadInfo.mkUnknownMonadResult", boxed, red_arg(x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn extract_monad_info_mk_unknown_monad_result(m: &mut TermM<'_>) -> R<Prod<MonadInfo, Expr>> {
    let meta = m.inner_mut();
    let u = crate::meta::meta_basic::exports::mk_fresh_level_mvar(meta)?;
    let v = crate::meta::meta_basic::exports::mk_fresh_level_mvar(meta)?;
    let arrow = crate::env::core_m_ops::mk_arrow(
        meta.inner_mut(),
        crate::data::vocab::expr::mk_sort(crate::data::vocab::level::mk_level_succ(u.clone())),
        crate::data::vocab::expr::mk_sort(crate::data::vocab::level::mk_level_succ(v.clone())),
    )?;
    let mm = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        meta,
        LOption::some(arrow),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        name_of(&["m"]),
    )?;
    let result_type = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        meta,
        LOption::some(crate::data::vocab::expr::mk_sort(
            crate::data::vocab::level::mk_level_succ(u.clone()),
        )),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        name_of(&["α"]),
    )?;
    Ok(Prod::new(mk_monad_info(mm, u, v), result_type))
}

/// `mkContext expectedType? ops`: the `do` elaboration context of a block of that expected type.
#[lean_obj::lean_export("Lean.Elab.Do.mkContext", boxed)]
pub fn mk_context(m: &mut TermM<'_>, expected_type_q: LOption<Expr>, ops: DoOps) -> R<Context> {
    let r = extract_monad_info(m, ops.clone(), expected_type_q)?;
    let (mi, result_type) = r.view();
    let return_cont = return_cont_mk_pure(m, result_type.clone())?;
    let cont_info = ContInfo::mk(return_cont, LOption::none(), LOption::none());
    use slean_rt::containers::PersistentHashMapExt as _;
    let empty_map =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Obj>::empty()
            .into_obj();
    let ref_obj =
        lean_types::externs::init::system::st::prim_mk_ref::<Obj, Obj>(empty_map).into_obj();
    let ci_cache = lean_types::lean::elab::r#do::infer_control_info::ControlInfoCache::mk(ref_obj);
    Ok(Context::mk(
        mi.clone(),
        LArray::new(),
        HashMap::empty(),
        result_type.clone(),
        cont_info.into_obj(),
        CodeLiveness::Alive,
        ops.into_obj(),
        ci_cache,
    ))
}

static K_DO: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "do"]));
static K_DO_SEQ_INDENT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqIndent"]));
static K_DO_SEQ_BRACKETED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doSeqBracketed"]));
static K_TERM_RETURN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "termReturn"]));
static K_TERM_UNLESS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "termUnless"]));
static K_TERM_TRY: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "termTry"]));
static K_TERM_FOR: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "termFor"]));
static K_LET_PAT_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letPatDecl"]));
static K_LET_EQNS_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letEqnsDecl"]));
static K_LET_ID_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letIdDecl"]));
static K_FUN: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "fun"]));
static K_MATCH_ALTS: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "matchAlts"]));
static K_DO_LET_REC: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLetRec"]));
static K_LETREC: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letrec"]));
static K_LET_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letDecl"]));
static K_NESTED_ACTION: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "nestedAction"]));
static K_TERM_DEP_IF_THEN_ELSE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["termDepIfThenElse"]));
static K_TERM_IF_THEN_ELSE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["termIfThenElse"]));

/// `stx[i]` (`Syntax.getArg`).
pub(crate) fn arg(stx: &Syntax, i: u64) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(i))
}

/// `stx.getKind`.
pub(crate) fn kind(stx: &Syntax) -> Name {
    slean_init::core_data::init::prelude::syntax_get_kind(stx.clone())
}

/// `stx.getNumArgs`.
pub(crate) fn num_args(stx: &Syntax) -> u64 {
    slean_init::core_data::init::prelude::syntax_get_num_args(stx)
        .to_u64()
        .unwrap_or(u64::MAX)
}

/// `liftNestedActionDelimiter k`: nested actions are not lifted out of these kinds.
pub fn lift_nested_action_delimiter(k: &Name) -> bool {
    [
        &K_DO,
        &K_DO_SEQ_INDENT,
        &K_DO_SEQ_BRACKETED,
        &K_TERM_RETURN,
        &K_TERM_UNLESS,
        &K_TERM_TRY,
        &K_TERM_FOR,
    ]
    .iter()
    .any(|n| dm::name_eq(k, n.get()))
}

/// `letDeclArgHasBinders letDeclArg`.
pub fn let_decl_arg_has_binders(let_decl_arg: Syntax) -> bool {
    let k = kind(&let_decl_arg);
    if dm::name_eq(&k, K_LET_PAT_DECL.get()) {
        false
    } else if dm::name_eq(&k, K_LET_EQNS_DECL.get()) {
        true
    } else if dm::name_eq(&k, K_LET_ID_DECL.get()) {
        // letIdLhs := letId >> many (ppSpace >> letIdBinder) >> optType
        num_args(&arg(&let_decl_arg, 1)) > 0
    } else {
        false
    }
}

/// `letDeclHasBinders letDecl`.
pub fn let_decl_has_binders(let_decl: &Syntax) -> bool {
    let_decl_arg_has_binders(arg(let_decl, 0))
}

/// `nestedActionForbiddenBinder stx`: lifting a nested action over `stx` is an error.
pub fn nested_action_forbidden_binder(stx: Syntax) -> bool {
    let k = kind(&stx);
    if [&K_FUN, &K_MATCH_ALTS, &K_DO_LET_REC, &K_LETREC]
        .iter()
        .any(|n| dm::name_eq(&k, n.get()))
    {
        true
    } else if dm::name_eq(&k, K_LET_DECL.get()) {
        let_decl_has_binders(&stx)
    } else {
        false
    }
}

/// `hasNestedActionsToLift stx`.
pub fn has_nested_actions_to_lift(stx: &Syntax) -> bool {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { kind: k, args, .. } => {
            if lift_nested_action_delimiter(k) {
                false
            } else if dm::name_eq(k, K_NESTED_ACTION.get()) {
                true
            } else if dm::name_eq(k, K_TERM_DEP_IF_THEN_ELSE.get())
                || dm::name_eq(k, K_TERM_IF_THEN_ELSE.get())
            {
                args.len() >= 2 && has_nested_actions_to_lift(args.get(1).expect("args[1]"))
            } else {
                args.iter().any(has_nested_actions_to_lift)
            }
        }
        _ => false,
    }
}

/// `expandNestedActions stx`: the nested actions `(← …)` of `stx` lifted out as `let` elements
/// before it.
pub fn expand_nested_actions(
    m: &mut DoElabM<'_>,
    _kind: &List<Name>,
    stx: TSyntax,
) -> R<Prod<LArray<TSyntax>, TSyntax>> {
    let raw = Syntax::from_obj(stx.clone().into_obj());
    if !has_nested_actions_to_lift(&raw) {
        return Ok(Prod::new(LArray::new(), stx));
    }
    let base_id = dm::fresh_macro_scoped_name(m, name_of(&["__do_lift"]));
    let r = expand_nested_actions_aux_top(m, base_id, false, false, raw, LArray::new())?;
    let (stx, do_elems_new) = r.view();
    Ok(Prod::new(
        do_elems_new.clone(),
        TSyntax::from_obj(stx.clone().into_obj()),
    ))
}

/// Exported `Lean.Elab.Do.expandNestedActions` (v4.38 runs in `TermElabM`).
#[lean_obj::lean_export("Lean.Elab.Do.expandNestedActions", boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn expand_nested_actions_export(
    m: &mut TermM<'_>,
    kind: &List<Name>,
    stx: TSyntax,
) -> R<Prod<LArray<TSyntax>, TSyntax>> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = lean_types::lean::elab::r#do::basic::Context::from_obj(Obj::boxed(0));
    let mut dm = lean_obj::monad::ReaderLayer::new(&ctx, m.reborrow());
    expand_nested_actions(&mut dm, kind, stx)
}

/// `withTermInfoContext' elaborator stx expectedType x` (private): `x` under a term info node.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.withTermInfoContext'",
    boxed
)]
pub fn with_term_info_context_prime(
    m: &mut DoElabM<'_>,
    elaborator: Name,
    stx: Syntax,
    expected_type: Expr,
    x: Obj,
) -> R<Expr> {
    let ctx = dm::ctx(m).clone();
    let x = dm::term_fn(ctx, 0, move |m, _| dm::run(m, &x, vec![]));
    crate::elab::term::term_elab_m::with_term_info_context_prime(
        dm::term(m),
        elaborator,
        stx,
        x.into_obj(),
        LOption::some(expected_type),
        LOption::none(),
        false,
        false,
    )
}

fn with_term_info_context_prime_r(
    m: &mut DoElabM<'_>,
    elaborator: Name,
    stx: Syntax,
    expected_type: Expr,
    x: impl Fn(&mut DoElabM<'_>) -> R<Expr> + 'static,
) -> R<Expr> {
    let ctx = dm::ctx(m).clone();
    let x = dm::term_fn(ctx, 0, move |m, _| Ok(x(m)?.into_obj()));
    crate::elab::term::term_elab_m::with_term_info_context_prime(
        dm::term(m),
        elaborator,
        stx,
        x.into_obj(),
        LOption::some(expected_type),
        LOption::none(),
        false,
        false,
    )
}

type DoElabEntry = lean_types::lean::keyed_decls_attribute::AttributeEntry<Obj>;

/// `elabDoElemFns stx cont fns catchExPostpone` (private): the first `do` element elaborator
/// that supports `stx`.
#[lean_obj::lean_export("_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.elabDoElemFns", boxed)]
pub fn elab_do_elem_fns(
    m: &mut DoElabM<'_>,
    stx: TSyntax,
    cont: DoElemCont,
    fns: List<DoElabEntry>,
    catch_ex_postpone: bool,
) -> R<Expr> {
    use lean_types::lean::keyed_decls_attribute::AttributeEntryApi;
    let s = do_elab_m_save_state(m)?;
    let fns: Vec<DoElabEntry> = fns.iter().cloned().collect();
    let Some((elab_fn, elab_fns)) = fns.split_first() else {
        return throw_error(
            m,
            msg(vec![
                text("unexpected `do` element syntax"),
                crate::data::vocab::message::indent_d(dm::of_syntax(&Syntax::from_obj(
                    stx.clone().into_obj(),
                ))),
            ]),
        );
    };
    let gamma = dm::ctx(m).do_block_result_type().clone();
    let expected_type = mk_monad_app(m, gamma)?;
    let elab_fns = List::from_vec(elab_fns.to_vec());
    let value = elab_fn.value().clone();
    let decl_name = {
        use lean_types::lean::keyed_decls_attribute::OLeanEntryApi;
        elab_fn.to_o_lean_entry().decl_name().clone()
    };
    let (stx2, cont2, et2) = (stx.clone(), cont.clone(), expected_type.clone());
    with_term_info_context_prime_r(
        m,
        decl_name,
        Syntax::from_obj(stx.into_obj()),
        expected_type,
        move |m| {
            let (stx, cont, value, s, elab_fns) = (
                stx2.clone(),
                cont2.clone(),
                value.clone(),
                s.clone(),
                elab_fns.clone(),
            );
            let expected_type = et2.clone();
            dm::try_catch(
                m,
                {
                    let (stx, cont, value) = (stx.clone(), cont.clone(), value.clone());
                    move |m| {
                        Ok(Expr::from_obj(dm::run(
                            m,
                            &value,
                            vec![stx.into_obj(), cont.into_obj()],
                        )?))
                    }
                },
                |m, ex| {
                    if internal_id_is(&ex, unsupported_syntax_id()) {
                        saved_state_restore(m, s, false)?;
                        elab_do_elem_fns(m, stx, cont, elab_fns, true)
                    } else if catch_ex_postpone && internal_id_is(&ex, postpone_id()) {
                        saved_state_restore(m, s, false)?;
                        let hint = msg(vec![
                            text("do element "),
                            dm::of_syntax(&Syntax::from_obj(stx.clone().into_obj())),
                        ]);
                        let (v, st, c) = (value.clone(), stx.clone(), cont.clone());
                        Ok(Expr::from_obj(do_elab_to_syntax_r(
                            m,
                            hint,
                            move |m| {
                                Ok(Expr::from_obj(dm::run(
                                    m,
                                    &v,
                                    vec![st.clone().into_obj(), c.clone().into_obj()],
                                )?))
                            },
                            move |m, stx| postpone_elab_term(m, stx, expected_type.clone()),
                            &Syntax::missing(),
                        )?))
                    } else {
                        Err(ex)
                    }
                },
            )
        },
    )
}

/// `DoElemCont.mkUnit k` (private): a nonduplicable continuation of result type `PUnit`.
#[lean_obj::lean_export("_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.DoElemCont.mkUnit", boxed, red_arg(x0, x1 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn do_elem_cont_mk_unit(m: &mut DoElabM<'_>, k: Obj) -> R<DoElemCont> {
    let unit = mk_p_unit(m)?;
    let r = mk_fresh_user_name(m, name_of(&["__r"]))?;
    Ok(DoElemCont::mk(r, unit, k, DoElemContKind::NonDuplicable))
}

/// `elabDoElem stx cont catchExPostpone`: the `do` element `stx` followed by `cont`.
#[lean_obj::lean_export("Lean.Elab.Do.elabDoElem", boxed)]
pub fn elab_do_elem(
    m: &mut DoElabM<'_>,
    stx: TSyntax,
    cont: DoElemCont,
    catch_ex_postpone: bool,
) -> R<Expr> {
    {
        let raw = Syntax::from_obj(stx.clone().into_obj());
        let k = kind(&raw);
        {
            let s = raw.clone();
            dm::trace(m, ELAB_DO_STEP.get(), || {
                msg(vec![text("do element: "), dm::of_syntax(&s)])
            })?;
        }
        dm::check_system(m, "do element elaborator")?;
        let opts = dm::options(m);
        // `profileitM Exception "do element elaborator" (decl := k)`: the body directly with the
        // profiler off, else timed as a `TermElabM` action under this `Do` context.
        if !crate::meta::imports::get_profiler(&opts) {
            return elab_do_elem_core(m, &k, stx, cont, catch_ex_postpone);
        }
        let k2 = k.clone();
        let act = dm::term_fn(dm::ctx(m).clone(), 0, move |m, _| {
            Ok(elab_do_elem_core(m, &k2, stx.clone(), cont.clone(), catch_ex_postpone)?.into_obj())
        });
        Ok(Expr::from_obj(
            crate::elab::term::term_elab_m::profileit_term(
                dm::term(m),
                "do element elaborator",
                &opts,
                act.into_obj(),
                k,
            )?,
        ))
    }
}

/// The body of `elabDoElem` under its `profileitM`; `k` is the element's kind.
fn elab_do_elem_core(
    m: &mut DoElabM<'_>,
    k: &Name,
    stx: TSyntax,
    cont: DoElemCont,
    catch_ex_postpone: bool,
) -> R<Expr> {
    let raw = Syntax::from_obj(stx.clone().into_obj());
    dm::with_ref(m, &raw, |m| {
        dm::with_inc_rec_depth(m, |m| {
            dm::with_fresh_macro_scope(m, |m| {
                let gamma = dm::ctx(m).do_block_result_type().clone();
                let m_gamma = mk_monad_app(m, gamma)?;
                let dead = dm::ctx(m).dead_code();
                if dead == CodeLiveness::DeadSyntactically {
                    crate::core::rt::log::log_warning_at(
                        m,
                        &raw,
                        text(
                            "This `do` element and its control-flow region are dead code. Consider removing it.",
                        ),
                    )?;
                    return mk_fresh_expr_mvar(
                        m,
                        LOption::some(m_gamma),
                        0,
                        name_of(&["deadCode"]),
                    );
                }
                if dead == CodeLiveness::DeadSemantically {
                    crate::core::rt::log::log_warning_at(
                        m,
                        &raw,
                        text(
                            "This `do` element and its control-flow region are dead code. Consider refactoring your code to remove it.",
                        ),
                    )?;
                }
                // we have warned for this doElem. No need to warn for every element of the block
                dm::with_do_ctx_map(
                    m,
                    |ctx| ctx.with_dead_code(CodeLiveness::Alive),
                    |m| {
                        let expanded =
                            crate::elab::term::term_elab_m::expand_macro_reporting_deprecated_q(
                                dm::term(m),
                                &raw,
                            )?;
                        if let Some((decl, stx_new)) = expanded {
                            let (s4, sn4, c4) = (raw.clone(), stx_new.clone(), cont.clone());
                            return with_term_info_context_prime_r(
                                m,
                                decl,
                                raw.clone(),
                                m_gamma.clone(),
                                move |m| {
                                    let (s5, sn5, c5) = (s4.clone(), sn4.clone(), c4.clone());
                                    let inner = do_fn(0, move |m, _| {
                                        let (s6, sn6, c6) = (s5.clone(), sn5.clone(), c5.clone());
                                        dm::with_ref(m, &sn6.clone(), |m| {
                                            Ok(with_deprecation_context_for_do_elem(
                                                m,
                                                &s6,
                                                c6,
                                                |m, c| {
                                                    elab_do_elem(
                                                        m,
                                                        TSyntax::from_obj(sn6.into_obj()),
                                                        c,
                                                        true,
                                                    )
                                                },
                                            )?
                                            .into_obj())
                                        })
                                    });
                                    Ok(Expr::from_obj(
                                        crate::elab::term::term_elab_m::with_macro_expansion_in_do(
                                            m,
                                            s4.clone(),
                                            sn4.clone(),
                                            |m| {
                                                crate::elab_decl::dm::run(m, inner.as_obj(), vec![])
                                            },
                                        )?,
                                    ))
                                },
                            );
                        }
                        let r = expand_nested_actions(m, &List::nil(), stx.clone())?;
                        let (do_elems, stx) = r.view();
                        if do_elems.len() > 0 {
                            return elab_do_elems1(
                                m,
                                do_elems.clone().push(stx.clone()),
                                cont.clone(),
                                true,
                            );
                        }
                        // After `expandNestedActions`, as syntax with nested actions is elaborated
                        // again without them
                        let stx_raw = Syntax::from_obj(stx.clone().into_obj());
                        crate::elab::term::term_elab_m::report_deprecated_syntax(
                            dm::term(m),
                            &stx_raw,
                        )?;
                        let entries = crate::env::keyed_decls_attribute::get_entries(
                            crate::lean_globals::lean::elab::r#do::basic::DO_ELEM_ELAB_ATTRIBUTE
                                .get(),
                            dm::env(m),
                            k,
                        );
                        if entries.is_nil() {
                            return throw_error(
                                m,
                                msg(vec![
                                    text("elaboration function for `"),
                                    crate::data::vocab::message::message_of_name(k.clone()),
                                    text("` has not been implemented"),
                                    crate::data::vocab::message::indent_d(dm::of_syntax(&stx_raw)),
                                ]),
                            );
                        }
                        with_deprecation_context_for_do_elem(m, &stx_raw, cont.clone(), |m, c| {
                            elab_do_elem_fns(m, stx.clone(), c, entries, catch_ex_postpone)
                        })
                    },
                )
            })
        })
    })
}

/// `withDeprecationContextForDoElem stx cont x` (private): `x cont`, which elaborates the `do`
/// element `stx` or its macro expansion and then `cont`, like
/// `Term.withDeprecationContextForSyntax stx`; the rest of the block `cont` is not part of `stx`,
/// so it keeps the current deprecation checks.
fn with_deprecation_context_for_do_elem(
    m: &mut DoElabM<'_>,
    stx: &Syntax,
    cont: DoElemCont,
    x: impl FnOnce(&mut DoElabM<'_>, DoElemCont) -> R<Expr>,
) -> R<Expr> {
    use lean_types::lean::core_m::{ContextApi as _, DeprecationCheck};
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    if !crate::elab::deprecated_syntax::is_deprecated_syntax(dm::env(m), &kind) {
        return x(m, cont);
    }
    let check_deprecated = dm::core_ctx(m).check_deprecated();
    let k = cont.k().clone();
    let k2 = do_fn(0, move |m, _| {
        let ctx = crate::core::rt::core_m::copy_of(dm::core_ctx(m))
            .with_check_deprecated(check_deprecated);
        dm::with_core_ctx(m, &ctx, |m| crate::elab_decl::dm::run(m, &k, vec![]))
    });
    let cont = cont.with_k(k2.into_obj());
    // `Term.withoutCheckDeprecatedSynthetic`
    let ctx = crate::core::rt::core_m::copy_of(dm::core_ctx(m));
    let ctx = if matches!(ctx.check_deprecated(), DeprecationCheck::All) {
        ctx.with_check_deprecated(DeprecationCheck::UserWritten)
    } else {
        ctx
    };
    dm::with_core_ctx(m, &ctx, |m| x(m, cont))
}

/// The export of `withDeprecationContextForDoElem`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.withDeprecationContextForDoElem",
    boxed
)]
pub fn entry_with_deprecation_context_for_do_elem(
    m: &mut DoElabM<'_>,
    stx: Syntax,
    cont: DoElemCont,
    x: Obj,
) -> R<Expr> {
    with_deprecation_context_for_do_elem(m, &stx, cont, |m, c| {
        crate::elab_decl::dm::run(m, &x, vec![c.into_obj()]).map(Expr::from_obj)
    })
}

/// `elabDoElems1 doElems cont catchExPostpone`: the elements in sequence, then `cont`.
#[lean_obj::lean_export("Lean.Elab.Do.elabDoElems1", boxed)]
pub fn elab_do_elems1(
    m: &mut DoElabM<'_>,
    do_elems: LArray<TSyntax>,
    cont: DoElemCont,
    catch_ex_postpone: bool,
) -> R<Expr> {
    let elems: Vec<TSyntax> = do_elems.iter().cloned().collect();
    let Some(back) = elems.last().cloned() else {
        return throw_error(
            m,
            text("Empty array of `do` elements passed to `elabDoElems1`."),
        );
    };
    let always = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, |m, _| {
        term_throw_error::<Obj>(m, text("always replaced")).map_err(|e| e.into_obj())
    });
    let init_cont = do_elem_cont_mk_unit(m, always.into_obj())?;
    if elems.len() == 1 {
        return elab_do_elem(m, back, cont, catch_ex_postpone);
    }
    // `doElems.pop.foldr (init := (back, elabDoElem back cont)) fun el (prev, k) =>
    // (el, elabDoElem el (mkCont prev k))`, the first element's action run.
    let mut k = do_fn(0, move |m, _| {
        Ok(elab_do_elem(m, back.clone(), cont.clone(), catch_ex_postpone)?.into_obj())
    });
    for el in elems[1..elems.len() - 1].iter().rev() {
        let el = el.clone();
        let c = init_cont.clone().with_k(k.into_obj());
        k = do_fn(0, move |m, _| {
            Ok(elab_do_elem(m, el.clone(), c.clone(), catch_ex_postpone)?.into_obj())
        });
    }
    elab_do_elem(
        m,
        elems[0].clone(),
        init_cont.with_k(k.into_obj()),
        catch_ex_postpone,
    )
}

/// `elabDoSeq doSeq cont catchExPostpone`: the `do` sequence followed by `cont`, postponed as a
/// whole when it postpones.
#[lean_obj::lean_export("Lean.Elab.Do.elabDoSeq", boxed)]
pub fn elab_do_seq(
    m: &mut DoElabM<'_>,
    do_seq: TSyntax,
    cont: DoElemCont,
    catch_ex_postpone: bool,
) -> R<Expr> {
    let s = do_elab_m_save_state(m)?;
    let elems = crate::parser::safe::term_preds::entries::get_do_elems(do_seq.clone());
    let (ds, c2) = (do_seq.clone(), cont.clone());
    dm::try_catch(
        m,
        |m| elab_do_elems1(m, elems, cont, catch_ex_postpone),
        move |m, ex| {
            if catch_ex_postpone && internal_id_is(&ex, postpone_id()) {
                saved_state_restore(m, s, false)?;
                let gamma = dm::ctx(m).do_block_result_type().clone();
                let expected_type = mk_monad_app(m, gamma)?;
                let hint = msg(vec![
                    text("do sequence "),
                    dm::of_syntax(&Syntax::from_obj(ds.clone().into_obj())),
                ]);
                let (ds2, c3) = (ds.clone(), c2.clone());
                Ok(Expr::from_obj(do_elab_to_syntax_r(
                    m,
                    hint,
                    move |m| elab_do_seq(m, ds2.clone(), c3.clone(), true),
                    move |m, stx| postpone_elab_term(m, stx, expected_type.clone()),
                    &Syntax::missing(),
                )?))
            } else {
                Err(ex)
            }
        },
    )
}

/// `elabNestedAction`: a nested action outside of a `do` block is an error.
#[lean_obj::lean_export("Lean.Elab.Do.elabNestedAction", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_nested_action(m: &mut TermM<'_>, stx: Syntax, _ty_q: &LOption<Expr>) -> R<Expr> {
    if !(slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        K_NESTED_ACTION.get(),
    ) && num_args(&stx) == 2)
    {
        return throw_unsupported_syntax();
    }
    let msg = msg(vec![
        text("Nested action `"),
        dm::of_syntax(&stx),
        text("` must be nested inside a `do` expression."),
    ]);
    term_throw_error_at(m, &stx, msg)
}

/// `throwErrorAt ref msg` in `TermElabM`: slean-elab's.
pub(crate) fn term_throw_error_at<T>(m: &mut TermM<'_>, r: &Syntax, msg: MessageData) -> R<T> {
    crate::elab::log::term_throw_error_at(m, r, msg)
}

/// `elabDoWith ops doSeq expectedType?`: the `do` sequence elaborated with `ops`' `pure` and
/// `bind`.
#[lean_obj::lean_export("Lean.Elab.Do.elabDoWith", boxed)]
pub fn elab_do_with(
    m: &mut TermM<'_>,
    ops: DoOps,
    do_seq: TSyntax,
    expected_type_q: LOption<Expr>,
) -> R<Expr> {
    crate::elab::term::term_elab_m::try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    let ctx = mk_context(m, expected_type_q, ops)?;
    let cont = do_elem_cont_mk_pure(m, ctx.do_block_result_type().clone())?;
    let res = crate::elab_decl::do_::infer_control_info::with_control_info_cache(|| {
        let mut d =
            lean_obj::monad::ReaderLayer::new(&ctx, lean_obj::monad::MonadHandle::reborrow(m));
        elab_do_seq(&mut d, do_seq, cont, true)
    })?;
    // Lean v4.38 (`Lean/Elab/Do/Basic.lean`, lean4#12826): verify no out-of-scope fvars escaped.
    {
        use lean_types::lean::meta::basic::ContextApi as _;
        let r_inst = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
            m,
            res.clone(),
        )?);
        let lctx = m.inner().ctx().lctx().clone();
        if let Some((x, x_id)) = find_unscoped_fvar(&lctx, &r_inst) {
            let encl = enclosing_closed_term(&x, &x_id, &r_inst);
            return term_throw_error(
                m,
                msg(vec![
                    text("Bug in a `do` elaborator. The free variable `"),
                    dm::of_expr(&x),
                    text("` is not in scope in"),
                    crate::data::vocab::message_format::indent_expr_port(encl),
                ]),
            );
        }
    }
    if crate::core::rt::trace::is_tracing_enabled_for(m.inner().inner(), ELAB_DO.get()) {
        let r = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
            m,
            res.clone(),
        )?);
        crate::core::rt::trace::add_trace(m, ELAB_DO.get(), dm::of_expr(&r))?;
    }
    Ok(res)
}

static K_DO_BLOCK: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "do"]));

/// `elabDo`: a `do` block with the default `pure` and `bind`.
#[lean_obj::lean_export("Lean.Elab.Do.elabDo", boxed)]
pub fn elab_do(m: &mut TermM<'_>, e: Syntax, expected_type_q: LOption<Expr>) -> R<Expr> {
    if !(slean_init::core_data::init::prelude::syntax_is_of_kind(e.clone(), K_DO_BLOCK.get())
        && num_args(&e) == 2)
    {
        return term_throw_error(
            m,
            msg(vec![
                text("unexpected `do` block syntax"),
                crate::data::vocab::message::indent_d(dm::of_syntax(&e)),
            ]),
        );
    }
    let do_seq = TSyntax::from_obj(arg(&e, 1).into_obj());
    elab_do_with(
        m,
        crate::lean_globals::lean::elab::r#do::basic::DO_OPS_DEFAULT
            .get()
            .clone(),
        do_seq,
        expected_type_q,
    )
}

static K_CHOICE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["choice"]));
static K_TERM_DEP_ITE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["termDepIfThenElse"]));
static K_TERM_ITE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["termIfThenElse"]));
static K_DO_EXPR_NA: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doExpr"]));
static K_DO_LET_ARROW_NA: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doLetArrow"]));
static K_LET_CONFIG_NA: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letConfig"]));
static K_DO_ID_DECL_NA: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doIdDecl"]));
static K_DO_ELEM_CAT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["doElem"]));

/// `expandNestedActionsAux baseId inQuot inBinder stx` (private; `StateT (Array DoElem)
/// DoElabM`): `stx` with each nested `(← e)` replaced by a fresh identifier, and the `let x ← e`
/// elements that bind them.
pub fn expand_nested_actions_aux_top(
    m: &mut DoElabM<'_>,
    base_id: Name,
    in_quot: bool,
    in_binder: bool,
    stx: Syntax,
    s: LArray<TSyntax>,
) -> R<Prod<Syntax, LArray<TSyntax>>> {
    let mut st: Vec<Syntax> = s
        .iter()
        .map(|x| Syntax::from_obj(x.clone().into_obj()))
        .collect();
    let r = expand_nested_actions_aux_r(m, &base_id, in_quot, in_binder, stx, &mut st)?;
    let s = st.into_iter().fold(LArray::new(), |a, x| {
        a.push(TSyntax::from_obj(x.into_obj()))
    });
    Ok(Prod::new(r, s))
}

fn expand_nested_actions_aux_r(
    m: &mut DoElabM<'_>,
    base_id: &Name,
    in_quot: bool,
    in_binder: bool,
    stx: Syntax,
    st: &mut Vec<Syntax>,
) -> R<Syntax> {
    use lean_types::init::prelude::{SyntaxApi, SyntaxView};
    let (info, k, args) = match stx.view() {
        SyntaxView::Node { info, kind, args } => (info.clone(), kind.clone(), args.clone()),
        _ => return Ok(stx),
    };
    if dm::name_eq(&k, K_CHOICE.get()) {
        // choice node: check that lifts are consistent
        let mut alts = Vec::with_capacity(args.len());
        for a in args.iter() {
            let mut s2 = Vec::new();
            let r =
                expand_nested_actions_aux_r(m, base_id, in_quot, in_binder, a.clone(), &mut s2)?;
            alts.push((r, s2));
        }
        let lifts = alts.first().map(|a| a.1.clone()).unwrap_or_default();
        let same = |a: &Vec<Syntax>| {
            a.len() == lifts.len()
                && a.iter()
                    .zip(lifts.iter())
                    .all(|(x, y)| slean_init::core_data::init::meta::defs::syntax_struct_eq(x, y))
        };
        if !alts.iter().all(|a| same(&a.1)) {
            let msg = msg(vec![
                text("Cannot lift nested action `"),
                dm::of_syntax(&stx),
                text(
                    "` over inconsistent syntax variants.\nConsider lifting out the binding manually.",
                ),
            ]);
            return throw_error_at(m, &stx, msg);
        }
        st.extend(lifts);
        return Ok(Syntax::node(
            info,
            k,
            LArray::from_vec(alts.into_iter().map(|a| a.0).collect()),
        ));
    }
    if lift_nested_action_delimiter(&k) {
        return Ok(stx);
    }
    let in_antiquot = crate::data::vocab::syntax::is_antiquot(&stx)
        && !crate::data::vocab::syntax::is_escaped_antiquot(&stx);
    let in_quot2 = in_quot && !in_antiquot || crate::data::vocab::syntax::is_quot(&stx);
    // For `pure` if-then-else, we only lift `(<- ...)` occurring in the condition.
    if args.len() >= 2
        && (dm::name_eq(&k, K_TERM_DEP_ITE.get()) || dm::name_eq(&k, K_TERM_ITE.get()))
    {
        let a1 = expand_nested_actions_aux_r(
            m,
            base_id,
            in_quot2,
            in_binder,
            args.iter().nth(1).cloned().unwrap_or_else(Syntax::missing),
            st,
        )?;
        return Ok(Syntax::node(info, k, args.set(1, a1)));
    }
    if dm::name_eq(&k, K_NESTED_ACTION.get()) && !in_quot {
        return dm::with_fresh_macro_scope(m, |m| {
            if in_binder {
                let msg = msg(vec![
                    text("Cannot lift nested action `"),
                    dm::of_syntax(&stx),
                    text(
                        "` over a binder.\nThis error usually happens when you are trying to lift a method nested in a `fun`, `let`, or `match`-alternative, and it can often be fixed by adding a missing `do`.",
                    ),
                ]);
                return throw_error_at(m, &stx, msg);
            }
            let a1 = args.iter().nth(1).cloned().unwrap_or_else(Syntax::missing);
            let a = expand_nested_actions_aux_r(m, base_id, in_quot, in_binder, a1, st)?;
            // Pre-stage0-update format stored a term in `args[1]`; the new format stores a doElem.
            // Wrap raw terms in `doExpr` so the subsequent `let _ ← _` quotation parses correctly.
            let env = dm::env(m);
            let is_do_elem = {
                use lean_types::lean::parser::basic::ParserCategoryApi;
                let ak = slean_init::core_data::init::prelude::syntax_get_kind(a.clone());
                crate::parser::safe::entries2::get_parser_category(env, K_DO_ELEM_CAT.get())
                    .get()
                    .map(|c| kinds_contains(c.kinds().as_obj(), &ak))
                    .unwrap_or(false)
            };
            let q = crate::elab_decl::quote::Q::of_core(dm::core_ctx(m));
            // `(doElem| $t:term)`
            let act = if is_do_elem {
                a
            } else {
                q.node(K_DO_EXPR_NA.get(), vec![a])
            };
            // keep name deterministic across choice branches
            let id_name = <Name as lean_types::init::prelude::NameApi>::num(
                base_id.clone(),
                Nat::small(st.len()),
            );
            let id = Syntax::from_obj(
                slean_init::core_data::init::meta::defs::mk_ident_from(
                    &dm::get_ref(m),
                    id_name,
                    false,
                )
                .into_obj(),
            );
            // `(doElem| let $id:ident ← $act)`
            let aux = q.node(
                K_DO_LET_ARROW_NA.get(),
                vec![
                    q.atom("let"),
                    q.null(vec![]),
                    q.node(K_LET_CONFIG_NA.get(), vec![q.null(vec![])]),
                    q.node(
                        K_DO_ID_DECL_NA.get(),
                        vec![id.clone(), q.null(vec![]), q.atom("←"), act],
                    ),
                ],
            );
            st.push(aux);
            Ok(id)
        });
    }
    let in_binder = in_binder || (!in_quot && nested_action_forbidden_binder(stx.clone()));
    let mut new_args = Vec::with_capacity(args.len());
    for a in args.iter() {
        new_args.push(expand_nested_actions_aux_r(
            m,
            base_id,
            in_quot2,
            in_binder,
            a.clone(),
            st,
        )?);
    }
    Ok(Syntax::node(info, k, LArray::from_vec(new_args)))
}

/// `ContInfoRefPointed` (private): a `NonemptyType` witness, irrelevant at run time (`box 0`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.ContInfoRefPointed",
    module = "Lean.Elab.Do.Basic"
)]
pub fn cont_info_ref_pointed() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `DoOpsRefPointed` (private): a `NonemptyType` witness, irrelevant at run time (`box 0`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.DoOpsRefPointed",
    module = "Lean.Elab.Do.Basic"
)]
pub fn do_ops_ref_pointed() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

// ----- `CodeLiveness`'s `ToString` and `ToMessageData` instances (spec 002 FR16) -----

static S_DEAD_SYNTACTICALLY: lean_obj::LeanLazy<lean_obj::LString> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("deadSyntactically"));
static S_DEAD_SEMANTICALLY: lean_obj::LeanLazy<lean_obj::LString> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("deadSemantically"));
static S_ALIVE: lean_obj::LeanLazy<lean_obj::LString> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("alive"));

fn code_liveness_str(l: lean_types::lean::elab::r#do::basic::CodeLiveness) -> lean_obj::LString {
    use lean_types::lean::elab::r#do::basic::CodeLiveness as L;
    match l {
        L::DeadSyntactically => S_DEAD_SYNTACTICALLY.get().clone(),
        L::DeadSemantically => S_DEAD_SEMANTICALLY.get().clone(),
        L::Alive => S_ALIVE.get().clone(),
    }
}

fn code_liveness_of(tag: u8) -> lean_types::lean::elab::r#do::basic::CodeLiveness {
    use lean_types::lean::elab::r#do::basic::CodeLiveness as L;
    match tag {
        0 => L::DeadSyntactically,
        1 => L::DeadSemantically,
        _ => L::Alive,
    }
}

/// `instToStringCodeLiveness`'s function.
#[lean_obj::lean_export("Lean.Elab.Do.instToStringCodeLiveness._lam_0", boxed)]
pub fn inst_to_string_code_liveness_lam_0(l: u8) -> lean_obj::Obj {
    lean_obj::Value::into_obj(code_liveness_str(code_liveness_of(l)))
}

/// `instToMessageDataCodeLiveness`'s function: `toString l` as text.
#[lean_obj::lean_export("Lean.Elab.Do.instToMessageDataCodeLiveness._lam_0", boxed)]
pub fn inst_to_message_data_code_liveness_lam_0(l: u8) -> lean_obj::Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let s = code_liveness_str(code_liveness_of(l));
    lean_obj::Value::into_obj(crate::data::vocab::message::message_of_format(
        Format::text(s),
    ))
}

lean_obj::import! {
    pap fn inst_to_string_code_liveness_pap() -> lean_obj::closure::Closure =
        "l_Lean_Elab_Do_instToStringCodeLiveness___lam__0___boxed" / 1;
    pap fn inst_to_message_data_code_liveness_pap() -> lean_obj::closure::Closure =
        "l_Lean_Elab_Do_instToMessageDataCodeLiveness___lam__0___boxed" / 1;
}

static INST_TO_STRING_CODE_LIVENESS: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(inst_to_string_code_liveness_pap()));
static INST_TO_MESSAGE_DATA_CODE_LIVENESS: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(inst_to_message_data_code_liveness_pap()));

/// `instToStringCodeLiveness`: its function as a closure.
#[lean_obj::lean_export("Lean.Elab.Do.instToStringCodeLiveness", module = "Lean.Elab.Do.Basic")]
pub fn inst_to_string_code_liveness() -> lean_obj::Obj {
    INST_TO_STRING_CODE_LIVENESS.get().clone()
}

/// `instToMessageDataCodeLiveness`: its function as a closure.
#[lean_obj::lean_export(
    "Lean.Elab.Do.instToMessageDataCodeLiveness",
    module = "Lean.Elab.Do.Basic"
)]
pub fn inst_to_message_data_code_liveness() -> lean_obj::Obj {
    INST_TO_MESSAGE_DATA_CODE_LIVENESS.get().clone()
}

// ----- `DoOps.default` (spec 002 FR16): its five closures as exported functions, in paps -----

static N_PURE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Pure"]));
static N_PURE_PURE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Pure", "pure"]));
static N_BIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Bind"]));
static N_BIND_BIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Bind", "bind"]));

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn monad_consts(info: &MonadInfo, n: &Name) -> Expr {
    crate::data::vocab::expr::mk_const(
        n.clone(),
        List::from_vec(vec![info.u().clone(), info.v().clone()]),
    )
}

/// `DoOps.default.mkPureApp α e` (`_lam_4`): `pure (α:=α) e`, or a fresh metavariable in
/// syntactically dead code.
#[lean_obj::lean_export(
    "Lean.Elab.Do.DoOps.default._lam_4",
    via = "Lean.Elab.Do.DoElabM",
    boxed
)]
pub fn do_ops_default_mk_pure_app(m: &mut DoElabM<'_>, a: Obj, e: Obj) -> R<Obj> {
    let (a, e) = (Expr::from_obj(a), Expr::from_obj(e));
    let info = dm::ctx(m).monad_info().clone();
    if matches!(dm::ctx(m).dead_code(), CodeLiveness::DeadSyntactically) {
        let t = Expr::app(info.m().clone(), a);
        return Ok(mk_fresh_expr_mvar(m, LOption::some(t), 0, Name::anonymous())?.into_obj());
    }
    let sort = crate::data::vocab::expr::mk_sort(crate::data::vocab::level::mk_level_succ(
        info.u().clone(),
    ));
    let a = ensure_has_type(m, sort, a)?;
    let e = ensure_has_type(m, a.clone(), e)?;
    let inst_ty = Expr::app(monad_consts(&info, N_PURE.get()), info.m().clone());
    let inst = crate::elab::term::term_elab_m::mk_inst_mvar(dm::term(m), inst_ty, LOption::none())?;
    let inst = crate::elab::term::term_elab_m::instantiate_mvars_spec(dm::term(m), inst)?;
    let f = monad_consts(&info, N_PURE_PURE.get());
    Ok(app_n(f, &[info.m().clone(), inst, a, e]).into_obj())
}

/// `DoOps.default.mkBindApp α β e k` (`_lam_3`): `bind (α:=α) (β:=β) e k`.
#[lean_obj::lean_export(
    "Lean.Elab.Do.DoOps.default._lam_3",
    via = "Lean.Elab.Do.DoElabM",
    boxed
)]
pub fn do_ops_default_mk_bind_app(m: &mut DoElabM<'_>, a: Obj, b: Obj, e: Obj, k: Obj) -> R<Obj> {
    let (a, b, e, k) = (
        Expr::from_obj(a),
        Expr::from_obj(b),
        Expr::from_obj(e),
        Expr::from_obj(k),
    );
    let info = dm::ctx(m).monad_info().clone();
    let sort = crate::data::vocab::expr::mk_sort(crate::data::vocab::level::mk_level_succ(
        info.u().clone(),
    ));
    let a = ensure_has_type(m, sort, a)?;
    let ma = Expr::app(info.m().clone(), a.clone());
    let e = ensure_has_type(m, ma, e)?;
    let arrow = crate::env::core_m_ops::mk_arrow(
        dm::core(m),
        a.clone(),
        Expr::app(info.m().clone(), b.clone()),
    )?;
    let k = ensure_has_type(m, arrow, k)?;
    let inst_ty = Expr::app(monad_consts(&info, N_BIND.get()), info.m().clone());
    let inst = crate::elab::term::term_elab_m::mk_inst_mvar(dm::term(m), inst_ty, LOption::none())?;
    let f = monad_consts(&info, N_BIND_BIND.get());
    Ok(app_n(f, &[info.m().clone(), inst, a, b, e, k]).into_obj())
}

/// `DoOps.default.isPureApp? e` (`_lam_2`): the value of a `Pure.pure` application.
#[lean_obj::lean_export("Lean.Elab.Do.DoOps.default._lam_2", boxed)]
pub fn do_ops_default_is_pure_app_q(e: &Obj) -> Obj {
    let e = Expr::cast_ref(e);
    let r = if crate::data::vocab::expr::is_app_of_arity(e, N_PURE_PURE.get(), Nat::small(4)) {
        let n =
            crate::data::vocab::expr_odb::app_spine_entries::get_app_num_args_aux(e, Nat::small(0));
        LOption::some(crate::data::vocab::expr_odb::more_entries::get_arg_bang(
            e,
            &Nat::small(3),
            &n,
        ))
    } else {
        LOption::none()
    };
    r.into_obj()
}

fn term_meta<'b, 'a>(m: &'b mut TermM<'a>) -> &'b mut lean_types::monad::MetaM<'a> {
    m.inner_mut()
}

/// `DoOps.default.splitMonadApp? type` (`_lam_1`, `TermElabM`): `m` and `α` of a type `m α`.
#[lean_obj::lean_export(
    "Lean.Elab.Do.DoOps.default._lam_1",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn do_ops_default_split_monad_app_q(m: &mut TermM<'_>, ty: Obj) -> Result<Obj, Exception> {
    use lean_types::lean::expr::ExprView;
    let ty = Expr::from_obj(ty);
    let c = crate::data::vocab::expr::consume_mdata(&ty);
    let (mm, result_type) = match c.view() {
        ExprView::App { r#fn, arg } => (r#fn.clone(), arg.clone()),
        _ => return Ok(LOption::<Obj>::none().into_obj()),
    };
    if !crate::meta::infer_type::exports::is_type(term_meta(m), result_type.clone())? {
        return Ok(LOption::<Obj>::none().into_obj());
    }
    let u = crate::meta::dec_level::exports::get_dec_level(term_meta(m), result_type.clone())?;
    let v = crate::meta::dec_level::exports::get_dec_level(term_meta(m), ty)?;
    let info = mk_monad_info(
        mm,
        crate::data::vocab::level::normalize(&u),
        crate::data::vocab::level::normalize(&v),
    );
    let pair = lean_types::Prod::new(info, result_type);
    Ok(LOption::some(pair).into_obj())
}

/// `DoOps.default.mkMonadApp α` (`_lam_0`): `m α`.
#[lean_obj::lean_export(
    "Lean.Elab.Do.DoOps.default._lam_0",
    via = "Lean.Elab.Do.DoElabM",
    boxed
)]
pub fn do_ops_default_mk_monad_app(m: &mut DoElabM<'_>, a: Obj) -> R<Obj> {
    let mm = dm::ctx(m).monad_info().m().clone();
    Ok(Expr::app(mm, Expr::from_obj(a)).into_obj())
}

lean_obj::import! {
    pap fn do_ops_default_lam_0_pap() -> Closure = "l_Lean_Elab_Do_DoOps_default___lam__0___boxed" / 9;
    pap fn do_ops_default_lam_1_pap() -> Closure = "l_Lean_Elab_Do_DoOps_default___lam__1___boxed" / 8;
    pap fn do_ops_default_lam_2_pap() -> Closure = "l_Lean_Elab_Do_DoOps_default___lam__2___boxed" / 1;
    pap fn do_ops_default_lam_3_pap() -> Closure = "l_Lean_Elab_Do_DoOps_default___lam__3___boxed" / 12;
    pap fn do_ops_default_lam_4_pap() -> Closure = "l_Lean_Elab_Do_DoOps_default___lam__4___boxed" / 10;
}

static DO_OPS_DEFAULT: LeanLazy<DoOps> = LeanLazy::new(|| {
    DoOps::mk(
        do_ops_default_lam_4_pap().into_obj(),
        do_ops_default_lam_3_pap().into_obj(),
        do_ops_default_lam_2_pap().into_obj(),
        do_ops_default_lam_1_pap().into_obj(),
        do_ops_default_lam_0_pap().into_obj(),
    )
});

/// `DoOps.default`: `Pure.pure`/`Bind.bind` and the default monad matching.
#[lean_obj::lean_export("Lean.Elab.Do.DoOps.default", module = "Lean.Elab.Do.Basic")]
pub fn do_ops_default() -> DoOps {
    DO_OPS_DEFAULT.get().clone()
}

// ----- `instMonadBacktrackSavedStateDoElabM` (spec 002 FR16) -----

/// `instMonadBacktrackSavedStateDoElabM`'s `restoreState b` (`_lam_0`): `b.restore`.
#[lean_obj::lean_export(
    "Lean.Elab.Do.instMonadBacktrackSavedStateDoElabM._lam_0",
    via = "Lean.Elab.Do.DoElabM",
    boxed
)]
pub fn inst_monad_backtrack_restore(m: &mut DoElabM<'_>, b: Obj) -> R<Obj> {
    saved_state_restore(m, SavedState::from_obj(b), false)?;
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    pap fn do_elab_m_save_state_pap() -> Closure = "l_Lean_Elab_Do_DoElabM_saveState___boxed" / 8;
    pap fn inst_monad_backtrack_restore_pap() -> Closure =
        "l_Lean_Elab_Do_instMonadBacktrackSavedStateDoElabM___lam__0___boxed" / 9;
}

static INST_MONAD_BACKTRACK: LeanLazy<Obj> = LeanLazy::new(|| {
    use lean_types::lean::util::monad_backtrack::{MonadBacktrack, MonadBacktrackApi};
    MonadBacktrack::<Obj>::mk(
        do_elab_m_save_state_pap().into_obj(),
        inst_monad_backtrack_restore_pap().into_obj(),
    )
    .into_obj()
});

/// `instMonadBacktrackSavedStateDoElabM`: `DoElabM.saveState` and `SavedState.restore`.
#[lean_obj::lean_export(
    "Lean.Elab.Do.instMonadBacktrackSavedStateDoElabM",
    module = "Lean.Elab.Do.Basic"
)]
pub fn inst_monad_backtrack_saved_state_do_elab_m() -> Obj {
    INST_MONAD_BACKTRACK.get().clone()
}

// ----- `mkDoElemElabAttributeUnsafe` -----

static N_BUILTIN_DO_ELEM_ELAB: LeanLazy<Name> = LeanLazy::new(|| name_of(&["builtin_doElem_elab"]));
static N_DO_ELEM_ELAB: LeanLazy<Name> = LeanLazy::new(|| name_of(&["doElem_elab"]));
static N_TERM_DO_ELEM: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doElem"]));
static N_DO_ELAB: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Elab", "Do", "DoElab"]));
static S_DO_ELEMENT: LeanLazy<lean_obj::LString> =
    LeanLazy::new(|| lean_obj::LString::new("do element"));

/// `mkDoElemElabAttributeUnsafe ref`: the `doElem_elab` elaboration attribute.
#[lean_obj::lean_export("Lean.Elab.Do.mkDoElemElabAttributeUnsafe", io, boxed)]
pub fn mk_do_elem_elab_attribute_unsafe(
    r#ref: Name,
) -> Result<
    lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<Obj>,
    lean_types::init::system::io_error::Error,
> {
    crate::elab::util::mk_elab_attribute(
        N_BUILTIN_DO_ELEM_ELAB.get().clone(),
        N_DO_ELEM_ELAB.get().clone(),
        N_TERM_DO_ELEM.get().clone(),
        N_DO_ELAB.get().clone(),
        S_DO_ELEMENT.get().clone(),
        r#ref,
    )
}

/// `warnIntrinsicExperimental kw what` (src/Lean/Elab/Do/Basic.lean; runtime's, from elab-do):
/// unless `experimental.intrinsic` is set, a warning at `kw` that `what` is experimental
/// (monad-generic; `MonadOptions`' instance is its `getOptions`).
#[lean_obj::lean_export("Lean.Elab.Do.warnIntrinsicExperimental", erased = [0], red_arg(x1, x2, x3, x4, x5, x6))]
pub fn warn_intrinsic_experimental(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    mlog: lean_types::lean::log::MonadLog<lean_obj::Obj>,
    ctx: lean_types::lean::message::AddMessageContext<lean_obj::Obj>,
    opts: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    kw: lean_types::init::prelude::Syntax,
    what: lean_types::lean::message::MessageData,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    let bind = Closure::cast_ref(monad.to_bind().bind()).clone();
    let get_options = opts.as_obj().clone();
    let caps = vec![
        monad.into_obj(),
        mlog.into_obj(),
        ctx.into_obj(),
        opts.into_obj(),
        kw.into_obj(),
        what.into_obj(),
    ];
    let k = Closure::from_fn_with(caps, 1, |c, a| {
        let o = a[0].clone();
        use lean_types::lean::data::options::OptionApi as _;
        use lean_types::lean::message::MessageData;
        let opt = crate::lean_globals::lean::elab::r#do::basic::INTRINSIC.get();
        let on = crate::data::data::options::option_get_bool(
            lean_types::lean::data::options::Options::from_obj(o),
            opt.name().clone(),
            opt.def_value().get(),
        );
        if on {
            let m = lean_types::init::prelude::Monad::<lean_obj::Obj>::cast_ref(&c[0]);
            return Closure::cast_ref(m.to_applicative().to_pure().pure())
                .apply2(lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(0));
        }
        let s = |t: &str| {
            crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
                t,
            ))
        };
        let msg = MessageData::compose(
            MessageData::compose(s("The "), MessageData::from_obj(c[5].clone())),
            s(
                " is part of the experimental intrinsic verification syntax; `set_option experimental.intrinsic true` acknowledges its experimental status and silences this warning.",
            ),
        );
        // `logWarningAt kw msg`
        crate::env::log::log_at(
            lean_types::init::prelude::Monad::from_obj(c[0].clone()),
            lean_types::lean::log::MonadLog::from_obj(c[1].clone()),
            lean_types::lean::message::AddMessageContext::from_obj(c[2].clone()),
            lean_types::lean::data::options::MonadOptions::from_obj(c[3].clone()),
            lean_types::init::prelude::Syntax::from_obj(c[4].clone()),
            msg,
            lean_types::lean::message::MessageSeverity::from_repr(1),
            false,
        )
    });
    bind.apply4(
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        get_options,
        k.into_obj(),
    )
}

/// `MessageData.ofUserName userName` (Lean/Message.lean) in `DoElabM`: the name with its macro
/// scopes simplified, hovering as the local declaration it names when one is in scope.
fn of_user_name(m: &mut DoElabM<'_>, user_name: Name) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::expr::ExprApi as _;
    let lctx = dm::lctx(m);
    let display = slean_init::core_data::init::prelude::name_simp_macro_scopes(user_name.clone());
    match crate::data::vocab::local_context::find_from_user_name_q(&lctx, &user_name).get() {
        None => crate::data::vocab::message::message_of_name(display),
        Some(decl) => {
            let fmt = Format::text(
                slean_init::core_data::init::data::to_string::name::name_to_string(display, true),
            );
            let e = Expr::fvar(crate::data::vocab::local_context::fvar_id(decl));
            crate::data::vocab::message_inline::hover::with_expr_hover(
                fmt,
                e,
                lctx,
                LOption::none(),
                LOption::none(),
                LOption::none(),
                false,
            )
        }
    }
}

/// `mapLetDecl name type val k nondep kind usedLetOnly` (Lean/Meta/Basic.lean) in `DoElabM`: `k x`
/// under the local declaration `x : type := val`, wrapped in its `let`/`have` (left out when `x`
/// is unused and `usedLetOnly`).
#[allow(clippy::too_many_arguments)]
fn map_let_decl(
    m: &mut DoElabM<'_>,
    name: Name,
    ty: Expr,
    val: Expr,
    nondep: bool,
    kind: u8,
    used_let_only: bool,
    k: impl FnOnce(&mut DoElabM<'_>, Expr) -> R<Expr>,
) -> R<Expr> {
    dm::with_let_decl(m, name, ty, val, nondep, kind, |m, x| {
        let e = k(m, x.clone())?;
        mk_let_fvars(m, &LArray::new().push(x), e, used_let_only, false)
    })
}

/// `mapLetDeclZeta name type rhs k nondep kind` (Lean/Meta/Basic.lean) in `DoElabM`: `k x` under
/// the local declaration `x : type := rhs`, with `x` replaced by `rhs` in the result.
fn map_let_decl_zeta(
    m: &mut DoElabM<'_>,
    name: Name,
    ty: Expr,
    rhs: Expr,
    nondep: bool,
    kind: u8,
    k: impl FnOnce(&mut DoElabM<'_>, Expr) -> R<Expr>,
) -> R<Expr> {
    dm::with_let_decl(m, name, ty, rhs.clone(), nondep, kind, |m, x| {
        let e = k(m, x.clone())?;
        crate::meta::basic_misc::replace_fvars_m(
            dm::meta(m),
            e,
            &LArray::new().push(x),
            &LArray::new().push(rhs),
        )
    })
}

/// `kinds.contains k` for a parser category's `SyntaxNodeKindSet` (a `PersistentHashMap
/// SyntaxNodeKind Unit`).
pub(crate) fn kinds_contains(kinds: &Obj, k: &Name) -> bool {
    use slean_rt::containers::PersistentHashMapExt as _;
    lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Obj>::cast_ref(kinds)
        .contains(k)
}

/// `instance : ToMessageData MutVar`'s `toMessageData mutVar` (`_lam_0`): `.ofLazyM <|
/// MessageData.withExprHoverM (format mutVar.getId.simpMacroScopes) (.fvar mutVar.baseId)`, over
/// the `MetaM` `Monad` and `MonadLCtx` dictionaries the compiled instance captures.
#[lean_obj::lean_export("Lean.Elab.Do.instToMessageDataMutVar._lam_0")]
pub fn inst_to_message_data_mut_var_lam_0(
    inst_monad: Obj,
    inst_lctx: Obj,
    mut_var: Obj,
) -> MessageData {
    let mut_var = MutVar::from_obj(mut_var);
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::elab::r#do::basic::MutVarApi as _;
    use lean_types::lean::expr::ExprApi as _;
    let display =
        slean_init::core_data::init::prelude::name_simp_macro_scopes(mut_var_get_id(&mut_var));
    let fmt = Format::text(
        slean_init::core_data::init::data::to_string::name::name_to_string(display, true),
    );
    let e = Expr::fvar(mut_var.base_id().clone());
    let action = crate::data::vocab::message_inline::hover::with_expr_hover_m(
        lean_types::init::prelude::Monad::from_obj(inst_monad),
        lean_types::lean::local_context::MonadLCtx::from_obj(inst_lctx),
        fmt,
        e,
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        false,
    );
    crate::meta::basic_misc::message_data_of_lazy_m(action, LArray::new())
}

/// `instance : MonadLift InferControlInfo.InferM DoElabM`'s compiler-made `_lam_0`
/// (src/Lean/Elab/Do/Basic.lean): `x` run on the `do` context's seventh field and the six
/// `TermElabM` contexts.
#[lean_obj::lean_export(
    "Lean.Elab.Do.instMonadLiftInferMDoElabM._lam_0",
    erased = [0],
    world,
    boxed
)]
pub fn inst_monad_lift_infer_m_do_elab_m_lam_0(
    x: Obj,
    ctx: &Obj,
    term_ctx: &Obj,
    term_sref: &Obj,
    meta_ctx: &Obj,
    meta_sref: &Obj,
    core_ctx: &Obj,
    core_sref: &Obj,
) -> Obj {
    let infer_ctx = ctx.ctor().expect("the do context").field(6).clone();
    lean_obj::closure::Closure::from_obj(x).apply(vec![
        infer_ctx,
        term_ctx.clone(),
        term_sref.clone(),
        meta_ctx.clone(),
        meta_sref.clone(),
        core_ctx.clone(),
        core_sref.clone(),
        Obj::boxed(0),
    ])
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_instmonadeio_redarg() -> lean_obj::Obj = "l_instMonadEIO___redArg";
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_statereft_x27_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_StateRefT_x27_instMonad___redArg";
        pap fn p_l_lean_core_instmonadcorem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__0___boxed" / 5;
        pap fn p_l_lean_core_instmonadcorem_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__1___boxed" / 7;
        pap fn p_l_lean_elab_do_instinhabiteddoelemcont_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Do_instInhabitedDoElemCont_default___lam__0___boxed" / 8;
        pap fn p_l_lean_elab_do_instinhabiteddoops_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Do_instInhabitedDoOps_default___lam__0___boxed" / 9;
        pap fn p_l_lean_elab_do_instinhabiteddoops_default_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Do_instInhabitedDoOps_default___lam__1___boxed" / 8;
        pap fn p_l_lean_elab_do_instinhabiteddoops_default_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Do_instInhabitedDoOps_default___lam__2___boxed" / 1;
        pap fn p_l_lean_elab_do_instinhabiteddoops_default_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Do_instInhabitedDoOps_default___lam__3___boxed" / 12;
        pap fn p_l_lean_elab_do_instinhabiteddoops_default_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Do_instInhabitedDoOps_default___lam__4___boxed" / 10;
        pap fn p_l_lean_elab_do_insttomessagedatamutvar_lam_0_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Do_instToMessageDataMutVar___lam__0" / 3;
        pap fn p_l_lean_meta_instmonadlctxmetam_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadLCtxMetaM___lam__0___boxed" / 5;
        pap fn p_l_lean_meta_instmonadmetam_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__0___boxed" / 7;
        pap fn p_l_lean_meta_instmonadmetam_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__1___boxed" / 9;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_3_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__3" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_4_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__4" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__0" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__1" / 6;
        pap fn p_l_lean_elab_do_instmonadliftinfermdoelabm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Do_instMonadLiftInferMDoElabM___lam__0___boxed" / 10;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Do.instInhabitedContInfo", module = "Lean.Elab.Do.Basic")] pub c_l_lean_elab_do_instinhabitedcontinfo "Lean.Elab.Do.instInhabitedContInfo" = { c_l_lean_elab_do_instinhabitedcontinfo_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Do.instInhabitedContInfo.default", module = "Lean.Elab.Do.Basic")] pub c_l_lean_elab_do_instinhabitedcontinfo_default "Lean.Elab.Do.instInhabitedContInfo.default" = {
        let v315_x_1 = boxed(0);
        let v315_x_2 = c_l_lean_elab_do_instinhabitedreturncont_default();
        ctor(0, [v315_x_2.clone(), v315_x_1.clone(), v315_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Do.instInhabitedDoElemCont", module = "Lean.Elab.Do.Basic")] pub c_l_lean_elab_do_instinhabiteddoelemcont "Lean.Elab.Do.instInhabitedDoElemCont" = { c_l_lean_elab_do_instinhabiteddoelemcont_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Do.instInhabitedDoElemCont.default", module = "Lean.Elab.Do.Basic")] pub c_l_lean_elab_do_instinhabiteddoelemcont_default "Lean.Elab.Do.instInhabitedDoElemCont.default" = {
        let v319_x_1 = 0u8;
        let v319_x_2 = obj(p_l_lean_elab_do_instinhabiteddoelemcont_default_lam_0_boxed_0());
        let v319_x_3 = c_l_lean_elab_do_instinhabiteddoelemcont_default_closed_3();
        let v319_x_4 = boxed(0);
        ctor(0, [v319_x_4.clone(), v319_x_3.clone(), v319_x_2.clone()], 1).u8(0, v319_x_1).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_do_instinhabiteddoelemcont_default_closed_3 "Lean.Elab.Do.instInhabitedDoElemCont.default._closed_3" = {
        let x_1 = boxed(0);
        let v318_x_1 = s("_inhabitedExprDummy");
        let x_2 = f_l_lean_name_mkstr1(v318_x_1.clone());
        f_l_lean_expr_const_override(x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Do.instInhabitedDoOps", module = "Lean.Elab.Do.Basic")] pub c_l_lean_elab_do_instinhabiteddoops "Lean.Elab.Do.instInhabitedDoOps" = { c_l_lean_elab_do_instinhabiteddoops_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Do.instInhabitedDoOps.default", module = "Lean.Elab.Do.Basic")] pub c_l_lean_elab_do_instinhabiteddoops_default "Lean.Elab.Do.instInhabitedDoOps.default" = {
        let v324_x_1 = c_l_lean_elab_do_instinhabiteddoops_default_closed_0();
        let v324_x_2 = obj(p_l_lean_elab_do_instinhabiteddoops_default_lam_1_boxed_0());
        let v324_x_3 = obj(p_l_lean_elab_do_instinhabiteddoops_default_lam_2_boxed_0());
        let v324_x_4 = obj(p_l_lean_elab_do_instinhabiteddoops_default_lam_3_boxed_0());
        let v324_x_5 = obj(p_l_lean_elab_do_instinhabiteddoops_default_lam_4_boxed_0());
        ctor(0, [v324_x_5.clone(), v324_x_4.clone(), v324_x_3.clone(), v324_x_2.clone(), v324_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_do_instinhabiteddoops_default_closed_0 "Lean.Elab.Do.instInhabitedDoOps.default._closed_0" = { obj(p_l_lean_elab_do_instinhabiteddoops_default_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Do.instInhabitedReturnCont", module = "Lean.Elab.Do.Basic")] pub c_l_lean_elab_do_instinhabitedreturncont "Lean.Elab.Do.instInhabitedReturnCont" = { c_l_lean_elab_do_instinhabitedreturncont_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Do.instInhabitedReturnCont.default", module = "Lean.Elab.Do.Basic")] pub c_l_lean_elab_do_instinhabitedreturncont_default "Lean.Elab.Do.instInhabitedReturnCont.default" = {
        let v325_x_1 = c_l_lean_elab_do_instinhabiteddoops_default_closed_0();
        let v325_x_2 = c_l_lean_elab_do_instinhabiteddoelemcont_default_closed_3();
        ctor(0, [v325_x_2.clone(), v325_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Do.instToMessageDataMutVar", module = "Lean.Elab.Do.Basic")] pub c_l_lean_elab_do_insttomessagedatamutvar "Lean.Elab.Do.instToMessageDataMutVar" = {
        let v327_x_1 = f_l_instmonadeio_redarg();
        let x_1 = f_l_statereft_x27_instmonad_redarg(v327_x_1.clone());
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = obj(p_l_lean_core_instmonadcorem_lam_0_boxed_0());
        let x_8 = obj(p_l_lean_core_instmonadcorem_lam_1_boxed_0());
        let x_9 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_11 = ctor(0, [x_9.clone(), x_10.clone()], 0).finish();
        let x_12 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_15 = ctor(0, [x_11.clone(), x_7.clone(), x_14.clone(), x_13.clone(), x_12.clone()], 0).finish();
        let x_16 = ctor(0, [x_15.clone(), x_8.clone()], 0).finish();
        let x_17 = f_l_statereft_x27_instmonad_redarg(x_16.clone());
        let x_18 = x_17.ctor().expect("a constructor object").field(0).clone();
        let _x_19 = boxed(0);
        let x_21 = x_18.ctor().expect("a constructor object").field(0).clone();
        let x_22 = x_18.ctor().expect("a constructor object").field(2).clone();
        let x_23 = x_18.ctor().expect("a constructor object").field(3).clone();
        let x_24 = x_18.ctor().expect("a constructor object").field(4).clone();
        let _x_25 = boxed(0);
        let x_27 = obj(p_l_lean_meta_instmonadmetam_lam_0_boxed_0());
        let x_28 = obj(p_l_lean_meta_instmonadmetam_lam_1_boxed_0());
        let x_29 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_21.clone()));
        let x_30 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_21.clone()));
        let x_31 = ctor(0, [x_29.clone(), x_30.clone()], 0).finish();
        let x_32 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_24.clone()));
        let x_33 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_23.clone()));
        let x_34 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_22.clone()));
        let x_40 = ctor(0, [x_31.clone(), x_27.clone(), x_34.clone(), x_33.clone(), x_32.clone()], 0).finish();
        let x_35 = x_40.clone();
        let x_39 = ctor(0, [x_35.clone(), x_28.clone()], 0).finish();
        let x_36 = x_39.clone();
        let x_37 = obj(p_l_lean_meta_instmonadlctxmetam_lam_0_boxed_0());
        obj(p_l_lean_elab_do_insttomessagedatamutvar_lam_0_2(x_36.clone(), x_37.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Do.instMonadLiftInferMDoElabM", module = "Lean.Elab.Do.Basic")] pub c_l_lean_elab_do_instmonadliftinfermdoelabm "Lean.Elab.Do.instMonadLiftInferMDoElabM" = {
        let x_1 = c_l_lean_elab_do_instmonadliftinfermdoelabm_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_do_instmonadliftinfermdoelabm_closed_0 "Lean.Elab.Do.instMonadLiftInferMDoElabM._closed_0" = {
        let x_1 = obj(p_l_lean_elab_do_instmonadliftinfermdoelabm_lam_0_boxed_0());
        x_1
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "basic/derived.rs"]
pub mod derived;
