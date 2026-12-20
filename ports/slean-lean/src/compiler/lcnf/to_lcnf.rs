//! Port of `Lean.Compiler.LCNF.ToLCNF` (`src/Lean/Compiler/LCNF/ToLCNF.lean`), first batch: the
//! visitors of `toLCNF` that run no MetaM (`visitLit`, `visitMData`, `visitProj`,
//! `mkOverApplication`, `etaIfUnderApplied`, `visitAppDefaultConst`). The rest of `toLCNF` stays
//! Lean's and calls these through their C symbols; `ToLCNF.M`'s context and state are Lean's
//! objects ([`ToLcnfM`]), so its caches behave as Lean's.

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::views::ExprExt;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{Arg, ArgView, LetValue, Param};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId, Literal};
use lean_types::monad::ToLcnfM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// `letValueToArg`'s default binder prefix, `_x`.
fn x() -> Name {
    crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("_x")))
}

/// `withoutExpectedType x`: `x` with the context's `expectedType` none.
fn without_expected_type<R>(m: &mut ToLcnfM<'_>, f: impl FnOnce(&mut ToLcnfM<'_>) -> R) -> R {
    let ctx = m
        .ctx()
        .clone()
        .with_expected_type(lean_types::Option::none());
    m.with_ctx(&ctx, f)
}

/// `toLCNF.visitLit`
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitLit", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn visit_lit(m: &mut ToLcnfM<'_>, lit: Literal) -> Res<Arg> {
    crate::compiler::lcnf::to_lcnf::let_value_to_arg(
        m,
        LetValue::lit(crate::compiler::lcnf::to_lcnf::lit_to_value(lit)),
        x(),
    )
}

/// `toLCNF.visitMData`
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitMData", boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn visit_m_data(
    m: &mut ToLcnfM<'_>,
    _mdata: &lean_types::lean::data::kv_map::KVMap,
    e: Expr,
) -> Res<Arg> {
    crate::compiler::lcnf::to_lcnf::visit(m, e)
}

/// `toLCNF.visitProj`: a runtime builtin structure's projection becomes its projection
/// function's application (`Meta.mkProjection` on the field's name, visited as an application).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitProj",
    boxed
)]
pub fn visit_proj(m: &mut ToLcnfM<'_>, s: Name, i: Nat, e: Expr) -> Res<Arg> {
    if crate::compiler::lcnf::util::is_runtime_builtin_type(&s) {
        use lean_types::lean::structure::StructureInfoApi as _;
        let env = m.inner().inner().env().clone();
        let info = crate::env::structure::get_structure_info(env, s);
        // `structInfo.fieldNames[i]!`
        let field = i
            .to_u64()
            .and_then(|k| info.field_names().get(k as usize).cloned())
            .unwrap_or_else(|| {
                lean_types::externs::init::prelude::panic_core(
                    &lean_types::init::prelude::Inhabited::mk(Name::anonymous()),
                    LString::new("Error: index out of bounds"),
                )
            });
        let proj = lift_meta(m, move |meta| {
            crate::meta::app_builder::mk_projection(meta, e, &field)
        })?;
        return visit_app(m, proj);
    }
    let r = without_expected_type(m, |m| crate::compiler::lcnf::to_lcnf::visit(m, e))?;
    match r.view() {
        ArgView::Fvar { fvar_id } => {
            let v = LetValue::proj(s, i, fvar_id.clone());
            crate::compiler::lcnf::to_lcnf::let_value_to_arg(m, v, x())
        }
        _ => Ok(Arg::erased()),
    }
}

/// `toLCNF.mkOverApplication`: `app` applied to the arguments past `arity`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.mkOverApplication",
    boxed
)]
pub fn mk_over_application(
    m: &mut ToLcnfM<'_>,
    app: Arg,
    args: &LArray<Expr>,
    arity: Nat,
) -> Res<Arg> {
    if Nat::small(args.len()) == arity {
        return Ok(app);
    }
    match app.view() {
        ArgView::Fvar { fvar_id } => {
            let f = fvar_id.clone();
            let from = arity.to_u64().map_or(usize::MAX, |a| a as usize);
            let mut args_new = Vec::new();
            for a in args.iter().skip(from) {
                args_new.push(crate::compiler::lcnf::to_lcnf::visit_app_arg(m, a.clone())?);
            }
            crate::compiler::lcnf::to_lcnf::let_value_to_arg(
                m,
                LetValue::fvar(f, LArray::from_vec(args_new)),
                x(),
            )
        }
        _ => Ok(Arg::erased()),
    }
}

/// `toLCNF.etaIfUnderApplied`: eta-expanded and visited when `e` has fewer than `arity`
/// arguments, else `k` (an `M (Arg .pure)` action).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.etaIfUnderApplied",
    boxed
)]
pub fn eta_if_under_applied(m: &mut ToLcnfM<'_>, e: Expr, arity: &Nat, k: Obj) -> Res<Arg> {
    let num_args = Nat::small(e.get_app_num_args());
    if num_args < *arity {
        let n = arity.sub(&num_args);
        let e = crate::compiler::lcnf::to_lcnf::eta_expand_n(m, e, n)?;
        return crate::compiler::lcnf::to_lcnf::visit(m, e);
    }
    Closure::from_obj(k)
        .call(m, Vec::new())
        .map(Arg::from_obj)
        .map_err(Exception::from_obj)
}

/// `toLCNF.visitAppDefaultConst`: `.const declName us args'`, the arguments visited without the
/// expected type; a `never_extract` constant turns caching off.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitAppDefaultConst",
    boxed
)]
pub fn visit_app_default_const(m: &mut ToLcnfM<'_>, f: Expr, args: LArray<Expr>) -> Res<Arg> {
    let env = m.inner().inner().env();
    let ExprView::Const { decl_name, us } = f.view() else {
        unreachable!("visitAppDefaultConst: not a constant");
    };
    let (decl_name, us) = (decl_name.clone(), us.clone());
    // `args.mapM`: the same (empty) array object when empty, else the visited arguments in place.
    let args_new: LArray<Arg> = if args.is_empty() {
        LArray::from_obj(args.into_obj())
    } else {
        let mut v = Vec::with_capacity(args.len());
        for a in args.iter() {
            v.push(without_expected_type(m, |m| {
                crate::compiler::lcnf::to_lcnf::visit_app_arg(m, a.clone())
            })?);
        }
        LArray::from_vec(v)
    };
    if crate::compiler_ir::compiler::never_extract_attr::has_never_extract_attribute(
        env,
        decl_name.clone(),
    ) {
        m.state().update(|s| s.with_should_cache(false));
    }
    crate::compiler::lcnf::to_lcnf::let_value_to_arg(
        m,
        LetValue::r#const(decl_name, us, args_new),
        x(),
    )
}

/// `liftMetaM x`: `x.run' { lctx := (← get).lctx }` (ToLCNF.lean). `x` runs over the CompilerM's
/// CoreM with a Meta context holding the ToLCNF state's local context and a fresh Meta state, with
/// no closure. A structure's derived `Inhabited` is its structure instance with defaults
/// (`struct_inst_default%`), so these defaults are Lean's `{}`.
fn lift_meta<T: Value>(
    m: &mut ToLcnfM<'_>,
    f: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> Result<T, Exception>,
) -> Res<T> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    let lctx = m.with_state(|s| s.lctx().clone());
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone()
        .with_lctx(lctx);
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let core = m.inner_mut().inner_mut();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

/// `lcProof` as a name, and `mkConst ``lcProof []` (the module's closed term).
fn lc_proof_name() -> Name {
    crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("lcProof")))
}

/// `isLCProof e` (ToLCNF.lean): `e.isAppOfArity ``lcProof 1`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.isLCProof",
    boxed
)]
pub fn is_lc_proof(e: &Expr) -> bool {
    use slean_rt::containers::key::Key;
    match e.view() {
        ExprView::App { r#fn, .. } => {
            matches!(r#fn.view(), ExprView::Const { decl_name, .. } if decl_name.key_eq(&lc_proof_name()))
        }
        _ => false,
    }
}

/// `mkLcProof p`: `mkApp (mkConst ``lcProof []) p`.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.mkLcProof")]
pub fn mk_lc_proof(p: Expr) -> Expr {
    Expr::app(
        crate::compiler::closed!(
            Expr,
            Expr::r#const(lc_proof_name(), lean_types::List::nil())
        ),
        p,
    )
}

/// `etaReduceImplicit e`: an implicit lambda `fun {x} => f x`, `x` not free in `f`, becomes `f`,
/// under any nesting of implicit lambdas. `bi.isImplicit` is `.implicit` only.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.etaReduceImplicit"
)]
pub fn eta_reduce_implicit(e: Expr) -> Expr {
    use crate::core::rt::views::ExprUpdate;
    use lean_types::lean::expr::BinderInfo;
    let ExprView::Lam {
        binder_type,
        body,
        binder_info,
        ..
    } = e.view()
    else {
        return e;
    };
    if binder_info != BinderInfo::Implicit {
        return e;
    }
    let b2 = eta_reduce_implicit(body.clone());
    if let ExprView::App { r#fn, arg } = b2.view()
        && matches!(arg.view(), ExprView::Bvar { de_bruijn_index } if *de_bruijn_index == Nat::from_u64(0))
        && !slean_leanobj::loose_bvars::has_loose_bvar_at(r#fn, &Nat::from_u64(0))
    {
        return slean_leanobj::loose_bvars::lower(r#fn, &Nat::from_u64(1), &Nat::from_u64(1));
    }
    let d = binder_type.clone();
    e.update_lambda(d, b2)
}

/// `isTypeFormerType.quick env type`: `true` for a sort under binders, `false` for a bound variable
/// or an inductive type's application, `undef` otherwise (a `let`, anything else).
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.isTypeFormerType.quick", boxed, ret_repr = u8)]
pub fn is_type_former_type_quick(
    env: lean_types::lean::environment::LeanEnvironment,
    ty: &Expr,
) -> lean_types::lean::data::l_bool::LBool {
    use lean_types::lean::data::l_bool::LBool;
    use lean_types::lean::declaration::ConstantInfoView;
    let mut t = ty;
    loop {
        match t.view() {
            ExprView::ForallE { body, .. } => t = body,
            ExprView::Mdata { expr, .. } => t = expr,
            ExprView::LetE { .. } => return LBool::Undef,
            ExprView::Sort { .. } => return LBool::True,
            ExprView::Bvar { .. } => return LBool::False,
            _ => {
                return match t.get_app_fn().view() {
                    ExprView::Bvar { .. } => LBool::False,
                    ExprView::Const { decl_name, .. } => {
                        let info = crate::env::environment::find_q(env, decl_name.clone(), false);
                        if matches!(
                            info.get().map(|c| c.view()),
                            Some(ConstantInfoView::InductInfo { .. })
                        ) {
                            LBool::False
                        } else {
                            LBool::Undef
                        }
                    }
                    _ => LBool::Undef,
                };
            }
        }
    }
}

/// `mustEtaExpand env e`: whether `e`'s head constant is a recursor, constructor or quotient, a
/// `casesOn`-like or `noConfusion` declaration, a projection function or `Eq.ndrec` (Lean's `||`
/// order).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.mustEtaExpand",
    boxed
)]
pub fn must_eta_expand(env: lean_types::lean::environment::LeanEnvironment, e: &Expr) -> bool {
    use lean_types::lean::declaration::ConstantInfoView;
    use slean_rt::containers::key::Key;
    let ExprView::Const { decl_name, .. } = e.get_app_fn().view() else {
        return false;
    };
    let info = crate::env::environment::find_q(env.clone(), decl_name.clone(), false);
    match info.get().map(|c| c.view()) {
        Some(
            ConstantInfoView::RecInfo { .. }
            | ConstantInfoView::CtorInfo { .. }
            | ConstantInfoView::QuotInfo { .. },
        ) => true,
        _ => {
            crate::core::aux_recursor::is_cases_on_like(env.clone(), decl_name.clone())
                || crate::core::aux_recursor::is_no_confusion(env.clone(), decl_name.clone())
                || crate::core::proj_fns::is_projection_fn(env, decl_name.clone())
                || decl_name.key_eq(&crate::compiler::closed!(
                    Name,
                    Name::str(
                        Name::str(Name::anonymous(), LString::new("Eq")),
                        LString::new("ndrec")
                    )
                ))
        }
    }
}

/// `withExpectedType e x`
fn with_expected_type<R>(
    m: &mut ToLcnfM<'_>,
    e: lean_types::Option<Expr>,
    f: impl FnOnce(&mut ToLcnfM<'_>) -> R,
) -> R {
    let ctx = m.ctx().clone().with_expected_type(e);
    m.with_ctx(&ctx, f)
}

fn infer_type(m: &mut ToLcnfM<'_>, e: &Expr) -> Res<Expr> {
    let e = e.clone();
    lift_meta(m, move |meta| {
        crate::meta::infer_type::exports::infer_type_imp(meta, e.clone())
    })
}

fn is_prop(m: &mut ToLcnfM<'_>, ty: &Expr) -> Res<bool> {
    let ty = ty.clone();
    let b: lean_types::Boxed<bool> = lift_meta(m, move |meta| {
        crate::meta::infer_type::exports::is_prop(meta, ty.clone()).map(lean_types::Boxed::new)
    })?;
    Ok(b.get())
}

/// `isTypeFormerType type` (ToLCNF.lean): `quick`'s answer when it has one, else the state's
/// cache, else Meta's `isTypeFormerType` through `liftMetaM`, cached in the state.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.isTypeFormerType", boxed, red_arg(x0, x2 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn is_type_former_type(m: &mut ToLcnfM<'_>, ty: Expr) -> Res<bool> {
    use lean_types::lean::data::l_bool::LBool;
    use slean_rt::containers::hash_map::HashMapExt;
    let env = m.inner().inner().env().clone();
    match is_type_former_type_quick(env, &ty) {
        LBool::True => return Ok(true),
        LBool::False => return Ok(false),
        LBool::Undef => {}
    }
    if let Some(r) = m.with_state(|s| s.is_type_former_type_cache().get(&ty).map(|b| b.get())) {
        return Ok(r);
    }
    let t = ty.clone();
    let b: lean_types::Boxed<bool> = lift_meta(m, move |meta| {
        crate::meta::infer_type::exports::is_type_former_type(meta, t.clone())
            .map(lean_types::Boxed::new)
    })?;
    let cached = b.clone();
    m.state().update(|s| {
        let cache = s.is_type_former_type_cache().clone().insert(ty, cached);
        s.with_is_type_former_type_cache(cache)
    });
    Ok(b.get())
}

/// `applyToAny type`: the state's `toAny` variables replaced by `lcAny` (`Expr.replace`; a
/// subterm without free variables is returned as it is, as the replacement only matches them).
fn apply_to_any(m: &mut ToLcnfM<'_>, ty: Expr) -> Expr {
    use crate::core::rt::views::ExprUpdate;
    use slean_rt::containers::tree_set::TreeSetExt;
    fn go(to_any: &lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>, e: &Expr) -> Expr {
        if !e.has_fvar() {
            return e.clone();
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => {
                if to_any.contains(
                    |a: &FVarId, b: &FVarId| {
                        slean_rt::containers::name::quick_cmp(a.name(), b.name())
                    },
                    fvar_id,
                ) {
                    crate::lean_globals::lean::compiler::lcnf::types::ANY_EXPR
                        .get()
                        .clone()
                } else {
                    e.clone()
                }
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let (d, b) = (go(to_any, binder_type), go(to_any, body));
                e.update_forall(d, b)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let (d, b) = (go(to_any, binder_type), go(to_any, body));
                e.update_lambda(d, b)
            }
            ExprView::Mdata { expr, .. } => {
                let b = go(to_any, expr);
                e.update_mdata(b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let (t, v, b) = (go(to_any, r#type), go(to_any, value), go(to_any, body));
                e.update_let(t, v, b)
            }
            ExprView::App { r#fn, arg } => {
                let (f, a) = (go(to_any, r#fn), go(to_any, arg));
                e.update_app(f, a)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = go(to_any, r#struct);
                e.update_proj(b)
            }
            _ => e.clone(),
        }
    }
    let to_any = m.with_state(|s| s.to_any().clone());
    go(&to_any, &ty)
}

/// `applyToAny type`, exported.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.applyToAny", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn apply_to_any_entry(m: &mut ToLcnfM<'_>, ty: &Expr) -> Res<Expr> {
    Ok(apply_to_any(m, ty.clone()))
}

/// A Lean `M α` action run on the handle.
fn run_action(m: &mut ToLcnfM<'_>, x: &Obj) -> Res<Obj> {
    Closure::cast_ref(x)
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
}

/// `withNewScope x` (ToLCNF.lean): `x` with an empty `seq`; afterwards the state is the one
/// before `x` (also when `x` fails), except `typeCache` and `isTypeFormerTypeCache`, which are
/// not backtracked.
fn with_new_scope<T>(m: &mut ToLcnfM<'_>, x: impl FnOnce(&mut ToLcnfM<'_>) -> Res<T>) -> Res<T> {
    let saved = m.with_state(|s| s.clone());
    m.state().update(|s| s.with_seq(LArray::new()));
    let r = x(m);
    let (type_cache, tft_cache) = m.with_state(|s| {
        (
            s.type_cache().clone(),
            s.is_type_former_type_cache().clone(),
        )
    });
    m.state().update(|_| {
        saved
            .with_type_cache(type_cache)
            .with_is_type_former_type_cache(tft_cache)
    });
    r
}

/// `withNewScope x`, exported.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.withNewScope", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn with_new_scope_entry(m: &mut ToLcnfM<'_>, x: Obj) -> Res<Obj> {
    with_new_scope(m, |m| run_action(m, &x))
}

/// `withExpectedType e x`, exported.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.withExpectedType", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn with_expected_type_entry(
    m: &mut ToLcnfM<'_>,
    e: lean_types::Option<Expr>,
    x: Obj,
) -> Res<Obj> {
    with_expected_type(m, e, |m| run_action(m, &x))
}

/// `withoutExpectedType x`, exported.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.withoutExpectedType", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn without_expected_type_entry(m: &mut ToLcnfM<'_>, x: Obj) -> Res<Obj> {
    without_expected_type(m, |m| run_action(m, &x))
}

/// `liftMetaM x`: the MetaM action `x` from Lean's default Meta context with the state's local
/// context, exported.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.liftMetaM", erased = [0], boxed, red_arg(x1, x3 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn lift_meta_m_entry(m: &mut ToLcnfM<'_>, x: Obj) -> Res<Obj> {
    lift_meta(m, move |meta| {
        Closure::cast_ref(&x)
            .call(meta, Vec::new())
            .map_err(Exception::from_obj)
    })
}

/// `ToLCNF.run expectedType x` (ToLCNF.lean): `x.run { expectedType } |>.run' {}`, the context
/// `{ ignoreNoncomputable := false, expectedType := some expectedType }` and the state's field
/// defaults (`shouldCache := true`, every map, set and array empty).
fn run<T>(
    m: &mut lean_types::monad::CompilerM<'_>,
    expected_type: Expr,
    x: impl FnOnce(&mut ToLcnfM<'_>) -> Res<T>,
) -> Res<T> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::compiler::lcnf::to_lcnf::{Context, State};
    use slean_rt::containers::hash_map::HashMapExt;
    use slean_rt::containers::phash_map::PersistentHashMapExt;
    use slean_rt::containers::tree_set::TreeSetExt;
    let ctx = Context::mk(false, lean_types::Option::some(expected_type));
    // An empty map is one object whatever its key type.
    let cache =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Expr, Obj>::empty()
            .into_obj();
    let st = State::mk(
        crate::lean_globals::lean::local_context::EMPTY
            .get()
            .clone(),
        cache,
        true,
        HashMapExt::empty(),
        HashMapExt::empty(),
        LArray::new(),
        TreeSetExt::empty(),
    );
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, m.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        x(&mut m3)
    });
    r
}

/// `ToLCNF.run expectedType x`, exported.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn run_entry(
    m: &mut lean_types::monad::CompilerM<'_>,
    expected_type: Expr,
    x: Obj,
) -> Res<Obj> {
    run(m, expected_type, |m| run_action(m, &x))
}

/// `mkAppN f xs`.
fn mk_app_n(f: Expr, xs: &LArray<Expr>) -> Expr {
    xs.iter().fold(f, |f, x| Expr::app(f, x.clone()))
}

/// `etaExpandN e n`: `e` under `n` lambdas, `fun xs => e xs`, the `xs` from
/// `Meta.forallBoundedTelescope (← Meta.inferType e) n` (in MetaM its implementation is
/// `forallTelescopeReducingAux type (some n) k (cleanupAnnotations := false) (whnfType := false)`).
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.etaExpandN", boxed, red_arg(x0, x1, x3 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn eta_expand_n(m: &mut ToLcnfM<'_>, e: Expr, n: Nat) -> Res<Expr> {
    if n.is_zero() {
        return Ok(e);
    }
    ::lean_obj::retype_result(lift_meta(m, |meta| {
        let ty = crate::meta::infer_type::exports::infer_type_imp(meta, e.clone())?;
        let k = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
            vec![e.into_obj()],
            2,
            |meta, caps, args| {
                let xs = LArray::<Expr>::from_obj(args[0].clone());
                let body = mk_app_n(Expr::cast_ref(&caps[0]).clone(), &xs);
                // `mkLambdaFVars xs body`'s defaults: usedOnly false, usedLetOnly true,
                // etaReduce false, generalizeNondepLet true, binderInfoForMVars implicit.
                crate::meta::binding::exports::mk_lambda_fvars(
                    meta,
                    &xs,
                    body,
                    false,
                    true,
                    false,
                    true,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )
                .map(Value::into_obj)
                .map_err(Value::into_obj)
            },
        );
        crate::meta::scoped::exports::forall_telescope_reducing_aux(
            meta,
            ty,
            lean_types::Option::some(n),
            k.into_obj(),
            false,
            false,
        )
    }))
}

/// `countProofOverApp motive maxArgs` (MetaM): under the motive's lambdas (`lambdaTelescope`, i.e.
/// `lambdaTelescopeImp e true false true false none k`), how many of its body's leading `∀`
/// binders (`forallTelescope`, i.e. `forallTelescopeReducingAuxAux (reducing := false) none`), at
/// most `maxArgs`, are proofs before the first that is not.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.countProofOverApp",
    boxed
)]
pub fn count_proof_over_app(
    m: &mut lean_types::monad::MetaM<'_>,
    motive: Expr,
    max_args: Nat,
) -> Res<Nat> {
    use lean_types::monad::MetaFamily;
    let k = Closure::from_monadic_fn_with::<MetaFamily>(
        vec![max_args.into_obj()],
        2,
        |meta, caps, args| {
            let body = Expr::from_obj(args[1].clone());
            let inner = Closure::from_monadic_fn_with::<MetaFamily>(
                vec![caps[0].clone()],
                2,
                |meta, caps, args| {
                    let vars = LArray::<Expr>::cast_ref(&args[0]);
                    // `min maxArgs forallVars.size`.
                    let n = Nat::cast_ref(&caps[0])
                        .to_u64()
                        .map_or(vars.len(), |m| vars.len().min(m as usize));
                    for (i, x) in vars.iter().take(n).enumerate() {
                        let is_proof = crate::meta::infer_type::exports::is_proof(meta, x.clone())
                            .map_err(Value::into_obj)?;
                        if !is_proof {
                            return Ok(Nat::from_u64(i as u64).into_obj());
                        }
                    }
                    Ok(Nat::from_u64(n as u64).into_obj())
                },
            );
            crate::meta::scoped::exports::forall_telescope_reducing_aux_aux(
                meta,
                false,
                lean_types::Option::none(),
                body,
                inner.into_obj(),
                false,
                false,
            )
            .map(Value::into_obj)
            .map_err(Value::into_obj)
        },
    );
    ::lean_obj::retype_result(crate::meta::scoped::exports::lambda_telescope_imp(
        m,
        motive,
        true,
        false,
        true,
        false,
        &lean_types::Option::none(),
        k.into_obj(),
        false,
    ))
}

lean_obj::import! {
    /// `Lean.Compiler.isUnsafeRecName?` (Lean/Compiler/Old.lean).
    fn is_unsafe_rec_name_q(n: &Name) -> lean_types::Option<Name> = "l_Lean_Compiler_isUnsafeRecName_x3f";
}

/// `constantReplacer.replaceUnsafeRecName fn args`: an `_unsafe_rec` constant applied, with the
/// safe constant in its place.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.constantReplacer.replaceUnsafeRecName", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn constant_replacer_replace_unsafe_rec_name(
    _m: &mut ToLcnfM<'_>,
    f: Expr,
    args: &LArray<Expr>,
) -> Res<lean_types::Option<Expr>> {
    let ExprView::Const { decl_name, us } = f.view() else {
        return Ok(lean_types::Option::none());
    };
    let safe = is_unsafe_rec_name_q(decl_name);
    let Some(safe) = safe.get() else {
        return Ok(lean_types::Option::none());
    };
    Ok(lean_types::Option::some(
        crate::data::vocab::expr::mk_app_n(Expr::r#const(safe.clone(), us.clone()), args),
    ))
}

/// `constantReplacer.macroInline fn args`: a `@[macro_inline]` constant's value, its level
/// parameters instantiated, beta-reduced with the arguments.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.constantReplacer.macroInline",
    boxed
)]
pub fn constant_replacer_macro_inline(
    m: &mut ToLcnfM<'_>,
    f: Expr,
    args: LArray<Expr>,
) -> Res<lean_types::Option<Expr>> {
    let ExprView::Const { decl_name, us } = f.view() else {
        return Ok(lean_types::Option::none());
    };
    let env = m.inner().inner().env().clone();
    if !crate::compiler_ir::compiler::inline_attrs::has_macro_inline_attribute(
        env.clone(),
        decl_name.clone(),
    ) {
        return Ok(lean_types::Option::none());
    }
    let found = crate::env::environment::find_q(env, decl_name.clone(), false);
    let info = match found.get() {
        Some(info) => info.clone(),
        // `getConstInfo`'s unknown-constant error, with ToLCNF's (CompilerM's) message context
        None => crate::core::rt::monad_env::get_const_info(
            &mut crate::compiler::lcnf::compiler_m::CompilerTrace(m.inner_mut()),
            decl_name.clone(),
        )?,
    };
    let us = us.clone();
    // `allowOpaque := false`, the default Lean's call takes.
    let val = crate::env::core_m_ops::instantiate_value_level_params(
        m.inner_mut().inner_mut(),
        &info,
        us,
        false,
    )?;
    Ok(lean_types::Option::some(crate::data::vocab::expr2::beta(
        val, args,
    )))
}

/// `constantReplacer.csimp fn args`: the `@[csimp]` replacement of `fn`, applied.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.constantReplacer.csimp", boxed, red_arg(x0 borrowed, x1 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn constant_replacer_csimp(
    m: &mut ToLcnfM<'_>,
    f: &Expr,
    args: &LArray<Expr>,
) -> Res<lean_types::Option<Expr>> {
    let env = m.inner().inner().env().clone();
    let r = crate::compiler_ir::compiler::c_simp_attr::replace_constant_q(
        m.inner_mut().inner_mut(),
        env,
        f,
    )?;
    Ok(match r.get() {
        Some(f2) => lean_types::Option::some(crate::data::vocab::expr::mk_app_n(f2.clone(), args)),
        None => lean_types::Option::none(),
    })
}

/// `constantReplacer e`: the first of `replaceUnsafeRecName`, `inlineMatcher`, `csimp`
/// and `macroInline` that applies to `e`'s head and arguments.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.constantReplacer",
    boxed
)]
pub fn constant_replacer(m: &mut ToLcnfM<'_>, e: Expr) -> Res<lean_types::Option<Expr>> {
    let f = e.get_app_fn().clone();
    let args = LArray::from_vec(e.get_app_args());
    let r = constant_replacer_replace_unsafe_rec_name(m, f.clone(), &args)?;
    if r.get().is_some() {
        return Ok(r);
    }
    let r = constant_replacer_inline_matcher(m, &e, &f, &args)?;
    if r.get().is_some() {
        return Ok(r);
    }
    let r = constant_replacer_csimp(m, &f, &args)?;
    if r.get().is_some() {
        return Ok(r);
    }
    let r = constant_replacer_macro_inline(m, f, args)?;
    if r.get().is_some() {
        return Ok(r);
    }
    Ok(lean_types::Option::none())
}

/// `Expr.getNumHeadForalls`: the leading `forallE`s, through `mdata`.
fn get_num_head_foralls(e: &Expr) -> u64 {
    let (mut n, mut e) = (0u64, e);
    loop {
        match e.view() {
            ExprView::Mdata { expr, .. } => e = expr,
            ExprView::ForallE { body, .. } => {
                n += 1;
                e = body;
            }
            _ => return n,
        }
    }
}

/// `mkProofOverApp.go type n vars`: `n` more proofs, each `lcProof` of the next binder type
/// instantiated with the proofs so far, then `e.beta vars`; `throwFunctionExpected` when the type
/// runs out of binders.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.mkProofOverApp.go",
    boxed
)]
pub fn mk_proof_over_app_go(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
    ty: &Expr,
    n: Nat,
    vars: LArray<Expr>,
) -> Res<Expr> {
    let mut ty = ty.clone();
    let mut n = n.to_u64().unwrap_or(u64::MAX);
    let mut vars: Vec<Expr> = vars.iter().cloned().collect();
    loop {
        if n == 0 {
            return Ok(crate::data::vocab::expr2::beta(e, LArray::from_vec(vars)));
        }
        let next = match ty.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let t = slean_leanobj::instantiate::instantiate_rev(
                    binder_type,
                    &LArray::from_vec(vars.clone()),
                );
                vars.push(mk_lc_proof(t));
                n -= 1;
                body.clone()
            }
            ExprView::Mdata { expr, .. } => expr.clone(),
            _ => {
                return ::lean_obj::retype_result(
                    crate::meta::infer_type::exports::throw_function_expected_obj(
                        m,
                        crate::data::vocab::expr2::beta(e, LArray::from_vec(vars)),
                    ),
                );
            }
        };
        ty = next;
    }
}

/// `mkProofOverApp e n`: `e` applied to `n` proofs. A type with fewer head foralls than `n` is
/// first put through `forallBoundedTelescope type n mkForallFVars` (exposing foralls behind
/// definitions).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.mkProofOverApp",
    boxed
)]
pub fn mk_proof_over_app(m: &mut lean_types::monad::MetaM<'_>, e: Expr, n: Nat) -> Res<Expr> {
    use crate::meta::basic::MetaOps as _;
    let mut ty = crate::meta::infer_type::exports::infer_type_imp(m, e.clone())?;
    let k = n.to_u64().unwrap_or(u64::MAX);
    if get_num_head_foralls(&ty) < k {
        let max = usize::try_from(k).unwrap_or(usize::MAX);
        ty = m.forall_telescope_reducing_aux(ty, Some(max), false, false, |m, xs, body| {
            crate::meta::binding::mk_forall_fvars(
                m,
                &LArray::from_vec(xs.to_vec()),
                body,
                false,
                true,
                true,
                lean_types::lean::expr::BinderInfo::Implicit,
            )
        })?;
    }
    mk_proof_over_app_go(m, e, &ty, n, LArray::new())
}

/// `checkComputable ref` (ToLCNF.lean): nothing to report when noncomputable code is ignored, for
/// `Quot.mk`, `Quot.lift` and `withPtrEq` (compiled specially), an extern or implemented_by
/// declaration, or a computable one. The two errors (a noncomputable declaration or its
/// `_unsafe_rec` implementation; an axiom, quotient, inductive or theorem) come from the original,
/// whose messages are Lean's `m!`/`f!` interpolations.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.checkComputable",
    boxed
)]
pub fn check_computable(m: &mut ToLcnfM<'_>, r: Name) -> Res<()> {
    use lean_types::lean::environment::{
        ConstantKind, EnvExtensionApi as _, PersistentEnvExtensionApi as _,
    };
    if m.ctx().ignore_noncomputable() {
        return Ok(());
    }
    let name_is = |parts: &[&str]| {
        use slean_rt::containers::key::Key;
        let target = parts
            .iter()
            .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)));
        r.key_eq(&target)
    };
    if name_is(&["Quot", "mk"]) || name_is(&["Quot", "lift"]) || name_is(&["withPtrEq"]) {
        return Ok(());
    }
    let env = m.inner().inner().env().clone();
    if crate::compiler_ir::compiler::extern_attr::is_extern(env.clone(), r.clone())
        || crate::compiler_ir::compiler::implemented_by_attr::get_implemented_by_q(
            env.clone(),
            r.clone(),
        )
        .get()
        .is_some()
    {
        return Ok(());
    }
    // `isNoncomputable env declName` at its default, `noncomputableExt.toEnvExtension.asyncMode`.
    let ext = crate::lean_globals::lean::compiler::noncomputable_attr::NONCOMPUTABLE_EXT
        .get()
        .downcast::<lean_types::lean::environment::kinds::PersistentEnvExtension<Obj, Obj, Obj>>()
        .expect("noncomputableExt is a PersistentEnvExtension");
    let async_mode = ext.to_env_extension().async_mode().clone();
    let noncomputable = |n: Name| {
        crate::compiler_ir::compiler::noncomputable_attr::is_noncomputable(
            env.clone(),
            n,
            &async_mode,
        )
    };
    let unsafe_rec = Name::str(r.clone(), LString::new("_unsafe_rec"));
    if noncomputable(r.clone()) || noncomputable(unsafe_rec) {
        use crate::core::rt::message::ToMessageData;
        let msg = if name_is(&["Erased", "out"]) {
            "failed to compile definition: it depends on 'Erased.out', which recovers the value of an erased variable. An erased variable's value is available in specifications such as `invariant` clauses and `assert`s, but not in compiled code. Consider marking the definition as 'noncomputable'."
                .to_message_data()
        } else {
            // `m!"… depends on '{.ofConstName ref}', which is 'noncomputable'"`
            lean_types::lean::message::MessageData::compose(
                lean_types::lean::message::MessageData::compose(
                    "failed to compile definition, consider marking it as 'noncomputable' because it depends on '"
                        .to_message_data(),
                    crate::data::vocab::message_format::of_const_name_port(r.clone(), false),
                ),
                "', which is 'noncomputable'".to_message_data(),
            )
        };
        return throw_depends_on_noncomputable(m, msg);
    }
    let kind = crate::core::original_const_kind::get_original_const_kind_q(env, r.clone());
    if matches!(
        kind.get().map(|k| k.get()),
        Some(ConstantKind::Axiom | ConstantKind::Quot | ConstantKind::Induct | ConstantKind::Thm)
    ) {
        use lean_types::init::data::format::basic::{Format, FormatApi as _};
        // `f!"`{ref}` not supported by code generator; …"`, as a message
        let text = |s: &str| Format::text(LString::new(s));
        let shown =
            slean_init::core_data::init::data::to_string::name::name_to_string(r.clone(), true);
        let f = Format::append(
            Format::append(text("`"), Format::text(shown)),
            text(
                "` not supported by code generator; consider marking definition as `noncomputable`",
            ),
        );
        return throw_depends_on_noncomputable(
            m,
            crate::data::vocab::message::message_of_format(f),
        );
    }
    Ok(())
}

/// `toLCNFType type`: the state's `typeCache` entry, else LCNF.toLCNFType through `liftMetaM` and
/// `applyToAny`, cached.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNFType", boxed, red_arg(x0, x2 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn to_lcnf_type(m: &mut ToLcnfM<'_>, ty: Expr) -> Res<Expr> {
    use slean_rt::containers::hash_map::HashMapExt;
    if let Some(t) = m.with_state(|s| s.type_cache().get(&ty).cloned()) {
        return Ok(t);
    }
    let t0 = ty.clone();
    let t = lift_meta(m, move |meta| {
        crate::compiler::lcnf::types::meta_entries::to_lcnf_type(meta, t0.clone())
    })?;
    let t = apply_to_any(m, t);
    let cached = t.clone();
    m.state().update(|s| {
        let cache = s.type_cache().clone().insert(ty, cached);
        s.with_type_cache(cache)
    });
    Ok(t)
}

/// `toLCNF.visitAppArg`: proofs and predicates erased, types and type formers as `.type`, the
/// rest visited.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitAppArg",
    boxed
)]
pub fn visit_app_arg(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    if is_lc_proof(&e) {
        return Ok(Arg::erased());
    }
    let ty = infer_type(m, &e)?;
    if is_prop(m, &ty)? {
        return Ok(Arg::erased());
    }
    if is_type_former_type(m, ty.clone())? {
        let ty_lcnf = to_lcnf_type(m, ty)?;
        if crate::compiler::lcnf::types::entries::is_predicate_type(ty_lcnf) {
            return Ok(Arg::erased());
        }
        return Ok(Arg::r#type(to_lcnf_type(m, e)?));
    }
    crate::compiler::lcnf::to_lcnf::visit_core(m, e)
}

/// `toLCNF.visitLet`: the `let` spine, proofs and type formers substituted, the other values
/// bound (iteratively; Lean recurses on the body).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitLet",
    boxed
)]
pub fn visit_let(m: &mut ToLcnfM<'_>, e: Expr, xs: LArray<Expr>) -> Res<Arg> {
    let (mut e, mut xs) = (e, xs);
    loop {
        let ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            ..
        } = e.view()
        else {
            let e = slean_leanobj::instantiate::instantiate_rev(&e, &xs);
            return crate::compiler::lcnf::to_lcnf::visit(m, e);
        };
        let (binder_name, body) = (decl_name.clone(), body.clone());
        let ty = slean_leanobj::instantiate::instantiate_rev(r#type, &xs);
        let value = slean_leanobj::instantiate::instantiate_rev(value, &xs);
        if is_prop(m, &ty)? || is_type_former_type(m, ty.clone())? {
            xs = xs.push(value);
        } else {
            let ty_lcnf = to_lcnf_type(m, ty.clone())?;
            let v = with_expected_type(m, lean_types::Option::some(ty_lcnf.clone()), |m| {
                crate::compiler::lcnf::to_lcnf::visit(m, value.clone())
            })?;
            let decl = crate::compiler::lcnf::to_lcnf::mk_let_decl(
                m,
                binder_name,
                ty,
                value,
                ty_lcnf,
                &v,
            )?;
            xs = xs.push(Expr::fvar(decl.fvar_id().clone()));
        }
        e = body;
    }
}

/// `toLCNF.visitApp`: a replaced constant is visited again, the rest by `visitAppCore`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitApp",
    boxed
)]
pub fn visit_app(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    match constant_replacer(m, e.clone())?.get() {
        Some(e) => crate::compiler::lcnf::to_lcnf::visit_core(m, e.clone()),
        None => crate::compiler::lcnf::to_lcnf::visit_app_core(m, e),
    }
}

/// A two-component name (`Quot.lift`).
fn n2(a: &str, b: &str) -> Name {
    Name::str(
        Name::str(Name::anonymous(), LString::new(a)),
        LString::new(b),
    )
}

/// `args.mapM (withoutExpectedType do visitAppArg ·)`: the same (empty) array object when empty.
fn visit_app_args(m: &mut ToLcnfM<'_>, args: LArray<Expr>) -> Res<LArray<Arg>> {
    if args.is_empty() {
        return Ok(LArray::from_obj(args.into_obj()));
    }
    let mut v = Vec::with_capacity(args.len());
    for a in args.iter() {
        v.push(without_expected_type(m, |m| {
            crate::compiler::lcnf::to_lcnf::visit_app_arg(m, a.clone())
        })?);
    }
    Ok(LArray::from_vec(v))
}

/// `toLCNF.visitAppCore`: an application by its head: the recursors and constructs with their
/// own translation (Lean's visitors), cases, constructors, `noConfusion`, projection functions,
/// else a constant's application, or an application of a visited head.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitAppCore",
    boxed
)]
pub fn visit_app_core(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    let f = e.get_app_fn().clone();
    if let ExprView::Const { decl_name, .. } = f.view() {
        let decl_name = decl_name.clone();
        check_computable(m, decl_name.clone())?;
        let is = |n: &Name| &decl_name == n;
        if is(&crate::compiler::closed!(Name, n2("Quot", "lift"))) {
            return crate::compiler::lcnf::to_lcnf::visit_quot_lift(m, e);
        }
        if is(&crate::compiler::closed!(Name, n2("Quot", "mk"))) {
            return crate::compiler::lcnf::to_lcnf::visit_ctor(m, &Nat::small(3), e);
        }
        if is(&crate::compiler::closed!(Name, n2("Eq", "rec")))
            || is(&crate::compiler::closed!(Name, n2("Eq", "recOn")))
            || is(&crate::compiler::closed!(Name, n2("Eq", "ndrec")))
        {
            return crate::compiler::lcnf::to_lcnf::visit_eq_rec(m, e);
        }
        if is(&crate::compiler::closed!(Name, n2("HEq", "rec")))
            || is(&crate::compiler::closed!(Name, n2("HEq", "ndrec")))
        {
            return crate::compiler::lcnf::to_lcnf::visit_h_eq_rec(m, e);
        }
        if is(&crate::compiler::closed!(Name, n2("And", "rec")))
            || is(&crate::compiler::closed!(Name, n2("Iff", "rec")))
        {
            return crate::compiler::lcnf::to_lcnf::visit_and_iff_rec_core(m, e, &Nat::small(3));
        }
        if is(&crate::compiler::closed!(Name, n2("False", "rec")))
            || is(&crate::compiler::closed!(Name, n2("Empty", "rec")))
        {
            return crate::compiler::lcnf::to_lcnf::visit_false_rec(m, e);
        }
        if is(&crate::compiler::closed!(
            Name,
            Name::str(Name::anonymous(), LString::new("lcUnreachable"))
        )) {
            return crate::compiler::lcnf::to_lcnf::visit_lc_unreachable(m, e);
        }
        if is(&crate::compiler::closed!(
            Name,
            Name::str(Name::anonymous(), LString::new("withPtrEq"))
        )) {
            return crate::compiler::lcnf::to_lcnf::visit_with_ptr_eq(m, e);
        }
        let ci = crate::meta::cases_info::exports::get_cases_info_q(
            m.inner_mut().inner_mut(),
            decl_name.clone(),
        )?;
        if let Some(ci) = ci.get() {
            return crate::compiler::lcnf::to_lcnf::visit_cases(m, ci.clone(), e);
        }
        let arity = crate::compiler::lcnf::util::entries::get_ctor_arity_q(
            m.inner_mut().inner_mut(),
            decl_name.clone(),
        )?;
        if let Some(arity) = arity.get() {
            return crate::compiler::lcnf::to_lcnf::visit_ctor(m, arity, e);
        }
        let env = m.inner().inner().env();
        if crate::core::aux_recursor::is_no_confusion(env.clone(), decl_name.clone()) {
            return crate::compiler::lcnf::to_lcnf::visit_no_confusion(m, e);
        }
        if let Some(pi) = crate::core::proj_fns::get_projection_fn_info_q(env, decl_name).get() {
            return crate::compiler::lcnf::to_lcnf::visit_proj_fn(m, pi, e);
        }
        let args = LArray::from_vec(e.get_app_args());
        return visit_app_default_const(m, f, args);
    }
    let args = LArray::from_vec(e.get_app_args());
    let r = without_expected_type(m, |m| crate::compiler::lcnf::to_lcnf::visit(m, f))?;
    match r.view() {
        ArgView::Fvar { fvar_id } => {
            let fv = fvar_id.clone();
            let args_new = visit_app_args(m, args)?;
            crate::compiler::lcnf::to_lcnf::let_value_to_arg(m, LetValue::fvar(fv, args_new), x())
        }
        _ => Ok(Arg::erased()),
    }
}

/// `mkAuxFunDecl`'s default binder prefix, `_f`.
fn f_name() -> Name {
    crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("_f")))
}

/// `toLCNF.visitLambda`: an eta-reducible implicit lambda's body visited (unless it must be
/// eta-expanded), else an auxiliary function declaration (built in a new scope) bound in the
/// sequence.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitLambda",
    boxed
)]
pub fn visit_lambda(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    let b = eta_reduce_implicit(e.clone());
    let env = m.inner().inner().env();
    if !matches!(b.view(), ExprView::Lam { .. }) && !must_eta_expand(env, &b) {
        return crate::compiler::lcnf::to_lcnf::visit(m, b);
    }
    let scope = Closure::from_monadic_fn_with::<lean_types::monad::ToLcnfFamily>(
        vec![e.into_obj()],
        0,
        |m, caps, _| {
            (|| -> Res<Obj> {
                let e = <Expr as Value>::cast_ref(&caps[0]).clone();
                let r = visit_lambda_top(m, e)?;
                let ps = r.fst().clone();
                let (body, e_type) = (r.snd().fst().clone(), r.snd().snd().clone());
                let arg = with_expected_type(m, e_type, |m| {
                    crate::compiler::lcnf::to_lcnf::visit(m, body)
                })?;
                let c = crate::compiler::lcnf::to_lcnf::to_code(m, arg)?;
                let decl = crate::compiler::lcnf::infer_type::entries::mk_aux_fun_decl(
                    m.inner_mut(),
                    ps,
                    c,
                    f_name(),
                )?;
                Ok(decl.into_obj())
            })()
            .map_err(Value::into_obj)
        },
    );
    let decl: lean_types::lean::compiler::lcnf::basic::FunDecl = ::lean_obj::retype(
        crate::compiler::lcnf::to_lcnf::with_new_scope_entry(m, scope.into_obj())?,
    );
    crate::compiler::lcnf::to_lcnf::push_element(
        m,
        lean_types::lean::compiler::lcnf::to_lcnf::Element::r#fun(decl.clone()),
    )?;
    Ok(Arg::fvar(decl.fvar_id().clone()))
}

/// A `Nat` index (an array position or count; small in practice).
fn idx(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |n| n as usize)
}

/// `xs[i]!`, in bounds by construction at every use.
fn at<T: Value + Clone>(xs: &LArray<T>, i: usize) -> T {
    xs.get(i).cloned().expect("ToLCNF: an index in bounds")
}

/// `toLCNF.visitCases`: a `casesOn` application. Lean runs `isInductivePredicateVal` and the
/// constructor telescope with `MetaM.run'` (the default context); `liftMetaM` differs only by the
/// local context, which those closed terms and the telescope's own variables do not depend on.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitCases",
    boxed
)]
pub fn visit_cases(
    m: &mut ToLcnfM<'_>,
    cases_info: lean_types::lean::meta::cases_info::CasesInfo,
    e: Expr,
) -> Res<Arg> {
    use lean_types::lean::meta::cases_info::{CasesAltInfoView, CasesInfoApi};
    // `etaIfUnderApplied e casesInfo.arity do ...`
    let arity0 = cases_info.arity().clone();
    let num_args = Nat::small(e.get_app_num_args());
    if num_args < arity0 {
        let e = crate::compiler::lcnf::to_lcnf::eta_expand_n(m, e, arity0.sub(&num_args))?;
        return crate::compiler::lcnf::to_lcnf::visit(m, e);
    }
    let args = LArray::from_vec(e.get_app_args());
    let motive = at(&args, idx(cases_info.motive_pos()));
    let max_args = Nat::small(args.len()).sub(&arity0);
    let nproofs: Nat = lift_meta(m, move |meta| {
        crate::compiler::lcnf::to_lcnf::count_proof_over_app(meta, motive.clone(), max_args.clone())
    })?;
    let arity = arity0.add(&nproofs);
    let prefix = LArray::from_vec(args.iter().take(idx(&arity)).cloned().collect());
    let app = crate::data::vocab::expr::mk_app_n(e.get_app_fn().clone(), &prefix);
    let ty = infer_type(m, &app)?;
    let mut result_type = to_lcnf_type(m, ty)?;
    let type_name = cases_info.ind_name().clone();
    let env = m.inner().inner().env();
    let info = crate::env::environment::find_q(env.clone(), type_name.clone(), false);
    let Some(lean_types::lean::declaration::ConstantInfoView::InductInfo { val: ind_val }) =
        info.get().map(|c| c.view())
    else {
        unreachable!("visitCases: not an inductive type");
    };
    let ind_val = ind_val.clone();
    if cases_info.alt_num_params().is_empty() {
        // `casesOn` of an empty type.
        return crate::compiler::lcnf::to_lcnf::mk_unreachable(m, result_type);
    }
    let iv = ind_val.clone();
    let is_pred: lean_types::Boxed<bool> = lift_meta(m, move |meta| {
        crate::meta::basic_misc::exports::is_inductive_predicate_val(meta, iv.clone())
            .map(lean_types::Boxed::new)
    })?;
    if is_pred.get() {
        let num_params = idx(ind_val.num_params());
        let ctor0 = ind_val
            .ctors()
            .iter()
            .next()
            .cloned()
            .expect("visitCases: an inductive predicate with one constructor");
        let ctor_info = crate::env::environment::find_q(env, ctor0, false);
        let Some(lean_types::lean::declaration::ConstantInfoView::CtorInfo { val: ctor_val }) =
            ctor_info.get().map(|c| c.view())
        else {
            unreachable!("visitCases: not a constructor");
        };
        let ctor_type = ctor_val.to_constant_val().r#type().clone();
        let alt0 = at(cases_info.alt_num_params(), 0);
        let CasesAltInfoView::Ctor { num_fields, .. } = alt0.view() else {
            unreachable!("visitCases: not a constructor alternative");
        };
        let num_ctor_fields = idx(num_fields);
        let k = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
            vec![args.clone().into_obj()],
            2,
            move |meta, caps, a| {
                (|| -> Res<Obj> {
                    let outer = <LArray<Expr> as Value>::cast_ref(&caps[0]);
                    let params = LArray::<Expr>::from_obj(a[0].clone());
                    let ind_app = Expr::from_obj(a[1].clone());
                    let fa = crate::data::vocab::expr::get_app_fn_args(ind_app);
                    let index_args: Vec<Expr> = fa.snd().iter().skip(num_params).cloned().collect();
                    let mut field_args = Vec::with_capacity(num_ctor_fields);
                    for i in 0..num_ctor_fields {
                        let p = at(&params, num_params + i);
                        let field = match index_args
                            .iter()
                            .position(|x| slean_leanobj::expr_eq::expr_eqv(x, &p))
                        {
                            Some(j) => at(outer, num_params + 1 + j),
                            None => {
                                let ExprView::Fvar { fvar_id } = p.view() else {
                                    unreachable!(
                                        "visitCases: a telescope parameter is a free variable"
                                    );
                                };
                                let ty = crate::meta::meta_basic::exports::fvar_id_get_type(
                                    meta,
                                    fvar_id.clone(),
                                )?;
                                mk_lc_proof(ty)
                            }
                        };
                        field_args.push(field);
                    }
                    Ok(LArray::from_vec(field_args).into_obj())
                })()
                .map_err(Value::into_obj)
            },
        );
        let k = k.into_obj();
        let field_args: LArray<Expr> = ::lean_obj::retype(lift_meta(m, move |meta| {
            crate::meta::scoped::exports::forall_telescope_imp(
                meta,
                ctor_type.clone(),
                k.clone(),
                false,
                false,
            )
        })?);
        let f = at(&args, idx(cases_info.alts_range().lower()));
        let app = crate::data::vocab::expr::mk_app_n(f, &field_args);
        if Nat::small(args.len()) == arity0 {
            return crate::compiler::lcnf::to_lcnf::visit(m, app);
        }
        return without_expected_type(m, |m| {
            let np = nproofs.clone();
            let app = lift_meta(m, move |meta| {
                mk_proof_over_app(meta, app.clone(), np.clone())
            })?;
            let result = crate::compiler::lcnf::to_lcnf::visit(m, app)?;
            mk_over_application(m, result, &args, arity)
        });
    }
    let discr_e = at(&args, idx(cases_info.discr_pos()));
    let discr = without_expected_type(m, |m| {
        crate::compiler::lcnf::to_lcnf::visit_app_arg(m, discr_e)
    })?;
    let discr_fvar = match discr.view() {
        ArgView::Fvar { fvar_id } => fvar_id.clone(),
        _ => crate::compiler::lcnf::to_lcnf::mk_aux_let_decl(m, LetValue::erased(), x())?,
    };
    let range = cases_info.alts_range();
    let (lo, hi) = (idx(range.lower()), idx(range.upper()));
    let mut alts = Vec::new();
    for (i, alt_info) in (lo..hi).zip(cases_info.alt_num_params().iter()) {
        let r = crate::compiler::lcnf::to_lcnf::visit_alt(
            m,
            alt_info.clone(),
            at(&args, i),
            nproofs.clone(),
        )?;
        result_type =
            crate::compiler::lcnf::types::entries::join_types(r.fst().clone(), result_type);
        alts.push(r.snd().clone());
    }
    let cases = lean_types::lean::compiler::lcnf::basic::Cases::mk(
        type_name,
        result_type.clone(),
        discr_fvar,
        LArray::from_vec(alts),
    );
    let aux = crate::compiler::lcnf::compiler_m_ports::entries::mk_aux_param(
        m.inner_mut(),
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        result_type,
        false,
    )?;
    crate::compiler::lcnf::to_lcnf::push_element(
        m,
        lean_types::lean::compiler::lcnf::to_lcnf::Element::cases(aux.clone(), cases),
    )?;
    let result = Arg::fvar(aux.fvar_id().clone());
    without_expected_type(m, |m| mk_over_application(m, result, &args, arity))
}

/// `etaIfUnderApplied e arity k` with a Rust continuation: `e` eta-expanded to `arity` arguments
/// and visited when it has fewer, else `k`.
fn eta_or(
    m: &mut ToLcnfM<'_>,
    e: &Expr,
    arity: usize,
    k: impl FnOnce(&mut ToLcnfM<'_>) -> Res<Arg>,
) -> Res<Arg> {
    let n = e.get_app_num_args();
    if n < arity {
        let e = crate::compiler::lcnf::to_lcnf::eta_expand_n(m, e.clone(), Nat::small(arity - n))?;
        return crate::compiler::lcnf::to_lcnf::visit(m, e);
    }
    k(m)
}

/// `Name.getPrefix`
fn name_prefix(n: &Name) -> Name {
    match n.view() {
        lean_types::init::prelude::NameView::Str { pre, .. }
        | lean_types::init::prelude::NameView::Num { pre, .. } => pre.clone(),
        _ => n.clone(),
    }
}

/// `toLCNF.visitEqRec`: the minor premise, over-applied to the extra arguments.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitEqRec",
    boxed
)]
pub fn visit_eq_rec(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    without_expected_type(m, |m| {
        eta_or(m, &e, 6, |m| {
            let args = LArray::from_vec(e.get_app_args());
            let ndrec = crate::data::vocab::expr::is_app_of(
                &e,
                &crate::compiler::closed!(Name, n2("Eq", "rec")),
            ) || crate::data::vocab::expr::is_app_of(
                &e,
                &crate::compiler::closed!(Name, n2("Eq", "ndrec")),
            );
            let minor =
                crate::compiler::lcnf::to_lcnf::visit(m, at(&args, if ndrec { 3 } else { 5 }))?;
            mk_over_application(m, minor, &args, Nat::small(6))
        })
    })
}

/// `toLCNF.visitHEqRec`: as `visitEqRec`, for `HEq`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitHEqRec",
    boxed
)]
pub fn visit_h_eq_rec(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    without_expected_type(m, |m| {
        eta_or(m, &e, 7, |m| {
            let args = LArray::from_vec(e.get_app_args());
            let ndrec = crate::data::vocab::expr::is_app_of(
                &e,
                &crate::compiler::closed!(Name, n2("HEq", "rec")),
            ) || crate::data::vocab::expr::is_app_of(
                &e,
                &crate::compiler::closed!(Name, n2("HEq", "ndrec")),
            );
            let minor =
                crate::compiler::lcnf::to_lcnf::visit(m, at(&args, if ndrec { 3 } else { 6 }))?;
            mk_over_application(m, minor, &args, Nat::small(7))
        })
    })
}

/// `unreachable` at `e`'s LCNF type (`visitFalseRec`, `visitLcUnreachable`).
fn unreachable_at(m: &mut ToLcnfM<'_>, e: &Expr, arity: usize) -> Res<Arg> {
    without_expected_type(m, |m| {
        eta_or(m, e, arity, |m| {
            let ty = infer_type(m, e)?;
            let ty = to_lcnf_type(m, ty)?;
            crate::compiler::lcnf::to_lcnf::mk_unreachable(m, ty)
        })
    })
}

/// `toLCNF.visitFalseRec`
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitFalseRec",
    boxed
)]
pub fn visit_false_rec(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    unreachable_at(m, &e, 2)
}

/// `toLCNF.visitLcUnreachable`
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitLcUnreachable",
    boxed
)]
pub fn visit_lc_unreachable(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    unreachable_at(m, &e, 1)
}

/// `toLCNF.visitAndIffRecCore`: the minor premise applied to proofs of both sides, then to the
/// extra arguments.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitAndIffRecCore",
    boxed
)]
pub fn visit_and_iff_rec_core(m: &mut ToLcnfM<'_>, e: Expr, minor_pos: &Nat) -> Res<Arg> {
    without_expected_type(m, |m| {
        eta_or(m, &e, 5, |m| {
            let args = e.get_app_args();
            let ha = mk_lc_proof(args[0].clone());
            let hb = mk_lc_proof(args[1].clone());
            let minor = args
                .get(idx(minor_pos))
                .cloned()
                .expect("visitAndIffRecCore: the minor premise in bounds");
            let minor = crate::data::vocab::expr2::beta(minor, LArray::from_vec(vec![ha, hb]));
            let rest = LArray::from_vec(args.iter().skip(5).cloned().collect());
            crate::compiler::lcnf::to_lcnf::visit(
                m,
                crate::data::vocab::expr::mk_app_n(minor, &rest),
            )
        })
    })
}

/// `toLCNF.visitQuotLift`: `f` applied to `Quot.lcInv`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitQuotLift",
    boxed
)]
pub fn visit_quot_lift(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    without_expected_type(m, |m| {
        eta_or(m, &e, 6, |m| {
            let args = LArray::from_vec(e.get_app_args());
            let alpha = crate::compiler::lcnf::to_lcnf::visit_app_arg(m, at(&args, 0))?;
            let r = crate::compiler::lcnf::to_lcnf::visit_app_arg(m, at(&args, 1))?;
            let f = crate::compiler::lcnf::to_lcnf::visit_app_arg(m, at(&args, 3))?;
            let q = crate::compiler::lcnf::to_lcnf::visit_app_arg(m, at(&args, 5))?;
            let ExprView::Const { us, .. } = e.get_app_fn().view() else {
                unreachable!("visitQuotLift: not a constant");
            };
            let u = us
                .iter()
                .next()
                .cloned()
                .expect("visitQuotLift: Quot.lift's two universes");
            let inv = LetValue::r#const(
                crate::compiler::closed!(Name, n2("Quot", "lcInv")),
                lean_types::List::from_vec(vec![u]),
                LArray::from_vec(vec![alpha, r, q]),
            );
            let invq = crate::compiler::lcnf::to_lcnf::mk_aux_let_decl(m, inv, x())?;
            match f.view() {
                ArgView::Fvar { fvar_id } => {
                    let v =
                        LetValue::fvar(fvar_id.clone(), LArray::from_vec(vec![Arg::fvar(invq)]));
                    let app = crate::compiler::lcnf::to_lcnf::let_value_to_arg(m, v, x())?;
                    mk_over_application(m, app, &args, Nat::small(6))
                }
                ArgView::Erased => Ok(Arg::erased()),
                _ => unreachable!("visitQuotLift: a type as the lifted function"),
            }
        })
    })
}

/// `toLCNF.visitProjFn`: a runtime builtin structure's projection function stays a constant's
/// application; the others are unfolded (their value, beta-reduced) and visited.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitProjFn",
    boxed
)]
pub fn visit_proj_fn(
    m: &mut ToLcnfM<'_>,
    proj_info: &lean_types::lean::proj_fns::ProjectionFunctionInfo,
    e: Expr,
) -> Res<Arg> {
    use lean_types::lean::proj_fns::ProjectionFunctionInfoApi;
    let type_name = name_prefix(proj_info.view().ctor_name);
    if crate::compiler::lcnf::util::is_runtime_builtin_type(&type_name) {
        let num_args = e.get_app_num_args();
        let arity = idx(proj_info.num_params()) + 1;
        if num_args < arity {
            let e =
                crate::compiler::lcnf::to_lcnf::eta_expand_n(m, e, Nat::small(arity - num_args))?;
            return crate::compiler::lcnf::to_lcnf::visit(m, e);
        }
        return visit_app_default_const(
            m,
            e.get_app_fn().clone(),
            LArray::from_vec(e.get_app_args()),
        );
    }
    let ExprView::Const { decl_name, us } = e.get_app_fn().view() else {
        unreachable!("visitProjFn: not a constant");
    };
    let (decl_name, us) = (decl_name.clone(), us.clone());
    let env = m.inner().inner().env();
    let info = crate::env::environment::find_q(env, decl_name, false);
    let Some(info) = info.get().cloned() else {
        unreachable!("visitProjFn: getProjectionFnInfo? found the constant");
    };
    let f = crate::env::core_m_ops::instantiate_value_level_params(
        m.inner_mut().inner_mut(),
        &info,
        us,
        false,
    )?;
    crate::compiler::lcnf::to_lcnf::visit(
        m,
        crate::data::vocab::expr2::beta(f, LArray::from_vec(e.get_app_args())),
    )
}

/// `toLCNF.visitCtor`: a constructor's application, its parameters visited with
/// `ignoreNoncomputable` on.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitCtor",
    boxed
)]
pub fn visit_ctor(m: &mut ToLcnfM<'_>, arity: &Nat, e: Expr) -> Res<Arg> {
    use lean_types::lean::declaration::ConstructorValApi;
    let arity = idx(arity);
    without_expected_type(m, |m| {
        eta_or(m, &e, arity, |m| {
            let f = e.get_app_fn().clone();
            let args = LArray::from_vec(e.get_app_args());
            let env = m.inner().inner().env();
            let ExprView::Const { decl_name, us } = f.view() else {
                unreachable!("visitCtor: not a constant");
            };
            let (decl_name, us) = (decl_name.clone(), us.clone());
            let found = crate::env::environment::find_q(env.clone(), decl_name.clone(), false);
            let num_params = match found.get().map(|c| c.view()) {
                Some(lean_types::lean::declaration::ConstantInfoView::CtorInfo { val }) => {
                    Some(idx(val.num_params()))
                }
                _ => None,
            };
            // `args.mapIdxM`: the same (empty) array object when empty.
            let args_new: LArray<Arg> = if args.is_empty() {
                LArray::from_obj(args.into_obj())
            } else {
                let mut v = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    let ignore =
                        m.ctx().ignore_noncomputable() || num_params.is_some_and(|n| i < n);
                    let ctx = m.ctx().clone().with_ignore_noncomputable(ignore);
                    v.push(m.with_ctx(&ctx, |m| {
                        crate::compiler::lcnf::to_lcnf::visit_app_arg(m, a.clone())
                    })?);
                }
                LArray::from_vec(v)
            };
            if crate::compiler_ir::compiler::never_extract_attr::has_never_extract_attribute(
                env,
                decl_name.clone(),
            ) {
                m.state().update(|s| s.with_should_cache(false));
            }
            crate::compiler::lcnf::to_lcnf::let_value_to_arg(
                m,
                LetValue::r#const(decl_name, us, args_new),
                x(),
            )
        })
    })
}

/// `CacheKey`'s derived `Hashable` and `BEq` instances (Lean's own), for the translation cache.
struct CacheKeyOps;

impl slean_rt::containers::key::KeyOps for CacheKeyOps {
    fn hash(&self, k: &Obj) -> u64 {
        ::lean_types::lean::compiler::lcnf::to_lcnf::private_lean_compiler_lcnf_to_lcnf_0_lean_compiler_lcnf_to_lcnf_inst_hashable_cache_key_hash::<crate::data::derive_rt::Rt>(lean_types::lean::compiler::lcnf::to_lcnf::CacheKey::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        use lean_types::lean::compiler::lcnf::to_lcnf::CacheKey;
        ::lean_types::lean::compiler::lcnf::to_lcnf::private_lean_compiler_lcnf_to_lcnf_0_lean_compiler_lcnf_to_lcnf_inst_beq_cache_key_beq::<crate::data::derive_rt::Rt>(CacheKey::cast_ref(a), CacheKey::cast_ref(b))
    }
}

/// `withIncRecDepth x` at `ToLCNF.M`: `throwMaxRecDepthAt` at the limit, else `x` with the Core
/// context one level deeper.
fn with_inc_rec_depth(
    m: &mut ToLcnfM<'_>,
    f: impl FnOnce(&mut ToLcnfM<'_>) -> Res<Arg>,
) -> Res<Arg> {
    let core = m.inner().inner();
    let ctx = core.ctx();
    let curr = ctx.curr_rec_depth().to_small().unwrap_or(usize::MAX);
    let max = ctx
        .to_cold()
        .max_rec_depth()
        .to_small()
        .unwrap_or(usize::MAX);
    // a maximum of `0` is no limit (Lean/Exception.lean's `withIncRecDepth`)
    if max != 0 && curr == max {
        return Err(crate::core::rt::core_m::max_rec_depth_error(core.ref_()));
    }
    let deeper = crate::core::rt::core_m::copy_of(ctx).with_curr_rec_depth(Nat::small(curr + 1));
    m.with_inner(|cm| cm.map_inner(|core| core.reborrow_with_ctx(&deeper)), f)
}

/// `toLCNF.visit`: proofs and type formers erased, the rest through `visitCore`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visit",
    boxed
)]
pub fn visit(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    with_inc_rec_depth(m, |m| {
        if is_lc_proof(&e) {
            return Ok(Arg::erased());
        }
        let ty = infer_type(m, &e)?;
        if is_prop(m, &ty)? {
            return Ok(Arg::erased());
        }
        if is_type_former_type(m, ty)? {
            return Ok(Arg::erased());
        }
        crate::compiler::lcnf::to_lcnf::visit_core(m, e)
    })
}

/// `toLCNF.visitCore`: cached by expression, expected type and `ignoreNoncomputable` (Lean's
/// `PHashMap` with the key's own instances), unless a `never_extract` constant turned caching off.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitCore",
    boxed
)]
pub fn visit_core(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    use lean_types::lean::compiler::lcnf::to_lcnf::{CacheKey, CacheKeyApi, StateApi};
    use slean_rt::containers::phash_map::raw;
    use slean_rt::containers::tree_set::TreeSetExt;
    with_inc_rec_depth(m, |m| {
        let key = CacheKey::mk(
            e.clone(),
            m.ctx().expected_type().clone(),
            m.ctx().ignore_noncomputable(),
        );
        let h = ::lean_types::lean::compiler::lcnf::to_lcnf::private_lean_compiler_lcnf_to_lcnf_0_lean_compiler_lcnf_to_lcnf_inst_hashable_cache_key_hash::<crate::data::derive_rt::Rt>(&key);
        let hit = m.with_state(|s| {
            raw::find_entry_aux(&CacheKeyOps, s.cache(), h, key.obj())
                .map(|(_, v)| Arg::from_obj(v.clone()))
        });
        if let Some(arg) = hit {
            return Ok(arg);
        }
        let r = match e.view() {
            ExprView::App { .. } | ExprView::Const { .. } => {
                crate::compiler::lcnf::to_lcnf::visit_app(m, e.clone())?
            }
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => crate::compiler::lcnf::to_lcnf::visit_proj(
                m,
                type_name.clone(),
                idx.clone(),
                r#struct.clone(),
            )?,
            ExprView::Mdata { data_0, expr } => {
                crate::compiler::lcnf::to_lcnf::visit_m_data(m, data_0, expr.clone())?
            }
            ExprView::Lam { .. } => crate::compiler::lcnf::to_lcnf::visit_lambda(m, e.clone())?,
            ExprView::LetE { .. } => crate::compiler::lcnf::to_lcnf::visit_let(
                m,
                e.clone(),
                LArray::from_vec(Vec::new()),
            )?,
            ExprView::Lit { a0 } => crate::compiler::lcnf::to_lcnf::visit_lit(m, a0.clone())?,
            ExprView::Fvar { fvar_id } => {
                let erased = m.with_state(|s| {
                    s.to_any().contains(
                        |a, b| slean_rt::containers::name::quick_cmp(a.name(), b.name()),
                        fvar_id,
                    )
                });
                if erased {
                    Arg::erased()
                } else {
                    Arg::fvar(fvar_id.clone())
                }
            }
            _ => unreachable!("visitCore: a binder type, metavariable, bound variable or sort"),
        };
        let value = r.clone();
        m.state().update(|s| {
            if !s.should_cache() {
                return s;
            }
            // The state's reference released first, so the insert updates the map in place.
            let c = s.cache().clone();
            let s = s.with_cache(Obj::boxed(0));
            let c = raw::insert_aux(&CacheKeyOps, c, h, 1, key.into_obj(), value.into_obj());
            s.with_cache(c)
        });
        Ok(r)
    })
}

/// `ToLCNF.cleanupBinderName`: a name with macro scopes becomes a fresh binder name for its
/// erasure.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.cleanupBinderName", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn cleanup_binder_name(
    m: &mut lean_types::monad::CompilerM<'_>,
    binder_name: Name,
) -> Res<Name> {
    if slean_init::core_data::init::prelude::name_has_macro_scopes(&binder_name) {
        let n = slean_init::core_data::init::prelude::name_erase_macro_scopes(&binder_name);
        return crate::compiler::lcnf::compiler_m_ports::entries::mk_fresh_binder_name(m, n);
    }
    Ok(binder_name)
}

/// A placeholder for a state field taken out for an in-place update (never seen by Lean).
fn hole<T: Value>() -> T {
    T::from_obj(Obj::boxed(0))
}

/// `ToLCNF.mkParam`: an LCNF parameter at the LCNF form of `type`, its Lean type recorded in the
/// state's local context.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.mkParam", boxed, red_arg(x0, x1, x2, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn mk_param(m: &mut ToLcnfM<'_>, binder_name: Name, ty: Expr, borrow: bool) -> Res<Param> {
    use lean_types::lean::compiler::lcnf::to_lcnf::StateApi;
    let binder_name = cleanup_binder_name(m.inner_mut(), binder_name)?;
    let ty_lcnf = to_lcnf_type(m, ty.clone())?;
    let p = crate::compiler::lcnf::compiler_m_ports::entries::mk_param(
        m.inner_mut(),
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        binder_name.clone(),
        ty_lcnf,
        borrow,
    )?;
    let fvar_id = p.fvar_id().clone();
    m.state().update(|s| {
        // The state's reference released first, so the local context is extended in place.
        let lctx = s.lctx().clone();
        let s = s.with_lctx(hole());
        s.with_lctx(crate::data::vocab::local_context::mk_local_decl(
            lctx,
            fvar_id,
            binder_name,
            ty,
            lean_types::lean::expr::BinderInfo::Default,
            lean_types::lean::local_context::LocalDeclKind::Default,
        ))
    });
    Ok(p)
}

/// `ToLCNF.mkLetDecl`: an LCNF let declaration binding `arg` (a free variable's value, else
/// erased), recorded in the local context and appended to the sequence.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.mkLetDecl", boxed, red_arg(x0, x1, x2, x3, x4 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn mk_let_decl(
    m: &mut ToLcnfM<'_>,
    binder_name: Name,
    ty: Expr,
    value: Expr,
    ty_lcnf: Expr,
    arg: &Arg,
) -> Res<lean_types::lean::compiler::lcnf::basic::LetDecl> {
    use lean_types::lean::compiler::lcnf::to_lcnf::{Element, StateApi};
    let binder_name = cleanup_binder_name(m.inner_mut(), binder_name)?;
    let value_lcnf = match arg.view() {
        ArgView::Fvar { fvar_id } => LetValue::fvar(fvar_id.clone(), LArray::from_vec(Vec::new())),
        _ => LetValue::erased(),
    };
    let decl = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
        m.inner_mut(),
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        binder_name.clone(),
        ty_lcnf,
        value_lcnf,
    )?;
    let fvar_id = decl.fvar_id().clone();
    let elem = Element::r#let(decl.clone());
    m.state().update(|s| {
        // The state's references released first, so both are extended in place.
        let (lctx, seq) = (s.lctx().clone(), s.seq().clone());
        let s = s.with_lctx(hole()).with_seq(hole());
        let lctx = crate::data::vocab::local_context::mk_let_decl(
            lctx,
            fvar_id,
            binder_name,
            ty,
            value,
            false,
            lean_types::lean::local_context::LocalDeclKind::Default,
        );
        s.with_lctx(lctx).with_seq(seq.push(elem))
    });
    Ok(decl)
}

/// `ToLCNF.visitBoundedLambda`: up to `n` leading binders of `e` as parameters, and the body.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.visitBoundedLambda", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn visit_bounded_lambda(
    m: &mut ToLcnfM<'_>,
    e: Expr,
    n: Nat,
) -> Res<lean_types::Prod<LArray<Param>, Expr>> {
    visit_bounded_lambda_go(
        m,
        e,
        n,
        LArray::from_vec(Vec::new()),
        LArray::from_vec(Vec::new()),
    )
}

/// `ToLCNF.visitBoundedLambda.go e n xs ps`: from parameters `ps` (as expressions `xs`).
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.visitBoundedLambda.go", boxed, red_arg(x0, x1, x2, x3, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn visit_bounded_lambda_go(
    m: &mut ToLcnfM<'_>,
    e: Expr,
    n: Nat,
    xs: LArray<Expr>,
    ps: LArray<Param>,
) -> Res<lean_types::Prod<LArray<Param>, Expr>> {
    let (mut e, mut n) = (e, n);
    let mut xs = xs;
    let mut ps = ps;
    while n != Nat::small(0) {
        let ExprView::Lam {
            binder_name,
            binder_type,
            body,
            ..
        } = e.view()
        else {
            break;
        };
        let (binder_name, body) = (binder_name.clone(), body.clone());
        let ty = slean_leanobj::instantiate::instantiate_rev(binder_type, &xs);
        let borrow = crate::compiler_ir::compiler::borrowed_annotation::is_marked_borrowed(&ty);
        let p = mk_param(m, binder_name, ty, borrow)?;
        xs = xs.push(Expr::fvar(p.fvar_id().clone()));
        ps = ps.push(p);
        e = body;
        n = n.sub(&Nat::small(1));
    }
    Ok(lean_types::Prod::new(
        ps,
        slean_leanobj::instantiate::instantiate_rev(&e, &xs),
    ))
}

/// `ToLCNF.visitLambda`: the leading binders of `e` as parameters (borrowed also when the expected
/// type's binder is), the body, and the body's expected type.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.visitLambda",
    boxed
)]
pub fn visit_lambda_top(
    m: &mut ToLcnfM<'_>,
    e: Expr,
) -> Res<lean_types::Prod<LArray<Param>, lean_types::Prod<Expr, lean_types::Option<Expr>>>> {
    let e_type = m.ctx().expected_type().clone();
    visit_lambda_go(
        m,
        e,
        LArray::from_vec(Vec::new()),
        LArray::from_vec(Vec::new()),
        e_type,
    )
}

/// `ToLCNF.visitLambda.go e xs ps eType?`: from parameters `ps` (as expressions `xs`) and the
/// remaining expected type.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.visitLambda.go",
    boxed
)]
pub fn visit_lambda_go(
    m: &mut ToLcnfM<'_>,
    e: Expr,
    xs: LArray<Expr>,
    ps: LArray<Param>,
    e_type: lean_types::Option<Expr>,
) -> Res<lean_types::Prod<LArray<Param>, lean_types::Prod<Expr, lean_types::Option<Expr>>>> {
    let mut e_type: Option<Expr> = e_type.get().cloned();
    let mut e = e;
    let mut xs = xs;
    let mut ps = ps;
    loop {
        let ExprView::Lam {
            binder_name,
            binder_type,
            body,
            ..
        } = e.view()
        else {
            break;
        };
        let (binder_name, body) = (binder_name.clone(), body.clone());
        let ty = slean_leanobj::instantiate::instantiate_rev(binder_type, &xs);
        let forall = e_type.as_ref().and_then(|t| match t.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => Some((binder_type.clone(), body.clone())),
            _ => None,
        });
        let p = match forall {
            Some((ty2, rest)) => {
                let borrow =
                    crate::compiler_ir::compiler::borrowed_annotation::is_marked_borrowed(&ty)
                        || crate::compiler_ir::compiler::borrowed_annotation::is_marked_borrowed(
                            &ty2,
                        );
                e_type = Some(rest);
                mk_param(m, binder_name, ty, borrow)?
            }
            None => {
                let borrow =
                    crate::compiler_ir::compiler::borrowed_annotation::is_marked_borrowed(&ty);
                e_type = None;
                mk_param(m, binder_name, ty, borrow)?
            }
        };
        xs = xs.push(Expr::fvar(p.fvar_id().clone()));
        ps = ps.push(p);
        e = body;
    }
    let body = slean_leanobj::instantiate::instantiate_rev(&e, &xs);
    let e_type = match e_type {
        Some(t) => lean_types::Option::some(slean_leanobj::instantiate::instantiate_rev(&t, &xs)),
        None => lean_types::Option::none(),
    };
    Ok(lean_types::Prod::new(
        ps,
        lean_types::Prod::new(body, e_type),
    ))
}

/// `toLCNF.visitAlt`: a `casesOn` alternative, built in a new scope (Lean's `withNewScope` running
/// a Rust closure), with its LCNF type.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitAlt",
    boxed
)]
pub fn visit_alt(
    m: &mut ToLcnfM<'_>,
    info: lean_types::lean::meta::cases_info::CasesAltInfo,
    e: Expr,
    nproofs: Nat,
) -> Res<lean_types::Prod<Expr, lean_types::lean::compiler::lcnf::basic::Alt>> {
    let scope = Closure::from_monadic_fn_with::<lean_types::monad::ToLcnfFamily>(
        vec![info.into_obj(), e.into_obj(), nproofs.into_obj()],
        0,
        |m, caps, _| {
            let info =
                <lean_types::lean::meta::cases_info::CasesAltInfo as Value>::cast_ref(&caps[0]);
            let e = <Expr as Value>::cast_ref(&caps[1]).clone();
            let nproofs = <Nat as Value>::cast_ref(&caps[2]);
            visit_alt_scoped(m, info, e, nproofs)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        },
    );
    ::lean_obj::retype_result(crate::compiler::lcnf::to_lcnf::with_new_scope_entry(
        m,
        scope.into_obj(),
    ))
}

/// `toLCNF.visitAlt`'s body, inside the new scope.
fn visit_alt_scoped(
    m: &mut ToLcnfM<'_>,
    info: &lean_types::lean::meta::cases_info::CasesAltInfo,
    e: Expr,
    nproofs: &Nat,
) -> Res<lean_types::Prod<Expr, lean_types::lean::compiler::lcnf::basic::Alt>> {
    use lean_types::lean::compiler::lcnf::basic::Alt;
    use lean_types::lean::compiler::lcnf::to_lcnf::StateApi;
    use lean_types::lean::meta::cases_info::CasesAltInfoView;
    use slean_rt::containers::tree_set::TreeSetExt;
    match info.view() {
        CasesAltInfoView::Default { num_hyps } => {
            let n = num_hyps.add(nproofs);
            let e = lift_meta(m, move |meta| mk_proof_over_app(meta, e.clone(), n.clone()))?;
            let arg = crate::compiler::lcnf::to_lcnf::visit(m, e)?;
            let c = crate::compiler::lcnf::to_lcnf::to_code(m, arg)?;
            let alt_type = crate::compiler::lcnf::infer_type::entries::code_infer_type(
                m.inner_mut(),
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                c.clone(),
            )?;
            Ok(lean_types::Prod::new(alt_type, Alt::default(c)))
        }
        CasesAltInfoView::Ctor {
            ctor_name,
            num_fields,
        } => {
            let (ctor_name, num_params) = (ctor_name.clone(), num_fields.clone());
            let np = num_params.clone();
            let r = without_expected_type(m, |m| visit_bounded_lambda(m, e, np))?;
            let (mut ps, mut e) = (r.fst().clone(), r.snd().clone());
            if Nat::small(ps.len()) < num_params {
                e = crate::compiler::lcnf::to_lcnf::eta_expand_n(
                    m,
                    e,
                    num_params.sub(&Nat::small(ps.len())),
                )?;
                let body = e.clone();
                let r = without_expected_type(m, |m| visit_lambda_top(m, body))?;
                // `ps ++ ps'`
                for p in r.fst().iter() {
                    ps = ps.push(p.clone());
                }
                e = r.snd().fst().clone();
            }
            // `ps.mapM`: the same (empty) array object when empty. Type-former fields join
            // `toAny`; every field's type has them replaced by `◾`.
            let ps = if ps.is_empty() {
                ps
            } else {
                let mut v = Vec::with_capacity(ps.len());
                for p in ps.iter() {
                    let ty = crate::compiler::lcnf::infer_type::entries::infer_type(
                        m.inner_mut(),
                        Expr::fvar(p.fvar_id().clone()),
                    )?;
                    if is_type_former_type(m, ty)? {
                        let fvar_id = p.fvar_id().clone();
                        m.state().update(|s| {
                            let to_any = s.to_any().clone();
                            let s = s.with_to_any(hole());
                            s.with_to_any(to_any.insert(
                                |a, b| slean_rt::containers::name::quick_cmp(a.name(), b.name()),
                                fvar_id,
                            ))
                        });
                    }
                    let ty = crate::compiler::lcnf::to_lcnf::apply_to_any_entry(m, p.r#type())?;
                    v.push(
                        crate::compiler::lcnf::compiler_m_ports::entries::update_param_imp(
                            m.inner_mut(),
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                            p.clone(),
                            ty,
                        )?,
                    );
                }
                LArray::from_vec(v)
            };
            let n = nproofs.clone();
            let e = lift_meta(m, move |meta| mk_proof_over_app(meta, e.clone(), n.clone()))?;
            let arg = crate::compiler::lcnf::to_lcnf::visit(m, e)?;
            let c = crate::compiler::lcnf::to_lcnf::to_code(m, arg)?;
            let alt_type = crate::compiler::lcnf::infer_type::entries::code_infer_type(
                m.inner_mut(),
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                c.clone(),
            )?;
            Ok(lean_types::Prod::new(alt_type, Alt::alt(ctor_name, ps, c)))
        }
        _ => unreachable!("visitAlt: a CasesAltInfo is a constructor or a default"),
    }
}

/// `mkAuxJpDecl`'s default binder prefix, `_jp`.
fn jp_name() -> Name {
    crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("_jp")))
}

/// `BindCasesM.State`: the `_alt.<idx>` variables' join points, in the order of Lean's
/// `FVarIdMap` (`Name.quickCmp` on the variables' names).
struct AltJps(
    Vec<(
        lean_types::lean::expr::FVarId,
        lean_types::lean::compiler::lcnf::basic::FunDecl,
    )>,
);

impl AltJps {
    fn pos(&self, f: &lean_types::lean::expr::FVarId) -> Result<usize, usize> {
        self.0
            .binary_search_by(|(k, _)| slean_rt::containers::name::quick_cmp(k.name(), f.name()))
    }
    fn get(
        &self,
        f: &lean_types::lean::expr::FVarId,
    ) -> Option<lean_types::lean::compiler::lcnf::basic::FunDecl> {
        self.pos(f).ok().map(|i| self.0[i].1.clone())
    }
    fn insert(
        &mut self,
        f: lean_types::lean::expr::FVarId,
        d: lean_types::lean::compiler::lcnf::basic::FunDecl,
    ) {
        match self.pos(&f) {
            Ok(i) => self.0[i].1 = d,
            Err(i) => self.0.insert(i, (f, d)),
        }
    }
    fn erase(&mut self, f: &lean_types::lean::expr::FVarId) {
        if let Ok(i) = self.pos(f) {
            self.0.remove(i);
        }
    }
}

/// `bindCases.findFun?`: the local function `f` names, directly or through `let` aliases.
fn find_fun(
    m: &mut lean_types::monad::CompilerM<'_>,
    f: &lean_types::lean::expr::FVarId,
) -> Res<Option<lean_types::lean::compiler::lcnf::basic::FunDecl>> {
    use lean_types::lean::compiler::lcnf::basic::LetValueView;
    let mut f = f.clone();
    loop {
        if let Some(d) = crate::compiler::lcnf::compiler_m_ports::entries::find_fun_decl_q(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
            &f,
        )?
        .get()
        {
            return Ok(Some(d.clone()));
        }
        let v = crate::compiler::lcnf::compiler_m_ports::entries::find_let_value_q(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
            &f,
        )?;
        match v.get().map(|v| v.view()) {
            Some(LetValueView::Fvar { fvar_id, args }) if args.is_empty() => f = fvar_id.clone(),
            _ => return Ok(None),
        }
    }
}

/// `bindCases.findFun? f`, exported.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.bindCases.findFun?", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn bind_cases_find_fun_q(
    m: &mut lean_types::monad::CompilerM<'_>,
    f: FVarId,
) -> Res<lean_types::Option<lean_types::lean::compiler::lcnf::basic::FunDecl>> {
    Ok(match find_fun(m, &f)? {
        Some(d) => lean_types::Option::some(d),
        None => lean_types::Option::none(),
    })
}

/// `bindCases.go`: `code` jumping to `jp` at its exits; a `let _x := _alt.<idx> args; return _x`
/// becomes a jump to an auxiliary join point calling `_alt.<idx>` (one per `_alt.<idx>`), placed
/// right after that variable's declaration.
fn bind_go(
    m: &mut lean_types::monad::CompilerM<'_>,
    jp: &lean_types::lean::compiler::lcnf::basic::FunDecl,
    s: &mut AltJps,
    code: lean_types::lean::compiler::lcnf::basic::Code,
) -> Res<lean_types::lean::compiler::lcnf::basic::Code> {
    use lean_types::lean::compiler::lcnf::basic::{AltView, Code, CodeView, LetValueView};
    use slean_rt::containers::hash_map::HashMapExt;
    match code.view() {
        CodeView::Let { decl, k } => {
            let (decl, k) = (decl.clone(), k.clone());
            if let CodeView::Return { fvar_id } = k.view()
                && decl.fvar_id().name() == fvar_id.name()
                && let LetValueView::Fvar { fvar_id: f, args } = decl.value().view()
            {
                let (f, args) = (f.clone(), args.clone());
                let binder_name =
                    crate::compiler::lcnf::compiler_m_ports::entries::get_binder_name(
                        m,
                        f.clone(),
                    )?;
                if name_prefix(&binder_name)
                    == crate::compiler::closed!(
                        Name,
                        Name::str(Name::anonymous(), LString::new("_alt"))
                    )
                    && let Some(fun_decl) = find_fun(m, &f)?
                {
                    crate::compiler::lcnf::compiler_m_ports::entries::erase_let_decl(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                        &decl,
                    )?;
                    if let Some(alt_jp) = s.get(&f) {
                        return Ok(Code::jmp(alt_jp.fvar_id().clone(), args));
                    }
                    let mut jp_params = Vec::new();
                    let mut subst = crate::compiler::lcnf::compiler_m::FVarSubst::empty();
                    let mut jp_args = Vec::new();
                    // `funDecl.params.size` may exceed `args.size`.
                    for param in fun_decl.params().iter().take(args.len()) {
                        let ty = crate::compiler::lcnf::compiler_m::norm_expr_imp(
                            &subst,
                            param.r#type(),
                            true,
                        );
                        let p = crate::compiler::lcnf::compiler_m_ports::entries::mk_aux_param(
                            m,
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                            ty,
                            false,
                        )?;
                        subst =
                            subst.insert(param.fvar_id().clone(), Arg::fvar(p.fvar_id().clone()));
                        jp_args.push(Arg::fvar(p.fvar_id().clone()));
                        jp_params.push(p);
                    }
                    let call = LetValue::fvar(f.clone(), LArray::from_vec(jp_args));
                    let let_decl = crate::compiler::lcnf::infer_type::entries::mk_aux_let_decl(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                        call,
                        x(),
                    )?;
                    let back = LArray::from_vec(vec![Arg::fvar(let_decl.fvar_id().clone())]);
                    let jp_value = Code::r#let(let_decl, Code::jmp(jp.fvar_id().clone(), back));
                    let alt_jp = crate::compiler::lcnf::infer_type::entries::mk_aux_jp_decl(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                        LArray::from_vec(jp_params),
                        jp_value,
                        jp_name(),
                    )?;
                    s.insert(f, alt_jp.clone());
                    return Ok(Code::jmp(alt_jp.fvar_id().clone(), args));
                }
            }
            let k = bind_go(m, jp, s, k)?;
            if let Some(alt_jp) = s.get(decl.fvar_id()) {
                s.erase(decl.fvar_id());
                return Ok(Code::r#let(decl, Code::jp(alt_jp, k)));
            }
            Ok(Code::r#let(decl, k))
        }
        CodeView::Fun { decl, k } => {
            let decl = decl.clone();
            Ok(Code::r#fun(decl, bind_go(m, jp, s, k.clone())?))
        }
        CodeView::Jp { decl, k } => {
            let (decl, k) = (decl.clone(), k.clone());
            let value = bind_go(m, jp, s, decl.value().clone())?;
            let ty = crate::compiler::lcnf::infer_type::entries::code_infer_param_type(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                decl.params().clone(),
                value.clone(),
            )?;
            let params = decl.params().clone();
            let decl = crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                decl,
                ty,
                params,
                value,
            )?;
            Ok(Code::jp(decl, bind_go(m, jp, s, k)?))
        }
        CodeView::Cases { cases } => {
            let c = cases.clone();
            // `c.alts.mapM`: the same (empty) array object when empty.
            let alts = if c.alts().is_empty() {
                c.alts().clone()
            } else {
                let mut v = Vec::with_capacity(c.alts().len());
                for alt in c.alts().iter() {
                    v.push(match alt.view() {
                        AltView::Alt {
                            ctor_name,
                            params,
                            code,
                        } => {
                            let (n, ps) = (ctor_name.clone(), params.clone());
                            lean_types::lean::compiler::lcnf::basic::Alt::alt(
                                n,
                                ps,
                                bind_go(m, jp, s, code.clone())?,
                            )
                        }
                        AltView::Default { code } => {
                            lean_types::lean::compiler::lcnf::basic::Alt::default(bind_go(
                                m,
                                jp,
                                s,
                                code.clone(),
                            )?)
                        }
                        _ => unreachable!("bindCases: a pure alternative"),
                    });
                }
                LArray::from_vec(v)
            };
            if alts.is_empty() {
                return crate::compiler::lcnf::compiler_m::throw_error(
                    m,
                    "`Code.bind` failed, empty `cases` found",
                );
            }
            let ty = crate::compiler::lcnf::infer_type::entries::mk_cases_result_type(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                alts.clone(),
            )?;
            Ok(Code::cases(
                lean_types::lean::compiler::lcnf::basic::Cases::mk(
                    c.type_name().clone(),
                    ty,
                    c.discr().clone(),
                    alts,
                ),
            ))
        }
        CodeView::Return { fvar_id } => {
            let back = LArray::from_vec(vec![Arg::fvar(fvar_id.clone())]);
            Ok(Code::jmp(jp.fvar_id().clone(), back))
        }
        _ => Ok(code),
    }
}

/// `bindCases`: `cases` jumping to `jpDecl` at each exit, its `_alt.<idx>` pre join points
/// promoted to proper join points.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.bindCases",
    boxed
)]
pub fn bind_cases(
    m: &mut lean_types::monad::CompilerM<'_>,
    jp_decl: lean_types::lean::compiler::lcnf::basic::FunDecl,
    cases: lean_types::lean::compiler::lcnf::basic::Cases,
) -> Res<lean_types::lean::compiler::lcnf::basic::Code> {
    use lean_types::lean::compiler::lcnf::basic::{AltView, Code};
    let mut s = AltJps(Vec::new());
    let alts = crate::compiler::lcnf::basic::map_mono_m(cases.alts(), |alt| {
        let code = match alt.view() {
            AltView::Alt { code, .. }
            | AltView::Default { code }
            | AltView::CtorAlt { code, .. } => code.clone(),
            _ => unreachable!("bindCases: an alternative"),
        };
        let k = bind_go(m, &jp_decl, &mut s, code)?;
        Ok::<_, Exception>(crate::compiler::lcnf::basic::alt_update_code(alt, k))
    })?;
    let result_type = crate::compiler::lcnf::infer_type::entries::mk_cases_result_type(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
        alts.clone(),
    )?;
    let mut result = Code::cases(lean_types::lean::compiler::lcnf::basic::Cases::mk(
        cases.type_name().clone(),
        result_type,
        cases.discr().clone(),
        alts,
    ));
    for (_, alt_jp) in s.0 {
        result = Code::jp(alt_jp, result);
    }
    Ok(Code::jp(jp_decl, result))
}

/// Port entries of `bindCases`' `BindCasesM` functions: Lean's `FVarIdMap (FunDecl .pure)` state
/// read into [`AltJps`] in its order, and rebuilt with `Name.quickCmp` afterwards, also after an
/// error.
pub mod bind_cases_entries {
    use super::*;
    use lean_types::lean::compiler::lcnf::basic::{Alt, AltView, Code, FunDecl};
    use lean_types::lean::expr::FVarId;
    use lean_types::monad::BindCasesM;
    use slean_rt::containers::tree_map::TreeMapExt;

    type LMap = lean_types::lean_std::data::tree_map::basic::TreeMap<FVarId, FunDecl>;

    fn cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
        slean_rt::containers::name::quick_cmp(a.name(), b.name())
    }

    /// The state, taken out of the cell, in its order.
    fn take(m: &mut BindCasesM<'_>) -> AltJps {
        let mut out = Vec::new();
        m.state().update(|s| {
            out = s.foldl(Vec::new(), |mut acc, k, v| {
                acc.push((k.clone(), v.clone()));
                acc
            });
            LMap::empty()
        });
        AltJps(out)
    }

    /// The state back in the cell.
    fn put(m: &mut BindCasesM<'_>, s: AltJps) {
        let map =
            s.0.into_iter()
                .fold(LMap::empty(), |acc, (k, v)| acc.insert(cmp, k, v));
        m.state().update(|_| map);
    }

    /// `bindCases.go code` (its `jpDecl` captured).
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.bindCases.go",
        boxed
    )]
    pub fn go(m: &mut BindCasesM<'_>, jp_decl: &FunDecl, code: Code) -> Res<Code> {
        let mut s = take(m);
        let r = bind_go(m.inner_mut(), jp_decl, &mut s, code);
        put(m, s);
        r
    }

    /// `bindCases.visitAlts alts`: `go` on each alternative's code (its `jpDecl` captured).
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.bindCases.visitAlts",
        boxed
    )]
    pub fn visit_alts(
        m: &mut BindCasesM<'_>,
        jp_decl: FunDecl,
        alts: LArray<Alt>,
    ) -> Res<LArray<Alt>> {
        let mut s = take(m);
        let r = crate::compiler::lcnf::basic::map_mono_m(&alts, |alt| {
            let code = match alt.view() {
                AltView::Alt { code, .. }
                | AltView::Default { code }
                | AltView::CtorAlt { code, .. } => code.clone(),
                _ => unreachable!("bindCases: an alternative"),
            };
            let k = bind_go(m.inner_mut(), &jp_decl, &mut s, code)?;
            Ok::<_, Exception>(crate::compiler::lcnf::basic::alt_update_code(alt, k))
        });
        put(m, s);
        r
    }
}

/// `seqToCode`: the sequence's elements wrapped around `k`, last innermost. An `unreach`
/// element discards the rest; a `cases` element whose result `k` returns becomes the code itself,
/// one producing a function becomes a local function, any other gets a join point for `k`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.seqToCode",
    boxed
)]
pub fn seq_to_code(
    m: &mut lean_types::monad::CompilerM<'_>,
    seq: LArray<lean_types::lean::compiler::lcnf::to_lcnf::Element>,
    k: lean_types::lean::compiler::lcnf::basic::Code,
) -> Res<lean_types::lean::compiler::lcnf::basic::Code> {
    let n = Nat::from_u64(seq.len() as u64);
    seq_to_code_go(m, seq, n, k)
}

/// `seqToCode.go seq i c`: the first `i` elements of `seq` around `c`, the last innermost.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.seqToCode.go",
    boxed
)]
pub fn seq_to_code_go(
    m: &mut lean_types::monad::CompilerM<'_>,
    seq: LArray<lean_types::lean::compiler::lcnf::to_lcnf::Element>,
    i: Nat,
    k: lean_types::lean::compiler::lcnf::basic::Code,
) -> Res<lean_types::lean::compiler::lcnf::basic::Code> {
    use lean_types::lean::compiler::lcnf::basic::{Code, CodeView, FunDecl};
    use lean_types::lean::compiler::lcnf::to_lcnf::ElementView;
    let mut c = k;
    let mut i = i
        .to_u64()
        .and_then(|i| usize::try_from(i).ok())
        .unwrap_or(usize::MAX)
        .min(seq.len());
    while i > 0 {
        let el = at(&seq, i - 1);
        c = match el.view() {
            ElementView::Jp { decl } => Code::jp(decl.clone(), c),
            ElementView::Fun { decl } => Code::r#fun(decl.clone(), c),
            ElementView::Let { decl } => Code::r#let(decl.clone(), c),
            ElementView::Unreach { .. } => {
                let ty = crate::compiler::lcnf::infer_type::entries::code_infer_type(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                    c.clone(),
                )?;
                crate::compiler::lcnf::compiler_m_ports::entries::erase_code(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                    &c,
                )?;
                for e in seq.iter().take(i) {
                    match e.view() {
                        ElementView::Let { decl } => {
                            crate::compiler::lcnf::compiler_m_ports::entries::erase_let_decl(
                                m,
                                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                                decl,
                            )?
                        }
                        ElementView::Jp { decl } | ElementView::Fun { decl } => {
                            crate::compiler::lcnf::compiler_m_ports::entries::erase_fun_decl(
                                m,
                                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                                decl,
                                true,
                            )?
                        }
                        ElementView::Cases { cases, .. } => {
                            crate::compiler::lcnf::compiler_m_ports::entries::erase_code(
                                m,
                                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                                &Code::cases(cases.clone()),
                            )?
                        }
                        ElementView::Unreach { p } => {
                            crate::compiler::lcnf::compiler_m_ports::entries::erase_param(
                                m,
                                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                                p,
                            )?
                        }
                        _ => unreachable!("seqToCode: an element"),
                    };
                }
                return Ok(Code::unreach(ty));
            }
            ElementView::Cases { p, cases } => {
                let (p, cases) = (p.clone(), cases.clone());
                if let CodeView::Return { fvar_id } = c.view() {
                    if p.fvar_id().name() == fvar_id.name() {
                        crate::compiler::lcnf::compiler_m_ports::entries::erase_param(
                            m,
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                            &p,
                        )?;
                        Code::cases(cases)
                    } else {
                        c
                    }
                } else if matches!(
                    crate::data::vocab::expr2::head_beta(p.r#type().clone()).view(),
                    ExprView::ForallE { .. }
                ) {
                    // `cases` produces a function: a local function holds the result instead of a
                    // join point taking a closure.
                    crate::compiler::lcnf::compiler_m_ports::entries::erase_param(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                        &p,
                    )?;
                    let aux = FunDecl::mk(
                        p.fvar_id().clone(),
                        p.binder_name().clone(),
                        LArray::from_vec(Vec::new()),
                        p.r#type().clone(),
                        Code::cases(cases),
                    );
                    let added = aux.clone();
                    crate::compiler::lcnf::lctx_store::add_fun_decl(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                        added,
                    );
                    let aux = crate::compiler::lcnf::bind::entries::fun_decl_eta_expand(m, aux)?;
                    Code::r#fun(aux, c)
                } else {
                    let jp = crate::compiler::lcnf::infer_type::entries::mk_aux_jp_decl_prime(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
                        p,
                        c,
                        jp_name(),
                    )?;
                    bind_cases(m, jp, cases)?
                }
            }
            _ => unreachable!("seqToCode: an element"),
        };
        i -= 1;
    }
    Ok(c)
}

/// `ToLCNF.pushElement`: `elem` appended to the sequence (in place: the state's reference is
/// released first).
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.pushElement", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn push_element(
    m: &mut ToLcnfM<'_>,
    elem: lean_types::lean::compiler::lcnf::to_lcnf::Element,
) -> Res<Obj> {
    use lean_types::lean::compiler::lcnf::to_lcnf::StateApi;
    m.state().update(|s| {
        let seq = s.seq().clone();
        let s = s.with_seq(hole());
        s.with_seq(seq.push(elem))
    });
    Ok(Obj::boxed(0))
}

/// `ToLCNF.mkUnreachable`: an auxiliary parameter of type `type` marking unreachable code.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.mkUnreachable", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn mk_unreachable(m: &mut ToLcnfM<'_>, ty: Expr) -> Res<Arg> {
    let p = crate::compiler::lcnf::compiler_m_ports::entries::mk_aux_param(
        m.inner_mut(),
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        ty,
        false,
    )?;
    let fvar_id = p.fvar_id().clone();
    push_element(
        m,
        lean_types::lean::compiler::lcnf::to_lcnf::Element::unreach(p),
    )?;
    Ok(Arg::fvar(fvar_id))
}

/// `ToLCNF.mkAuxLetDecl`: a free variable for `e`: itself when `e` is one, else a fresh `let`
/// appended to the sequence.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.mkAuxLetDecl", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn mk_aux_let_decl(
    m: &mut ToLcnfM<'_>,
    e: LetValue,
    prefix_name: Name,
) -> Res<lean_types::lean::expr::FVarId> {
    use lean_types::lean::compiler::lcnf::basic::LetValueView;
    if let LetValueView::Fvar { fvar_id, args } = e.view()
        && args.is_empty()
    {
        return Ok(fvar_id.clone());
    }
    let binder_name = crate::compiler::lcnf::compiler_m_ports::entries::mk_fresh_binder_name(
        m.inner_mut(),
        prefix_name,
    )?;
    let ty = crate::compiler::lcnf::infer_type::entries::let_value_infer_type(
        m.inner_mut(),
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
        e.clone(),
    )?;
    let decl = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
        m.inner_mut(),
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(0),
        binder_name,
        ty,
        e,
    )?;
    let fvar_id = decl.fvar_id().clone();
    push_element(
        m,
        lean_types::lean::compiler::lcnf::to_lcnf::Element::r#let(decl),
    )?;
    Ok(fvar_id)
}

/// `ToLCNF.letValueToArg`
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.letValueToArg", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn let_value_to_arg(m: &mut ToLcnfM<'_>, e: LetValue, prefix_name: Name) -> Res<Arg> {
    Ok(Arg::fvar(mk_aux_let_decl(m, e, prefix_name)?))
}

/// `ToLCNF.toCode`: the sequence's code returning `result` (an erased result through an erased
/// `let`).
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toCode", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn to_code(
    m: &mut ToLcnfM<'_>,
    result: Arg,
) -> Res<lean_types::lean::compiler::lcnf::basic::Code> {
    use lean_types::lean::compiler::lcnf::basic::Code;
    use lean_types::lean::compiler::lcnf::to_lcnf::StateApi;
    let fvar_id = match result.view() {
        ArgView::Fvar { fvar_id } => fvar_id.clone(),
        _ => mk_aux_let_decl(m, LetValue::erased(), x())?,
    };
    let seq = m.with_state(|s| s.seq().clone());
    seq_to_code(m.inner_mut(), seq, Code::r#return(fvar_id))
}

/// `ToLCNF.litToValue`
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.litToValue"
)]
pub fn lit_to_value(lit: Literal) -> lean_types::lean::compiler::lcnf::basic::LitValue {
    use lean_types::lean::compiler::lcnf::basic::LitValue;
    use lean_types::lean::expr::LiteralView;
    match lit.view() {
        LiteralView::NatVal { val } => LitValue::nat(val.clone()),
        LiteralView::StrVal { val } => LitValue::str(val.clone()),
        LiteralView::ByteArrayVal { val } => LitValue::byte_array(val.clone()),
        _ => unreachable!("litToValue: a literal"),
    }
}

/// `withPtrEqUnsafe`
fn with_ptr_eq_unsafe() -> Name {
    crate::compiler::closed!(
        Name,
        Name::str(Name::anonymous(), LString::new("withPtrEqUnsafe"))
    )
}

/// `toLCNF.visitWithPtrEq`: the type at which `withPtrEq` is used checked, then `withPtrEqUnsafe`
/// at the same universes over the same arguments visited. Expanding only the implicit type
/// argument would be undone by `etaReduceImplicit`, hence the full arity 5.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitWithPtrEq",
    boxed
)]
pub fn visit_with_ptr_eq(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    eta_or(m, &e, 5, |m| {
        let ExprView::Const { us, .. } = e.get_app_fn().view() else {
            unreachable!("visitWithPtrEq: not a constant");
        };
        let us = us.clone();
        let args = LArray::from_vec(e.get_app_args());
        let ty = at(&args, 0);
        lift_meta(m, move |meta| {
            let _ = (&meta, &ty);

            crate::meta_match::with_ptr_eq::exports::check_with_ptr_eq_type(meta, ty.clone())
                .map(|()| lean_obj::Obj::boxed(0))
        })?;
        let f = Expr::r#const(with_ptr_eq_unsafe(), us);
        crate::compiler::lcnf::to_lcnf::visit_core(m, crate::data::vocab::expr::mk_app_n(f, &args))
    })
}

/// `toLCNF.expandNoConfusionMajor`: `major`'s first `numFields` binders instantiated with
/// `lcProof`s, `major` eta-expanded to `numFields` arguments when it has fewer lambdas.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.expandNoConfusionMajor", boxed, red_arg(x0, x1, x3 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn expand_no_confusion_major(m: &mut ToLcnfM<'_>, major: Expr, num_fields: Nat) -> Res<Expr> {
    let mut major = major;
    let mut n = num_fields;
    let zero = Nat::small(0);
    while n != zero {
        if let ExprView::Lam {
            binder_type, body, ..
        } = major.view()
        {
            let proof = mk_lc_proof(binder_type.clone());
            let next = slean_leanobj::instantiate::instantiate1(body, &proof);
            major = next;
            n = n.sub(&Nat::small(1));
        } else {
            major = crate::compiler::lcnf::to_lcnf::eta_expand_n(m, major, n.clone())?;
        }
    }
    Ok(major)
}

/// `toLCNF.visitNoConfusion`: a `noConfusion` application, its major premise expanded over the
/// non-propositional fields when both sides are the same constructor (or per constructor),
/// `unreachable` when they are different constructors.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.toLCNF.visitNoConfusion",
    boxed
)]
pub fn visit_no_confusion(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    use lean_types::lean::aux_recursor::NoConfusionInfoView;
    use lean_types::lean::declaration::{ConstantValApi, ConstructorValApi};
    let ExprView::Const { decl_name, .. } = e.get_app_fn().view() else {
        unreachable!("visitNoConfusion: not a constant");
    };
    let decl_name = decl_name.clone();
    let env = m.inner().inner().env();
    let info = crate::core::aux_recursor::get_no_confusion_info(env, decl_name.clone());
    let arity = match info.view() {
        NoConfusionInfoView::Regular { arity, .. } | NoConfusionInfoView::PerCtor { arity, .. } => {
            idx(arity)
        }
        _ => unreachable!("NoConfusionInfo: regular or perCtor"),
    };
    without_expected_type(m, |m| {
        eta_or(m, &e, arity, |m| {
            let args = LArray::from_vec(e.get_app_args());
            let visit_major = |m: &mut ToLcnfM<'_>, num_non_prop_fields: Nat| -> Res<Arg> {
                eta_or(m, &e, arity + 1, |m| {
                    let major = at(&args, arity);
                    let major = crate::compiler::lcnf::to_lcnf::expand_no_confusion_major(
                        m,
                        major,
                        num_non_prop_fields,
                    )?;
                    let rest: Vec<Expr> = args.iter().skip(arity + 1).cloned().collect();
                    let major = crate::data::vocab::expr::mk_app_n(major, &LArray::from_vec(rest));
                    crate::compiler::lcnf::to_lcnf::visit(m, major)
                })
            };
            match info.view() {
                NoConfusionInfoView::Regular { lhs, rhs, .. } => {
                    let (lhs, rhs) = (at(&args, idx(lhs)), at(&args, idx(rhs)));
                    let lhs = lift_meta(m, move |meta| {
                        crate::meta::whnf::exports::whnf_imp(meta, lhs.clone())
                    })?;
                    let rhs = lift_meta(m, move |meta| {
                        crate::meta::whnf::exports::whnf_imp(meta, rhs.clone())
                    })?;
                    let lhs = lift_meta(m, move |meta| {
                        crate::meta::whnf::exports::to_ctor_if_lit(meta, lhs.clone())
                    })?;
                    let rhs = lift_meta(m, move |meta| {
                        crate::meta::whnf::exports::to_ctor_if_lit(meta, rhs.clone())
                    })?;
                    let lc = lift_meta(m, move |meta| {
                        crate::meta::dec_level::exports::is_constructor_app_q(meta, lhs.clone())
                    })?;
                    let rc = lift_meta(m, move |meta| {
                        crate::meta::dec_level::exports::is_constructor_app_q(meta, rhs.clone())
                    })?;
                    match (lc.get(), rc.get()) {
                        (Some(lv), Some(rv)) => {
                            if lv.to_constant_val().name() == rv.to_constant_val().name() {
                                let n = num_non_prop_fields(m, lv)?;
                                visit_major(m, n)
                            } else {
                                let ty = infer_type(m, &e)?;
                                let ty = to_lcnf_type(m, ty)?;
                                crate::compiler::lcnf::to_lcnf::mk_unreachable(m, ty)
                            }
                        }
                        _ => {
                            use lean_types::lean::message::{MessageData, MessageDataApi};
                            let msg = MessageData::compose(
                                MessageData::compose(
                                    crate::core::rt::message::ToMessageData::to_message_data(
                                        "code generator failed, unsupported occurrence of `",
                                    ),
                                    crate::data::vocab::message_format::of_const_name_port(
                                        decl_name.clone(),
                                        false,
                                    ),
                                ),
                                crate::core::rt::message::ToMessageData::to_message_data("`"),
                            );
                            crate::compiler::lcnf::compiler_m::throw_error(m.inner_mut(), msg)
                        }
                    }
                }
                NoConfusionInfoView::PerCtor { fields, .. } => visit_major(m, fields.clone()),
                _ => unreachable!("NoConfusionInfo: regular or perCtor"),
            }
        })
    })
}

/// `visitNoConfusion`'s count of a constructor's non-propositional fields: its type's binders after
/// the parameters, in a `forallTelescope`.
fn num_non_prop_fields(
    m: &mut ToLcnfM<'_>,
    ctor: &lean_types::lean::declaration::ConstructorVal,
) -> Res<Nat> {
    use lean_types::lean::declaration::{ConstantValApi, ConstructorValApi};
    let num_params = idx(ctor.num_params());
    let ty = ctor.to_constant_val().r#type().clone();
    let k = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        Vec::new(),
        2,
        move |meta, _, a| {
            (|| -> Res<Obj> {
                let params = LArray::<Expr>::from_obj(a[0].clone());
                let mut n = Nat::small(0);
                for p in params.iter().skip(num_params) {
                    let ExprView::Fvar { fvar_id } = p.view() else {
                        unreachable!("forallTelescope: a parameter is a free variable");
                    };
                    let ty =
                        crate::meta::meta_basic::exports::fvar_id_get_type(meta, fvar_id.clone())?;
                    if !crate::meta::infer_type::exports::is_prop(meta, ty)? {
                        n = n.add(&Nat::small(1));
                    }
                }
                Ok(n.into_obj())
            })()
            .map_err(Value::into_obj)
        },
    );
    let k = k.into_obj();
    ::lean_obj::retype_result(lift_meta(m, move |meta| {
        crate::meta::scoped::exports::forall_telescope_imp(
            meta,
            ty.clone(),
            k.clone(),
            false,
            false,
        )
    }))
}

/// `toLCNF e eType`: `e` in LCNF, `run eType` over `toCode (← visit e)`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.ToLCNF.toLCNF", boxed)]
pub fn to_lcnf(
    m: &mut lean_types::monad::CompilerM<'_>,
    e: Expr,
    e_type: Expr,
) -> Res<lean_types::lean::compiler::lcnf::basic::Code> {
    run(m, e_type, |m| {
        let a = crate::compiler::lcnf::to_lcnf::visit(m, e)?;
        crate::compiler::lcnf::to_lcnf::to_code(m, a)
    })
}

crate::static_name! {
    ALT_NAME = "_alt";
    K_NAME = "_k";
}

/// `constantReplacer.inlineMatcher e fn args` (ToLCNF.lean): a matcher application inlined, its
/// alternatives let-bound (`_alt`, each normalized to its parameter count) so that none is
/// duplicated and the overapplied arguments applied again; an under-applied one eta-expanded; a
/// matcher-like declaration (`match_on_same_ctor.het`) beta-reduced.
pub fn constant_replacer_inline_matcher(
    m: &mut ToLcnfM<'_>,
    e: &Expr,
    f: &Expr,
    args: &LArray<Expr>,
) -> Res<lean_types::Option<Expr>> {
    use crate::meta_match::match_::matcher_info as mi;
    let ExprView::Const { decl_name, us } = f.view() else {
        return Ok(lean_types::Option::none());
    };
    let env = m.inner().inner().env().clone();
    if let Some(info) = mi::get_matcher_info_core_q(&env, decl_name) {
        let arity = mi::arity(&info);
        let all: Vec<Expr> = args.iter().cloned().collect();
        if all.len() < arity {
            let n = Nat::from_u64((arity - all.len()) as u64);
            return Ok(lean_types::Option::some(eta_expand_n(m, e.clone(), n)?));
        }
        let alt_num_params = mi::alt_num_params(&info);
        let app = MatcherApp {
            decl_name,
            us,
            first_alt: mi::get_first_alt_pos(&info),
            alt_num_params: &alt_num_params,
        };
        let inlined = lift_meta(m, |meta| {
            inline_matcher_aux(meta, &app, 0, all[..arity].to_vec(), Vec::new())
        })?;
        let over = LArray::from_vec(all[arity..].to_vec());
        return Ok(lean_types::Option::some(mk_app_n(inlined, &over)));
    }
    if mi::is_matcher_like_core(&env, decl_name) {
        let info = crate::core::rt::monad_env::get_const_info(
            m.inner_mut().inner_mut(),
            decl_name.clone(),
        )?;
        let value = crate::env::core_m_ops::instantiate_value_level_params(
            m.inner_mut().inner_mut(),
            &info,
            us.clone(),
            false,
        )?;
        return Ok(lean_types::Option::some(crate::data::vocab::expr2::beta(
            value,
            args.clone(),
        )));
    }
    Ok(lean_types::Option::none())
}

/// What `inlineMatcher`'s `aux` keeps fixed: the matcher, its universe levels, the position of
/// its first alternative and each alternative's parameter count.
struct MatcherApp<'a> {
    decl_name: &'a Name,
    us: &'a lean_types::List<lean_types::lean::level::Level>,
    first_alt: usize,
    alt_num_params: &'a [usize],
}

/// `inlineMatcher.aux i args letFVars` (MetaM): alternative `i` on normalized and let-bound, the
/// matcher's value applied to the arguments once every alternative is a let variable.
fn inline_matcher_aux(
    m: &mut lean_types::monad::MetaM<'_>,
    app: &MatcherApp<'_>,
    i: usize,
    mut args: Vec<Expr>,
    mut let_fvars: Vec<Expr>,
) -> Result<Expr, Exception> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::expr::BinderInfo;
    if i < app.alt_num_params.len() {
        let alt_idx = i + app.first_alt;
        let alt = normalize_alt(m, args[alt_idx].clone(), app.alt_num_params[i])?;
        let n = crate::env::core_m_ops::mk_fresh_user_name(m.core_mut(), ALT_NAME.get().clone())?;
        let ty = crate::meta::imports::infer_type(m, alt.clone())?;
        m.with_let_decl(n, ty, alt, false, 0, |m, x| {
            args[alt_idx] = x.clone();
            let_fvars.push(x);
            inline_matcher_aux(m, app, i + 1, args, let_fvars)
        })
    } else {
        let info = crate::core::rt::monad_env::get_const_info(m, app.decl_name.clone())?;
        let value = crate::env::core_m_ops::instantiate_value_level_params(
            m.core_mut(),
            &info,
            app.us.clone(),
            false,
        )?;
        let value = crate::data::vocab::expr2::beta(value, LArray::from_vec(args));
        crate::meta::binding::exports::mk_let_fvars(
            m,
            &LArray::from_vec(let_fvars),
            value,
            true,
            true,
            BinderInfo::Implicit,
        )
    }
}

/// `mkLambdaFVars xs e` with Lean's defaults.
fn lambda_fvars(
    m: &mut lean_types::monad::MetaM<'_>,
    xs: Vec<Expr>,
    e: Expr,
) -> Result<Expr, Exception> {
    crate::meta::imports::mk_lambda_fvars(
        m,
        &LArray::from_vec(xs),
        e,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

/// `inlineMatcher.normalizeAlt e numParams` (MetaM): `e` with exactly `numParams` leading
/// lambdas: the extra ones folded into a let-bound `_k`, the missing ones eta-expanded.
fn normalize_alt(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
    num_params: usize,
) -> Result<Expr, Exception> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::expr::BinderInfo;
    let e0 = e.clone();
    crate::meta::imports::lambda_telescope_imp(
        m,
        e,
        true,
        false,
        true,
        false,
        None,
        false,
        |m, xs, body| {
            if xs.len() == num_params {
                return Ok(e0);
            }
            if xs.len() > num_params {
                let body = lambda_fvars(m, xs[num_params..].to_vec(), body)?;
                let n =
                    crate::env::core_m_ops::mk_fresh_user_name(m.core_mut(), K_NAME.get().clone())?;
                let ty = crate::meta::imports::infer_type(m, body.clone())?;
                let body = m.with_let_decl(n, ty, body, false, 0, |m, x| {
                    crate::meta::binding::exports::mk_let_fvars(
                        m,
                        &LArray::from_vec(vec![x.clone()]),
                        x,
                        true,
                        true,
                        BinderInfo::Implicit,
                    )
                })?;
                return lambda_fvars(m, xs[..num_params].to_vec(), body);
            }
            let ty = crate::meta::imports::infer_type(m, body.clone())?;
            m.forall_telescope_reducing_aux(
                ty,
                Some(num_params - xs.len()),
                false,
                false,
                |m, ys, _| {
                    let all: Vec<Expr> = xs.iter().chain(ys.iter()).cloned().collect();
                    let applied = mk_app_n(body.clone(), &LArray::from_vec(ys.to_vec()));
                    lambda_fvars(m, all, applied)
                },
            )
        },
    )
}

/// `throwNamedError lean.dependsOnNoncomputable msg` in ToLCNF's monad: the message tagged with
/// the error's name, then thrown with CompilerM's message context.
fn throw_depends_on_noncomputable<T>(
    m: &mut ToLcnfM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Res<T> {
    let name = ["lean", "dependsOnNoncomputable"]
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)));
    let msg = crate::data::vocab::message::tag_with_error_name(msg, name);
    crate::compiler::lcnf::compiler_m::throw_error(m.inner_mut(), msg)
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "to_lcnf/derived.rs"]
pub mod derived;
