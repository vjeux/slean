//! Port of `Lean.Compiler.LCNF.ToLCNF` (`src/Lean/Compiler/LCNF/ToLCNF.lean`), first batch: the
//! visitors of `toLCNF` that run no MetaM (`visitLit`, `visitMData`, `visitProj`,
//! `mkOverApplication`, `etaIfUnderApplied`, `visitAppDefaultConst`). The rest of `toLCNF` stays
//! Lean's and calls these through their C symbols; `ToLCNF.M`'s context and state are Lean's
//! objects ([`ToLcnfM`]), so its caches behave as Lean's.

use crate::exports::lean_compiler_lcnf_tolcnf::originals as orig;
use lean_calls::lean::compiler::lcnf::to_lcnf as lt;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{Arg, ArgView, LetValue};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, Literal};
use lean_types::monad::ToLcnfM;
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;
use slean_core::rt::views::ExprExt;

type Res<T> = Result<T, Exception>;

/// `letValueToArg`'s default binder prefix, `_x`.
fn x() -> Name {
    crate::closed!(Name, Name::str(Name::anonymous(), LString::new("_x")))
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
pub fn visit_lit(m: &mut ToLcnfM<'_>, lit: Literal) -> Res<Arg> {
    lt::let_value_to_arg(m, LetValue::lit(lt::lit_to_value(lit)), x())
}

/// `toLCNF.visitMData`
pub fn visit_m_data(
    m: &mut ToLcnfM<'_>,
    _mdata: &lean_types::lean::data::kv_map::KVMap,
    e: Expr,
) -> Res<Arg> {
    lt::visit(m, e)
}

/// `toLCNF.visitProj`: a runtime builtin structure's projection becomes its projection
/// function's application (`Meta.mkProjection`, the original's).
pub fn visit_proj(m: &mut ToLcnfM<'_>, s: Name, i: Nat, e: Expr) -> Res<Arg> {
    if lean_calls::lean::compiler::lcnf::util::is_runtime_builtin_type(&s) {
        return orig::visit_proj(m, s, i, e);
    }
    let r = without_expected_type(m, |m| lt::visit(m, e))?;
    match r.view() {
        ArgView::Fvar { fvar_id } => {
            let v = LetValue::proj(s, i, fvar_id.clone());
            lt::let_value_to_arg(m, v, x())
        }
        _ => Ok(Arg::erased()),
    }
}

/// `toLCNF.mkOverApplication`: `app` applied to the arguments past `arity`.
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
                args_new.push(lt::visit_app_arg(m, a.clone())?);
            }
            lt::let_value_to_arg(m, LetValue::fvar(f, LArray::from_vec(args_new)), x())
        }
        _ => Ok(Arg::erased()),
    }
}

/// `toLCNF.etaIfUnderApplied`: eta-expanded and visited when `e` has fewer than `arity`
/// arguments, else `k` (an `M (Arg .pure)` action).
pub fn eta_if_under_applied(m: &mut ToLcnfM<'_>, e: Expr, arity: &Nat, k: Obj) -> Res<Arg> {
    let num_args = Nat::small(e.get_app_num_args());
    if num_args < *arity {
        let n = arity.sub(&num_args);
        let e = lt::eta_expand_n(m, e, n)?;
        return lt::visit(m, e);
    }
    Closure::from_obj(k)
        .call(m, Vec::new())
        .map(Arg::from_obj)
        .map_err(Exception::from_obj)
}

/// `toLCNF.visitAppDefaultConst`: `.const declName us args'`, the arguments visited without the
/// expected type; a `never_extract` constant turns caching off.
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
                lt::visit_app_arg(m, a.clone())
            })?);
        }
        LArray::from_vec(v)
    };
    if lean_calls::lean::compiler::never_extract_attr::has_never_extract_attribute(
        env,
        decl_name.clone(),
    ) {
        m.state().update(|s| s.with_should_cache(false));
    }
    lt::let_value_to_arg(m, LetValue::r#const(decl_name, us, args_new), x())
}

/// `liftMetaM x`: `x` run in MetaM over the state's local context, through Lean's own
/// `liftMetaM` (its Meta context and state are Lean's defaults).
fn lift_meta<T: Value>(
    m: &mut ToLcnfM<'_>,
    f: impl Fn(&mut lean_types::monad::MetaM<'_>) -> Result<T, Exception> + 'static,
) -> Res<T> {
    let c = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, move |meta, _| {
        f(meta).map(Value::into_obj).map_err(Value::into_obj)
    });
    lt::lift_meta_m::<T>(m, c.into_obj())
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
        lean_calls::lean::meta::basic::infer_type(meta, e.clone())
    })
}

fn is_prop(m: &mut ToLcnfM<'_>, ty: &Expr) -> Res<bool> {
    let ty = ty.clone();
    let b: lean_types::Boxed<bool> = lift_meta(m, move |meta| {
        lean_calls::lean::meta::infer_type::is_prop(meta, ty.clone()).map(lean_types::Boxed::new)
    })?;
    Ok(b.get())
}

/// `toLCNF.visitAppArg`: proofs and predicates erased, types and type formers as `.type`, the
/// rest visited.
pub fn visit_app_arg(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    if lt::is_lc_proof(&e) {
        return Ok(Arg::erased());
    }
    let ty = infer_type(m, &e)?;
    if is_prop(m, &ty)? {
        return Ok(Arg::erased());
    }
    if lt::is_type_former_type(m, ty.clone())? {
        let ty_lcnf = lt::to_lcnf_type(m, ty)?;
        if lean_calls::lean::compiler::lcnf::types::is_predicate_type(ty_lcnf) {
            return Ok(Arg::erased());
        }
        return Ok(Arg::r#type(lt::to_lcnf_type(m, e)?));
    }
    lt::visit_core(m, e)
}

/// `toLCNF.visitLet`: the `let` spine, proofs and type formers substituted, the other values
/// bound (iteratively; Lean recurses on the body).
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
            let e = lean_calls::lean::expr::instantiate_rev(&e, &xs);
            return lt::visit(m, e);
        };
        let (binder_name, body) = (decl_name.clone(), body.clone());
        let ty = lean_calls::lean::expr::instantiate_rev(r#type, &xs);
        let value = lean_calls::lean::expr::instantiate_rev(value, &xs);
        if is_prop(m, &ty)? || lt::is_type_former_type(m, ty.clone())? {
            xs = xs.push(value);
        } else {
            let ty_lcnf = lt::to_lcnf_type(m, ty.clone())?;
            let v = with_expected_type(m, lean_types::Option::some(ty_lcnf.clone()), |m| {
                lt::visit(m, value.clone())
            })?;
            let decl = lt::mk_let_decl(m, binder_name, ty, value, ty_lcnf, &v)?;
            xs = xs.push(Expr::fvar(decl.fvar_id().clone()));
        }
        e = body;
    }
}

/// `toLCNF.visitApp`: a replaced constant is visited again, the rest by `visitAppCore`.
pub fn visit_app(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    match lt::constant_replacer(m, e.clone())?.get() {
        Some(e) => lt::visit_core(m, e.clone()),
        None => lt::visit_app_core(m, e),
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
            lt::visit_app_arg(m, a.clone())
        })?);
    }
    Ok(LArray::from_vec(v))
}

/// `toLCNF.visitAppCore`: an application by its head: the recursors and constructs with their
/// own translation (Lean's visitors), cases, constructors, `noConfusion`, projection functions,
/// else a constant's application, or an application of a visited head.
pub fn visit_app_core(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    let f = e.get_app_fn().clone();
    if let ExprView::Const { decl_name, .. } = f.view() {
        let decl_name = decl_name.clone();
        lt::check_computable(m, decl_name.clone())?;
        let is = |n: &Name| &decl_name == n;
        if is(&crate::closed!(Name, n2("Quot", "lift"))) {
            return lt::visit_quot_lift(m, e);
        }
        if is(&crate::closed!(Name, n2("Quot", "mk"))) {
            return lt::visit_ctor(m, &Nat::small(3), e);
        }
        if is(&crate::closed!(Name, n2("Eq", "rec")))
            || is(&crate::closed!(Name, n2("Eq", "recOn")))
            || is(&crate::closed!(Name, n2("Eq", "ndrec")))
        {
            return lt::visit_eq_rec(m, e);
        }
        if is(&crate::closed!(Name, n2("HEq", "rec")))
            || is(&crate::closed!(Name, n2("HEq", "ndrec")))
        {
            return lt::visit_h_eq_rec(m, e);
        }
        if is(&crate::closed!(Name, n2("And", "rec")))
            || is(&crate::closed!(Name, n2("Iff", "rec")))
        {
            return lt::visit_and_iff_rec_core(m, e, &Nat::small(3));
        }
        if is(&crate::closed!(Name, n2("False", "rec")))
            || is(&crate::closed!(Name, n2("Empty", "rec")))
        {
            return lt::visit_false_rec(m, e);
        }
        if is(&crate::closed!(
            Name,
            Name::str(Name::anonymous(), LString::new("lcUnreachable"))
        )) {
            return lt::visit_lc_unreachable(m, e);
        }
        if is(&crate::closed!(
            Name,
            Name::str(Name::anonymous(), LString::new("withPtrEq"))
        )) {
            return lt::visit_with_ptr_eq(m, e);
        }
        let ci = lean_calls::lean::meta::cases_info::get_cases_info_q(
            m.inner_mut().inner_mut(),
            decl_name.clone(),
        )?;
        if let Some(ci) = ci.get() {
            return lt::visit_cases(m, ci.clone(), e);
        }
        let arity = lean_calls::lean::compiler::lcnf::util::get_ctor_arity_q(
            m.inner_mut().inner_mut(),
            decl_name.clone(),
        )?;
        if let Some(arity) = arity.get() {
            return lt::visit_ctor(m, arity, e);
        }
        let env = m.inner().inner().env();
        if lean_calls::lean::aux_recursor::is_no_confusion(env.clone(), decl_name.clone()) {
            return lt::visit_no_confusion(m, e);
        }
        if let Some(pi) =
            lean_calls::lean::proj_fns::environment_get_projection_fn_info_q(env, decl_name).get()
        {
            return lt::visit_proj_fn(m, pi, e);
        }
        let args = LArray::from_vec(e.get_app_args());
        return visit_app_default_const(m, f, args);
    }
    let args = LArray::from_vec(e.get_app_args());
    let r = without_expected_type(m, |m| lt::visit(m, f))?;
    match r.view() {
        ArgView::Fvar { fvar_id } => {
            let fv = fvar_id.clone();
            let args_new = visit_app_args(m, args)?;
            lt::let_value_to_arg(m, LetValue::fvar(fv, args_new), x())
        }
        _ => Ok(Arg::erased()),
    }
}

/// `mkAuxFunDecl`'s default binder prefix, `_f`.
fn f_name() -> Name {
    crate::closed!(Name, Name::str(Name::anonymous(), LString::new("_f")))
}

/// `toLCNF.visitLambda`: an eta-reducible implicit lambda's body visited (unless it must be
/// eta-expanded), else an auxiliary function declaration (built in a new scope) bound in the
/// sequence.
pub fn visit_lambda(m: &mut ToLcnfM<'_>, e: Expr) -> Res<Arg> {
    let b = lt::eta_reduce_implicit(e.clone());
    let env = m.inner().inner().env();
    if !matches!(b.view(), ExprView::Lam { .. }) && !lt::must_eta_expand(env, &b) {
        return lt::visit(m, b);
    }
    let scope = Closure::from_monadic_fn::<lean_types::monad::ToLcnfFamily>(0, move |m, _| {
        (|| -> Res<Obj> {
            let r = lt::to_lcnf_visit_lambda_private(m, e.clone())?;
            let ps = r.fst().clone();
            let (body, e_type) = (r.snd().fst().clone(), r.snd().snd().clone());
            let arg = with_expected_type(m, e_type, |m| lt::visit(m, body))?;
            let c = lt::to_code(m, arg)?;
            let decl = lean_calls::lean::compiler::lcnf::infer_type::mk_aux_fun_decl(
                m.inner_mut(),
                ps,
                c,
                f_name(),
            )?;
            Ok(decl.into_obj())
        })()
        .map_err(Value::into_obj)
    });
    let decl: lean_types::lean::compiler::lcnf::basic::FunDecl =
        lt::with_new_scope(m, scope.into_obj())?;
    lt::push_element(
        m,
        lean_types::lean::compiler::lcnf::to_lcnf::Element::r#fun(decl.clone()),
    )?;
    Ok(Arg::fvar(decl.fvar_id().clone()))
}
