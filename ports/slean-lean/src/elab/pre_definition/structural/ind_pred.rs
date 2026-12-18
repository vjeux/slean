//! Port of Lean v4.37.0's `src/Lean/Elab/PreDefinition/Structural/IndPred.lean` (Copyright
//! Microsoft Corporation, Apache 2.0): `andProj`, the recursive-application replacement
//! (`replaceIndPredRecApp`, and `replaceIndPredRecApps` with its matcher side effects, run by
//! `mkIndPredBRecOnF`), `withFunTypes` and `mkIndPredBRecOnMotive`.

use crate::elab::options::name_of;
use lean_obj::{LeanLazy, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprApi};

static AND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["And"]));

/// `andProj i n e`: the `i`th projection of `e`, a conjunction of `n` propositions.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Structural.IndPred.0.Lean.Elab.Structural.andProj"
)]
pub fn and_proj(i: Nat, n: Nat, e: Expr) -> Expr {
    let (Some(mut i), Some(mut n)) = (i.to_u64(), n.to_u64()) else {
        // Past `u64`, neither index reaches its base case before the expression runs out.
        return e;
    };
    let mut e = e;
    loop {
        match (i, n) {
            (0, 1) => return e,
            (0, k) if k >= 1 => return Expr::proj(AND.get().clone(), Nat::from_u64(0), e),
            (i2, k) if i2 >= 1 && k >= 1 => {
                e = Expr::proj(AND.get().clone(), Nat::from_u64(1), e);
                i = i2 - 1;
                n = k - 1;
            }
            _ => return e,
        }
    }
}

// ------------------------------------------------------------------ the `brecOn` motive and types

use lean_obj::{LArray, Obj, Value};
use lean_types::lean::exception::Exception;
use lean_types::monad::MetaM;

/// `mkIndPredBRecOnMotive recArgInfo value funType`: the `.brecOn` motive of one function,
/// `fun indicesMajor => ∀ others, funType xs`.
#[lean_obj::lean_export("Lean.Elab.Structural.mkIndPredBRecOnMotive", boxed)]
pub fn mk_ind_pred_b_rec_on_motive(
    m: &mut MetaM<'_>,
    rec_arg_info: lean_types::lean::elab::pre_definition::structural::rec_arg_info::RecArgInfo,
    value: Expr,
    fun_type: Expr,
) -> Result<Expr, Exception> {
    use lean_types::ProdApi;
    let (ctx, xs, _) = crate::elab::port_util::lambda_telescope_ctx(m, value, false)?;
    m.with_ctx(&ctx, |m| {
        let ty = crate::data::vocab::expr::mk_app_n(fun_type, &xs);
        let p =
            crate::sym::elab::pre_definition::structural::rec_arg_info::entry_pick_indices_major(
                rec_arg_info,
                xs.clone(),
            );
        let motive = crate::meta::binding::exports::mk_forall_fvars(
            m,
            p.snd(),
            ty,
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::from_repr(1),
        )?;
        crate::meta::binding::exports::mk_lambda_fvars(
            m,
            p.fst(),
            motive,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::from_repr(1),
        )
    })
}

/// `withLetDecl n type val k`'s context and variable (`k` runs after it in Rust).
fn with_let_decl_ctx(
    m: &mut MetaM<'_>,
    n: Name,
    ty: Expr,
    val: Expr,
) -> Result<(lean_types::lean::meta::basic::Context, Expr), Exception> {
    use lean_types::{Prod, ProdApi};
    let k = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(
        1,
        |mm, args| {
            let x = args.into_iter().next().expect("the let variable");
            Ok(Prod::new(mm.ctx().clone(), Expr::from_obj(x)).into_obj())
        },
    );
    let r: Obj = crate::meta::scoped::exports::with_let_decl_imp(
        m,
        n,
        ty,
        val,
        k.into_obj(),
        false,
        lean_types::lean::local_context::LocalDeclKind::from_repr(0),
    )?;
    let p = Prod::<lean_types::lean::meta::basic::Context, Expr>::from_obj(r);
    Ok((p.fst().clone(), p.snd().clone()))
}

/// `withFunTypes values k`: `k` with a `funTypeᵢ := fun xs => α` let variable per value
/// `fun xs => (x : α)`.
#[lean_obj::lean_export("Lean.Elab.Structural.withFunTypes", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn with_fun_types(m: &mut MetaM<'_>, values: LArray<Expr>, k: Obj) -> Result<Obj, Exception> {
    with_fun_types_go(m, values, k, Nat::from_u64(0), LArray::new())
}

/// `withFunTypes.go values k i res`.
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Structural.IndPred.0.Lean.Elab.Structural.withFunTypes.go", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn with_fun_types_go(
    m: &mut MetaM<'_>,
    values: LArray<Expr>,
    k: Obj,
    i: Nat,
    res: LArray<Expr>,
) -> Result<Obj, Exception> {
    let idx = i.to_u64().map(|i| i as usize);
    let Some(value) = idx.and_then(|i| values.get(i).cloned()) else {
        return lean_obj::closure::Closure::from_obj(k)
            .call(m, vec![res.into_obj()])
            .map_err(Exception::from_obj);
    };
    let (ctx, xs, body) = crate::elab::port_util::lambda_telescope_ctx(m, value, false)?;
    m.with_ctx(&ctx, |m| {
        let ty = crate::meta::infer_type::exports::infer_type_imp(m, body)?;
        let ty = crate::data::vocab::expr2::head_beta(ty);
        let fun_type = crate::meta::binding::exports::mk_lambda_fvars(
            m,
            &xs,
            ty,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::from_repr(1),
        )?;
        let fun_type_ty = crate::meta::infer_type::exports::infer_type_imp(m, fun_type.clone())?;
        let next = i.add(&Nat::from_u64(1));
        let name = slean_init::core_data::init::meta::defs::name_append_index_after(
            crate::elab::options::name_of(&["funType"]),
            next.clone(),
        );
        let (ctx2, x) = with_let_decl_ctx(m, name, fun_type_ty, fun_type)?;
        let mut res2: Vec<Expr> = res.iter().cloned().collect();
        res2.push(x);
        m.with_ctx(&ctx2, |m| {
            with_fun_types_go(m, values.clone(), k.clone(), next, LArray::from_vec(res2))
        })
    })
}

// ------------------------------------------------------------------ the recursive applications

use crate::meta::basic::MetaOps;
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::pre_definition::structural::ind_group_info::IndGroupInstApi;
use lean_types::lean::elab::pre_definition::structural::rec_arg_info::{RecArgInfo, RecArgInfoApi};
use lean_types::lean::expr::{ExprView, FVarId, FVarIdApi};
use lean_types::lean::meta::ind_pred_below::{RecursionContext, RecursionContextApi};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use slean_rt::containers::tree_map::TreeMapExt;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

type MetaResult<T> = Result<T, Exception>;
type Positions = LArray<LArray<Nat>>;

fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

fn msg_str(s: &str) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s))
}

/// `throwError msg` in `MetaM`.
fn throw_error<T>(m: &mut MetaM<'_>, msg: lean_types::lean::message::MessageData) -> MetaResult<T> {
    crate::elab::port_util::throw_error(m, msg)
}

/// `xs[i]!`'s panic (the caller then uses the default value).
fn panic_out_of_bounds() {
    let none = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
    let _ = slean_init::core_data::init::prelude::panic(
        &none,
        lean_obj::LString::new("index out of bounds"),
    );
}

fn nat_usize(n: &Nat) -> Option<usize> {
    n.to_u64().and_then(|v| usize::try_from(v).ok())
}

/// `replaceIndPredRecApp recArgInfo ctx fidx positions e args`: the recursive application `e`
/// (of the `fidx`th function, with arguments `args`) as the projection of the `below` hypothesis
/// its recursive argument's motive maps to.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Structural.IndPred.0.Lean.Elab.Structural.replaceIndPredRecApp",
    boxed
)]
pub fn replace_ind_pred_rec_app(
    m: &mut MetaM<'_>,
    rec_arg_info: &RecArgInfo,
    ctx: &RecursionContext,
    fidx: &Nat,
    positions: &Positions,
    e: Expr,
    args: &LArray<Expr>,
) -> MetaResult<Expr> {
    let fail = |m: &mut MetaM<'_>, e: Expr| -> MetaResult<Expr> {
        throw_error(
            m,
            lean_types::lean::message::MessageData::compose(
                msg_str("failed to eliminate recursive application"),
                crate::data::vocab::message_format::indent_expr_port(e),
            ),
        )
    };
    let rec_arg_pos = rec_arg_info.rec_arg_pos().clone();
    let Some(rec_arg) = nat_usize(&rec_arg_pos).and_then(|i| args.get(i)).cloned() else {
        return throw_error(
            m,
            lean_types::lean::message::MessageData::compose(
                msg_str("insufficient number of parameters at recursive application "),
                crate::data::vocab::message_format::indent_expr_port(e),
            ),
        );
    };
    let rec_arg = crate::meta::whnf::exports::whnf_core(m, rec_arg)?;
    let rec_fn = crate::data::vocab::expr::get_app_fn(&rec_arg);
    let ExprView::Fvar { fvar_id: rec_var } = rec_fn.view() else {
        return fail(m, e);
    };
    let motives = TreeMap::<FVarId, lean_types::Prod<Nat, Expr>>::cast_ref(ctx.motives());
    let Some(p) = motives.get(fvar_cmp, rec_var).cloned() else {
        return fail(m, e);
    };
    let (motive_idx, motive) = (p.fst().clone(), p.snd().clone());
    let rec_app = crate::data::vocab::expr::mk_app_n(
        motive,
        &crate::data::vocab::expr::get_app_args(rec_arg),
    );
    // `positions[motiveIdx]!`
    let pos_arr = match nat_usize(&motive_idx).and_then(|i| positions.get(i)) {
        Some(a) => a.clone(),
        None => {
            panic_out_of_bounds();
            LArray::new()
        }
    };
    let Some(pos) = pos_arr.iter().position(|n| n == fidx) else {
        return fail(m, e);
    };
    let indices_pos = rec_arg_info.indices_pos();
    let perm = rec_arg_info.fixed_param_perm();
    let mut ys: Vec<Expr> = Vec::new();
    for (i, a) in args.iter().enumerate() {
        let n = Nat::from_u64(i as u64);
        if indices_pos.iter().any(|j| *j == n) || n == rec_arg_pos {
            continue;
        }
        if crate::elab::pre_definition::fixed_params::perm_is_fixed(perm, &n) {
            continue;
        }
        ys.push(a.clone());
    }
    let rec_app = and_proj(
        Nat::from_u64(pos as u64),
        Nat::from_u64(pos_arr.len() as u64),
        rec_app,
    );
    Ok(crate::data::vocab::expr::mk_app_n(
        rec_app,
        &LArray::from_vec(ys),
    ))
}

/// What `replaceIndPredRecApps`' loop reads.
struct IndPredEnv {
    rec_arg_infos: LArray<RecArgInfo>,
    positions: Positions,
    params: LArray<Expr>,
    rec_fn_names: LArray<Name>,
}

/// Its state: the `HasConstCache recFnNames` (by address, each expression kept alive) and the
/// matcher side effects (`IndPredM`'s `Array (MetaM Unit)`).
#[derive(Default)]
struct IndPredState {
    cache: HashMap<usize, (Expr, bool)>,
    matchers: Vec<Obj>,
}

/// `HasConstCache.contains e`: whether `e` mentions one of the recursive functions.
fn contains_rec_fn(env: &IndPredEnv, st: &RefCell<IndPredState>, e: &Expr) -> bool {
    let key = e.as_obj().addr();
    if let Some((_, r)) = st.borrow().cache.get(&key) {
        return *r;
    }
    let r = match e.view() {
        ExprView::Const { decl_name, .. } => {
            return env
                .rec_fn_names
                .iter()
                .any(|n| lean_types::externs::init::prelude::name_beq(n, decl_name));
        }
        ExprView::App { r#fn, arg } => {
            let (f, a) = (r#fn.clone(), arg.clone());
            contains_rec_fn(env, st, &f) || contains_rec_fn(env, st, &a)
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (t, b) = (binder_type.clone(), body.clone());
            contains_rec_fn(env, st, &t) || contains_rec_fn(env, st, &b)
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            let (t, v, b) = (r#type.clone(), value.clone(), body.clone());
            contains_rec_fn(env, st, &t)
                || contains_rec_fn(env, st, &v)
                || contains_rec_fn(env, st, &b)
        }
        ExprView::Mdata { expr, .. } => {
            let x = expr.clone();
            return contains_rec_fn(env, st, &x);
        }
        ExprView::Proj { r#struct, .. } => {
            let x = r#struct.clone();
            contains_rec_fn(env, st, &x)
        }
        _ => false,
    };
    st.borrow_mut().cache.insert(key, (e.clone(), r));
    r
}

/// `withRef ref x` in `MetaM`.
fn with_ref_meta<R>(m: &mut MetaM<'_>, r: &Syntax, f: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
    use lean_types::lean::core_m::ContextApi as _;
    let core_ctx = m.inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(|core| core.rebind(&core_ctx), f)
}

/// `replaceIndPredRecApps.loop ctx e`.
fn ind_pred_loop(
    m: &mut MetaM<'_>,
    env: &Rc<IndPredEnv>,
    st: &Rc<RefCell<IndPredState>>,
    ctx: RecursionContext,
    e: Expr,
) -> MetaResult<Expr> {
    if !contains_rec_fn(env, st, &e) {
        return Ok(e);
    }
    match e.view() {
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let (n, c, b) = (binder_name.clone(), binder_info, body.clone());
            let d = ind_pred_loop(m, env, st, ctx.clone(), binder_type.clone())?;
            m.with_local_decl(n, c, d, |m, x| {
                let body = ind_pred_loop(
                    m,
                    env,
                    st,
                    ctx,
                    slean_leanobj::instantiate::instantiate1(&b, &x),
                )?;
                crate::meta::binding::exports::mk_lambda_fvars(
                    m,
                    &LArray::from_vec(vec![x]),
                    body,
                    false,
                    true,
                    false,
                    true,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )
            })
        }
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let (n, c, b) = (binder_name.clone(), binder_info, body.clone());
            let d = ind_pred_loop(m, env, st, ctx.clone(), binder_type.clone())?;
            m.with_local_decl(n, c, d, |m, x| {
                let body = ind_pred_loop(
                    m,
                    env,
                    st,
                    ctx,
                    slean_leanobj::instantiate::instantiate1(&b, &x),
                )?;
                crate::meta::binding::exports::mk_forall_fvars(
                    m,
                    &LArray::from_vec(vec![x]),
                    body,
                    false,
                    true,
                    true,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )
            })
        }
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            let (n, b, nondep) = (decl_name.clone(), body.clone(), nondep);
            let t = ind_pred_loop(m, env, st, ctx.clone(), r#type.clone())?;
            let v = ind_pred_loop(m, env, st, ctx.clone(), value.clone())?;
            // `mapLetDecl n t v (loop ctx <| body.instantiate1 ·) (nondep := nondep)`
            m.with_let_decl(n, t, v, nondep, 0, |m, x| {
                let body = ind_pred_loop(
                    m,
                    env,
                    st,
                    ctx,
                    slean_leanobj::instantiate::instantiate1(&b, &x),
                )?;
                crate::meta::binding::exports::mk_let_fvars(
                    m,
                    &LArray::from_vec(vec![x]),
                    body,
                    true,
                    false,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )
            })
        }
        ExprView::Mdata { data_0, expr: b } => {
            let (data, b) = (data_0.clone(), b.clone());
            if let Some(stx) = crate::elab::rec_app_syntax::get_rec_app_syntax_entry(&e)
                .get()
                .cloned()
            {
                return with_ref_meta(m, &stx, |m| ind_pred_loop(m, env, st, ctx, b));
            }
            let b2 = ind_pred_loop(m, env, st, ctx, b.clone())?;
            if b2.as_obj().ptr_eq(b.as_obj()) {
                Ok(e)
            } else {
                Ok(Expr::mdata(data, b2))
            }
        }
        ExprView::Proj {
            type_name,
            idx,
            r#struct: e2,
        } => {
            let (t, i, e2) = (type_name.clone(), idx.clone(), e2.clone());
            let e3 = ind_pred_loop(m, env, st, ctx, e2.clone())?;
            if e3.as_obj().ptr_eq(e2.as_obj()) {
                Ok(e)
            } else {
                Ok(Expr::proj(t, i, e3))
            }
        }
        ExprView::App { .. } => {
            let Some(matcher_app) =
                crate::meta_match::match_::matcher_app::basic::match_matcher_app_q_opt(
                    m,
                    e.clone(),
                    false,
                )?
                .get()
                .cloned()
            else {
                return process_app(m, env, st, ctx, e);
            };
            let any_loose = env.rec_arg_infos.iter().any(|i| {
                crate::elab::pre_definition::structural::basic::rec_arg_has_loose_bvars_at(
                    i.fn_name().clone(),
                    i.rec_arg_pos().clone(),
                    &e,
                )
            });
            if !any_loose {
                return process_app(m, env, st, ctx, e);
            }
            let ma = matcher_app.clone();
            crate::core::rt::trace::trace(m, ELAB_DEFINITION_STRUCTURAL.get(), || {
                lean_types::lean::message::MessageData::compose(
                    msg_str("matcherApp before adding below transformation:\n"),
                    crate::data::vocab::message_format::of_expr_port(
                        crate::meta_match::match_::matcher_app::basic::exports::to_expr(ma),
                    ),
                )
            })?;
            // `recArgInfos[0]!.indGroupInst.params.size`
            let nreal_params = match env.rec_arg_infos.get(0) {
                Some(i) => i.ind_group_inst().params().len(),
                None => 0,
            };
            // the alternatives' transformation runs `loop` on this thread, before mkBelowMatcher
            // returns (a scoped closure, spec 003 FR13)
            let (env2, st2) = (env.clone(), st.clone());
            let (transform, _scope_transform) = crate::elab::scoped::scoped_monadic_fn::<
                lean_types::monad::MetaFamily,
            >(2, move |m, args| {
                let mut it = args.into_iter();
                let ctx = RecursionContext::from_obj(it.next().expect("the context"));
                let e = Expr::from_obj(it.next().expect("the alternative"));
                ind_pred_loop(m, &env2, &st2, ctx, e)
                    .map(|e| e.into_obj())
                    .map_err(|e| e.into_obj())
            });
            let r = crate::meta_match::ind_pred_below::exports::mk_below_matcher(
                m,
                matcher_app,
                env.params.clone(),
                Nat::from_u64(nreal_params as u64),
                ctx.clone(),
                transform.into_obj(),
            )?;
            match r.get().cloned() {
                Some(p) => {
                    st.borrow_mut().matchers.push(p.snd().clone());
                    // recursive applications may still be hidden in e.g. the discriminants
                    process_app(m, env, st, ctx, p.fst().clone())
                }
                None => process_app(m, env, st, ctx, e),
            }
        }
        _ => {
            crate::elab::pre_definition::basic::ensure_no_rec_fn(
                m,
                env.rec_fn_names.clone(),
                e.clone(),
            )?;
            Ok(e)
        }
    }
}

/// `replaceIndPredRecApps.loop`'s `processApp e`: the arguments transformed, a recursive
/// application replaced.
fn process_app(
    m: &mut MetaM<'_>,
    env: &Rc<IndPredEnv>,
    st: &Rc<RefCell<IndPredState>>,
    ctx: RecursionContext,
    e: Expr,
) -> MetaResult<Expr> {
    let f = crate::data::vocab::expr::get_app_fn(&e);
    let mut args = Vec::new();
    for a in crate::data::vocab::expr::get_app_args(e.clone()).iter() {
        args.push(ind_pred_loop(m, env, st, ctx.clone(), a.clone())?);
    }
    let args = LArray::from_vec(args);
    if let ExprView::Const { decl_name: c, .. } = f.view() {
        if let Some(fidx) = env
            .rec_fn_names
            .iter()
            .position(|n| lean_types::externs::init::prelude::name_beq(n, c))
        {
            // `recArgInfos[fidx]!`: `fidx` indexes `recFnNames`, as long
            let info = env
                .rec_arg_infos
                .get(fidx)
                .cloned()
                .expect("recArgInfos and recFnNames have one entry per function");
            return replace_ind_pred_rec_app(
                m,
                &info,
                &ctx,
                &Nat::from_u64(fidx as u64),
                &env.positions,
                e,
                &args,
            );
        }
    }
    let f2 = ind_pred_loop(m, env, st, ctx, f)?;
    Ok(crate::data::vocab::expr::mk_app_n(f2, &args))
}

static ELAB_DEFINITION_STRUCTURAL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Elab", "definition", "structural"]));

/// `replaceIndPredRecApps recArgInfos positions params ctx e`, run with an empty matcher array:
/// the transformed expression and the matchers' side effects.
fn replace_ind_pred_rec_apps(
    m: &mut MetaM<'_>,
    rec_arg_infos: LArray<RecArgInfo>,
    positions: Positions,
    params: LArray<Expr>,
    ctx: RecursionContext,
    e: Expr,
) -> MetaResult<(Expr, Vec<Obj>)> {
    let rec_fn_names =
        LArray::from_vec(rec_arg_infos.iter().map(|i| i.fn_name().clone()).collect());
    let env = Rc::new(IndPredEnv {
        rec_arg_infos,
        positions,
        params,
        rec_fn_names,
    });
    let st = Rc::new(RefCell::new(IndPredState::default()));
    let r = ind_pred_loop(m, &env, &st, ctx, e)?;
    let matchers = std::mem::take(&mut st.borrow_mut().matchers);
    Ok((r, matchers))
}

/// `mkIndPredBRecOnF recArgInfos positions recArgInfo value FType params`: the functional of the
/// `.brecOn` application, over the indices and major premise, the `below` hypothesis and the
/// other arguments, with the matchers' side effects to run.
#[lean_obj::lean_export("Lean.Elab.Structural.mkIndPredBRecOnF", boxed)]
pub fn mk_ind_pred_b_rec_on_f(
    m: &mut MetaM<'_>,
    rec_arg_infos: LArray<RecArgInfo>,
    positions: Positions,
    rec_arg_info: RecArgInfo,
    value: Expr,
    f_type: Expr,
    params: LArray<Expr>,
) -> MetaResult<lean_types::Prod<Expr, LArray<Obj>>> {
    crate::meta::imports::lambda_telescope_imp(
        m,
        value,
        true,
        false,
        true,
        false,
        None,
        false,
        |m, xs, value| {
            let p = crate::sym::elab::pre_definition::structural::rec_arg_info::entry_pick_indices_major(
            rec_arg_info.clone(),
            LArray::from_vec(xs.to_vec()),
        );
            let (indices_major_args, other_args) = (p.fst().clone(), p.snd().clone());
            let f_type = crate::meta::basic_misc::exports::instantiate_forall(
                m,
                f_type,
                &indices_major_args,
            )?;
            m.forall_telescope_reducing_aux(f_type, Some(1), false, false, |m, below, _| {
                let below = below.first().cloned().unwrap_or_else(|| {
                    panic_out_of_bounds();
                    Expr::sort(lean_types::lean::level::Level::zero())
                });
                let below_ty = m.infer_type(below.clone())?;
                let below_name = crate::data::vocab::expr::const_name_bang(
                    &crate::data::vocab::expr::get_app_fn(
                        &crate::data::vocab::expr::get_forall_body(&below_ty),
                    ),
                );
                let major = indices_major_args
                    .get(indices_major_args.len().wrapping_sub(1))
                    .cloned()
                    .unwrap_or_else(|| Expr::sort(lean_types::lean::level::Level::zero()));
                let belows = TreeMap::<FVarId, lean_types::Prod<Name, Expr>>::empty().insert(
                    fvar_cmp,
                    crate::data::vocab::expr::fvar_id_bang(&major),
                    lean_types::Prod::new(below_name, below.clone()),
                );
                let ctx = RecursionContext::mk(
                    belows.into_obj(),
                    TreeMap::<FVarId, lean_types::Prod<Nat, Expr>>::empty().into_obj(),
                );
                let (value_new, matchers) =
                    crate::elab::pre_definition::basic::with_decl_name_for_aux_naming_meta(
                        m,
                        rec_arg_info.fn_name().clone(),
                        |m| {
                            replace_ind_pred_rec_apps(
                                m,
                                rec_arg_infos.clone(),
                                positions.clone(),
                                params.clone(),
                                ctx.clone(),
                                value.clone(),
                            )
                        },
                    )?;
                let mut lam_xs: Vec<Expr> = indices_major_args.iter().cloned().collect();
                lam_xs.push(below);
                lam_xs.extend(other_args.iter().cloned());
                let expr = crate::meta::binding::exports::mk_lambda_fvars(
                    m,
                    &LArray::from_vec(lam_xs),
                    value_new,
                    false,
                    true,
                    false,
                    true,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )?;
                Ok(lean_types::Prod::new(expr, LArray::from_vec(matchers)))
            })
        },
    )
}
