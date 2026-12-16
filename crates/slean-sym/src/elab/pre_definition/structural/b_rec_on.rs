//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/Structural/BRecOn.lean` (Copyright (c) 2021
//! Microsoft Corporation, Apache 2.0): structural recursion compiled to `.brecOn` — the search
//! for the induction hypothesis in the `below` dictionary (`toBelow`), the rewriting of
//! recursive calls (`replaceRecApps`), and the `.brecOn` motive, functional, constant and
//! application builders.

use super::rec_arg_info::{get_bang, pick_indices_major};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::pre_definition::structural::ind_group_info::IndGroupInstApi;
use lean_types::lean::elab::pre_definition::structural::rec_arg_info::{RecArgInfo, RecArgInfoApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_core::rt::message::{MessageData, indent_expr, of_expr, of_str};
use slean_core::rt::trace::{default_trace_result, trace, with_trace_node};
use slean_meta::basic::MetaOps;
use std::collections::HashMap;

type Res<T> = Result<T, Exception>;

crate::name! {
    PPROD = "PProd",
    AND = "And",
    PUNIT = "PUnit",
    TRUE = "True",
    ELAB_DEFINITION_STRUCTURAL = "Elab.definition.structural",
    C = "C",
}

fn cls() -> &'static Name {
    ELAB_DEFINITION_STRUCTURAL.get()
}

fn c(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}

use crate::elab::pre_definition::util::{NatExt, exprs_msg as util_exprs_msg, nat_msg};
pub(crate) use crate::elab::pre_definition::util::{caught, throw};

/// `lambdaTelescope e k`.
pub(crate) fn lambda_telescope<R>(
    m: &mut MetaM<'_>,
    e: Expr,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> Res<R>,
) -> Res<R> {
    slean_meta::imports::lambda_telescope_imp(m, e, true, false, true, false, None, false, k)
}

/// `lambdaBoundedTelescope e maxFVars k`.
pub(crate) fn lambda_bounded_telescope<R>(
    m: &mut MetaM<'_>,
    e: Expr,
    max: usize,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> Res<R>,
) -> Res<R> {
    slean_meta::imports::lambda_telescope_imp(m, e, true, false, true, false, Some(max), false, k)
}

/// `mkLambdaFVars xs e` (defaults).
pub(crate) fn mk_lambda_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> Res<Expr> {
    slean_meta::imports::mk_lambda_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        e,
        false,
        true,
        false,
        true,
        BinderInfo::Implicit,
    )
}

/// `mkForallFVars xs e` (defaults).
pub(crate) fn mk_forall_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> Res<Expr> {
    slean_meta::imports::mk_forall_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        e,
        false,
        true,
        true,
        BinderInfo::Implicit,
    )
}

/// `mkAppN f args`.
pub(crate) fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

/// `e.getAppFn` and `e.getAppArgs`.
pub(crate) fn get_app(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut f = e.clone();
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        let next = r#fn.clone();
        f = next;
    }
    args.reverse();
    (f, args)
}

fn eqv(a: &Expr, b: &Expr) -> bool {
    slean_leanobj::expr_eq::expr_eqv(a, b)
}

fn name_eq(a: &Name, b: &Name) -> bool {
    lean_calls::init::prelude::name_beq(a, b)
}

/// `Level.ofNat n`.
fn level_of_nat(n: u32) -> Level {
    (0..n).fold(Level::zero(), |l, _| Level::succ(l))
}

/// `throwToBelowFailed`.
fn throw_to_below_failed<T>(m: &mut MetaM<'_>) -> Res<T> {
    throw(m, of_str("toBelow failed"))
}

type BelowK<'k, T = Expr> = dyn FnMut(&mut MetaM<'_>, &Expr, &Expr) -> Res<T> + 'k;

/// `searchPProd e F k`: `k` on the component of the `PProd`/`And` packing `e` that it accepts,
/// trying the left component first (`<|>`: the state restored before the right one).
pub fn search_pprod<T>(m: &mut MetaM<'_>, e: &Expr, f: &Expr, k: &mut BelowK<'_, T>) -> Res<T> {
    let w = m.whnf(e.clone())?;
    if let ExprView::App { r#fn: f1, arg: d2 } = w.view()
        && let ExprView::App {
            r#fn: head,
            arg: d1,
        } = f1.view()
        && let ExprView::Const { decl_name, .. } = head.view()
    {
        let pair = if name_eq(decl_name, PPROD.get()) {
            Some(PPROD.get())
        } else if name_eq(decl_name, AND.get()) {
            Some(AND.get())
        } else {
            None
        };
        if let Some(s) = pair {
            let (d1, d2) = (d1.clone(), d2.clone());
            let saved = m.save_state()?;
            let left = Expr::proj(s.clone(), Nat::small(0), f.clone());
            return match search_pprod(m, &d1, &left, k) {
                Ok(v) => Ok(v),
                Err(ex) if !caught(&ex) => Err(ex),
                Err(_) => {
                    m.restore(&saved)?;
                    let right = Expr::proj(s.clone(), Nat::small(1), f.clone());
                    search_pprod(m, &d2, &right, k)
                }
            };
        }
    }
    if let ExprView::Const { decl_name, .. } = w.view()
        && (name_eq(decl_name, PUNIT.get()) || name_eq(decl_name, TRUE.get()))
    {
        return throw_to_below_failed(m);
    }
    k(m, e, f)
}

/// `toBelowAux C belowDict arg F`.
fn to_below_aux(
    m: &mut MetaM<'_>,
    cc: &Expr,
    below_dict: &Expr,
    arg: &Expr,
    f: &Expr,
) -> Res<Expr> {
    trace(m, cls(), || {
        c(
            c(
                c(of_str("belowDict start:"), indent_expr(below_dict)),
                of_str("\narg:"),
            ),
            indent_expr(arg),
        )
    })?;
    search_pprod(m, below_dict, f, &mut |m, below_dict, f| {
        trace(m, cls(), || {
            c(of_str("belowDict step 1:"), indent_expr(below_dict))
        })?;
        let (cc, arg, f) = (cc.clone(), arg.clone(), f.clone());
        m.forall_telescope_reducing(
            below_dict.clone(),
            false,
            false,
            move |m, xs, below_dict| {
                let arg =
                    slean_meta::transform::exports::zeta_reduce(m, arg.clone(), true, true, true)?;
                let (_, arg_args) = get_app(&arg);
                if arg_args.len() < xs.len() {
                    return throw_to_below_failed(m);
                }
                let n = arg_args.len();
                let tail: Vec<Expr> = arg_args[n - xs.len()..n].to_vec();
                let below_dict = slean_data::vocab::expr2::replace_fvars(
                    &below_dict,
                    &LArray::from_vec(xs.to_vec()),
                    &LArray::from_vec(tail.clone()),
                );
                let f2 = mk_app_n(f.clone(), &tail);
                search_pprod(m, &below_dict, &f2, &mut |m, below_dict, f| {
                    trace(m, cls(), || {
                        c(of_str("belowDict step 2:"), indent_expr(below_dict))
                    })?;
                    match below_dict.view() {
                        ExprView::App {
                            r#fn: fun,
                            arg: below_arg,
                        } => {
                            let (h, _) = get_app(fun);
                            if !eqv(&h, &cc) {
                                return throw_to_below_failed(m);
                            }
                            if !m.is_def_eq(below_arg.clone(), arg.clone())? {
                                return throw_to_below_failed(m);
                            }
                            Ok(f.clone())
                        }
                        _ => {
                            trace(m, cls(), || {
                                c(of_str("belowDict not an app:"), indent_expr(below_dict))
                            })?;
                            throw_to_below_failed(m)
                        }
                    }
                })
            },
        )
    })
}

/// `isTracingEnabledFor cls`.
fn tracing(m: &mut MetaM<'_>) -> bool {
    slean_core::rt::trace::is_tracing_enabled_for(m.inner(), cls())
}

/// Whether `withBelowDict` type-checks its terms: when tracing (v4.36), always (v4.35).
fn check_types(m: &mut MetaM<'_>) -> bool {
    slean_version::if_else_ge_4_36!({ tracing(m) } else {
        {
            let _ = (m, tracing);
            true
        }
    })
}

/// `Positions.numIndices positions`: the number of functions over all type formers.
pub(crate) fn num_indices(positions: &LArray<LArray<Nat>>) -> usize {
    positions.iter().map(|p| p.len()).sum()
}

/// `Positions.mapMwith f positions ys xs`: `f y (poss.map (xs[·]!))` along `ys` and `positions`.
pub(crate) fn map_m_with<T>(
    m: &mut MetaM<'_>,
    positions: &LArray<LArray<Nat>>,
    ys: &[Expr],
    xs: &[Expr],
    mut f: impl FnMut(&mut MetaM<'_>, &Expr, Vec<Expr>) -> Res<T>,
) -> Res<Vec<T>> {
    if positions.len() != ys.len() {
        crate::sym_m::lean_panic(
            "PANIC at Lean.Elab.Structural.Positions.mapMwith Lean.Elab.PreDefinition.Structural.Basic:73:2: assertion violation: positions.size = ys.size\n  ",
        );
    }
    if num_indices(positions) != xs.len() {
        crate::sym_m::lean_panic(
            "PANIC at Lean.Elab.Structural.Positions.mapMwith Lean.Elab.PreDefinition.Structural.Basic:74:2: assertion violation: positions.numIndices = xs.size\n  ",
        );
    }
    let mut out = Vec::new();
    for (y, poss) in ys.iter().zip(positions.iter()) {
        let picked: Vec<Expr> = poss
            .iter()
            .map(|p| get_bang(xs, p.to_usize().unwrap_or(usize::MAX)))
            .collect();
        out.push(f(m, y, picked)?);
    }
    Ok(out)
}

/// `PProdN.packLambdas type es`.
fn pack_lambdas(m: &mut MetaM<'_>, ty: &Expr, es: Vec<Expr>) -> Res<Expr> {
    slean_meta::prod_n::exports::pack_lambdas(m, ty.clone(), LArray::from_vec(es))
}

/// `withLocalDeclsD decls k` for constant types.
fn with_local_decls_d<R>(
    m: &mut MetaM<'_>,
    decls: Vec<(Name, Expr)>,
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> Res<R>,
) -> Res<R> {
    fn go<R>(
        m: &mut MetaM<'_>,
        mut decls: std::vec::IntoIter<(Name, Expr)>,
        mut acc: Vec<Expr>,
        k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> Res<R>,
    ) -> Res<R> {
        match decls.next() {
            None => k(m, acc),
            Some((n, t)) => m.with_local_decl(n, BinderInfo::Default, t, move |m, x| {
                acc.push(x);
                go(m, decls, acc, k)
            }),
        }
    }
    go(m, decls.into_iter(), Vec::new(), k)
}

/// `toMessageData xs` for an array of expressions: `[x, y, …]`.
fn exprs_msg(xs: &[Expr]) -> MessageData {
    util_exprs_msg(xs)
}

/// `withBelowDict below numIndParams positions k`: `k` on fresh canary motives `Cs` and the
/// `below` dictionary with them in place of the real motives.
fn with_below_dict(
    m: &mut MetaM<'_>,
    below: &Expr,
    num_ind_params: usize,
    positions: &LArray<LArray<Nat>>,
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>, Expr) -> Res<Expr>,
) -> Res<Expr> {
    let num_type_formers = positions.len();
    let below_type = m.infer_type(below.clone())?;
    trace(m, cls(), || c(of_str("belowType: "), of_expr(&below_type)))?;
    // v4.35 checks the type whether or not it traces (spec 036 FR4).
    if check_types(m) && !slean_meta::check::exports::is_type_correct(m, below.clone())? {
        trace(m, cls(), || of_str("not type correct!"))?;
    }
    let (f, args) = get_app(&below_type);
    if num_ind_params + num_type_formers >= args.len() {
        trace(m, cls(), || {
            c(of_str("unexpected 'below' type"), indent_expr(&below_type))
        })?;
        return throw_to_below_failed(m);
    }
    let params = &args[..num_ind_params];
    let final_args = &args[num_ind_params + num_type_formers..];
    let pre = mk_app_n(f, params);
    let motive_types: Vec<Expr> = slean_meta::infer_type::exports::infer_argument_types_n(
        m,
        Nat::from_u64(num_type_formers as u64),
        pre.clone(),
    )?
    .iter()
    .cloned()
    .collect();
    let num_motives = num_indices(positions);
    trace(m, cls(), || {
        c(
            of_str("numMotives: "),
            nat_msg(&Nat::from_u64(num_motives as u64)),
        )
    })?;
    let mut c_types = vec![Expr::sort(level_of_nat(37)); num_motives];
    for (poss, motive_type) in positions.iter().zip(motive_types.iter()) {
        for pos in poss.iter() {
            match pos.to_usize() {
                Some(p) if p < c_types.len() => c_types[p] = motive_type.clone(),
                _ => crate::sym_m::lean_panic("Error: index out of bounds"),
            }
        }
    }
    let mut c_decls = Vec::with_capacity(c_types.len());
    for t in c_types {
        let n = slean_env::core_m_ops::mk_fresh_user_name(m.inner_mut(), C.get().clone())?;
        c_decls.push((n, t));
    }
    with_local_decls_d(m, c_decls, move |m, cs| {
        let packed_cs = map_m_with(m, positions, &motive_types, &cs, |m, y, es| {
            pack_lambdas(m, y, es)
        })?;
        let below_dict = mk_app_n(pre.clone(), &packed_cs);
        let below_dict = mk_app_n(below_dict, final_args);
        trace(m, cls(), || {
            c(
                c(
                    c(of_str("initial belowDict for "), exprs_msg(&cs)),
                    of_str(":"),
                ),
                indent_expr(&below_dict),
            )
        })?;
        if check_types(m) && !slean_meta::check::exports::is_type_correct(m, below_dict.clone())? {
            trace(m, cls(), || of_str("not type correct!"))?;
        }
        k(m, cs, below_dict)
    })
}

/// `toBelow below numIndParams positions fnIndex recArg`: the induction hypothesis for the
/// recursive call on `recArg`, read from the `below` dictionary.
pub fn to_below(
    m: &mut MetaM<'_>,
    below: &Expr,
    num_ind_params: usize,
    positions: &LArray<LArray<Nat>>,
    fn_index: usize,
    rec_arg: &Expr,
) -> Res<Expr> {
    let (below2, rec_arg2) = (below.clone(), rec_arg.clone());
    with_trace_node(
        m,
        cls(),
        default_trace_result,
        move |m, _| {
            let t = m.infer_type(below2.clone())?;
            Ok(c(
                c(
                    c(of_str("searching IH for "), of_expr(&rec_arg2)),
                    of_str(" in "),
                ),
                of_expr(&t),
            ))
        },
        |m| {
            with_below_dict(m, below, num_ind_params, positions, |m, cs, below_dict| {
                let cc = get_bang(&cs, fn_index);
                to_below_aux(m, &cc, &below_dict, rec_arg, below)
            })
        },
        true,
        "",
    )
}

/// `replaceRecApps`' `containsRecFn`: whether `e` mentions one of the functions, memoized by
/// pointer (`HasConstCache`).
pub(crate) struct HasConst<'n> {
    pub(crate) names: &'n [Name],
    pub(crate) cache: HashMap<usize, (Expr, bool)>,
}

impl HasConst<'_> {
    pub(crate) fn contains(&mut self, e: &Expr) -> bool {
        let key = e.as_obj().addr();
        if let Some((_, r)) = self.cache.get(&key) {
            return *r;
        }
        let r = match e.view() {
            ExprView::Const { decl_name, .. } => {
                return self.names.iter().any(|n| name_eq(n, decl_name));
            }
            ExprView::App { r#fn, arg } => {
                let (f, a) = (r#fn.clone(), arg.clone());
                self.contains(&f) || self.contains(&a)
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                let (t, b) = (binder_type.clone(), body.clone());
                self.contains(&t) || self.contains(&b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let (t, v, b) = (r#type.clone(), value.clone(), body.clone());
                self.contains(&t) || self.contains(&v) || self.contains(&b)
            }
            ExprView::Mdata { expr, .. } => {
                let x = expr.clone();
                return self.contains(&x);
            }
            ExprView::Proj { r#struct, .. } => {
                let x = r#struct.clone();
                return self.contains(&x);
            }
            _ => return false,
        };
        self.cache.insert(key, (e.clone(), r));
        r
    }
}

/// `withRef stx x` in `MetaM`.
pub(crate) fn with_ref<R>(
    m: &mut MetaM<'_>,
    stx: &lean_types::init::prelude::Syntax,
    x: impl FnOnce(&mut MetaM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::ContextApi;
    let core = m.inner().ctx();
    let r = slean_init::core_data::init::prelude::replace_ref(stx, core.r#ref());
    let ctx = core.clone().with_ref(r);
    m.with_inner(|cm| cm.rebind(&ctx), x)
}

/// `replaceRecApps recArgInfos positions below e`: every recursive call replaced by its
/// induction hypothesis from `below`.
fn replace_rec_apps(
    m: &mut MetaM<'_>,
    rec_arg_infos: &[RecArgInfo],
    positions: &LArray<LArray<Nat>>,
    below: &Expr,
    e: &Expr,
) -> Res<Expr> {
    let rec_fn_names: Vec<Name> = rec_arg_infos.iter().map(|r| r.fn_name().clone()).collect();
    let mut cache = HasConst {
        names: &rec_fn_names,
        cache: HashMap::new(),
    };
    let ctx = ReplaceCtx {
        rec_arg_infos,
        positions,
        rec_fn_names: &rec_fn_names,
    };
    replace_loop(m, &ctx, &mut cache, below, e)
}

struct ReplaceCtx<'a> {
    rec_arg_infos: &'a [RecArgInfo],
    positions: &'a LArray<LArray<Nat>>,
    rec_fn_names: &'a [Name],
}

/// `replaceRecApps.loop below e`.
fn replace_loop(
    m: &mut MetaM<'_>,
    ctx: &ReplaceCtx<'_>,
    cache: &mut HasConst<'_>,
    below: &Expr,
    e: &Expr,
) -> Res<Expr> {
    if !cache.contains(e) {
        return Ok(e.clone());
    }
    match e.view() {
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let d = replace_loop(m, ctx, cache, below, binder_type)?;
            let (n, b) = (binder_name.clone(), body.clone());
            m.with_local_decl(n, binder_info, d, |m, x| {
                let b2 = replace_loop(
                    m,
                    ctx,
                    cache,
                    below,
                    &slean_leanobj::instantiate::instantiate1(&b, &x),
                )?;
                mk_lambda_fvars(m, &[x], b2)
            })
        }
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let d = replace_loop(m, ctx, cache, below, binder_type)?;
            let (n, b) = (binder_name.clone(), body.clone());
            m.with_local_decl(n, binder_info, d, |m, x| {
                let b2 = replace_loop(
                    m,
                    ctx,
                    cache,
                    below,
                    &slean_leanobj::instantiate::instantiate1(&b, &x),
                )?;
                mk_forall_fvars(m, &[x], b2)
            })
        }
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            let t = replace_loop(m, ctx, cache, below, r#type)?;
            let v = replace_loop(m, ctx, cache, below, value)?;
            let (n, b) = (decl_name.clone(), body.clone());
            // `mapLetDecl n t v (nondep := nondep) (usedLetOnly := false) k`.
            m.with_let_decl(n, t, v, nondep, 0, |m, x| {
                let b2 = replace_loop(
                    m,
                    ctx,
                    cache,
                    below,
                    &slean_leanobj::instantiate::instantiate1(&b, &x),
                )?;
                slean_meta::binding::exports::mk_let_fvars(
                    m,
                    &LArray::from_vec(vec![x]),
                    b2,
                    false,
                    false,
                    BinderInfo::Implicit,
                )
            })
        }
        ExprView::Mdata { data_0: data, expr } => {
            if let Some(stx) = lean_calls::lean::elab::rec_app_syntax::get_rec_app_syntax_q(e).get()
            {
                let b = expr.clone();
                let stx = stx.clone();
                with_ref(m, &stx, |m| replace_loop(m, ctx, cache, below, &b))
            } else {
                let (d, b) = (data.clone(), expr.clone());
                let b2 = replace_loop(m, ctx, cache, below, &b)?;
                Ok(Expr::mdata(d, b2))
            }
        }
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            let (n, i, s) = (type_name.clone(), idx.clone(), r#struct.clone());
            let s2 = replace_loop(m, ctx, cache, below, &s)?;
            Ok(Expr::proj(n, i, s2))
        }
        ExprView::App { .. } => {
            let e = e.clone();
            match slean_meta_match::match_::matcher_app::basic::match_matcher_app_q_opt(
                m,
                e.clone(),
                true,
            )?
            .get()
            {
                Some(matcher_app) => {
                    let all_clear = ctx.rec_arg_infos.iter().all(|r| {
                        !lean_calls::lean::elab::pre_definition::structural::basic::rec_arg_has_loose_b_vars_at(
                            r.fn_name().clone(),
                            r.rec_arg_pos().clone(),
                            &e,
                        )
                    });
                    if all_clear {
                        return process_app(m, ctx, cache, below, &e);
                    }
                    let below_ty = m.infer_type(below.clone())?;
                    trace(m, cls(), || {
                        c(
                            c(
                                c(of_str("below before matcherApp.addArg: "), of_expr(below)),
                                of_str(" : "),
                            ),
                            of_expr(&below_ty),
                        )
                    })?;
                    let matcher_app = matcher_app.clone();
                    match slean_meta_match::match_::matcher_app::transform::exports::add_arg_q(
                        m,
                        matcher_app,
                        below.clone(),
                    )?
                    .get()
                    {
                        Some(ma) => {
                            use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi;
                            let ma = ma.clone();
                            let alts: Vec<Expr> = ma.alts().iter().cloned().collect();
                            let nums: Vec<Nat> = slean_meta_match::match_::matcher_app::basic::exports::alt_num_params(ma.clone()).iter().cloned().collect();
                            let mut alts_new = Vec::with_capacity(alts.len());
                            for (alt, num_params) in alts.iter().zip(nums.iter()) {
                                let np = num_params.to_usize().unwrap_or(usize::MAX);
                                let (alt2, e2) = (alt.clone(), e.clone());
                                let np_nat = num_params.clone();
                                let a = lambda_bounded_telescope(
                                    m,
                                    alt.clone(),
                                    np.saturating_add(1),
                                    |m, xs, alt_body| {
                                        trace(m, cls(), || {
                                            c(
                                                c(
                                                    c(of_str("altNumParams: "), nat_msg(&np_nat)),
                                                    of_str(", xs: "),
                                                ),
                                                exprs_msg(xs),
                                            )
                                        })?;
                                        if xs.len() != np.saturating_add(1) {
                                            return throw(
                                                m,
                                                c(
                                                    c(
                                                        c(
                                                            of_str(
                                                                "unexpected matcher application alternative",
                                                            ),
                                                            indent_expr(&alt2),
                                                        ),
                                                        of_str("\nat application"),
                                                    ),
                                                    indent_expr(&e2),
                                                ),
                                            );
                                        }
                                        let below_for_alt = get_bang(xs, np);
                                        let body =
                                            replace_loop(m, ctx, cache, &below_for_alt, &alt_body)?;
                                        mk_lambda_fvars(m, xs, body)
                                    },
                                )?;
                                alts_new.push(a);
                            }
                            let ma2 = ma.with_alts(LArray::from_vec(alts_new));
                            Ok(slean_meta_match::match_::matcher_app::basic::exports::to_expr(ma2))
                        }
                        None => {
                            trace(m, cls(), || of_str("`matcherApp.addArg?` failed"))?;
                            process_app(m, ctx, cache, below, &e)
                        }
                    }
                }
                None => process_app(m, ctx, cache, below, &e),
            }
        }
        _ => {
            lean_calls::lean::elab::pre_definition::basic::ensure_no_rec_fn(
                m,
                LArray::from_vec(ctx.rec_fn_names.to_vec()),
                e.clone(),
            )?;
            Ok(e.clone())
        }
    }
}

/// `replaceRecApps.loop`'s `processApp e`.
fn process_app(
    m: &mut MetaM<'_>,
    ctx: &ReplaceCtx<'_>,
    cache: &mut HasConst<'_>,
    below: &Expr,
    e: &Expr,
) -> Res<Expr> {
    let (f, args) = get_app(e);
    let fn_idx = ctx.rec_arg_infos.iter().position(|r| match f.view() {
        ExprView::Const { decl_name, .. } => name_eq(decl_name, r.fn_name()),
        _ => false,
    });
    if let Some(fn_idx) = fn_idx {
        let info = &ctx.rec_arg_infos[fn_idx];
        let Some(rec_arg) = info
            .rec_arg_pos()
            .to_usize()
            .and_then(|p| args.get(p))
            .cloned()
        else {
            return throw(
                m,
                c(
                    of_str("insufficient number of parameters at recursive application "),
                    indent_expr(e),
                ),
            );
        };
        let rec_arg = replace_loop(m, ctx, cache, below, &rec_arg)?;
        let num_params = info.ind_group_inst().params().len();
        let f = match to_below(m, below, num_params, ctx.positions, fn_idx, &rec_arg) {
            Ok(f) => f,
            Err(ex) if !caught(&ex) => return Err(ex),
            Err(_) => {
                return throw(
                    m,
                    c(
                        of_str("failed to eliminate recursive application"),
                        indent_expr(e),
                    ),
                );
            }
        };
        let ys: Vec<Expr> = slean_meta::fixed_params::perm_pick_varying_as::<Expr>(
            info.fixed_param_perm(),
            &LArray::from_vec(args.clone()),
        )
        .iter()
        .cloned()
        .collect();
        let (_, f_args) = pick_indices_major(info, &ys);
        let mut out = Vec::with_capacity(f_args.len());
        for a in &f_args {
            out.push(replace_loop(m, ctx, cache, below, a)?);
        }
        return Ok(mk_app_n(f, &out));
    }
    let f2 = replace_loop(m, ctx, cache, below, &f)?;
    let mut out = Vec::with_capacity(args.len());
    for a in &args {
        out.push(replace_loop(m, ctx, cache, below, a)?);
    }
    Ok(mk_app_n(f2, &out))
}

/// `mkBRecOnMotive recArgInfo value type`.
pub fn mk_brec_on_motive(
    m: &mut MetaM<'_>,
    info: &RecArgInfo,
    value: &Expr,
    ty: &Expr,
) -> Res<Expr> {
    lambda_telescope(m, value.clone(), |m, xs, _| {
        let ty = slean_meta::basic_misc::exports::instantiate_forall(
            m,
            ty.clone(),
            &LArray::from_vec(xs.to_vec()),
        )?;
        let (index_major, others) = pick_indices_major(info, xs);
        let motive = mk_forall_fvars(m, &others, ty)?;
        mk_lambda_fvars(m, &index_major, motive)
    })
}

/// `mkBRecOnF recArgInfos positions recArgInfo value FType`.
pub fn mk_brec_on_f(
    m: &mut MetaM<'_>,
    rec_arg_infos: &[RecArgInfo],
    positions: &LArray<LArray<Nat>>,
    info: &RecArgInfo,
    value: &Expr,
    f_type: &Expr,
) -> Res<Expr> {
    lambda_telescope(m, value.clone(), |m, xs, value| {
        let (index_major, others) = pick_indices_major(info, xs);
        let f_type = slean_meta::basic_misc::exports::instantiate_forall(
            m,
            f_type.clone(),
            &LArray::from_vec(index_major.clone()),
        )?;
        // v4.35 opens the binder with `forallBoundedTelescope FType (some 1)`, no `whnfForall`, the
        // variable a local instance when its type is a class (spec 036 FR4).
        if slean_version::if_else_ge_4_36!({ false } else { true }) {
            return m.forall_telescope_reducing_aux(
                f_type,
                Some(1),
                false,
                false,
                |m, below, _| {
                    let below = match below.first() {
                        Some(b) => b.clone(),
                        None => {
                            crate::sym_m::lean_panic("Error: index out of bounds");
                            Expr::bvar(Nat::small(0))
                        }
                    };
                    let value_new = replace_rec_apps(m, rec_arg_infos, positions, &below, &value)?;
                    let mut all = index_major.clone();
                    all.push(below);
                    all.extend(others.iter().cloned());
                    mk_lambda_fvars(m, &all, value_new)
                },
            );
        }
        let w = slean_meta::meta_basic::exports::whnf_forall(m, f_type.clone())?;
        let ExprView::ForallE {
            binder_name,
            binder_type,
            binder_info,
            ..
        } = w.view()
        else {
            return throw(
                m,
                c(
                    of_str("unexpected type of `brecOn` argument"),
                    indent_expr(&f_type),
                ),
            );
        };
        let (n, below_type) = (binder_name.clone(), binder_type.clone());
        // `withLocalDeclNoLocalInstanceUpdate`.
        let fvar_id = m.mk_fresh_fvar_id();
        let lctx = slean_data::vocab::local_context::mk_local_decl(
            m.lctx().clone(),
            fvar_id.clone(),
            n,
            below_type,
            lean_types::lean::expr::BinderInfo::from_repr(binder_info as u8),
            lean_types::lean::local_context::LocalDeclKind::from_repr(0),
        );
        m.with_lctx(lctx, |m| {
            let below = Expr::fvar(fvar_id);
            let value_new = replace_rec_apps(m, rec_arg_infos, positions, &below, &value)?;
            let mut all = index_major.clone();
            all.push(below);
            all.extend(others.iter().cloned());
            mk_lambda_fvars(m, &all, value_new)
        })
    })
}

/// `mkBRecOnConst`'s `brecOnCons idx`: the `.brecOn` of the `idx`-th type former, applied to the
/// group's parameters.
fn brec_on_cons(info0: &RecArgInfo, brec_on_univ: &Option<Level>, idx: &Nat) -> Expr {
    let group = info0.ind_group_inst();
    let n = lean_calls::lean::elab::pre_definition::structural::ind_group_info::brec_on_name(
        group.to_ind_group_info(),
        idx,
    );
    let us = match brec_on_univ {
        None => group.levels().clone(),
        Some(u) => lean_types::List::cons(u.clone(), group.levels().clone()),
    };
    let params: Vec<Expr> = group.params().iter().cloned().collect();
    mk_app_n(Expr::r#const(n, us), &params)
}

/// `mkBRecOnConst recArgInfos positions motives isIndPred`: the `.brecOn` constants applied to
/// the packed motives, as a function of the type former's index.
pub fn mk_brec_on_const(
    m: &mut MetaM<'_>,
    rec_arg_infos: &[RecArgInfo],
    positions: &LArray<LArray<Nat>>,
    motives: &[Expr],
    is_ind_pred: bool,
) -> Res<BRecOnConst> {
    let info0 = get_info_bang(rec_arg_infos, 0);
    let motive = get_bang(motives, 0);
    let brec_on_univ = if is_ind_pred {
        None
    } else {
        Some(lambda_telescope(m, motive, |m, _, ty| {
            slean_meta::infer_type::exports::get_level(m, ty)
        })?)
    };
    let brec_on_aux = brec_on_cons(&info0, &brec_on_univ, &Nat::small(0));
    let num_motives =
        lean_calls::lean::elab::pre_definition::structural::ind_group_info::num_motives(
            info0.ind_group_inst().to_ind_group_info(),
        );
    let packed_motive_types: Vec<Expr> =
        slean_meta::infer_type::exports::infer_argument_types_n(m, num_motives, brec_on_aux)?
            .iter()
            .cloned()
            .collect();
    let packed_motives = map_m_with(m, positions, &packed_motive_types, motives, |m, y, es| {
        pack_lambdas(m, y, es)
    })?;
    Ok(BRecOnConst {
        info0,
        brec_on_univ,
        packed_motives,
    })
}

/// The result of `mkBRecOnConst`: `fun n => mkAppN (brecOnCons n) packedMotives`.
pub struct BRecOnConst {
    info0: RecArgInfo,
    brec_on_univ: Option<Level>,
    packed_motives: Vec<Expr>,
}

impl BRecOnConst {
    pub fn get(&self, n: &Nat) -> Expr {
        mk_app_n(
            brec_on_cons(&self.info0, &self.brec_on_univ, n),
            &self.packed_motives,
        )
    }
}

fn get_info_bang(xs: &[RecArgInfo], i: usize) -> RecArgInfo {
    match xs.get(i) {
        Some(x) => x.clone(),
        None => {
            crate::sym_m::lean_panic("Error: index out of bounds");
            crate::lean_globals::lean::elab::pre_definition::structural::rec_arg_info::INST_INHABITED_REC_ARG_INFO.get().default().clone()
        }
    }
}

/// `inferBRecOnFTypes recArgInfos positions brecOnConst`: the types of the `F` arguments, one
/// per function.
pub fn infer_brec_on_f_types(
    m: &mut MetaM<'_>,
    rec_arg_infos: &[RecArgInfo],
    positions: &LArray<LArray<Nat>>,
    brec_on_const: &dyn Fn(&Nat) -> Expr,
) -> Res<Vec<Expr>> {
    let num_type_formers = positions.len();
    let info = get_info_bang(rec_arg_infos, 0);
    let brec_on = brec_on_const(info.ind_idx());
    // `prependError m!"brecOn is type incorrect" do check brecOn`.
    if let Err(ex) = slean_meta::check::exports::check(
        m,
        brec_on.clone(),
        lean_types::init::meta_types::TransparencyMode::from_repr(0),
    ) {
        return Err(prepend_error(ex, of_str("brecOn is type incorrect")));
    }
    let brec_on_type = m.infer_type(brec_on)?;
    let skip = info.indices_pos().len() + 1;
    let packed: Vec<Expr> =
        m.forall_telescope_reducing_aux(brec_on_type, Some(skip), false, false, |m, _, t| {
            slean_meta::infer_type::exports::arrow_domains_n(
                m,
                Nat::from_u64(num_type_formers as u64),
                t,
            )
            .map(|a| a.iter().cloned().collect::<Vec<Expr>>())
        })?;
    let mut f_types = vec![Expr::sort(Level::zero()); num_indices(positions)];
    for (pt, poss) in packed.iter().zip(positions.iter()) {
        for pos in poss.iter() {
            match pos.to_usize() {
                Some(p) if p < f_types.len() => f_types[p] = pt.clone(),
                _ => crate::sym_m::lean_panic("Error: index out of bounds"),
            }
        }
    }
    Ok(f_types)
}

pub(crate) use crate::elab::pre_definition::util::prepend_error;

/// `mkBRecOnApp positions fnIdx brecOnConst packedFArgs funTypes recArgInfo value`.
#[allow(clippy::too_many_arguments)]
pub fn mk_brec_on_app(
    m: &mut MetaM<'_>,
    positions: &LArray<LArray<Nat>>,
    fn_idx: usize,
    brec_on_const: &dyn Fn(&Nat) -> Expr,
    packed_f_args: &[Expr],
    fun_types: &[Expr],
    info: &RecArgInfo,
    value: &Expr,
) -> Res<Expr> {
    lambda_telescope(m, value.clone(), |m, ys, _| {
        let (index_major, others) = pick_indices_major(info, ys);
        let brec_on = brec_on_const(info.ind_idx());
        let brec_on = mk_app_n(brec_on, &index_major);
        let brec_on = mk_app_n(brec_on, packed_f_args);
        let found = positions.iter().find_map(|pos| {
            pos.iter()
                .position(|p| p.to_usize() == Some(fn_idx))
                .map(|i| (pos.len(), i))
        });
        let Some((size, idx)) = found else {
            let msg = c(
                c(
                    c(
                        of_str("mkBRecOnApp: Could not find "),
                        nat_msg(&Nat::from_u64(fn_idx as u64)),
                    ),
                    of_str(" in "),
                ),
                crate::elab::pre_definition::util::list_msg(
                    positions
                        .iter()
                        .map(|p| {
                            crate::elab::pre_definition::util::list_msg(
                                p.iter().map(nat_msg).collect(),
                            )
                        })
                        .collect(),
                ),
            );
            return throw(m, msg);
        };
        let brec_on = slean_meta::prod_n::exports::proj_m(
            m,
            &Nat::from_u64(size as u64),
            &Nat::from_u64(idx as u64),
            brec_on,
        )?;
        let body = slean_meta::binding::exports::mk_let_fvars(
            m,
            &LArray::from_vec(fun_types.to_vec()),
            mk_app_n(brec_on, &others),
            true,
            true,
            BinderInfo::Implicit,
        )?;
        mk_lambda_fvars(m, ys, body)
    })
}

#[allow(dead_code)]
fn _uses(_: Obj) {
    let _ = <Expr as Value>::from_obj;
}

// ----- C entries (the compiled signatures' argument forms)

/// The compiled `brecOnConst : Nat → Expr` closure, as a Rust function.
fn brec_on_const_of(obj: &Obj) -> impl Fn(&Nat) -> Expr + '_ {
    move |n: &Nat| {
        let f = lean_obj::closure::Closure::from_obj(obj.clone());
        Expr::from_obj(f.apply1(n.clone().into_obj()))
    }
}

/// `toBelow below numIndParams positions fnIndex recArg`.
pub fn entry_to_below(
    m: &mut MetaM<'_>,
    below: Expr,
    num_ind_params: Nat,
    positions: LArray<LArray<Nat>>,
    fn_index: Nat,
    rec_arg: Expr,
) -> Res<Expr> {
    let nip = num_ind_params.to_usize().unwrap_or(usize::MAX);
    let fi = fn_index.to_usize().unwrap_or(usize::MAX);
    to_below(m, &below, nip, &positions, fi, &rec_arg)
}

/// `mkBRecOnMotive recArgInfo value type`.
pub fn entry_mk_brec_on_motive(
    m: &mut MetaM<'_>,
    info: RecArgInfo,
    value: Expr,
    ty: Expr,
) -> Res<Expr> {
    mk_brec_on_motive(m, &info, &value, &ty)
}

/// `mkBRecOnF recArgInfos positions recArgInfo value FType`.
pub fn entry_mk_brec_on_f(
    m: &mut MetaM<'_>,
    rec_arg_infos: LArray<RecArgInfo>,
    positions: LArray<LArray<Nat>>,
    info: RecArgInfo,
    value: Expr,
    f_type: Expr,
) -> Res<Expr> {
    let infos: Vec<RecArgInfo> = rec_arg_infos.iter().cloned().collect();
    mk_brec_on_f(m, &infos, &positions, &info, &value, &f_type)
}

/// `mkBRecOnConst recArgInfos positions motives isIndPred`: the `Nat → Expr` closure.
pub fn entry_mk_brec_on_const(
    m: &mut MetaM<'_>,
    rec_arg_infos: &LArray<RecArgInfo>,
    positions: &LArray<LArray<Nat>>,
    motives: &LArray<Expr>,
    is_ind_pred: bool,
) -> Res<Obj> {
    let infos: Vec<RecArgInfo> = rec_arg_infos.iter().cloned().collect();
    let mots: Vec<Expr> = motives.iter().cloned().collect();
    let k = mk_brec_on_const(m, &infos, positions, &mots, is_ind_pred)?;
    // its Lean values as the closure's captures (spec 003 FR13)
    let univ = match &k.brec_on_univ {
        Some(u) => lean_types::Option::some(u.clone()),
        None => lean_types::Option::none(),
    };
    let captures = vec![
        k.info0.clone().into_obj(),
        univ.into_obj(),
        LArray::from_vec(k.packed_motives.clone()).into_obj(),
    ];
    Ok(
        lean_obj::closure::Closure::from_fn_with(captures, 1, |caps, args| {
            let k = BRecOnConst {
                info0: RecArgInfo::cast_ref(&caps[0]).clone(),
                brec_on_univ: lean_types::Option::<Level>::cast_ref(&caps[1])
                    .get()
                    .cloned(),
                packed_motives: LArray::<Expr>::cast_ref(&caps[2]).iter().cloned().collect(),
            };
            let n = Nat::from_obj(args[0].clone());
            k.get(&n).into_obj()
        })
        .into_obj(),
    )
}

/// `inferBRecOnFTypes recArgInfos positions brecOnConst`.
pub fn entry_infer_brec_on_f_types(
    m: &mut MetaM<'_>,
    rec_arg_infos: &LArray<RecArgInfo>,
    positions: LArray<LArray<Nat>>,
    brec_on_const: Obj,
) -> Res<LArray<Expr>> {
    let infos: Vec<RecArgInfo> = rec_arg_infos.iter().cloned().collect();
    let bc = brec_on_const_of(&brec_on_const);
    Ok(LArray::from_vec(infer_brec_on_f_types(
        m, &infos, &positions, &bc,
    )?))
}

/// `mkBRecOnApp positions fnIdx brecOnConst packedFArgs funTypes recArgInfo value`.
#[allow(clippy::too_many_arguments)]
pub fn entry_mk_brec_on_app(
    m: &mut MetaM<'_>,
    positions: LArray<LArray<Nat>>,
    fn_idx: Nat,
    brec_on_const: Obj,
    packed_f_args: LArray<Expr>,
    fun_types: LArray<Expr>,
    info: RecArgInfo,
    value: Expr,
) -> Res<Expr> {
    let bc = brec_on_const_of(&brec_on_const);
    let pf: Vec<Expr> = packed_f_args.iter().cloned().collect();
    let ft: Vec<Expr> = fun_types.iter().cloned().collect();
    let fi = fn_idx.to_usize().unwrap_or(usize::MAX);
    mk_brec_on_app(m, &positions, fi, &bc, &pf, &ft, &info, &value)
}

/// `searchPProd e F k` with a Lean continuation `k : Expr → Expr → MetaM α`.
pub fn entry_search_pprod(
    m: &mut MetaM<'_>,
    e: Expr,
    f: Expr,
    k: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    use lean_obj::Value;
    let k = lean_obj::closure::Closure::from_obj(k);
    search_pprod(m, &e, &f, &mut |m, e, f| {
        k.call(m, vec![e.clone().into_obj(), f.clone().into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}
