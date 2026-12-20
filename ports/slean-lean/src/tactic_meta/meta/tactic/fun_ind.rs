//! `Lean.Meta.Tactic.FunInd` (`Lean/Meta/Tactic/FunInd.lean`): from the definition of a recursive
//! function (structural or well-founded, possibly mutual), its functional induction principle
//! `foo.induct` (`foo.mutual_induct`, `foo.induct_unfolding`), and the functional cases principle
//! `foo.fun_cases` of any definition.
//!
//! The monads `M := StateT (Array Expr) MetaM` (the collected induction hypotheses) and
//! `M2 α := StateT (Array MVarId) M α` (also the cases, as metavariables) are Rust functions over
//! `&mut` state. `MatcherApp.transform` runs compiled, at the specializations the module's
//! compiled code uses, with Rust closures. The reserved-name predicates and action stay the
//! module's compiled initializer.

use std::rc::Rc;

use crate::core::rt::message::indent_expr;
use crate::core::rt::trace::{default_trace_result, trace, with_trace_node};
use crate::core::rt::views::ExprExt;
use crate::m;
use crate::meta::basic::{LocalDeclExt, MetaOps};
use crate::meta::expr_match::safe::app_args_m;
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::local_context::LocalDecl;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::r#match::matcher_app::basic::{MatcherApp, MatcherAppApi};
use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi as _};
use lean_types::monad::{MetaFamily, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

crate::name! {
    TRACE_FUN_IND = "Meta.FunInd",
    ITE = "ite",
    DITE = "dite",
    COND = "cond",
    AND = "And",
    TRUE = "True",
    P_PROD = "PProd",
    P_PROD_MK = "PProd.mk",
    FALSE_ELIM = "False.elim",
    ABSURD = "absurd",
    BOOL_DCOND = "Bool.dcond",
    WELL_FOUNDED_FIX = "WellFounded.fix",
    WELL_FOUNDED_NAT_FIX = "WellFounded.Nat.fix",
    WELL_FOUNDED_NAT_FIX_LOWER = "WellFounded.Nat.Fix",
    P_SIGMA_CASES_ON = "PSigma.casesOn",
    P_SIGMA_MK = "PSigma.mk",
    P_SIGMA_FST = "PSigma.fst",
    P_SIGMA_SND = "PSigma.snd",
    P_SUM_CASES_ON = "PSum.casesOn",
    P_SUM_INL = "PSum.inl",
    P_SUM_INR = "PSum.inr",
    N_H = "h",
    N_HYP = "hyp",
    N_FAKE_NEW_IH = "fakeNewIH",
    N_R = "r",
    N_MOTIVE = "motive",
    N_MINOR = "minor",
    N_FAKE_IH = "fakeIH",
}

crate::const_exprs! {
    TRUE_CONST = "True",
    TRUE_INTRO = "True.intro",
    AND_INTRO = "And.intro",
    BOOL_TRUE = "Bool.true",
    BOOL_FALSE = "Bool.false",
    UNIT = "Unit",
}

const MODULE: &str = "Lean.Meta.Tactic.FunInd";
const PRIVATE: &str = "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd";

/// `isRecCall`: recognizes a motive application and gives the corresponding recursive call.
pub type IsRecCall = Rc<dyn Fn(&Expr) -> Option<Expr>>;

/// The state of `M2`: the cases (outer) and the induction hypotheses (`M`'s state).
#[derive(Default)]
pub struct St {
    pub cases: Vec<MVarId>,
    pub ihs: Vec<Expr>,
}

fn larray<T: Value + Clone>(xs: &[T]) -> LArray<T> {
    LArray::from_vec(xs.to_vec())
}

fn throw<T>(m: &mut MetaM<'_>, msg: MessageData) -> MetaResult<T> {
    crate::tactic_meta::helpers::throw_error_meta(m, msg)
}

fn panic_at<T>(m: &mut MetaM<'_>, decl: &str, line: usize, col: usize, msg: &str) -> MetaResult<T> {
    crate::meta::imports::panic_meta(m, &format!("{PRIVATE}.{decl}"), MODULE, line, col, msg)
}

/// `e.containsFVar fvarId`.
fn contains_fvar(e: &Expr, fvar: &FVarId) -> bool {
    crate::data::vocab::expr2::contains_fvar(e, fvar)
}

/// `e.isFVarOf fvarId`.
fn is_fvar_of(e: &Expr, fvar: &FVarId) -> bool {
    matches!(e.view(), ExprView::Fvar { fvar_id } if ::lean_types::lean::expr::lean_inst_beq_fvar_id_beq::<crate::data::derive_rt::Rt>(fvar_id, fvar))
}

/// `e.fvarId!`.
fn fvar_id_bang(e: &Expr) -> FVarId {
    crate::data::vocab::expr::fvar_id_bang(e)
}

/// `mkLambdaFVars xs e (usedOnly) (usedLetOnly := true) (etaReduce := false)
/// (generalizeNondepLet := true) (binderInfoForMVars := .implicit)`.
fn mk_lambda_fvars_with(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    e: Expr,
    used_only: bool,
) -> MetaResult<Expr> {
    if xs.is_empty() {
        return Ok(e);
    }
    crate::meta::binding::exports::mk_lambda_fvars(
        m,
        &larray(xs),
        e,
        used_only,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::from_repr(1),
    )
}

fn mk_lambda_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> MetaResult<Expr> {
    mk_lambda_fvars_with(m, xs, e, false)
}

fn mk_forall_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> MetaResult<Expr> {
    crate::tactic::calls::mk_forall_fvars(m, xs, e)
}

/// `mkLetFVars xs e (usedLetOnly) (generalizeNondepLet)`.
fn mk_let_fvars(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    e: Expr,
    used_let_only: bool,
    generalize_nondep_let: bool,
) -> MetaResult<Expr> {
    if xs.is_empty() {
        return Ok(e);
    }
    crate::meta::binding::exports::mk_let_fvars(
        m,
        &larray(xs),
        e,
        used_let_only,
        generalize_nondep_let,
        lean_types::lean::expr::BinderInfo::from_repr(1),
    )
}

/// `lambdaTelescope e k`.
fn lambda_telescope<R>(
    m: &mut MetaM<'_>,
    e: Expr,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<R>,
) -> MetaResult<R> {
    crate::meta::imports::lambda_telescope_imp(m, e, true, false, true, false, None, false, k)
}

/// `forallBoundedTelescope type maxFVars? k`.
fn forall_bounded_telescope<R>(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_fvars: Option<usize>,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<R>,
) -> MetaResult<R> {
    m.forall_telescope_reducing_aux(ty, max_fvars, false, false, k)
}

/// `forallTelescope type k`.
fn forall_telescope<R>(
    m: &mut MetaM<'_>,
    ty: Expr,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<R>,
) -> MetaResult<R> {
    m.forall_telescope(ty, false, k)
}

/// `withLocalDeclD n type k`.
fn with_local_decl_d<R>(
    m: &mut MetaM<'_>,
    n: Name,
    ty: Expr,
    k: impl FnOnce(&mut MetaM<'_>, Expr) -> MetaResult<R>,
) -> MetaResult<R> {
    m.with_local_decl(n, BinderInfo::Default, ty, k)
}

/// `withLocalDeclsDND decls k`: nested `withLocalDecl`s, each of default binder info.
fn with_local_decls_dnd<R>(
    m: &mut MetaM<'_>,
    decls: &[(Name, Expr)],
    k: impl FnOnce(&mut MetaM<'_>, &[Expr]) -> MetaResult<R>,
) -> MetaResult<R> {
    fn go<R>(
        m: &mut MetaM<'_>,
        decls: &[(Name, Expr)],
        acc: &mut Vec<Expr>,
        k: impl FnOnce(&mut MetaM<'_>, &[Expr]) -> MetaResult<R>,
    ) -> MetaResult<R> {
        match decls.split_first() {
            None => k(m, acc),
            Some(((n, ty), rest)) => {
                m.with_local_decl(n.clone(), BinderInfo::Default, ty.clone(), |m, x| {
                    acc.push(x);
                    go(m, rest, acc, k)
                })
            }
        }
    }
    go(m, decls, &mut Vec::new(), k)
}

/// `withErasedFVars fvarIds k`: `k` without those local declarations and local instances.
fn with_erased_fvars<R>(
    m: &mut MetaM<'_>,
    fvar_ids: &[FVarId],
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    use lean_types::lean::metavar_context::LocalInstanceApi;
    let lctx = fvar_ids.iter().fold(m.lctx().clone(), |lctx, f| {
        crate::data::vocab::local_context::erase(lctx, f)
    });
    let insts: Vec<_> = m
        .local_instances()
        .iter()
        .filter(|li| {
            let f = fvar_id_bang(li.fvar());
            !fvar_ids.iter().any(|x| {
                ::lean_types::lean::expr::lean_inst_beq_fvar_id_beq::<crate::data::derive_rt::Rt>(
                    x, &f,
                )
            })
        })
        .cloned()
        .collect();
    let ctx = m
        .ctx()
        .clone()
        .with_lctx(lctx)
        .with_local_instances(LArray::from_vec(insts));
    m.with_meta_ctx(&ctx, k)
}

/// `MessageData.ofList` of the expressions (`{xs}` for an array of expressions).
fn msg_exprs(xs: &[Expr]) -> MessageData {
    crate::core::rt::message::of_list(List::from_vec(
        xs.iter().map(crate::core::rt::message::of_expr).collect(),
    ))
}

/// `{mvars}` for an array of metavariables (`ofGoal` each).
fn msg_goals(xs: &[MVarId]) -> MessageData {
    use lean_types::lean::message::MessageDataApi;
    crate::core::rt::message::of_list(List::from_vec(
        xs.iter().map(|g| MessageData::of_goal(g.clone())).collect(),
    ))
}

/// `lambdaTelescope1 e k`: one binder of `e` opened.
pub fn lambda_telescope1<R>(
    m: &mut MetaM<'_>,
    e: &Expr,
    k: impl FnOnce(&mut MetaM<'_>, FVarId, Expr) -> MetaResult<R>,
) -> MetaResult<R> {
    let e0 = e.clone();
    crate::meta::imports::lambda_telescope_imp(
        m,
        e.clone(),
        true,
        false,
        true,
        false,
        Some(1),
        false,
        |m, xs, body| {
            if xs.len() != 1 {
                return throw(
                    m,
                    m!(
                        "Internal error in `lambdaTelescope1`: Expected lambda, got `",
                        &e0,
                        "`"
                    ),
                );
            }
            k(m, fvar_id_bang(&xs[0]), body)
        },
    )
}

/// `elimTypeAnnotations type`: `optParam`, `autoParam`, `outParam` and `semiOutParam` removed.
pub fn elim_type_annotations(
    c: &mut lean_types::monad::CoreM<'_>,
    ty: &Expr,
) -> crate::core::rt::core_m::CoreResult<Expr> {
    use crate::meta::transform::Step;
    crate::meta::transform::core_transform(
        c,
        ty,
        &mut |_, e| {
            if crate::data::vocab::expr2::is_opt_param(e)
                || crate::data::vocab::expr2::is_auto_param(e)
            {
                Ok(Step::Visit(crate::data::vocab::expr::app_arg_bang(
                    &crate::data::vocab::expr::app_fn_bang(e),
                )))
            } else if crate::data::vocab::expr2::is_out_param(e)
                || crate::data::vocab::expr2::is_semi_out_param(e)
            {
                Ok(Step::Visit(crate::data::vocab::expr::app_arg_bang(e)))
            } else {
                Ok(Step::Continue(None))
            }
        },
        &mut crate::meta::transform::core_continue,
    )
}

/// `M.localM f act`: `act` on the current hypotheses, then `f` on the ones it added.
fn local_m<R>(
    m: &mut MetaM<'_>,
    xs: &mut Vec<Expr>,
    f: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> MetaResult<Vec<Expr>>,
    act: impl FnOnce(&mut MetaM<'_>, &mut Vec<Expr>) -> MetaResult<R>,
) -> MetaResult<R> {
    let n = xs.len();
    let b = act(m, xs)?;
    let tail = xs.split_off(n.min(xs.len()));
    let tail = f(m, tail)?;
    xs.extend(tail);
    Ok(b)
}

/// `M.localMapM f act`.
fn local_map_m<R>(
    m: &mut MetaM<'_>,
    xs: &mut Vec<Expr>,
    f: impl Fn(&mut MetaM<'_>, Expr) -> MetaResult<Expr>,
    act: impl FnOnce(&mut MetaM<'_>, &mut Vec<Expr>) -> MetaResult<R>,
) -> MetaResult<R> {
    local_m(
        m,
        xs,
        |m, ys| ys.into_iter().map(|y| f(m, y)).collect(),
        act,
    )
}

/// `M2.branch act`: the hypotheses `act` adds are dropped, its cases kept.
fn m2_branch<R>(
    m: &mut MetaM<'_>,
    st: &mut St,
    act: impl FnOnce(&mut MetaM<'_>, &mut St) -> MetaResult<R>,
) -> MetaResult<R> {
    let n = st.ihs.len();
    let r = act(m, st)?;
    st.ihs.truncate(n);
    Ok(r)
}

/// `M.eval act`: `act` from no hypotheses.
fn m_eval<R>(
    m: &mut MetaM<'_>,
    act: impl FnOnce(&mut MetaM<'_>, &mut Vec<Expr>) -> MetaResult<R>,
) -> MetaResult<R> {
    act(m, &mut Vec::new())
}

/// `M.exec act`: the hypotheses `act` collects from none.
fn m_exec<R>(
    m: &mut MetaM<'_>,
    act: impl FnOnce(&mut MetaM<'_>, &mut Vec<Expr>) -> MetaResult<R>,
) -> MetaResult<Vec<Expr>> {
    let mut xs = Vec::new();
    act(m, &mut xs)?;
    Ok(xs)
}

/// `M2.run act`.
fn m2_run<R>(
    m: &mut MetaM<'_>,
    act: impl FnOnce(&mut MetaM<'_>, &mut St) -> MetaResult<R>,
) -> MetaResult<(R, Vec<MVarId>)> {
    let mut st = St::default();
    let r = act(m, &mut st)?;
    Ok((r, st.cases))
}

/// A Rust closure as a Lean `MetaM` action of `n` arguments.
fn meta_closure(
    n: usize,
    f: impl Fn(&mut MetaM<'_>, Vec<Obj>) -> MetaResult<Obj> + 'static,
) -> Obj {
    Closure::from_monadic_fn_local::<MetaFamily>(n, move |m, args| {
        f(m, args).map_err(Value::into_obj)
    })
    .into_obj()
}

/// A Rust closure as a Lean `M2` action of `n` arguments: the state arguments (cases, then
/// hypotheses) come last, and the result is `((a, cases), ihs)`.
fn m2_closure(
    n: usize,
    f: impl Fn(&mut MetaM<'_>, &mut St, Vec<Obj>) -> MetaResult<Obj> + 'static,
) -> Obj {
    Closure::from_monadic_fn_local::<MetaFamily>(n + 2, move |m, mut args| {
        let ihs = LArray::<Expr>::from_obj(args.pop().expect("the hypotheses"));
        let cases = LArray::<MVarId>::from_obj(args.pop().expect("the cases"));
        let mut st = St {
            cases: cases.iter().cloned().collect(),
            ihs: ihs.iter().cloned().collect(),
        };
        let a = f(m, &mut st, args).map_err(Value::into_obj)?;
        let inner = Prod::new(a, LArray::from_vec(st.cases).into_obj());
        Ok(Prod::new(inner.into_obj(), LArray::from_vec(st.ihs).into_obj()).into_obj())
    })
    .into_obj()
}

/// `matchMatcherApp? e (alsoCasesOn := true)`.
fn match_matcher_app_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<MatcherApp>> {
    crate::meta_match::match_::matcher_app::basic::match_matcher_app_q(m, e, true)
}

/// The arguments and the eliminated hypothesis of an alternative, for the `transform` closures.
fn shared_is_rec_call(f: &IsRecCall) -> IsRecCall {
    f.clone()
}

/// `foldAndCollect oldIH newIH isRecCall e`: the recursive calls (applications of `oldIH`) folded
/// back, and the induction hypotheses (after replacing `oldIH` by `newIH`) collected.
pub fn fold_and_collect(
    m: &mut MetaM<'_>,
    ihs: &mut Vec<Expr>,
    old_ih: &FVarId,
    new_ih: &FVarId,
    is_rec_call: &IsRecCall,
    e: &Expr,
) -> MetaResult<Expr> {
    crate::meta::abstract_nested_proofs::without_exporting(m, |m| {
        if !contains_fvar(e, old_ih) {
            return Ok(e.clone());
        }
        let (o, n, e0) = (
            Expr::fvar(old_ih.clone()),
            Expr::fvar(new_ih.clone()),
            e.clone(),
        );
        with_trace_node(
            m,
            TRACE_FUN_IND.get(),
            default_trace_result,
            |_, _| {
                Ok(m!(
                    "foldAndCollect (",
                    &o,
                    " → ",
                    &n,
                    ")::",
                    indent_expr(&e0)
                ))
            },
            |m| {
                let e2 = fold_and_collect_core(m, ihs, old_ih, new_ih, is_rec_call, e)?;
                if contains_fvar(&e2, old_ih) {
                    let o = Expr::fvar(old_ih.clone());
                    return throw(
                        m,
                        m!("Failed to eliminate ", &o, " from:", indent_expr(&e2)),
                    );
                }
                Ok(e2)
            },
            false,
            "",
        )
    })
}

/// The `transform` closures folding recursive calls in the parameters (`onParams`).
fn fold_params_closure(old_ih: &FVarId, new_ih: &FVarId, is_rec_call: &IsRecCall) -> Obj {
    let (o, n, r) = (
        old_ih.clone(),
        new_ih.clone(),
        shared_is_rec_call(is_rec_call),
    );
    meta_closure(1, move |m, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        m_eval(m, |m, ihs| fold_and_collect(m, ihs, &o, &n, &r, &e)).map(Value::into_obj)
    })
}

/// `foldAndCollect.finishApp`: folds `args` left-to-right while tracking the type of `f'`.
fn fold_finish_app(
    m: &mut MetaM<'_>,
    ihs: &mut Vec<Expr>,
    old_ih: &FVarId,
    new_ih: &FVarId,
    is_rec_call: &IsRecCall,
    f2: Expr,
    args: &[Expr],
) -> MetaResult<Expr> {
    if !contains_fvar(&f2, new_ih) {
        let mut folded = Vec::with_capacity(args.len());
        for a in args {
            folded.push(fold_and_collect(m, ihs, old_ih, new_ih, is_rec_call, a)?);
        }
        return Ok(folded.into_iter().fold(f2, Expr::app));
    }
    let mut r = f2.clone();
    let mut ty = m.infer_type(f2.clone())?;
    for i in 0..=args.len() {
        let ty2 = m.whnf(ty)?;
        if let Some(call) = is_rec_call(&ty2) {
            let h = crate::tactic::calls::mk_expected_type_hint(m, r, ty2)?;
            ihs.push(h);
            let mut rest = Vec::with_capacity(args.len() - i);
            for a in &args[i..] {
                rest.push(fold_and_collect(m, ihs, old_ih, new_ih, is_rec_call, a)?);
            }
            return Ok(rest.into_iter().fold(call, Expr::app));
        }
        if i < args.len() {
            let a2 = fold_and_collect(m, ihs, old_ih, new_ih, is_rec_call, &args[i])?;
            r = Expr::app(r, a2.clone());
            let ExprView::ForallE { body, .. } = ty2.view() else {
                return throw(
                    m,
                    m!(
                        "Internal error in `foldAndCollect`: ",
                        &r,
                        " has type",
                        indent_expr(&ty2),
                        "\nwhich is not a function type"
                    ),
                );
            };
            ty = slean_leanobj::instantiate::instantiate1(body, &a2);
        } else {
            ty = ty2;
        }
    }
    if matches!(ty.view(), ExprView::ForallE { .. }) && !is_fvar_of(&f2, new_ih) {
        let call_q = m.forall_telescope_reducing(ty.clone(), false, false, |m, xs, body| {
            let body_w = m.whnf(body)?;
            let Some(call) = is_rec_call(&body_w) else {
                return Ok(None);
            };
            let lam = mk_lambda_fvars(m, xs, call)?;
            Ok(Some(crate::data::vocab::expr3::eta(lam)))
        })?;
        if let Some(call) = call_q {
            let h = crate::tactic::calls::mk_expected_type_hint(m, r, ty)?;
            ihs.push(h);
            return Ok(call);
        }
    }
    Ok(r)
}

/// `foldAndCollect.foldMatcher?`: folds a match refining `oldIH` (possibly with extra args).
fn fold_matcher_q(
    m: &mut MetaM<'_>,
    ihs: &mut Vec<Expr>,
    old_ih: &FVarId,
    new_ih: &FVarId,
    is_rec_call: &IsRecCall,
    e: &Expr,
) -> MetaResult<Option<(Expr, Vec<Expr>)>> {
    let Some(matcher_app) = match_matcher_app_q(m, e)? else {
        return Ok(None);
    };
    let rem: Vec<Expr> = matcher_app.remaining().iter().cloned().collect();
    let Some(ih) = rem.first() else {
        return Ok(None);
    };
    if !is_fvar_of(ih, old_ih) {
        return Ok(None);
    }
    let extra_args = rem[1..].to_vec();
    let matcher_app = matcher_app.with_remaining(LArray::from_vec(vec![ih.clone()]));
    let discrs: Vec<Expr> = matcher_app.discrs().iter().cloned().collect();
    let new_ih2 = new_ih.clone();
    let (o_m, n_m, r_m) = (
        old_ih.clone(),
        new_ih.clone(),
        shared_is_rec_call(is_rec_call),
    );
    let on_motive = meta_closure(2, move |m, mut args| {
        let motive_body = Expr::from_obj(args.pop().expect("two arguments"));
        let xs = LArray::<Expr>::from_obj(args.pop().expect("two arguments"));
        let Some((_extra, body)) = crate::tactic::calls::expr_arrow_q(&motive_body) else {
            return throw(m, m!("motive not an arrow"));
        };
        let e_type = crate::meta::meta_basic::exports::fvar_id_get_type(m, new_ih2.clone())?;
        let mut abst = e_type;
        for i in (0..discrs.len()).rev() {
            let motive_arg = xs
                .get(i)
                .cloned()
                .unwrap_or_else(crate::tactic::calls::default_expr);
            let a = crate::meta::kabstract::exports::kabstract(
                m,
                abst,
                discrs[i].clone(),
                occurrences_all(),
            )?;
            abst = slean_leanobj::instantiate::instantiate1(&a, &motive_arg);
        }
        let body2 = m_eval(m, |m, ihs| {
            fold_and_collect(m, ihs, &o_m, &n_m, &r_m, &body)
        })?;
        crate::env::core_m_ops::mk_arrow(m.inner_mut(), abst, body2).map(Value::into_obj)
    });
    let alt_ihs_shared = std::sync::Arc::new(std::sync::Mutex::new(Vec::<Expr>::new()));
    let alt_ihs_c = alt_ihs_shared.clone();
    let r = shared_is_rec_call(is_rec_call);
    let on_alt = meta_closure(4, move |m, mut args| {
        let alt = Expr::from_obj(args.pop().expect("four arguments"));
        let alt_fvars =
            lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars::from_obj(
                args.pop().expect("four arguments"),
            );
        let alt_type = Expr::from_obj(args.pop().expect("four arguments"));
        let r = r.clone();
        let alt_ihs_c = alt_ihs_c.clone();
        let mut fvars: Vec<Expr> =
            crate::meta_match::match_::matcher_app::transform::exports::all(alt_fvars)
                .iter()
                .cloned()
                .collect();
        lambda_telescope1(m, &alt, |m, old_ih2, alt| {
            forall_bounded_telescope(m, alt_type, Some(1), |m, new_ih2, _goal2| {
                let [new_ih2] = new_ih2 else {
                    return panic_at(
                        m,
                        "foldAndCollect",
                        350,
                        42,
                        "unreachable code has been reached",
                    );
                };
                let mut local_ihs = Vec::new();
                let alt2 = fold_and_collect(
                    m,
                    &mut local_ihs,
                    &old_ih2,
                    &fvar_id_bang(new_ih2),
                    &r,
                    &alt,
                )?;
                let packed = crate::meta::prod_n::exports::mk(
                    m,
                    Level::zero(),
                    LArray::from_vec(local_ihs),
                )?;
                fvars.push(new_ih2.clone());
                let alt_ih = mk_lambda_fvars(m, &fvars, packed)?;
                alt_ihs_c.lock().unwrap().push(alt_ih);
                mk_lambda_fvars(m, std::slice::from_ref(new_ih2), alt2)
            })
        })
        .map(Value::into_obj)
    });
    let new_ih3 = new_ih.clone();
    let on_remaining = meta_closure(1, move |_, _| {
        Ok(LArray::from_vec(vec![Expr::fvar(new_ih3.clone())]).into_obj())
    });
    let matcher_app2 = matcher_app_transform_meta(
        m,
        &matcher_app,
        false,
        false,
        &fold_params_closure(old_ih, new_ih, is_rec_call),
        &on_motive,
        &on_alt,
        &on_remaining,
    )?;
    let alt_ihs: Vec<Expr> = std::mem::take(&mut *alt_ihs_shared.lock().unwrap());
    let on_motive_ih = meta_closure(2, move |m, mut args| {
        let motive_body = Expr::from_obj(args.pop().expect("two arguments"));
        let Some((ih_type, _body)) = crate::tactic::calls::expr_arrow_q(&motive_body) else {
            return throw(m, m!("motive not an arrow"));
        };
        crate::env::core_m_ops::mk_arrow(m.inner_mut(), ih_type, TRUE_CONST.get().clone())
            .map(Value::into_obj)
    });
    let on_alt_ih = meta_closure(4, move |m, mut args| {
        let _alt = args.pop();
        let alt_fvars =
            lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars::from_obj(
                args.pop().expect("four arguments"),
            );
        let _alt_type = args.pop();
        let alt_idx = Nat::from_obj(args.pop().expect("four arguments"))
            .to_u64()
            .unwrap_or(0) as usize;
        let alt_ih = alt_ihs
            .get(alt_idx)
            .cloned()
            .unwrap_or_else(crate::tactic::calls::default_expr);
        let all_fvars = crate::meta_match::match_::matcher_app::transform::exports::all(alt_fvars);
        crate::meta::basic_misc::exports::instantiate_lambda(m, alt_ih, &all_fvars)
            .map(Value::into_obj)
    });
    let id_param = meta_closure(1, |_, mut args| Ok(args.pop().expect("one arg")));
    let id_rem = meta_closure(1, |_, mut args| Ok(args.pop().expect("one arg")));
    let ih_matcher_app = matcher_app_transform_meta(
        m,
        &matcher_app2,
        false,
        false,
        &id_param,
        &on_motive_ih,
        &on_alt_ih,
        &id_rem,
    )?;
    let ih_matcher_app =
        crate::meta_match::match_::matcher_app::transform::exports::infer_match_type(
            m,
            ih_matcher_app,
        )?;
    ihs.push(crate::meta_match::match_::matcher_app::basic::exports::to_expr(ih_matcher_app));

    let on_motive_drop = meta_closure(2, move |m, mut args| {
        let motive_body = Expr::from_obj(args.pop().expect("two arguments"));
        let Some((_ih_type, body)) = crate::tactic::calls::expr_arrow_q(&motive_body) else {
            return throw(m, m!("motive not an arrow"));
        };
        Ok(body.into_obj())
    });
    let on_alt_drop = meta_closure(4, move |m, mut args| {
        let alt = Expr::from_obj(args.pop().expect("four arguments"));
        lambda_telescope1(m, &alt, |m, new_ih2, alt| {
            if contains_fvar(&alt, &new_ih2) {
                let n = Expr::fvar(new_ih2);
                return throw(
                    m,
                    m!("Failed to eliminate ", &n, " from:", indent_expr(&alt)),
                );
            }
            Ok(alt)
        })
        .map(Value::into_obj)
    });
    let empty_rem = meta_closure(1, |_, _| Ok(LArray::<Expr>::new().into_obj()));
    let matcher_app3 = matcher_app_transform_meta(
        m,
        &matcher_app2,
        false,
        false,
        &id_param,
        &on_motive_drop,
        &on_alt_drop,
        &empty_rem,
    )?;
    Ok(Some((
        crate::meta_match::match_::matcher_app::basic::exports::to_expr(matcher_app3),
        extra_args,
    )))
}

/// `foldAndCollect.foldApp`: folds an application spine `f a₁ … aₙ` (possibly with `n = 0`).
fn fold_app(
    m: &mut MetaM<'_>,
    ihs: &mut Vec<Expr>,
    old_ih: &FVarId,
    new_ih: &FVarId,
    is_rec_call: &IsRecCall,
    e: &Expr,
) -> MetaResult<Expr> {
    if let Some((matcher_app2, extra_args)) =
        fold_matcher_q(m, ihs, old_ih, new_ih, is_rec_call, e)?
    {
        return fold_finish_app(
            m,
            ihs,
            old_ih,
            new_ih,
            is_rec_call,
            matcher_app2,
            &extra_args,
        );
    }
    let f = e.get_app_fn().clone();
    let args = e.get_app_args();
    if args.iter().any(|a| is_fvar_of(a, old_ih)) {
        // Fix.lean sometimes abstracts over oldIH in a proof definition: delta-beta-reduce it,
        // looking through theorems.
        if let ExprView::Const { decl_name, us } = f.view() {
            let env = m.env();
            if let Some(cinfo) = crate::env::environment::find_q(env, decl_name.clone(), false)
                .get()
                .cloned()
            {
                if let Some(val) = crate::data::vocab::declaration::value_q(cinfo.clone(), true)
                    .get()
                    .cloned()
                {
                    let lps = crate::data::vocab::declaration::level_params(&cinfo);
                    let val = crate::meta::imports::expr_instantiate_level_params(&val, &lps, us);
                    let mut rev = args.clone();
                    rev.reverse();
                    let e2 = crate::data::vocab::expr2::beta_rev(
                        val,
                        &LArray::from_vec(rev),
                        false,
                        false,
                    );
                    return fold_and_collect(m, ihs, old_ih, new_ih, is_rec_call, &e2);
                }
            }
        }
        return throw(
            m,
            m!(
                "Internal error in `foldAndCollect`: Cannot reduce application of `",
                &f,
                "` in:",
                indent_expr(e)
            ),
        );
    }
    let f2 = if !contains_fvar(&f, old_ih) {
        f
    } else {
        match f.view() {
            ExprView::Fvar { .. } => Expr::fvar(new_ih.clone()),
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } if crate::tactic::calls::name_beq(type_name, P_PROD.get())
                && idx.to_small() == Some(0) =>
            {
                let s = fold_and_collect(m, ihs, old_ih, new_ih, is_rec_call, r#struct)?;
                crate::meta::prod_n::exports::mk_pprod_fst_m(m, s)?
            }
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } if crate::tactic::calls::name_beq(type_name, P_PROD.get())
                && idx.to_small() == Some(1) =>
            {
                let s = fold_and_collect(m, ihs, old_ih, new_ih, is_rec_call, r#struct)?;
                crate::meta::prod_n::exports::mk_pprod_snd_m(m, s)?
            }
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => {
                let s = fold_and_collect(m, ihs, old_ih, new_ih, is_rec_call, r#struct)?;
                Expr::proj(type_name.clone(), idx.clone(), s)
            }
            _ => fold_and_collect(m, ihs, old_ih, new_ih, is_rec_call, &f)?,
        }
    };
    fold_finish_app(m, ihs, old_ih, new_ih, is_rec_call, f2, &args)
}

/// The body of `foldAndCollect`.
fn fold_and_collect_core(
    m: &mut MetaM<'_>,
    ihs: &mut Vec<Expr>,
    old_ih: &FVarId,
    new_ih: &FVarId,
    is_rec_call: &IsRecCall,
    e: &Expr,
) -> MetaResult<Expr> {
    let fold = |m: &mut MetaM<'_>, ihs: &mut Vec<Expr>, x: &Expr| {
        fold_and_collect(m, ihs, old_ih, new_ih, is_rec_call, x)
    };
    match e.view() {
        ExprView::App { .. } | ExprView::Proj { .. } | ExprView::Fvar { .. } => {
            fold_app(m, ihs, old_ih, new_ih, is_rec_call, e)
        }
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let t2 = fold(m, ihs, binder_type)?;
            m.with_local_decl(binder_name.clone(), binder_info, t2, |m, x| {
                local_map_m(
                    m,
                    ihs,
                    |m, y| mk_lambda_fvars_with(m, std::slice::from_ref(&x), y, true),
                    |m, ihs| {
                        let b = slean_leanobj::instantiate::instantiate1(body, &x);
                        let body2 = fold(m, ihs, &b)?;
                        mk_lambda_fvars(m, std::slice::from_ref(&x), body2)
                    },
                )
            })
        }
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let t2 = fold(m, ihs, binder_type)?;
            m.with_local_decl(binder_name.clone(), binder_info, t2, |m, x| {
                local_map_m(
                    m,
                    ihs,
                    |m, y| mk_lambda_fvars_with(m, std::slice::from_ref(&x), y, true),
                    |m, ihs| {
                        let b = slean_leanobj::instantiate::instantiate1(body, &x);
                        let body2 = fold(m, ihs, &b)?;
                        mk_forall_fvars(m, std::slice::from_ref(&x), body2)
                    },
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
            let t2 = fold(m, ihs, r#type)?;
            let v2 = fold(m, ihs, value)?;
            m.with_let_decl(decl_name.clone(), t2, v2, nondep, 0, |m, x| {
                local_map_m(
                    m,
                    ihs,
                    |m, y| mk_let_fvars(m, std::slice::from_ref(&x), y, true, false),
                    |m, ihs| {
                        let b = slean_leanobj::instantiate::instantiate1(body, &x);
                        let b2 = fold(m, ihs, &b)?;
                        mk_let_fvars(m, std::slice::from_ref(&x), b2, true, false)
                    },
                )
            })
        }
        ExprView::Mdata { data_0, expr } => {
            let b = fold(m, ihs, expr)?;
            Ok(Expr::mdata(data_0.clone(), b))
        }
        // Cannot contain free variables, so the early exit above kicks in.
        _ => panic_at(
            m,
            "foldAndCollect",
            395,
            6,
            "unreachable code has been reached",
        ),
    }
}

/// `.all` occurrences.
fn occurrences_all() -> lean_types::init::meta_types::Occurrences {
    lean_types::init::meta_types::Occurrences::from_obj(Obj::boxed(0))
}

/// `deduplicateIHs vals`: one hypothesis per type (by `==`).
pub fn deduplicate_ihs(m: &mut MetaM<'_>, vals: &[Expr]) -> MetaResult<Vec<Expr>> {
    let mut vals2 = Vec::new();
    let mut types: Vec<Expr> = Vec::new();
    for v in vals {
        let t = m.infer_type(v.clone())?;
        if !types
            .iter()
            .any(|t2| crate::tactic::calls::expr_eqv(t2, &t))
        {
            vals2.push(v.clone());
            types.push(t);
        }
    }
    Ok(vals2)
}

/// `assertIHs vals mvarid`: `ih1`, `ih2`, ... asserted, the last value first.
pub fn assert_ihs(m: &mut MetaM<'_>, vals: &[Expr], mvarid: &MVarId) -> MetaResult<MVarId> {
    let mut mvarid = mvarid.clone();
    for (i, v) in vals.iter().rev().enumerate() {
        let ty = m.infer_type(v.clone())?;
        let name = crate::sym::names::make(&format!("ih{}", i + 1));
        mvarid =
            crate::tactic::meta::tactic::assert::exports::assert(m, mvarid, name, ty, v.clone())?;
    }
    Ok(mvarid)
}

/// `cleanupAfter mvarId index`: equations substituted (`substVar`) and unused lets cleared after
/// `index`; a first pass looks only at variables whose names have macro scopes.
pub fn cleanup_after(m: &mut MetaM<'_>, mvar_id: &MVarId, index: usize) -> MetaResult<MVarId> {
    let mvar_id = cleanup_after_go(m, mvar_id, index, true)?;
    cleanup_after_go(m, &mvar_id, index, false)
}

fn cleanup_after_go(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    index: usize,
    first_pass: bool,
) -> MetaResult<MVarId> {
    let mut mvar_id = mvar_id.clone();
    while let Some(g) = cleanup_after_q(m, &mvar_id, index, first_pass)? {
        mvar_id = g;
    }
    Ok(mvar_id)
}

fn local_decl_index(d: &LocalDecl) -> usize {
    crate::tactic::calls::nat_to_usize(&crate::data::vocab::local_context::index(d))
}

/// `cleanupAfter.allHeqToEq mvarId index`.
fn all_heq_to_eq(m: &mut MetaM<'_>, mvar_id: &MVarId, index: usize) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let mut mvar_id = mvar_id.clone();
        for d in crate::tactic::calls::lctx_decls(m.lctx()) {
            if local_decl_index(&d) > index {
                let r = crate::tactic::meta::tactic::subst::exports::heq_to_eq(
                    m,
                    mvar_id.clone(),
                    d.fvar_id().clone(),
                    true,
                )?;
                mvar_id = r.snd().clone();
            }
        }
        Ok(mvar_id)
    })
}

/// `observing? x`: `none`, with the state restored, when `x` throws.
fn observing_q<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<Option<T>> {
    let s = m.save_state()?;
    lean_obj::except::try_catch(
        m,
        |m| x(m).map(Some),
        |m, _| {
            m.restore(&s)?;
            Ok(None)
        },
    )
}

/// `cleanupAfter.cleanupAfter? mvarId index firstPass`.
fn cleanup_after_q(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    index: usize,
    first_pass: bool,
) -> MetaResult<Option<MVarId>> {
    m.with_mvar_context(mvar_id, |m| {
        for d in crate::tactic::calls::lctx_decls(m.lctx()) {
            let user_name = crate::data::vocab::local_context::user_name(&d);
            if local_decl_index(&d) > index
                && (!first_pass || crate::tactic::calls::has_macro_scopes(&user_name))
            {
                if crate::data::vocab::local_context::is_let(&d, false) {
                    let fvar = d.fvar_id().clone();
                    if crate::tactic::calls::is_prop(m, d.type_().clone())? {
                        let g = mvar_id.clone();
                        let f = fvar.clone();
                        if let Some(g2) = observing_q(m, |m| {
                            crate::tactic::meta::tactic::replace::exports::clear_value(m, g, f)
                        })? {
                            return Ok(Some(g2));
                        } else {
                            continue;
                        }
                    }
                    let g = mvar_id.clone();
                    if let Some(g2) = observing_q(m, |m| {
                        crate::tactic::meta::tactic::clear::exports::clear(m, g, fvar)
                    })? {
                        return Ok(Some(g2));
                    }
                }
                if let Some(g2) = crate::tactic::meta::tactic::subst::exports::subst_var_q(
                    m,
                    mvar_id.clone(),
                    d.fvar_id().clone(),
                )?
                .get()
                .cloned()
                {
                    // After substituting, some HEq might turn into Eqs, to be substituted too.
                    let g2 = all_heq_to_eq(m, &g2, index)?;
                    return Ok(Some(g2));
                }
            }
        }
        Ok(None)
    })
}

/// `buildInductionCase oldIH newIH isRecCall toErase toClear goal e`: a case of the final
/// induction hypothesis, as a new metavariable with the collected hypotheses asserted.
#[allow(clippy::too_many_arguments)]
pub fn build_induction_case(
    m: &mut MetaM<'_>,
    st: &mut St,
    old_ih: &FVarId,
    new_ih: &FVarId,
    is_rec_call: &IsRecCall,
    to_erase: &[FVarId],
    to_clear: &[FVarId],
    goal: &Expr,
    e: &Expr,
) -> MetaResult<Expr> {
    let e0 = e.clone();
    with_trace_node(
        m,
        TRACE_FUN_IND.get(),
        default_trace_result,
        |_, _| Ok(m!("buildInductionCase:", indent_expr(&e0))),
        |m| {
            let _e2 = fold_and_collect(m, &mut st.ihs, old_ih, new_ih, is_rec_call, e)?;
            let ihs = st.ihs.clone();
            let ihs = deduplicate_ihs(m, &ihs)?;
            with_erased_fvars(m, to_erase, |m| {
                let mvar = crate::tactic::calls::mk_fresh_expr_synthetic_opaque_mvar(
                    m,
                    goal.clone(),
                    N_HYP.get().clone(),
                )?;
                let mvar_id = crate::data::vocab::expr::mvar_id_bang(&mvar);
                let mvar_id = assert_ihs(m, &ihs, &mvar_id)?;
                let g = mvar_id.clone();
                trace(m, TRACE_FUN_IND.get(), || {
                    use lean_types::lean::message::MessageDataApi;
                    m!("Goal before cleanup:", MessageData::of_goal(g))
                })?;
                let r = crate::tactic::meta::tactic::clear::exports::try_clear_many_prime(
                    m,
                    mvar_id,
                    larray(to_clear),
                )?;
                st.cases.push(r.fst().clone());
                Ok(m.instantiate_mvars(mvar))
            })
        },
        false,
        "",
    )
}

/// `mkLambdaFVarsMasked xs e`: `mkLambdaFVars (usedOnly := true)` over the free variables of `xs`
/// that `e` mentions and that are not let-bound, with the mask of those abstracted.
pub fn mk_lambda_fvars_masked(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    e: &Expr,
) -> MetaResult<(Vec<bool>, Expr)> {
    mk_lambda_fvars_masked_with(m, xs, e, false)
}

/// `mkLambdaFVarsMasked xs e (checkTypeCorrect := c)` (v4.37): without the check as before; with
/// it, when the plain abstraction is not type correct, again skipping each variable whose
/// abstraction is not (its mask entry `false`, as for a let-bound variable).
pub fn mk_lambda_fvars_masked_with(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    e: &Expr,
    check_type_correct: bool,
) -> MetaResult<(Vec<bool>, Expr)> {
    mk_lambda_fvars_masked_go(m, xs, e, check_type_correct, &[])
}

/// `mkLambdaFVarsMasked` skipping `skip` fvars (Lean v4.38).
fn mk_lambda_fvars_masked_go(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    e: &Expr,
    check: bool,
    skip: &[FVarId],
) -> MetaResult<(Vec<bool>, Expr)> {
    let mut e = e.clone();
    let mut xs = xs.to_vec();
    let mut mask = Vec::new();
    while let Some(discr) = xs.pop() {
        if let ExprView::Fvar { fvar_id } = discr.view() {
            let skipped = skip.iter().any(|s| {
                ::lean_types::lean::expr::lean_inst_beq_fvar_id_beq::<crate::data::derive_rt::Rt>(
                    s, fvar_id,
                )
            });
            if !skipped && contains_fvar(&e, fvar_id) {
                let is_let = crate::meta::meta_basic::exports::fvar_id_is_let_var(
                    m,
                    fvar_id.clone(),
                    false,
                )?;
                if !is_let {
                    let e2 = mk_lambda_fvars(m, std::slice::from_ref(&discr), e.clone())?;
                    if !check || crate::meta::check::is_type_correct(m, &e2)? {
                        e = e2;
                        mask.push(true);
                        continue;
                    }
                }
            }
        }
        mask.push(false);
    }
    mask.reverse();
    Ok((mask, e))
}

/// `abstractDiscrs discrs goal` (Lean v4.38): iteratively skips discriminants whose type depends
/// on an unabstracted discriminant.
fn abstract_discrs(
    m: &mut MetaM<'_>,
    discrs: &[Expr],
    goal: &Expr,
) -> MetaResult<(Vec<bool>, Expr)> {
    let closed = |m: &mut MetaM<'_>, check_tc: bool| -> MetaResult<(Vec<bool>, Expr)> {
        let mut skip: Vec<FVarId> = Vec::new();
        loop {
            let (mask, e) = mk_lambda_fvars_masked_go(m, discrs, goal, check_tc, &skip)?;
            let unabstracted: Vec<FVarId> = discrs
                .iter()
                .zip(mask.iter())
                .filter_map(|(x, &abs)| {
                    if !abs {
                        if let ExprView::Fvar { fvar_id } = x.view() {
                            return Some(fvar_id.clone());
                        }
                    }
                    None
                })
                .collect();
            let mut bad = Vec::new();
            if !unabstracted.is_empty() {
                for (x, &abs) in discrs.iter().zip(mask.iter()) {
                    if abs {
                        if let ExprView::Fvar { fvar_id } = x.view() {
                            let ty = crate::meta::meta_basic::exports::fvar_id_get_type(
                                m,
                                fvar_id.clone(),
                            )?;
                            if unabstracted.iter().any(|u| contains_fvar(&ty, u)) {
                                bad.push(fvar_id.clone());
                            }
                        }
                    }
                }
            }
            if bad.is_empty() {
                return Ok((mask, e));
            }
            skip.extend(bad);
        }
    };
    let r = closed(m, false)?;
    if crate::meta::check::is_type_correct(m, &r.1)? {
        return Ok(r);
    }
    closed(m, true)
}

/// A rewrite of a motive: `Expr → MetaM Simp.Result`.
pub type Rw<'a> = &'a dyn Fn(&mut MetaM<'_>, &Expr) -> MetaResult<SimpResult>;

/// `{ expr := e }`.
fn simp_result(e: Expr) -> SimpResult {
    SimpResult::mk(e, LOption::none(), true)
}

/// `withRewrittenMotive goal rw k`: `k` on the rewritten goal, its result cast back.
pub fn with_rewritten_motive(
    m: &mut MetaM<'_>,
    st: &mut St,
    goal: &Expr,
    rw: Rw<'_>,
    k: impl FnOnce(&mut MetaM<'_>, &mut St, Expr) -> MetaResult<Expr>,
) -> MetaResult<Expr> {
    let r = rw(m, goal)?;
    let e = k(m, st, r.expr().clone())?;
    crate::simp::types::exports::result_mk_eq_mpr_e(m, r, e)
}

/// `inLastArg rw goal`.
pub fn in_last_arg(m: &mut MetaM<'_>, rw: Rw<'_>, goal: &Expr) -> MetaResult<SimpResult> {
    match goal.view() {
        ExprView::App { r#fn, arg } => {
            let r = rw(m, arg)?;
            crate::simp::types::exports::mk_congr_arg(m, r#fn.clone(), r)
        }
        _ => Ok(simp_result(goal.clone())),
    }
}

/// `withRewrittenMotiveArg goal rw k`: as [`with_rewritten_motive`] on the last argument of
/// `motive a b e`.
pub fn with_rewritten_motive_arg(
    m: &mut MetaM<'_>,
    st: &mut St,
    goal: &Expr,
    rw: Rw<'_>,
    k: impl FnOnce(&mut MetaM<'_>, &mut St, Expr) -> MetaResult<Expr>,
) -> MetaResult<Expr> {
    with_rewritten_motive(m, st, goal, &|m, g| in_last_arg(m, rw, g), k)
}

/// `inProdLambdaLastArg rw goal`: inside the packed motives of mutual structural recursion.
pub fn in_prod_lambda_last_arg(
    m: &mut MetaM<'_>,
    rw: Rw<'_>,
    goal: &Expr,
) -> MetaResult<SimpResult> {
    if let Some(args) = app_args_m(m, goal, P_PROD_MK.get(), 4) {
        let r1 = in_prod_lambda_last_arg(m, rw, &args[2])?;
        let r2 = in_prod_lambda_last_arg(m, rw, &args[3])?;
        let f = crate::data::vocab::expr::app_fn_bang(&crate::data::vocab::expr::app_fn_bang(goal));
        let r1 = crate::simp::types::exports::mk_congr_arg(m, f, r1)?;
        return crate::simp::types::exports::mk_congr(m, r1, r2);
    }
    lambda_telescope(m, goal.clone(), |m, xs, goal| {
        let r = in_last_arg(m, rw, &goal)?;
        crate::simp::types::exports::result_add_lambdas(m, r, &larray(xs))
    })
}

/// `rwLetWith h e`: the let `e` instantiated with `h` when its value is `h`.
pub fn rw_let_with(m: &mut MetaM<'_>, h: &Expr, e: &Expr) -> MetaResult<SimpResult> {
    if let ExprView::LetE { value, body, .. } = e.view() {
        if m.is_def_eq(value.clone(), h.clone())? {
            return Ok(simp_result(slean_leanobj::instantiate::instantiate1(
                body, h,
            )));
        }
    }
    trace(m, TRACE_FUN_IND.get(), || {
        let v = crate::data::vocab::expr::let_value_bang(e);
        m!(
            "rwLetWith failed:",
            crate::data::vocab::message_inline::inline_expr(e.clone(), Nat::small(30)),
            "not a let expression or `",
            h,
            "` is not definitionally equal to `",
            &v,
            "`"
        )
    })?;
    Ok(simp_result(e.clone()))
}

/// `rwMData e`.
pub fn rw_m_data(e: &Expr) -> SimpResult {
    simp_result(crate::data::vocab::expr::consume_mdata(e))
}

/// `rwFun names e`: the unfold equation of the function among `names` heading `e`.
pub fn rw_fun(m: &mut MetaM<'_>, names: &[Name], e: &Expr) -> MetaResult<SimpResult> {
    let f = e.get_app_fn().clone();
    let xs = e.get_app_args();
    let found = match f.view() {
        ExprView::Const { decl_name, .. } => names
            .iter()
            .find(|n| crate::tactic::calls::name_beq(decl_name, n))
            .cloned(),
        _ => None,
    };
    let Some(name) = found else {
        return Ok(simp_result(e.clone()));
    };
    let Some(unfold_thm) = crate::meta::eqns::exports::get_unfold_eqn_for_q(m, name, true)?
        .get()
        .cloned()
    else {
        return Ok(simp_result(e.clone()));
    };
    let us = match f.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    };
    let h = xs.iter().fold(Expr::r#const(unfold_thm, us), |a, x| {
        Expr::app(a, x.clone())
    });
    let ty = m.infer_type(h.clone())?;
    let Some((_, _, rhs)) = crate::tactic::calls::eq_q(&ty) else {
        return throw(m, m!("Not an equality: `", &h, "`"));
    };
    Ok(SimpResult::mk(rhs, LOption::some(h), true))
}

/// `rwIfWith h` and `rwMatcher altIdx` (compiled, Lean.Meta.Match.Rewrite).
fn rw_if_with(m: &mut MetaM<'_>, h: &Expr, e: &Expr) -> MetaResult<SimpResult> {
    crate::meta_match::match_::rewrite::exports::rw_if_with(m, h.clone(), e.clone())
}

fn rw_matcher(m: &mut MetaM<'_>, alt_idx: &Nat, e: &Expr) -> MetaResult<SimpResult> {
    crate::meta_match::match_::rewrite::exports::rw_matcher(m, &alt_idx, e.clone())
}

/// The `onParams` closure of the `M2` transforms: `(foldAndCollect oldIH newIH isRecCall ·)`.
fn m2_fold_params_closure(old_ih: &FVarId, new_ih: &FVarId, is_rec_call: &IsRecCall) -> Obj {
    let (o, n, r) = (old_ih.clone(), new_ih.clone(), is_rec_call.clone());
    m2_closure(1, move |m, st, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        fold_and_collect(m, &mut st.ihs, &o, &n, &r, &e).map(Value::into_obj)
    })
}

/// The `onMotive` closure of the `M2` transforms: `fun xs _body => pure (absMotiveBody.beta
/// (Array.mask mask xs))`.
fn m2_motive_closure(mask: Vec<bool>, abs_motive_body: Expr) -> Obj {
    m2_closure(2, move |_, _, mut args| {
        let _body = args.pop();
        let xs = LArray::<Expr>::from_obj(args.pop().expect("two arguments"));
        let masked: Vec<Expr> = mask
            .iter()
            .zip(xs.iter())
            .filter(|(b, _)| **b)
            .map(|(_, x)| x.clone())
            .collect();
        Ok(crate::tactic::calls::beta(abs_motive_body.clone(), &masked).into_obj())
    })
}

/// `buildInductionBody toErase toClear goal oldIH newIH isRecCall e`: a term of type `goal`
/// replicating `e` into its tail-call positions, where it calls [`build_induction_case`]; the
/// cases of the final induction hypothesis collected as metavariables.
#[allow(clippy::too_many_arguments)]
pub fn build_induction_body(
    m: &mut MetaM<'_>,
    st: &mut St,
    to_erase: &[FVarId],
    to_clear: &[FVarId],
    goal: &Expr,
    old_ih: &FVarId,
    new_ih: &FVarId,
    is_rec_call: &IsRecCall,
    e: &Expr,
) -> MetaResult<Expr> {
    let (o, n, g, e0) = (old_ih.clone(), new_ih.clone(), goal.clone(), e.clone());
    with_trace_node(
        m,
        TRACE_FUN_IND.get(),
        default_trace_result,
        |_, _| {
            use lean_types::lean::expr::FVarIdApi;
            Ok(m!(
                "buildInductionBody: ",
                o.name(),
                " → ",
                n.name(),
                "\ngoal: ",
                &g,
                ":",
                indent_expr(&e0)
            ))
        },
        |m| {
            build_induction_body_core(
                m,
                st,
                to_erase,
                to_clear,
                goal,
                old_ih,
                new_ih,
                is_rec_call,
                e,
            )
        },
        false,
        "",
    )
}

#[allow(clippy::too_many_arguments)]
fn build_induction_body_core(
    m: &mut MetaM<'_>,
    st: &mut St,
    to_erase: &[FVarId],
    to_clear: &[FVarId],
    goal: &Expr,
    old_ih: &FVarId,
    new_ih: &FVarId,
    is_rec_call: &IsRecCall,
    e: &Expr,
) -> MetaResult<Expr> {
    let recurse = |m: &mut MetaM<'_>, st: &mut St, goal: &Expr, e: &Expr| {
        build_induction_body(
            m,
            st,
            to_erase,
            to_clear,
            goal,
            old_ih,
            new_ih,
            is_rec_call,
            e,
        )
    };
    let fold = |m: &mut MetaM<'_>, st: &mut St, x: &Expr| {
        fold_and_collect(m, &mut st.ihs, old_ih, new_ih, is_rec_call, x)
    };
    // if-then-else causes a case split.
    if let Some(args) = app_args_m(m, e, ITE.get(), 5) {
        let (c, h, t, f) = (&args[1], &args[2], &args[3], &args[4]);
        let c2 = fold(m, st, c)?;
        let h2 = fold(m, st, h)?;
        let t2 = m.with_local_decl(
            N_H.get().clone(),
            BinderInfo::Default,
            c2.clone(),
            |m, h| {
                m2_branch(m, st, |m, st| {
                    let t2 = with_rewritten_motive_arg(
                        m,
                        st,
                        goal,
                        &|m, g| rw_if_with(m, &h, g),
                        |m, st, goal2| recurse(m, st, &goal2, t),
                    )?;
                    mk_lambda_fvars(m, std::slice::from_ref(&h), t2)
                })
            },
        )?;
        let not_c = crate::data::vocab::expr3::mk_not(c2.clone());
        let f2 = m.with_local_decl(N_H.get().clone(), BinderInfo::Default, not_c, |m, h| {
            m2_branch(m, st, |m, st| {
                let f2 = with_rewritten_motive_arg(
                    m,
                    st,
                    goal,
                    &|m, g| rw_if_with(m, &h, g),
                    |m, st, goal2| recurse(m, st, &goal2, f),
                )?;
                mk_lambda_fvars(m, std::slice::from_ref(&h), f2)
            })
        })?;
        let u = crate::tactic::calls::get_level(m, goal.clone())?;
        let d = Expr::r#const(DITE.get().clone(), List::cons(u, List::nil()));
        return Ok([goal.clone(), c2, h2, t2, f2]
            .into_iter()
            .fold(d, Expr::app));
    }
    if let Some(args) = app_args_m(m, e, DITE.get(), 5) {
        let (c, h, t, f) = (&args[1], &args[2], &args[3], &args[4]);
        let c2 = fold(m, st, c)?;
        let h2 = fold(m, st, h)?;
        let t2 = m.with_local_decl(
            N_H.get().clone(),
            BinderInfo::Default,
            c2.clone(),
            |m, h| {
                m2_branch(m, st, |m, st| {
                    let t = crate::meta::basic_misc::exports::instantiate_lambda(
                        m,
                        t.clone(),
                        &larray(std::slice::from_ref(&h)),
                    )?;
                    let t2 = with_rewritten_motive_arg(
                        m,
                        st,
                        goal,
                        &|m, g| rw_if_with(m, &h, g),
                        |m, st, goal2| recurse(m, st, &goal2, &t),
                    )?;
                    mk_lambda_fvars(m, std::slice::from_ref(&h), t2)
                })
            },
        )?;
        let not_c = crate::data::vocab::expr3::mk_not(c2.clone());
        let f2 = m.with_local_decl(N_H.get().clone(), BinderInfo::Default, not_c, |m, h| {
            m2_branch(m, st, |m, st| {
                let f = crate::meta::basic_misc::exports::instantiate_lambda(
                    m,
                    f.clone(),
                    &larray(std::slice::from_ref(&h)),
                )?;
                let f2 = with_rewritten_motive_arg(
                    m,
                    st,
                    goal,
                    &|m, g| rw_if_with(m, &h, g),
                    |m, st, goal2| recurse(m, st, &goal2, &f),
                )?;
                mk_lambda_fvars(m, std::slice::from_ref(&h), f2)
            })
        })?;
        let u = crate::tactic::calls::get_level(m, goal.clone())?;
        let d = Expr::r#const(DITE.get().clone(), List::cons(u, List::nil()));
        return Ok([goal.clone(), c2, h2, t2, f2]
            .into_iter()
            .fold(d, Expr::app));
    }
    if let Some(args) = app_args_m(m, e, COND.get(), 4) {
        let (c, t, f) = (&args[1], &args[2], &args[3]);
        let c2 = fold(m, st, c)?;
        let eq_t = crate::tactic::calls::mk_eq(m, c2.clone(), BOOL_TRUE.get().clone())?;
        let t2 = m.with_local_decl(N_H.get().clone(), BinderInfo::Default, eq_t, |m, h| {
            m2_branch(m, st, |m, st| {
                let t2 = with_rewritten_motive_arg(
                    m,
                    st,
                    goal,
                    &|m, g| rw_if_with(m, &h, g),
                    |m, st, goal2| recurse(m, st, &goal2, t),
                )?;
                mk_lambda_fvars(m, std::slice::from_ref(&h), t2)
            })
        })?;
        let eq_f = crate::tactic::calls::mk_eq(m, c2.clone(), BOOL_FALSE.get().clone())?;
        let f2 = m.with_local_decl(N_H.get().clone(), BinderInfo::Default, eq_f, |m, h| {
            m2_branch(m, st, |m, st| {
                let t2 = with_rewritten_motive_arg(
                    m,
                    st,
                    goal,
                    &|m, g| rw_if_with(m, &h, g),
                    |m, st, goal2| recurse(m, st, &goal2, f),
                )?;
                mk_lambda_fvars(m, std::slice::from_ref(&h), t2)
            })
        })?;
        let u = crate::tactic::calls::get_level(m, goal.clone())?;
        let d = Expr::r#const(BOOL_DCOND.get().clone(), List::cons(u, List::nil()));
        return Ok([goal.clone(), c2, t2, f2].into_iter().fold(d, Expr::app));
    }

    // Unreachable cases, of the kind `by contradiction` produces.
    let num_args = e.get_app_num_args();
    if crate::data::vocab::expr::is_app_of(e, FALSE_ELIM.get()) && 1 < num_args {
        let a = e.get_app_args()[1].clone();
        return crate::meta::app_builder::mk_false_elim(m, goal.clone(), a);
    }
    if crate::data::vocab::expr::is_app_of(e, ABSURD.get()) && 3 < num_args {
        let args = e.get_app_args();
        return crate::meta::app_builder::exports::mk_absurd(
            m,
            goal.clone(),
            args[2].clone(),
            args[3].clone(),
        );
    }

    // `PProd.mk`, of the mutual structural recursion construction.
    if let Some(gs) = app_args_m(m, goal, AND.get(), 2) {
        let Some(es) = app_args_m(m, e, P_PROD_MK.get(), 4) else {
            return throw(m, m!("Goal is PProd, but expression is:", indent_expr(e)));
        };
        let e1 = m2_branch(m, st, |m, st| recurse(m, st, &gs[0], &es[2]))?;
        let e2 = m2_branch(m, st, |m, st| recurse(m, st, &gs[1], &es[3]))?;
        return Ok([gs[0].clone(), gs[1].clone(), e1, e2]
            .into_iter()
            .fold(AND_INTRO.get().clone(), Expr::app));
    }
    if app_args_m(m, goal, TRUE.get(), 0).is_some() {
        return Ok(TRUE_INTRO.get().clone());
    }

    // match and casesOn applications cause case splits.
    if let Some(matcher_app) = match_matcher_app_q(m, e)? {
        let remaining = matcher_app.remaining();
        let discrs: Vec<Expr> = matcher_app.discrs().iter().cloned().collect();
        // A match refining the parameter was modified by Fix.lean to refine the IH, which is
        // replaced.
        if remaining.len() == 1
            && remaining
                .iter()
                .next()
                .is_some_and(|r| is_fvar_of(r, old_ih))
        {
            // Lean v4.38: refine `newIH`'s type like Fix.lean refined `oldIH`'s, even if `goal`
            // cannot be refined (e.g. `match (generalizing := false)`).
            let (mask, abs_goal) = abstract_discrs(m, &discrs, goal)?;
            let new_ih_m = new_ih.clone();
            let discrs_m = discrs.clone();
            let on_motive = m2_closure(2, move |m, _st, mut args| {
                let _body = args.pop();
                let xs = LArray::<Expr>::from_obj(args.pop().expect("two arguments"));
                let e_type =
                    crate::meta::meta_basic::exports::fvar_id_get_type(m, new_ih_m.clone())?;
                let mut abst = e_type;
                for i in (0..discrs_m.len()).rev() {
                    let motive_arg = xs
                        .get(i)
                        .cloned()
                        .unwrap_or_else(crate::tactic::calls::default_expr);
                    let a = crate::meta::kabstract::exports::kabstract(
                        m,
                        abst,
                        discrs_m[i].clone(),
                        occurrences_all(),
                    )?;
                    abst = slean_leanobj::instantiate::instantiate1(&a, &motive_arg);
                }
                let masked: Vec<Expr> = mask
                    .iter()
                    .zip(xs.iter())
                    .filter_map(|(&b, x)| if b { Some(x.clone()) } else { None })
                    .collect();
                let mut rev = masked;
                rev.reverse();
                let g = crate::data::vocab::expr2::beta_rev(
                    abs_goal.clone(),
                    &LArray::from_vec(rev),
                    false,
                    false,
                );
                crate::env::core_m_ops::mk_arrow(m.inner_mut(), abst, g).map(Value::into_obj)
            });
            let (te, tc, r) = (to_erase.to_vec(), to_clear.to_vec(), is_rec_call.clone());
            let ds = discrs.clone();
            let on_alt = m2_closure(4, move |m, st, mut args| {
                let alt = Expr::from_obj(args.pop().expect("four arguments"));
                let _alt_fvars = args.pop();
                let exp_alt_type = Expr::from_obj(args.pop().expect("four arguments"));
                let alt_idx = Nat::from_obj(args.pop().expect("four arguments"));
                let (te, tc, r, ds) = (&te, &tc, &r, &ds);
                m2_branch(m, st, |m, st| {
                    lambda_telescope1(m, &alt, |m, old_ih2, alt| {
                        forall_bounded_telescope(m, exp_alt_type, Some(1), |m, new_ih2, goal2| {
                            let [new_ih2] = new_ih2 else {
                                return panic_at(
                                    m,
                                    "buildInductionBody",
                                    699,
                                    40,
                                    "unreachable code has been reached",
                                );
                            };
                            let new_ih2_id = fvar_id_bang(new_ih2);
                            let mut to_erase2 = te.clone();
                            to_erase2.push(old_ih2.clone());
                            to_erase2.push(new_ih2_id.clone());
                            let mut to_clear2 = tc.clone();
                            to_clear2.extend(ds.iter().filter_map(|d| match d.view() {
                                ExprView::Fvar { fvar_id } => Some(fvar_id.clone()),
                                _ => None,
                            }));
                            let alt2 = with_rewritten_motive_arg(
                                m,
                                st,
                                &goal2,
                                &|m, g| rw_matcher(m, &alt_idx, g),
                                |m, st, goal3| {
                                    build_induction_body(
                                        m,
                                        st,
                                        &to_erase2,
                                        &to_clear2,
                                        &goal3,
                                        &old_ih2,
                                        &new_ih2_id,
                                        r,
                                        &alt,
                                    )
                                },
                            )?;
                            mk_lambda_fvars(m, std::slice::from_ref(new_ih2), alt2)
                        })
                    })
                })
                .map(Value::into_obj)
            });
            let n = new_ih.clone();
            let on_remaining = m2_closure(1, move |_, _, _| {
                Ok(LArray::from_vec(vec![Expr::fvar(n.clone())]).into_obj())
            });
            let r = matcher_app_transform_m2(
                m,
                st,
                &matcher_app,
                true,
                true,
                &m2_fold_params_closure(old_ih, new_ih, is_rec_call),
                &on_motive,
                &on_alt,
                &on_remaining,
            )?;
            return Ok(crate::meta_match::match_::matcher_app::basic::exports::to_expr(r));
        }

        // A match not refining the parameter, still split into separate cases.
        if remaining.is_empty() {
            let (mask, abs_motive_body) = abstract_discrs(m, &discrs, goal)?;
            let (te, tc, r) = (to_erase.to_vec(), to_clear.to_vec(), is_rec_call.clone());
            let (o, n) = (old_ih.clone(), new_ih.clone());
            let on_alt = m2_closure(4, move |m, st, mut args| {
                let alt = Expr::from_obj(args.pop().expect("four arguments"));
                let _alt_fvars = args.pop();
                let exp_alt_type = Expr::from_obj(args.pop().expect("four arguments"));
                let alt_idx = Nat::from_obj(args.pop().expect("four arguments"));
                m2_branch(m, st, |m, st| {
                    with_rewritten_motive_arg(
                        m,
                        st,
                        &exp_alt_type,
                        &|m, g| rw_matcher(m, &alt_idx, g),
                        |m, st, exp_alt_type2| {
                            build_induction_body(m, st, &te, &tc, &exp_alt_type2, &o, &n, &r, &alt)
                        },
                    )
                })
                .map(Value::into_obj)
            });
            let on_remaining =
                m2_closure(1, |_, _, mut args| Ok(args.pop().expect("one argument")));
            let r = matcher_app_transform_m2(
                m,
                st,
                &matcher_app,
                true,
                true,
                &m2_fold_params_closure(old_ih, new_ih, is_rec_call),
                &m2_motive_closure(mask, abs_motive_body),
                &on_alt,
                &on_remaining,
            )?;
            return Ok(crate::meta_match::match_::matcher_app::basic::exports::to_expr(r));
        }
    }

    // Through mdata.
    if let ExprView::Mdata { expr: inner, .. } = e.view() {
        let inner = inner.clone();
        let b =
            with_rewritten_motive_arg(m, st, goal, &|_, g| Ok(rw_m_data(g)), |m, st, goal2| {
                recurse(m, st, &goal2, &inner)
            })?;
        return Ok(
            crate::data::vocab::expr_odb::more_entries::update_mdata_bang_impl(e.clone(), b),
        );
    }

    if let ExprView::LetE {
        decl_name,
        r#type,
        value,
        body,
        ..
    } = e.view()
    {
        let t2 = fold(m, st, r#type)?;
        let v2 = fold(m, st, value)?;
        return m.with_let_decl(decl_name.clone(), t2, v2, false, 0, |m, x| {
            m2_branch(m, st, |m, st| {
                let b2 = with_rewritten_motive_arg(
                    m,
                    st,
                    goal,
                    &|m, g| rw_let_with(m, &x, g),
                    |m, st, goal2| {
                        let b = slean_leanobj::instantiate::instantiate1(body, &x);
                        recurse(m, st, &goal2, &b)
                    },
                )?;
                mk_let_fvars(m, std::slice::from_ref(&x), b2, true, true)
            })
        });
    }

    // The PProd'ed bodies of the structural mutual recursion encoding.
    if let ExprView::Lam {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    {
        if matches!(goal.view(), ExprView::ForallE { .. }) {
            let t2 = fold(m, st, binder_type)?;
            return m.with_local_decl(binder_name.clone(), binder_info, t2, |m, x| {
                m2_branch(m, st, |m, st| {
                    let goal2 = crate::meta::basic_misc::exports::instantiate_forall(
                        m,
                        goal.clone(),
                        &larray(std::slice::from_ref(&x)),
                    )?;
                    let b = slean_leanobj::instantiate::instantiate1(body, &x);
                    let b2 = recurse(m, st, &goal2, &b)?;
                    mk_lambda_fvars(m, std::slice::from_ref(&x), b2)
                })
            });
        }
    }

    // Constant applications taking `oldIH` (`_f` auxiliary definitions of structural recursion)
    // unfolded, to see their body structure.
    if matches!(e.get_app_fn().view(), ExprView::Const { .. })
        && e.get_app_args().iter().any(|a| is_fvar_of(a, old_ih))
    {
        let e1 = e.clone();
        let r = m.with_transparency(crate::meta::basic::TransparencyMode::All, |m| {
            crate::meta::whnf::exports::unfold_definition_q(m, e1, false)
        })?;
        if let Some(e2) = r.get().cloned() {
            return recurse(m, st, goal, &e2);
        }
    }

    build_induction_case(
        m,
        st,
        old_ih,
        new_ih,
        is_rec_call,
        to_erase,
        to_clear,
        goal,
        e,
    )
}

/// `abstractIndependentMVars mvars index e`: after more cleanup, the metavariables lifted to the
/// current context (reverting the declarations after `index`) and abstracted as `case1`, ...
pub fn abstract_independent_mvars(
    m: &mut MetaM<'_>,
    mvars: &[MVarId],
    index: usize,
    e: &Expr,
) -> MetaResult<Expr> {
    let ms = mvars.to_vec();
    trace(m, TRACE_FUN_IND.get(), || {
        m!(
            "abstractIndependentMVars, to revert after ",
            index,
            ", original mvars: ",
            msg_goals(&ms)
        )
    })?;
    let mut mvars2 = Vec::with_capacity(mvars.len());
    for mvar in mvars {
        let mvar = cleanup_after(m, mvar, index)?;
        let mvar = m.with_mvar_context(&mvar, |m| {
            let fvar_ids: Vec<FVarId> = crate::tactic::calls::lctx_decls(m.lctx())
                .into_iter()
                .filter(|d| local_decl_index(d) >= index + 1)
                .map(|d| d.fvar_id().clone())
                .collect();
            let (_, g) =
                crate::tactic::meta::tactic::revert::revert(m, &mvar, &fvar_ids, false, false)?;
            Ok(g)
        })?;
        mvars2.push(mvar);
    }
    let ms = mvars2.clone();
    trace(m, TRACE_FUN_IND.get(), || {
        m!("abstractIndependentMVars, reverted mvars: ", msg_goals(&ms))
    })?;
    let mut decls = Vec::with_capacity(mvars2.len());
    for (i, mvar) in mvars2.iter().enumerate() {
        let ty = crate::tactic::meta::tactic::util::get_type(m, mvar)?;
        decls.push((crate::sym::names::make(&format!("case{}", i + 1)), ty));
    }
    with_local_decls_dnd(m, &decls, |m, xs| {
        for (mvar, x) in mvars2.iter().zip(xs.iter()) {
            crate::tactic::calls::assign(m, mvar, x.clone());
        }
        let e = m.instantiate_mvars(e.clone());
        mk_lambda_fvars(m, xs, e)
    })
}

use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoView, ConstantValApi, Declaration, DeclarationApi, DefinitionVal,
    DefinitionValApi, InductiveVal, RecursorVal, TheoremValApi,
};
use lean_types::lean::elab::pre_definition::fixed_params::{FixedParamPerms, FixedParamPermsApi};
use lean_types::lean::meta::tactic::fun_ind_info::{FunIndInfo, FunIndInfoApi, FunIndParamKind};

/// `getConstInfo n` in `MetaM`.
fn get_const_info(m: &mut MetaM<'_>, n: &Name) -> MetaResult<ConstantInfo> {
    crate::core::rt::monad_env::get_const_info(m, n.clone())
}

/// `(← getEnv).find? n`.
fn env_find(m: &MetaM<'_>, n: &Name) -> Option<ConstantInfo> {
    crate::env::environment::find_q(m.env(), n.clone(), false)
        .get()
        .cloned()
}

fn of_const_name(n: &Name) -> MessageData {
    crate::data::vocab::message_format::of_const_name_port(n.clone(), false)
}

/// `getConstInfoDefn n`.
fn get_const_info_defn(m: &mut MetaM<'_>, n: &Name) -> MetaResult<DefinitionVal> {
    if let Some(ci) = env_find(m, n) {
        if let ConstantInfoView::DefnInfo { val } = ci.view() {
            return Ok(val.clone());
        }
    }
    throw(m, m!("`", of_const_name(n), "` is not a definition"))
}

/// `getConstInfoInduct n`.
fn get_const_info_induct(m: &mut MetaM<'_>, n: &Name) -> MetaResult<InductiveVal> {
    if let Some(ci) = env_find(m, n) {
        if let ConstantInfoView::InductInfo { val } = ci.view() {
            return Ok(val.clone());
        }
    }
    throw(m, m!("`", of_const_name(n), "` is not an inductive type"))
}

/// `getConstInfoRec n`.
fn get_const_info_rec(m: &mut MetaM<'_>, n: &Name) -> MetaResult<RecursorVal> {
    if let Some(ci) = env_find(m, n) {
        if let ConstantInfoView::RecInfo { val } = ci.view() {
            return Ok(val.clone());
        }
    }
    throw(m, m!("`", of_const_name(n), "` is not a recursor"))
}

/// `mkConst n (lps.map mkLevelParam)`.
fn mk_const_level_params(n: &Name, lps: &List<Name>) -> Expr {
    let us: Vec<Level> = lps.iter().map(|p| Level::param(p.clone())).collect();
    Expr::r#const(n.clone(), List::from_vec(us))
}

/// `mkConstWithLevelParams n`.
fn mk_const_with_level_params(m: &mut MetaM<'_>, n: &Name) -> MetaResult<Expr> {
    let ci = get_const_info(m, n)?;
    let lps = crate::data::vocab::declaration::level_params(&ci);
    Ok(mk_const_level_params(n, &lps))
}

/// `realizeConst forConst constName realize`, `realize` a Rust function.
fn realize_const(
    m: &mut MetaM<'_>,
    for_const: &Name,
    const_name: &Name,
    realize: impl Fn(&mut MetaM<'_>) -> MetaResult<()> + 'static,
) -> MetaResult<()> {
    let c = meta_closure(0, move |m, _| realize(m).map(|()| Obj::boxed(0)));
    crate::meta::realize::exports::realize_const(m, for_const.clone(), const_name.clone(), c)
        .map(|_| ())
}

/// `prependError msg x`: an error of `x` becomes `m!"{msg}{indentD e}"` (with the message
/// context, `mapErrorImp`).
fn prepend_error<R>(
    m: &mut MetaM<'_>,
    msg: MessageData,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    use lean_types::lean::exception::{Exception, ExceptionView};
    lean_obj::except::try_catch(m, x, |m, ex: Exception| match ex.view() {
        ExceptionView::Error { r#ref, msg: e } => {
            let msg2 = m!(msg, crate::core::rt::message::indent_d(e.clone()));
            let msg2 = crate::core::rt::trace::TraceM::add_message_context(m, msg2)?;
            Err(Exception::error(r#ref.clone(), msg2))
        }
        _ => Err(ex),
    })
}

/// `addDecl <| Declaration.thmDecl { name, levelParams, type, value }`.
fn add_thm_decl(
    m: &mut MetaM<'_>,
    name: &Name,
    level_params: List<Name>,
    ty: Expr,
    value: Expr,
) -> MetaResult<()> {
    use lean_types::lean::declaration::{ConstantVal, TheoremVal};
    let cv = ConstantVal::mk(name.clone(), level_params, ty);
    let tv = TheoremVal::mk(cv, value, List::cons(name.clone(), List::nil()));
    crate::env::add_decl::add_decl(m.inner_mut(), Declaration::thm_decl(tv), false).map(|_| ())
}

/// The level parameters of `funUs` that `eTyp` mentions, in order, and their mask.
fn used_level_params(fun_us: &List<Name>, e_typ: &Expr) -> (Vec<bool>, List<Name>) {
    use lean_types::lean::util::collect_level_params::StateApi;
    let s0 = crate::lean_globals::lean::util::collect_level_params::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    let s = crate::data::util::collect_level_params::collect_level_params(s0, e_typ.clone());
    let params: Vec<Name> = s.params().iter().cloned().collect();
    let fun_us: Vec<Name> = fun_us.iter().cloned().collect();
    let mask: Vec<bool> = fun_us
        .iter()
        .map(|u| params.iter().any(|p| crate::tactic::calls::name_beq(p, u)))
        .collect();
    let us: Vec<Name> = mask
        .iter()
        .zip(fun_us.iter())
        .filter(|(b, _)| **b)
        .map(|(_, u)| u.clone())
        .collect();
    (mask, List::from_vec(us))
}

/// `setFunIndInfo { funName, funIndName, levelMask, params }`.
fn set_fun_ind_info(
    m: &mut MetaM<'_>,
    fun_name: &Name,
    fun_ind_name: &Name,
    level_mask: &[bool],
    params: &[FunIndParamKind],
) -> MetaResult<()> {
    let info = FunIndInfo::mk(
        fun_name.clone(),
        fun_ind_name.clone(),
        LArray::from_vec(
            level_mask
                .iter()
                .map(|&b| lean_types::Boxed::new(b))
                .collect(),
        ),
        LArray::from_vec(params.iter().map(|&p| lean_types::Boxed::new(p)).collect()),
    );
    crate::tactic::meta::tactic::fun_ind_info::exports::set_fun_ind_info(m.inner_mut(), info)
        .map(|_| ())
}

/// `e.isAppOfArity n k`.
fn is_app_of_arity(e: &Expr, n: &Name, k: usize) -> bool {
    crate::data::vocab::expr::is_app_of_arity(e, n, Nat::small(k))
}

/// `deriveUnaryInduction unfolding name`: `foo.induct` for a unary definition by
/// `WellFounded.fix`.
pub fn derive_unary_induction(m: &mut MetaM<'_>, unfolding: bool, name: &Name) -> MetaResult<Name> {
    let induct_name = crate::tactic::meta::tactic::fun_ind_info::exports::get_fun_induct_name(
        name.clone(),
        unfolding,
    );
    let (n, i) = (name.clone(), induct_name.clone());
    realize_const(m, name, &induct_name, move |m| {
        derive_unary_induction_do_realize(m, unfolding, &n, &i)
    })?;
    Ok(induct_name)
}

fn derive_unary_induction_do_realize(
    m: &mut MetaM<'_>,
    unfolding: bool,
    name: &Name,
    induct_name: &Name,
) -> MetaResult<()> {
    let info = get_const_info_defn(m, name)?;
    let info_type = info.to_constant_val().r#type().clone();
    let var_names = forall_telescope(m, info_type.clone(), |m, xs, _| {
        xs.iter()
            .map(|x| crate::meta::meta_basic::exports::fvar_id_get_user_name(m, fvar_id_bang(x)))
            .collect::<MetaResult<Vec<Name>>>()
    })?;
    // Uses of WellFounded.fix can be partially applied: the body is eta-expanded so that the
    // target is indeed the last parameter.
    let e = info.value().clone();
    let e0 = e.clone();
    let e = lambda_telescope(m, e.clone(), |m, params, body| {
        if is_app_of_arity(&body, WELL_FOUNDED_FIX.get(), 5)
            || is_app_of_arity(&body, WELL_FOUNDED_NAT_FIX.get(), 4)
        {
            let ty = m.infer_type(body.clone())?;
            forall_bounded_telescope(m, ty, Some(1), |m, xs, _| {
                if xs.len() != 1 {
                    return throw(
                        m,
                        m!(
                            "functional induction: Failed to eta-expand",
                            indent_expr(&e0)
                        ),
                    );
                }
                let mut ps = params.to_vec();
                ps.extend(xs.iter().cloned());
                let app = xs.iter().fold(body.clone(), |a, x| Expr::app(a, x.clone()));
                mk_lambda_fvars(m, &ps, app)
            })
        } else {
            Ok(e.clone())
        }
    })?;
    let e1 = e.clone();
    let lps = info.to_constant_val().level_params().clone();
    let (e2, param_mask) = lambda_telescope(m, e.clone(), |m, params, fun_body| {
        with_user_names(m, params, &var_names, |m| {
            let is_app2 = match fun_body.view() {
                ExprView::App { r#fn, .. } => matches!(r#fn.view(), ExprView::App { .. }),
                _ => false,
            };
            if !is_app2 {
                return throw(m, m!("functional induction: unexpected body ", &fun_body));
            }
            let body = crate::data::vocab::expr::app_arg_bang(
                &crate::data::vocab::expr::app_fn_bang(&fun_body),
            );
            let target = crate::data::vocab::expr::app_arg_bang(&fun_body);
            let last = params
                .last()
                .cloned()
                .unwrap_or_else(crate::tactic::calls::default_expr);
            if !crate::tactic::calls::expr_eqv(&last, &target) {
                return throw(
                    m,
                    m!(
                        "functional induction: expected the target as last parameter",
                        indent_expr(&e1)
                    ),
                );
            }
            let fixed_param_perms = &params[..params.len() - 1];
            let sort0 = Expr::sort(Level::zero());
            let motive_type = if unfolding {
                let ty = crate::meta::basic_misc::exports::instantiate_forall(
                    m,
                    info_type.clone(),
                    &larray(params),
                )?;
                with_local_decl_d(m, N_R.get().clone(), ty, |m, r| {
                    mk_forall_fvars(m, &[target.clone(), r], sort0.clone())
                })?
            } else {
                mk_forall_fvars(m, std::slice::from_ref(&target), sort0.clone())?
            };
            with_local_decl_d(m, N_MOTIVE.get().clone(), motive_type, |m, motive| {
                let f0 = mk_const_with_level_params(m, name)?;
                let fn_ = fixed_param_perms
                    .iter()
                    .fold(f0, |a, x| Expr::app(a, x.clone()));
                let motive_id = fvar_id_bang(&motive);
                let is_rec_call: IsRecCall = Rc::new(move |e: &Expr| {
                    let f = e.get_app_fn();
                    let xs = e.get_app_args();
                    if is_fvar_of(f, &motive_id) && !xs.is_empty() {
                        Some(Expr::app(fn_.clone(), xs[0].clone()))
                    } else {
                        None
                    }
                });
                let motive_arg = if unfolding {
                    let c = mk_const_with_level_params(m, name)?;
                    let call = params.iter().fold(c, |a, x| Expr::app(a, x.clone()));
                    let ma = Expr::app(Expr::app(motive.clone(), target.clone()), call);
                    mk_lambda_fvars(m, std::slice::from_ref(&target), ma)?
                } else {
                    motive.clone()
                };
                let e3 = if let Some(args) = app_args_m(m, &fun_body, WELL_FOUNDED_FIX.get(), 6) {
                    let fix = fun_body.get_app_fn().clone();
                    let u0 = first_const_level(&fix);
                    let c = Expr::r#const(
                        WELL_FOUNDED_FIX.get().clone(),
                        List::cons(u0, List::cons(Level::zero(), List::nil())),
                    );
                    [
                        args[0].clone(),
                        motive_arg,
                        args[2].clone(),
                        args[3].clone(),
                    ]
                    .into_iter()
                    .fold(c, Expr::app)
                } else if let Some(args) = app_args_m(m, &fun_body, WELL_FOUNDED_NAT_FIX.get(), 5) {
                    let fix = fun_body.get_app_fn().clone();
                    let u0 = first_const_level(&fix);
                    let c = Expr::r#const(
                        WELL_FOUNDED_NAT_FIX.get().clone(),
                        List::cons(u0, List::cons(Level::zero(), List::nil())),
                    );
                    [args[0].clone(), motive_arg, args[2].clone()]
                        .into_iter()
                        .fold(c, Expr::app)
                } else if crate::data::vocab::expr::is_app_of(&fun_body, WELL_FOUNDED_FIX.get())
                    || crate::data::vocab::expr::is_app_of(
                        &fun_body,
                        WELL_FOUNDED_NAT_FIX_LOWER.get(),
                    )
                {
                    let n_args = fun_body.get_app_num_args();
                    return throw(
                        m,
                        m!(
                            "Function ",
                            name,
                            " defined via WellFounded.fix with unexpected arity ",
                            n_args,
                            ":",
                            indent_expr(&fun_body)
                        ),
                    );
                } else {
                    return throw(
                        m,
                        m!(
                            "Function ",
                            name,
                            " not defined via WellFounded.fix:",
                            indent_expr(&fun_body)
                        ),
                    );
                };
                let (body2, mvars) = m2_run(m, |m, st| {
                    let ty = m.infer_type(e3.clone())?;
                    let dom = crate::data::vocab::expr::binding_domain_bang(&ty);
                    forall_telescope(m, dom, |m, xs, goal| {
                        if xs.len() != 2 {
                            return throw(
                                m,
                                m!(
                                    "expected recursor argument to take 2 parameters, got ",
                                    msg_exprs(xs)
                                ),
                            );
                        }
                        let targets = &xs[..1];
                        let gen_ih = xs[1].clone();
                        let extra_params = &xs[2..];
                        // Open the body with the same argument.
                        let body = crate::meta::basic_misc::exports::instantiate_lambda(
                            m,
                            body.clone(),
                            &larray(targets),
                        )?;
                        lambda_telescope1(m, &body, |m, old_ih, body| {
                            let body = crate::meta::basic_misc::exports::instantiate_lambda(
                                m,
                                body,
                                &larray(extra_params),
                            )?;
                            let gen_ih_id = fvar_id_bang(&gen_ih);
                            let names = [name.clone()];
                            let body2 = with_rewritten_motive_arg(
                                m,
                                st,
                                &goal,
                                &|m, g| rw_fun(m, &names, g),
                                |m, st, goal| {
                                    build_induction_body(
                                        m,
                                        st,
                                        &[old_ih.clone(), gen_ih_id.clone()],
                                        &[],
                                        &goal,
                                        &old_ih,
                                        &gen_ih_id,
                                        &is_rec_call,
                                        &body,
                                    )
                                },
                            )?;
                            if contains_fvar(&body2, &old_ih) {
                                let o = Expr::fvar(old_ih.clone());
                                return throw(
                                    m,
                                    m!(
                                        "Did not fully eliminate `",
                                        &o,
                                        "` from induction principle body:",
                                        indent_expr(&body)
                                    ),
                                );
                            }
                            let mut tg = targets.to_vec();
                            tg.push(gen_ih.clone());
                            let inner = mk_lambda_fvars(m, extra_params, body2)?;
                            mk_lambda_fvars(m, &tg, inner)
                        })
                    })
                })?;
                let e4 = Expr::app(Expr::app(e3, body2), target.clone());
                let e4 = mk_lambda_fvars(m, std::slice::from_ref(&target), e4)?;
                let decl = m.get_fvar_decl(&fvar_id_bang(&motive))?;
                let e4 = abstract_independent_mvars(m, &mvars, local_decl_index(&decl), &e4)?;
                let e4 = mk_lambda_fvars(m, std::slice::from_ref(&motive), e4)?;
                // usedOnly-like masking of the fixed parameters (fewer avoidable parameters).
                let (param_mask, e4) = mk_lambda_fvars_masked(m, fixed_param_perms, &e4)?;
                let e4 = m.instantiate_mvars(e4);
                Ok((e4, param_mask))
            })
        })
    })?;
    let e_typ = m.infer_type(e2.clone())?;
    let e_typ = elim_type_annotations(m.inner_mut(), &e_typ)?;
    let e_typ = crate::tactic::calls::let_to_have(m, e_typ)?;
    let (us_mask, us) = used_level_params(&lps, &e_typ);
    add_thm_decl(m, induct_name, us, e_typ, e2)?;
    let mut params: Vec<FunIndParamKind> = param_mask
        .iter()
        .map(|&b| {
            if b {
                FunIndParamKind::Param
            } else {
                FunIndParamKind::Dropped
            }
        })
        .collect();
    params.push(FunIndParamKind::Target);
    set_fun_ind_info(m, name, induct_name, &us_mask, &params)
}

/// `fix.constLevels![0]!`.
fn first_const_level(f: &Expr) -> Level {
    match f.view() {
        ExprView::Const { us, .. } => us.iter().next().cloned().unwrap_or_else(Level::zero),
        _ => Level::zero(),
    }
}

/// `MatcherApp.withUserNames fvars names k` (`withUserNamesImpl`): the user names of the free
/// variables set, the shorter of the two arrays deciding.
fn with_user_names<R>(
    m: &mut MetaM<'_>,
    fvars: &[Expr],
    names: &[Name],
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    let lctx = fvars
        .iter()
        .zip(names.iter())
        .fold(m.lctx().clone(), |lctx, (x, n)| {
            crate::tactic::calls::lctx_set_user_name(lctx, &fvar_id_bang(x), n.clone())
        });
    m.with_lctx(lctx, k)
}

/// `projectMutualInduct unfolding names mutualInduct finalizeFirstInd`: `foo.induct`, `bar.induct`
/// ... from the realizer of `foo.mutual_induct`.
pub fn project_mutual_induct(
    m: &mut MetaM<'_>,
    unfolding: bool,
    names: &[Name],
    mutual_induct: Rc<dyn Fn(&mut MetaM<'_>) -> MetaResult<Name>>,
    finalize_first_ind: Rc<dyn Fn(&mut MetaM<'_>) -> MetaResult<()>>,
) -> MetaResult<()> {
    for (idx, name) in names.iter().enumerate() {
        let induct_name = crate::tactic::meta::tactic::fun_ind_info::exports::get_fun_induct_name(
            name.clone(),
            unfolding,
        );
        let (mi, fi, i, n) = (
            mutual_induct.clone(),
            finalize_first_ind.clone(),
            induct_name.clone(),
            names.len(),
        );
        realize_const(m, &names[0], &induct_name, move |m| {
            let mutual = mi(m)?;
            let ci = get_const_info(m, &mutual)?;
            let level_params = crate::data::vocab::declaration::level_params(&ci);
            let ci_name = crate::data::vocab::declaration::ci_name(&ci);
            let ci_type = crate::data::vocab::declaration::ci_type(&ci);
            let value = forall_telescope(m, ci_type, |m, xs, _body| {
                let value = mk_const_level_params(&ci_name, &level_params);
                let value = xs.iter().fold(value, |a, x| Expr::app(a, x.clone()));
                let value = crate::meta::prod_n::exports::proj_m(
                    m,
                    &Nat::small(n),
                    &Nat::small(idx),
                    value,
                )?;
                mk_lambda_fvars(m, xs, value)
            })?;
            let ty = m.infer_type(value.clone())?;
            let ty = crate::tactic::calls::let_to_have(m, ty)?;
            add_thm_decl(m, &i, level_params.clone(), ty, value)?;
            if idx == 0 {
                fi(m)?;
            }
            Ok(())
        })?;
    }
    Ok(())
}

/// `setNaryFunIndInfo unfolding fixedParamPerms funName unaryInduct`: the `FunIndInfo` of the n-ary
/// (non-mutual) function from that of `unaryInduct`.
pub fn set_nary_fun_ind_info(
    m: &mut MetaM<'_>,
    unfolding: bool,
    fixed_param_perms: &FixedParamPerms,
    fun_name: &Name,
    unary_induct: &Name,
) -> MetaResult<()> {
    if fixed_param_perms.perms().len() != 1 {
        let _: MetaResult<()> = panic_at(
            m,
            "setNaryFunIndInfo",
            932,
            2,
            "assertion violation: fixedParamPerms.perms.size = 1 -- only non-mutual for now\n  ",
        );
    }
    let fun_ind_name = crate::tactic::meta::tactic::fun_ind_info::exports::get_fun_induct_name(
        fun_name.clone(),
        unfolding,
    );
    if crate::tactic::calls::name_beq(&fun_ind_name, unary_induct) {
        return Ok(());
    }
    let Some(unary) = crate::tactic::meta::tactic::fun_ind_info::get_fun_ind_info_for_induct_q(
        m.inner_mut(),
        unary_induct,
    )?
    else {
        return throw(m, m!("Expected `", unary_induct, "` to have FunIndInfo"));
    };
    let perm: Vec<Option<usize>> = match fixed_param_perms.perms().iter().next() {
        Some(p) => p
            .iter()
            .map(|o| o.get().map(|n| crate::tactic::calls::nat_to_usize(n)))
            .collect(),
        None => Vec::new(),
    };
    let unary_params: Vec<lean_types::Boxed<FunIndParamKind>> =
        unary.params().iter().cloned().collect();
    let mut params: Vec<FunIndParamKind> = Vec::new();
    let mut j = 0usize;
    for p in &perm {
        if p.is_some() {
            if j + 1 >= unary_params.len() {
                let _: MetaResult<()> = panic_at(
                    m,
                    "setNaryFunIndInfo",
                    942,
                    8,
                    "assertion violation: j + 1 < unaryFunIndInfo.params.size\n        ",
                );
            }
            params.push(
                unary_params
                    .get(j)
                    .map(|b| b.get())
                    .unwrap_or(FunIndParamKind::Dropped),
            );
            j += 1;
        } else {
            params.push(FunIndParamKind::Target);
        }
    }
    if j + 1 != unary_params.len() {
        let _: MetaResult<()> = panic_at(
            m,
            "setNaryFunIndInfo",
            947,
            4,
            "assertion violation: j + 1 = unaryFunIndInfo.params.size\n\n    ",
        );
    }
    let level_mask: Vec<bool> = unary.level_mask().iter().map(|b| b.get()).collect();
    set_fun_ind_info(m, fun_name, &fun_ind_name, &level_mask, &params)
}

use lean_types::lean::elab::pre_definition::structural::eqns::EqnInfo as StructuralEqnInfo;
use lean_types::lean::elab::pre_definition::structural::ind_group_info::{
    IndGroupInst, IndGroupInstApi,
};
use lean_types::lean::elab::pre_definition::structural::rec_arg_info::{RecArgInfo, RecArgInfoApi};
use lean_types::lean::elab::pre_definition::wf::eqns::EqnInfo as WfEqnInfo;

fn is_const_of(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if crate::tactic::calls::name_beq(decl_name, n))
}

fn beta(f: &Expr, args: &[Expr]) -> Expr {
    crate::tactic::calls::beta(f.clone(), args)
}

/// `cleanPackedArgs eqnInfo value`: beta-redexes, `PSigma`/`PSum` eliminations of constructors and
/// `foo._unary (PSum.inl (PSigma.mk a b))` reduced in the type of `value`, as a type hint.
pub fn clean_packed_args(
    m: &mut MetaM<'_>,
    eqn_info: &WfEqnInfo,
    value: &Expr,
) -> MetaResult<Expr> {
    use crate::meta::transform::Step;
    use lean_types::lean::elab::pre_definition::wf::eqns::EqnInfoApi;
    let ty = m.infer_type(value.clone())?;
    let decl_name_non_rec = eqn_info.decl_name_non_rec().clone();
    let fpp = eqn_info.fixed_param_perms().clone();
    let num_fixed = crate::tactic::calls::nat_to_usize(fpp.num_fixed());
    let packer = eqn_info.args_packer().clone();
    let decl_names: Vec<Name> = eqn_info.decl_names().iter().cloned().collect();
    let clean_type = crate::meta::transform::transform(
        m,
        &ty,
        &mut crate::meta::transform::meta_continue,
        &mut |m, e| {
            // Beta-reduce first.
            let e2 = crate::tactic::calls::head_beta(e.clone());
            if !crate::tactic::calls::expr_eqv(&e2, e) {
                return Ok(Step::Visit(e2));
            }
            let f = e.get_app_fn().clone();
            let args = e.get_app_args();
            // PSigma redexes.
            if is_const_of(&f, P_SIGMA_CASES_ON.get()) && 5 <= args.len() {
                let (scrut, k, extra) = (&args[3], &args[4], &args[5..]);
                if is_app_of_arity(scrut, P_SIGMA_MK.get(), 4) {
                    let sa = scrut.get_app_args();
                    let e2 = beta(&beta(k, &[sa[2].clone(), sa[3].clone()]), extra);
                    return Ok(Step::Visit(e2));
                }
            }
            // PSigma projections.
            if is_const_of(&f, P_SIGMA_FST.get()) && 3 <= args.len() {
                let (scrut, extra) = (&args[2], &args[3..]);
                if is_app_of_arity(scrut, P_SIGMA_MK.get(), 4) {
                    let sa = scrut.get_app_args();
                    return Ok(Step::Visit(beta(&sa[2], extra)));
                }
            }
            if is_const_of(&f, P_SIGMA_SND.get()) && 3 <= args.len() {
                let (scrut, extra) = (&args[2], &args[3..]);
                if is_app_of_arity(scrut, P_SIGMA_MK.get(), 4) {
                    let sa = scrut.get_app_args();
                    return Ok(Step::Visit(beta(&sa[3], extra)));
                }
            }
            if matches!(f.view(), ExprView::Proj { .. }) {
                let scrut = crate::data::vocab::expr::proj_expr_bang(e);
                if is_app_of_arity(&scrut, P_SIGMA_MK.get(), 4) {
                    let sa = scrut.get_app_args();
                    let idx = crate::data::vocab::expr::proj_idx_bang(e);
                    let x = if idx.to_small() == Some(0) {
                        &sa[2]
                    } else {
                        &sa[3]
                    };
                    return Ok(Step::Visit(beta(x, &args)));
                }
            }
            // PSum redexes.
            if is_const_of(&f, P_SUM_CASES_ON.get()) && 6 <= args.len() {
                let (scrut, k1, k2, extra) = (&args[3], &args[4], &args[5], &args[6..]);
                if is_app_of_arity(scrut, P_SUM_INL.get(), 3) {
                    let a = crate::data::vocab::expr::app_arg_bang(scrut);
                    return Ok(Step::Visit(beta(&beta(k1, &[a]), extra)));
                }
                if is_app_of_arity(scrut, P_SUM_INR.get(), 3) {
                    let a = crate::data::vocab::expr::app_arg_bang(scrut);
                    return Ok(Step::Visit(beta(&beta(k2, &[a]), extra)));
                }
            }
            // `_unary` redexes.
            if is_const_of(&f, &decl_name_non_rec) && args.len() >= num_fixed + 1 {
                let xs = &args[..num_fixed];
                let packed_arg = args[num_fixed].clone();
                let extra_args = &args[num_fixed + 1..];
                let Some(r) =
                    crate::meta::args_packer::exports::unpack(&packer, packed_arg.clone())
                        .get()
                        .cloned()
                else {
                    return throw(m, m!("Unexpected packedArg:", indent_expr(&packed_arg)));
                };
                let fun_idx = crate::tactic::calls::nat_to_usize(r.fst());
                let ys = r.snd().clone();
                let perm = fpp
                    .perms()
                    .get(fun_idx)
                    .cloned()
                    .unwrap_or_else(LArray::new);
                let args2 = crate::meta::fixed_params::perm_build_args_as(perm, &larray(xs), ys);
                let us = match f.view() {
                    ExprView::Const { us, .. } => us.clone(),
                    _ => List::nil(),
                };
                let c = Expr::r#const(
                    decl_names
                        .get(fun_idx)
                        .cloned()
                        .unwrap_or_else(crate::tactic_meta::ext::anonymous),
                    us,
                );
                let e2 = args2.iter().fold(c, |a, x| Expr::app(a, x.clone()));
                let e2 = extra_args.iter().fold(e2, |a, x| Expr::app(a, x.clone()));
                return Ok(Step::Continue(Some(e2)));
            }
            Ok(Step::Continue(Some(e.clone())))
        },
        false,
        true,
    )?;
    crate::tactic::calls::mk_expected_type_hint(m, value.clone(), clean_type)
}

/// `unpackMutualInduction unfolding eqnInfo`: `foo._unary.induct` (a `PSigma`/`PSum` motive)
/// unpacked into an n-ary and possibly joint induction principle.
pub fn unpack_mutual_induction(
    m: &mut MetaM<'_>,
    unfolding: bool,
    eqn_info: &WfEqnInfo,
) -> MetaResult<Name> {
    use lean_types::lean::elab::pre_definition::wf::eqns::EqnInfoApi;
    let decl_names = eqn_info.decl_names();
    let first = decl_names
        .get(0)
        .cloned()
        .unwrap_or_else(crate::tactic_meta::ext::anonymous);
    let induct_name = if decl_names.len() > 1 {
        crate::tactic::meta::tactic::fun_ind_info::exports::get_mutual_induct_name(
            first.clone(),
            unfolding,
        )
    } else {
        // Without mutual recursion, `foo.induct` directly.
        crate::tactic::meta::tactic::fun_ind_info::exports::get_fun_induct_name(
            first.clone(),
            unfolding,
        )
    };
    let (ei, i) = (eqn_info.clone(), induct_name.clone());
    realize_const(m, &first, &induct_name, move |m| {
        unpack_mutual_induction_do_realize(m, unfolding, &ei, &i)
    })?;
    Ok(induct_name)
}

fn unpack_mutual_induction_do_realize(
    m: &mut MetaM<'_>,
    unfolding: bool,
    eqn_info: &WfEqnInfo,
    induct_name: &Name,
) -> MetaResult<()> {
    use lean_types::lean::elab::pre_definition::wf::eqns::EqnInfoApi;
    let unary_induct_name = derive_unary_induction(m, unfolding, eqn_info.decl_name_non_rec())?;
    let msg = m!(
        "Cannot unpack functional cases principle ",
        of_const_name(&unary_induct_name),
        " (please report this issue)"
    );
    prepend_error(m, msg, |m| {
        let ci = get_const_info(m, &unary_induct_name)?;
        let us = crate::data::vocab::declaration::level_params(&ci);
        let ci_name = crate::data::vocab::declaration::ci_name(&ci);
        let ci_type = crate::data::vocab::declaration::ci_type(&ci);
        let value0 = mk_const_level_params(&ci_name, &us);
        let uin = unary_induct_name.clone();
        let motive_pos = forall_telescope(m, ci_type.clone(), |m, xs, concl| {
            let motive = concl.get_app_fn().clone();
            let targets = concl.get_app_args();
            let n_targets = if unfolding { 2 } else { 1 };
            let ok = matches!(motive.view(), ExprView::Fvar { .. })
                && targets.len() == n_targets
                && targets
                    .first()
                    .is_some_and(|t| matches!(t.view(), ExprView::Fvar { .. }));
            if !ok {
                return throw(
                    m,
                    m!(
                        "conclusion `",
                        &concl,
                        "` does not look like a packed motive application"
                    ),
                );
            }
            let packed_target = &targets[0];
            let last = xs
                .last()
                .cloned()
                .unwrap_or_else(crate::tactic::calls::default_expr);
            if !crate::tactic::calls::expr_eqv(&last, packed_target) {
                return throw(m, m!("packed target not last argument to `", &uin, "`"));
            }
            let Some(pos) = xs
                .iter()
                .position(|x| crate::tactic::calls::expr_eqv(x, &motive))
            else {
                return throw(
                    m,
                    m!("could not find motive `", &motive, "` in ", msg_exprs(xs)),
                );
            };
            Ok(pos)
        })?;
        let ei = eqn_info.clone();
        let value = forall_bounded_telescope(m, ci_type, Some(motive_pos), |m, params, ty| {
            let value = params
                .iter()
                .fold(value0.clone(), |a, x| Expr::app(a, x.clone()));
            let params = params.to_vec();
            let ei2 = ei.clone();
            let k = meta_closure(3, move |m, mut args| {
                let ty = Expr::from_obj(args.pop().expect("three arguments"));
                let value = Expr::from_obj(args.pop().expect("three arguments"));
                let motives = LArray::<Expr>::from_obj(args.pop().expect("three arguments"));
                let motives: Vec<Expr> = motives.iter().cloned().collect();
                // Bring the rest into scope.
                forall_telescope(m, ty, |m, xs, _concl| {
                    let alts = &xs[..xs.len().saturating_sub(1)];
                    let value = alts.iter().fold(value, |a, x| Expr::app(a, x.clone()));
                    let value =
                        crate::meta::args_packer::exports::curry(m, ei2.args_packer(), value)?;
                    let value = mk_lambda_fvars(m, alts, value)?;
                    let value = mk_lambda_fvars(m, &motives, value)?;
                    let value = mk_lambda_fvars(m, &params, value)?;
                    clean_packed_args(m, &ei2, &value)
                })
                .map(Value::into_obj)
            });
            crate::meta::args_packer::exports::curry_param(
                m,
                ei.args_packer().clone(),
                value,
                ty,
                k,
            )
            .map(Expr::from_obj)
        })?;
        let ty = m.infer_type(value.clone())?;
        let ty = crate::meta::injective::exports::elim_opt_param(m.inner_mut(), ty)?;
        let ty = crate::tactic::calls::let_to_have(m, ty)?;
        add_thm_decl(m, induct_name, us.clone(), ty, value)?;
        if crate::meta::args_packer::exports::num_funcs(eqn_info.args_packer()).to_small()
            == Some(1)
        {
            let first = eqn_info
                .decl_names()
                .get(0)
                .cloned()
                .unwrap_or_else(crate::tactic_meta::ext::anonymous);
            set_nary_fun_ind_info(
                m,
                unfolding,
                eqn_info.fixed_param_perms(),
                &first,
                &unary_induct_name,
            )?;
        }
        Ok(())
    })
}

/// `withLetDecls name ts es k`: `name` (or `name_1`, `name_2`, ...) let-bound to each `es[i] : ts[i]`.
pub fn with_let_decls<R>(
    m: &mut MetaM<'_>,
    name: &Name,
    ts: &[Expr],
    es: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>, &[Expr]) -> MetaResult<R>,
) -> MetaResult<R> {
    if es.len() != ts.len() {
        let _: MetaResult<()> = panic_at(
            m,
            "withLetDecls",
            1086,
            2,
            "assertion violation: es.size = ts.size\n  ",
        );
    }
    fn go<R>(
        m: &mut MetaM<'_>,
        name: &Name,
        ts: &[Expr],
        es: &[Expr],
        i: usize,
        acc: &mut Vec<Expr>,
        k: impl FnOnce(&mut MetaM<'_>, &[Expr]) -> MetaResult<R>,
    ) -> MetaResult<R> {
        if i < es.len() {
            let n = if es.len() == 1 {
                name.clone()
            } else {
                crate::tactic::calls::name_append_index_after(name, i + 1)
            };
            let t = ts
                .get(i)
                .cloned()
                .unwrap_or_else(crate::tactic::calls::default_expr);
            m.with_let_decl(n, t, es[i].clone(), false, 0, |m, x| {
                acc.push(x);
                go(m, name, ts, es, i + 1, acc, k)
            })
        } else {
            k(m, acc)
        }
    }
    go(m, name, ts, es, 0, &mut Vec::new(), k)
}

/// `Structural.Positions.groupAndSort (·.indIdx) xs ys`.
fn positions_group_and_sort(m: &mut MetaM<'_>, xs: &[RecArgInfo], ys: &[usize]) -> Vec<Vec<usize>> {
    let positions: Vec<Vec<usize>> = ys
        .iter()
        .map(|&y| {
            (0..xs.len())
                .filter(|&i| crate::tactic::calls::nat_to_usize(xs[i].ind_idx()) == y)
                .collect()
        })
        .collect();
    let mut flat: Vec<usize> = positions.iter().flatten().copied().collect();
    flat.sort();
    if flat != (0..xs.len()).collect::<Vec<_>>() {
        let _ = slean_init::core_data::init::prelude::panic(
            &lean_types::init::prelude::Inhabited::mk(Obj::boxed(0)),
            lean_obj::LString::new(
                "PANIC at Lean.Elab.Structural.Positions.groupAndSort Lean.Elab.PreDefinition.Structural.Basic:63:2: assertion violation: Array.range xs.size == positions.flatten.qsort Nat.blt\n  ",
            ),
        );
        let _ = m;
    }
    positions
}

/// `positions.mapMwith PProdN.packLambdas ys xs`.
fn positions_map_m_with_pack_lambdas(
    m: &mut MetaM<'_>,
    positions: &[Vec<usize>],
    ys: &[Expr],
    xs: &[Expr],
) -> MetaResult<Vec<Expr>> {
    ys.iter()
        .zip(positions.iter())
        .map(|(y, poss)| {
            let es: Vec<Expr> = poss
                .iter()
                .map(|&i| {
                    xs.get(i)
                        .cloned()
                        .unwrap_or_else(crate::tactic::calls::default_expr)
                })
                .collect();
            crate::meta::prod_n::exports::pack_lambdas(m, y.clone(), LArray::from_vec(es))
        })
        .collect()
}

/// `FixedParamPerm.forallTelescope perm type k` (the compiled `forallTelescopeImpl`), `k` a Rust
/// function whose result is handed back through a cell.
fn fixed_param_perm_forall_telescope<R: 'static>(
    m: &mut MetaM<'_>,
    perm: &LArray<LOption<Nat>>,
    ty: &Expr,
    k: impl Fn(&mut MetaM<'_>, Vec<Expr>) -> MetaResult<R> + 'static,
) -> MetaResult<R> {
    let cell: Rc<std::cell::RefCell<Option<R>>> = Rc::new(std::cell::RefCell::new(None));
    let c2 = cell.clone();
    let clo = meta_closure(1, move |m, mut args| {
        let xs = LArray::<Expr>::from_obj(args.pop().expect("one argument"));
        let r = k(m, xs.iter().cloned().collect())?;
        *c2.borrow_mut() = Some(r);
        Ok(Obj::boxed(0))
    });
    let _: Obj = crate::elab::pre_definition::fixed_params::perm_forall_telescope_impl(
        m,
        perm.clone(),
        ty.clone(),
        clo,
    )?;
    let r = cell
        .borrow_mut()
        .take()
        .expect("the telescope ran its continuation");
    Ok(r)
}

/// `deriveInductionStructural unfolding names fixedParamPerms`: `foo.mutual_induct` (or
/// `foo.induct` for a single function) for a structurally recursive group.
pub fn derive_induction_structural(
    m: &mut MetaM<'_>,
    unfolding: bool,
    names: &[Name],
    fixed_param_perms: &FixedParamPerms,
) -> MetaResult<Name> {
    let first = names
        .first()
        .cloned()
        .unwrap_or_else(crate::tactic_meta::ext::anonymous);
    let induct_name = if names.len() == 1 {
        crate::tactic::meta::tactic::fun_ind_info::exports::get_fun_induct_name(
            first.clone(),
            unfolding,
        )
    } else {
        crate::tactic::meta::tactic::fun_ind_info::exports::get_mutual_induct_name(
            first.clone(),
            unfolding,
        )
    };
    let (ns, fpp, i) = (
        names.to_vec(),
        fixed_param_perms.clone(),
        induct_name.clone(),
    );
    realize_const(m, &first, &induct_name, move |m| {
        derive_induction_structural_do_realize(m, unfolding, &ns, &fpp, &i)
    })?;
    Ok(induct_name)
}

fn derive_induction_structural_do_realize(
    m: &mut MetaM<'_>,
    unfolding: bool,
    names: &[Name],
    fixed_param_perms: &FixedParamPerms,
    induct_name: &Name,
) -> MetaResult<()> {
    let infos = names
        .iter()
        .map(|n| get_const_info_defn(m, n))
        .collect::<MetaResult<Vec<DefinitionVal>>>()?;
    if infos.is_empty() {
        let _: MetaResult<()> = panic_at(
            m,
            "deriveInductionStructural.doRealize",
            1111,
            2,
            "assertion violation: infos.size > 0\n  ",
        );
    }
    let perms: Vec<LArray<LOption<Nat>>> = fixed_param_perms.perms().iter().cloned().collect();
    let perm0 = perms.first().cloned().unwrap_or_else(LArray::new);
    let info0 = infos[0].clone();
    let (infos2, perms2, names2) = (infos.clone(), perms.clone(), names.to_vec());
    let (e2, param_mask, _motive_arities) = fixed_param_perm_forall_telescope(
        m,
        &perm0,
        &info0.to_constant_val().r#type().clone(),
        move |m, xs| derive_induction_structural_body(m, unfolding, &names2, &infos2, &perms2, &xs),
    )?;
    let e_typ = m.infer_type(e2.clone())?;
    let e_typ = elim_type_annotations(m.inner_mut(), &e_typ)?;
    let e_typ = crate::tactic::calls::let_to_have(m, e_typ)?;
    let (us_mask, us) = used_level_params(info0.to_constant_val().level_params(), &e_typ);
    add_thm_decl(m, induct_name, us, e_typ, e2)?;
    if names.len() == 1 {
        let mut params = Vec::new();
        for p in perm0.iter() {
            match p.get() {
                Some(idx) => {
                    let idx = crate::tactic::calls::nat_to_usize(idx);
                    if param_mask.get(idx).copied().unwrap_or(false) {
                        params.push(FunIndParamKind::Param);
                    } else {
                        params.push(FunIndParamKind::Dropped);
                    }
                }
                None => params.push(FunIndParamKind::Target),
            }
        }
        set_fun_ind_info(m, &names[0], induct_name, &us_mask, &params)?;
    }
    Ok(())
}

/// The body of `deriveInductionStructural.doRealize` under the fixed parameters `xs`.
fn derive_induction_structural_body(
    m: &mut MetaM<'_>,
    unfolding: bool,
    names: &[Name],
    infos: &[DefinitionVal],
    perms: &[LArray<LOption<Nat>>],
    xs: &[Expr],
) -> MetaResult<(Expr, Vec<bool>, Vec<usize>)> {
    use lean_types::lean::elab::pre_definition::structural::eqns::EqnInfoApi as _;
    let perm = |i: usize| perms.get(i).cloned().unwrap_or_else(LArray::new);
    let info0 = &infos[0];
    let info0_name = info0.to_constant_val().name().clone();
    // The body of an arbitrary of the functions (they are the same up to the final projections).
    let body = crate::elab::pre_definition::fixed_params::perm_instantiate_lambda(
        m,
        perm(0),
        info0.value().clone(),
        larray(xs),
    )?;
    let body = crate::data::vocab::expr3::eta(body);
    lambda_telescope(m, body, |m, ys, body| {
        // The body is (brecOn …).2.2.1 extra1 extra2 etc; the projection is ignored here.
        let f2 = body.get_app_fn().clone();
        let body2 = crate::meta::prod_n::exports::strip_projs(&f2);
        let f = body2.get_app_fn().clone();
        let mut args = body2.get_app_args();
        args.extend(body.get_app_args());
        let body = crate::meta::prod_n::exports::strip_projs(&body);
        let ExprView::Const {
            decl_name: brec_on_name,
            us,
        } = f.view()
        else {
            let v = info0.value().clone();
            return throw(
                m,
                m!(
                    &info0_name,
                    ": unexpected body:",
                    indent_expr(&v),
                    "\ninstantiated to",
                    indent_expr(&body)
                ),
            );
        };
        let (brec_on_name, us) = (brec_on_name.clone(), us.clone());
        if !crate::core::aux_recursor::is_b_rec_on_recursor(m.env(), brec_on_name.clone()) {
            return throw(
                m,
                m!(
                    &info0_name,
                    ": expected .brecOn application, found:",
                    indent_expr(&body)
                ),
            );
        }
        let ind_name = match brec_on_name.view() {
            lean_types::init::prelude::NameView::Str { pre, .. } => pre.clone(),
            _ => {
                return panic_at(
                    m,
                    "deriveInductionStructural.doRealize",
                    1133,
                    41,
                    "unreachable code has been reached",
                );
            }
        };
        let ind_info = get_const_info_induct(m, &ind_name)?;
        // A `.brecOn` application: the length of the fixed prefix, from the `.rec`'s info (`.brecOn`
        // has a similar structure).
        let rec_info = get_const_info_rec(
            m,
            &crate::data::vocab::declaration::mk_rec_name(ind_name.clone()),
        )?;
        let np = crate::tactic::calls::nat_to_usize(rec_info.num_params());
        let nm = crate::tactic::calls::nat_to_usize(rec_info.num_motives());
        let ni = crate::tactic::calls::nat_to_usize(rec_info.num_indices());
        if args.len() < np + nm + ni + 1 + nm {
            return throw(
                m,
                m!("insufficient arguments to .brecOn:", indent_expr(&body)),
            );
        }
        let brec_on_args = args[..np].to_vec();
        let brec_on_targets = args[np + nm..np + nm + ni + 1].to_vec();
        let brec_on_minors = args[np + nm + ni + 1..np + nm + ni + 1 + nm].to_vec();
        let brec_on_extras = args[np + nm + ni + 1 + nm..].to_vec();
        if !brec_on_targets
            .iter()
            .all(|t| matches!(t.view(), ExprView::Fvar { .. }))
        {
            return throw(
                m,
                m!(
                    "the indices and major argument of the brecOn application are not variables:",
                    indent_expr(&body)
                ),
            );
        }
        if !brec_on_extras
            .iter()
            .all(|t| matches!(t.view(), ExprView::Fvar { .. }))
        {
            return throw(
                m,
                m!(
                    "the extra arguments to the brecOn application are not variables:",
                    indent_expr(&body)
                ),
            );
        }
        let ind_levels = match us.iter().next() {
            Some(_) => List::from_vec(us.iter().skip(1).cloned().collect()),
            None => {
                return throw(
                    m,
                    m!(
                        "Too few universe parameters in .brecOn application:",
                        indent_expr(&body)
                    ),
                );
            }
        };
        let group = IndGroupInst::mk(
            crate::elab::pre_definition::structural::ind_group_info::of_inductive_val(
                ind_info.clone(),
            ),
            ind_levels.clone(),
            larray(&brec_on_args),
        );
        // The number of indices of each type former, the auxiliary ones included, read off the
        // motive types of the recursor.
        let num_type_former_targetss = {
            let aux = Expr::r#const(
                rec_info.to_constant_val().name().clone(),
                List::cons(Level::zero(), group.levels().clone()),
            );
            let aux = group
                .params()
                .iter()
                .fold(aux, |a, x| Expr::app(a, x.clone()));
            let motives =
                crate::meta::infer_type::exports::infer_argument_types_n(m, Nat::small(nm), aux)?;
            motives
                .iter()
                .map(|motive| {
                    m.forall_telescope_reducing(motive.clone(), false, false, |_, xs, _| {
                        Ok(xs.len())
                    })
                })
                .collect::<MetaResult<Vec<usize>>>()?
        };
        // The recArgInfos, recreated.
        let mut rec_arg_infos: Vec<RecArgInfo> = Vec::new();
        for (fun_idx, info) in infos.iter().enumerate() {
            let info_name = info.to_constant_val().name().clone();
            let found = map_decl_find(
                crate::lean_globals::lean::elab::pre_definition::structural::eqns::INST_INHABITED_EQN_INFO
                    .get()
                    .clone(),
                crate::lean_globals::lean::elab::pre_definition::structural::eqns::EQN_INFO_EXT.get(),
                m.env(),
                &info_name,
            );
            let Some(eqn_info): Option<StructuralEqnInfo> = found else {
                return throw(m, m!("`", &info_name, "` missing eqnInfo"));
            };
            let value = crate::elab::pre_definition::fixed_params::perm_instantiate_lambda(
                m,
                perm(fun_idx),
                info.value().clone(),
                larray(xs),
            )?;
            let p = perm(fun_idx);
            let rec_arg_info2 = lambda_telescope(m, value.clone(), |m, ys, _| {
                let args = crate::meta::fixed_params::perm_build_args_as(
                    p.clone(),
                    &larray(xs),
                    larray(ys),
                );
                crate::elab::pre_definition::structural::find_rec_arg::get_rec_arg_info(
                    m,
                    info_name.clone(),
                    p.clone(),
                    &args,
                    eqn_info.rec_arg_pos().clone(),
                )
            })?;
            let r = crate::elab::pre_definition::structural::find_rec_arg::args_in_group(
                m,
                group.clone(),
                larray(xs),
                value,
                &LArray::from_vec(vec![rec_arg_info2]),
            )?;
            if r.len() != 1 {
                return throw(m, m!("Structural.argsInGroup did not return a recArgInfo"));
            }
            rec_arg_infos.push(r.get(0).cloned().expect("one recArgInfo"));
        }
        let num_type_formers = crate::tactic::calls::nat_to_usize(
            &crate::data::vocab::declaration::num_type_formers(&ind_info),
        );
        let positions = positions_group_and_sort(
            m,
            &rec_arg_infos,
            &(0..num_type_formers).collect::<Vec<_>>(),
        );
        // The types of the motive arguments (brecOn argument order).
        let brec0 = crate::elab::pre_definition::structural::ind_group_info::ind_group_inst_brec_on(
            &group,
            Level::zero(),
            &Nat::small(0),
        );
        let brec_motive_types: Vec<Expr> =
            crate::meta::infer_type::exports::infer_argument_types_n(
                m,
                Nat::small(nm),
                brec0.clone(),
            )?
            .iter()
            .cloned()
            .collect();
        let bmt = brec_motive_types.clone();
        trace(m, TRACE_FUN_IND.get(), || {
            m!("brecMotiveTypes: ", msg_exprs(&bmt))
        })?;
        if brec_motive_types.len() != positions.len() {
            let _: MetaResult<()> = panic_at(
                m,
                "deriveInductionStructural.doRealize",
                1182,
                6,
                "assertion violation: brecMotiveTypes.size = positions.size\n\n      ",
            );
        }
        // The varying parameters removed from the context.
        let ys_ids: Vec<FVarId> = ys.iter().map(fvar_id_bang).collect();
        with_erased_fvars(m, &ys_ids, |m| {
            // The types of the induction motives (natural argument order) of each function.
            let mut motive_types = Vec::new();
            for (fun_idx, info) in infos.iter().enumerate() {
                let fun_type = crate::elab::pre_definition::fixed_params::perm_instantiate_forall(
                    m,
                    perm(fun_idx),
                    info.to_constant_val().r#type().clone(),
                    larray(xs),
                )?;
                let n = perm(fun_idx).len().saturating_sub(xs.len());
                let mt = forall_bounded_telescope(m, fun_type, Some(n), |m, ys, r_type| {
                    let sort0 = Expr::sort(Level::zero());
                    if unfolding {
                        with_local_decl_d(m, N_R.get().clone(), r_type, |m, r| {
                            let mut ys = ys.to_vec();
                            ys.push(r);
                            mk_forall_fvars(m, &ys, sort0)
                        })
                    } else {
                        mk_forall_fvars(m, ys, sort0)
                    }
                })?;
                motive_types.push(mt);
            }
            let mts = motive_types.clone();
            trace(m, TRACE_FUN_IND.get(), || {
                m!("motiveTypes: ", msg_exprs(&mts))
            })?;
            let motive_arities = motive_types
                .iter()
                .map(|mt| forall_telescope(m, mt.clone(), |_, ys, _| Ok(ys.len())))
                .collect::<MetaResult<Vec<usize>>>()?;
            let motive_names: Vec<Name> = (0..infos.len())
                .map(|i| {
                    if infos.len() == 1 {
                        N_MOTIVE.get().clone()
                    } else {
                        crate::sym::names::make(&format!("motive_{}", i + 1))
                    }
                })
                .collect();
            let decls: Vec<(Name, Expr)> = motive_names
                .into_iter()
                .zip(motive_types.iter().cloned())
                .collect();
            with_local_decls_dnd(m, &decls, |m, motives| {
                // The `isRecCall` recognizing recursive calls.
                let (mv, ar, ifs, pm, xv) = (
                    motives.to_vec(),
                    motive_arities.clone(),
                    infos.to_vec(),
                    perms.to_vec(),
                    xs.to_vec(),
                );
                let is_rec_call: IsRecCall = Rc::new(move |e: &Expr| {
                    let f = e.get_app_fn();
                    let fun_idx = mv
                        .iter()
                        .position(|x| crate::tactic::calls::expr_eqv(x, f))?;
                    if e.get_app_num_args() != ar.get(fun_idx).copied().unwrap_or(0) {
                        return None;
                    }
                    let info = ifs.get(fun_idx)?;
                    let mut args = e.get_app_args();
                    if unfolding {
                        args.pop();
                    }
                    let p = pm.get(fun_idx).cloned().unwrap_or_else(LArray::new);
                    let args = crate::meta::fixed_params::perm_build_args_as(
                        p,
                        &larray(&xv),
                        LArray::from_vec(args),
                    );
                    let c = mk_const_level_params(
                        info.to_constant_val().name(),
                        info.to_constant_val().level_params(),
                    );
                    Some(args.iter().fold(c, |a, x| Expr::app(a, x.clone())))
                });
                // The motives with their parameters reordered (indices and major first), and the
                // result instantiated when unfolding.
                let mut brec_motives = Vec::new();
                for (fun_idx, ((motive, rec_arg_info), info)) in motives
                    .iter()
                    .zip(rec_arg_infos.iter())
                    .zip(infos.iter())
                    .enumerate()
                {
                    let mt = m.infer_type(motive.clone())?;
                    let bm = forall_telescope(m, mt, |m, ys, _| {
                        let ys: Vec<Expr> = if unfolding {
                            ys[..ys.len().saturating_sub(1)].to_vec()
                        } else {
                            ys.to_vec()
                        };
                        let r = crate::sym::elab::pre_definition::structural::rec_arg_info::entry_pick_indices_major(
                            rec_arg_info.clone(),
                            larray(&ys),
                        );
                        let (indices_major, rest): (Vec<Expr>, Vec<Expr>) = (
                            r.fst().iter().cloned().collect(),
                            r.snd().iter().cloned().collect(),
                        );
                        let motive_arg = ys
                            .iter()
                            .fold(motive.clone(), |a, x| Expr::app(a, x.clone()));
                        let motive_arg = if unfolding {
                            let args = crate::meta::fixed_params::perm_build_args_as(
                                perm(fun_idx),
                                &larray(xs),
                                larray(&ys),
                            );
                            let c = mk_const_level_params(
                                info.to_constant_val().name(),
                                info.to_constant_val().level_params(),
                            );
                            let fn_call = args.iter().fold(c, |a, x| Expr::app(a, x.clone()));
                            Expr::app(motive_arg, fn_call)
                        } else {
                            motive_arg
                        };
                        let inner = mk_forall_fvars(m, &rest, motive_arg)?;
                        mk_lambda_fvars(m, &indices_major, inner)
                    })?;
                    brec_motives.push(bm);
                }
                // Packed according to the `positions` assignment.
                let packed_motives = positions_map_m_with_pack_lambdas(
                    m,
                    &positions,
                    &brec_motive_types,
                    &brec_motives,
                )?;
                let pms = packed_motives.clone();
                trace(m, TRACE_FUN_IND.get(), || {
                    m!("packedMotives: ", msg_exprs(&pms))
                })?;
                // The expected types of the minor arguments.
                let app = packed_motives
                    .iter()
                    .chain(brec_on_targets.iter())
                    .fold(brec0.clone(), |a, x| Expr::app(a, x.clone()));
                let minor_types: Vec<Expr> =
                    crate::meta::infer_type::exports::infer_argument_types_n(
                        m,
                        Nat::small(nm),
                        app,
                    )?
                    .iter()
                    .cloned()
                    .collect();
                let mts = minor_types.clone();
                trace(m, TRACE_FUN_IND.get(), || {
                    m!("minorTypes: ", msg_exprs(&mts))
                })?;
                // ... to transform them.
                let (minors2, mvars) = m2_run(m, |m, st| {
                    let mut minors2 = Vec::new();
                    for ((brec_on_minor, goal), num_targets) in brec_on_minors
                        .iter()
                        .zip(minor_types.iter())
                        .zip(num_type_former_targetss.iter())
                    {
                        let num_targets = *num_targets;
                        let minor2 = forall_telescope(m, goal.clone(), |m, xs2, goal| {
                            m2_branch(m, st, |m, st| {
                                if xs2.len() < num_targets {
                                    return throw(
                                        m,
                                        m!(
                                            ".brecOn argument has too few parameters, expected at least ",
                                            num_targets,
                                            ": ",
                                            msg_exprs(xs2)
                                        ),
                                    );
                                }
                                let targets = &xs2[..num_targets];
                                let gen_ih = xs2
                                    .get(num_targets)
                                    .cloned()
                                    .unwrap_or_else(crate::tactic::calls::default_expr);
                                let extra_params = if num_targets < xs2.len() {
                                    &xs2[num_targets + 1..]
                                } else {
                                    &[][..]
                                };
                                // Open the body with the same argument.
                                let body = crate::meta::basic_misc::exports::instantiate_lambda(
                                    m,
                                    brec_on_minor.clone(),
                                    &larray(targets),
                                )?;
                                lambda_telescope1(m, &body, |m, old_ih, body| {
                                    let (o, g) = (Expr::fvar(old_ih.clone()), gen_ih.clone());
                                    trace(m, TRACE_FUN_IND.get(), || {
                                        m!("replacing ", &o, " with ", &g)
                                    })?;
                                    let body =
                                        crate::meta::basic_misc::exports::instantiate_lambda(
                                            m,
                                            body,
                                            &larray(extra_params),
                                        )?;
                                    let gen_ih_id = fvar_id_bang(&gen_ih);
                                    let body2 = with_rewritten_motive(
                                        m,
                                        st,
                                        &goal,
                                        &|m, g| {
                                            in_prod_lambda_last_arg(
                                                m,
                                                &|m, e| rw_fun(m, names, e),
                                                g,
                                            )
                                        },
                                        |m, st, goal2| {
                                            build_induction_body(
                                                m,
                                                st,
                                                &[old_ih.clone(), gen_ih_id.clone()],
                                                &[],
                                                &goal2,
                                                &old_ih,
                                                &gen_ih_id,
                                                &is_rec_call,
                                                &body,
                                            )
                                        },
                                    )?;
                                    if contains_fvar(&body2, &old_ih) {
                                        let o = Expr::fvar(old_ih.clone());
                                        return throw(
                                            m,
                                            m!(
                                                "Did not fully eliminate `",
                                                &o,
                                                "` from induction principle body:",
                                                indent_expr(&body)
                                            ),
                                        );
                                    }
                                    let mut tg = targets.to_vec();
                                    tg.push(gen_ih.clone());
                                    let inner = mk_lambda_fvars(m, extra_params, body2)?;
                                    mk_lambda_fvars(m, &tg, inner)
                                })
                            })
                        })?;
                        minors2.push(minor2);
                    }
                    Ok(minors2)
                })?;
                let ms = minors2.clone();
                trace(m, TRACE_FUN_IND.get(), || {
                    m!("processed minors: ", msg_exprs(&ms))
                })?;
                // The mutual_induct theorem, with the transformed minors let-bound (no duplication of
                // possibly large terms under mutual induction).
                let e2 = with_let_decls(m, N_MINOR.get(), &minor_types, &minors2, |m, minors3| {
                    let mut brec_on_apps = Vec::new();
                    for (idx, (info, rec_arg_info)) in
                        infos.iter().zip(rec_arg_infos.iter()).enumerate()
                    {
                        // The `ys` from the type (the user's variable names), the value's arity.
                        let v = crate::elab::pre_definition::fixed_params::perm_instantiate_lambda(
                            m,
                            perm(idx),
                            info.value().clone(),
                            larray(xs),
                        )?;
                        let arity = lambda_telescope(m, v, |_, ys, _| Ok(ys.len()))?;
                        let t = crate::elab::pre_definition::fixed_params::perm_instantiate_forall(
                            m,
                            perm(idx),
                            info.to_constant_val().r#type().clone(),
                            larray(xs),
                        )?;
                        let e = forall_bounded_telescope(m, t, Some(arity), |m, ys, _| {
                            let r = crate::sym::elab::pre_definition::structural::rec_arg_info::entry_pick_indices_major(
                                rec_arg_info.clone(),
                                larray(ys),
                            );
                            let (indices_major, rest): (Vec<Expr>, Vec<Expr>) = (
                                r.fst().iter().cloned().collect(),
                                r.snd().iter().cloned().collect(),
                            );
                            // Where in the function packing we are.
                            let Some(ind_idx) = positions.iter().position(|p| p.contains(&idx))
                            else {
                                return panic_at(
                                    m,
                                    "deriveInductionStructural.doRealize",
                                    1278,
                                    73,
                                    "invalid positions",
                                );
                            };
                            let pos = &positions[ind_idx];
                            let Some(pack_idx) = pos.iter().position(|&i| i == idx) else {
                                return panic_at(
                                    m,
                                    "deriveInductionStructural.doRealize",
                                    1280,
                                    62,
                                    "invalid positions",
                                );
                            };
                            let e = crate::elab::pre_definition::structural::ind_group_info::ind_group_inst_brec_on(
                                &group,
                                Level::zero(),
                                &Nat::small(ind_idx),
                            );
                            let e = packed_motives
                                .iter()
                                .fold(e, |a, x| Expr::app(a, x.clone()));
                            let e = indices_major.iter().fold(e, |a, x| Expr::app(a, x.clone()));
                            let e = minors3.iter().fold(e, |a, x| Expr::app(a, x.clone()));
                            let e = crate::meta::prod_n::exports::proj_m(
                                m,
                                &Nat::small(pos.len()),
                                &Nat::small(pack_idx),
                                e,
                            )?;
                            let e = rest.iter().fold(e, |a, x| Expr::app(a, x.clone()));
                            let e = mk_lambda_fvars(m, ys, e)?;
                            let (n, e1) = (info.to_constant_val().name().clone(), e.clone());
                            trace(m, TRACE_FUN_IND.get(), || {
                                m!("assembled call for ", &n, ": ", &e1)
                            })?;
                            Ok(e)
                        })?;
                        brec_on_apps.push(e);
                    }
                    let packed = crate::meta::prod_n::exports::mk(
                        m,
                        Level::zero(),
                        LArray::from_vec(brec_on_apps),
                    )?;
                    mk_let_fvars(m, minors3, packed, true, true)
                })?;
                let last = motives
                    .last()
                    .cloned()
                    .unwrap_or_else(crate::tactic::calls::default_expr);
                let decl = m.get_fvar_decl(&fvar_id_bang(&last))?;
                let e2 = abstract_independent_mvars(m, &mvars, local_decl_index(&decl), &e2)?;
                let e2 = mk_lambda_fvars(m, motives, e2)?;
                // usedOnly-like masking of the fixed parameters (fewer avoidable parameters).
                let (param_mask, e2) = mk_lambda_fvars_masked(m, xs, &e2)?;
                let e2 = m.instantiate_mvars(e2);
                let e3 = e2.clone();
                trace(m, TRACE_FUN_IND.get(), || {
                    m!(
                        "complete body of mutual induction principle:",
                        indent_expr(&e3)
                    )
                })?;
                Ok((e2, param_mask, motive_arities.clone()))
            })
        })
    })
}

/// `ext.find? env declName` for a `MapDeclarationExtension` (its own async mode, exported level).
fn map_decl_find<T: Value>(
    inst: lean_types::init::prelude::Inhabited<T>,
    ext: &lean_types::lean::env_extension::MapDeclarationExtension<T>,
    env: lean_types::lean::environment::LeanEnvironment,
    n: &Name,
) -> Option<T> {
    use lean_types::lean::env_extension::MapDeclarationExtensionApi;
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    // `EnvExtension.find?` borrows its `Inhabited` instance from v4.37 (spec 036 FR4).
    crate::env::env_extension::map_find(
        &inst,
        ext,
        env,
        n.clone(),
        &mode,
        lean_types::lean::environment::OLeanLevel::from_repr(0),
    )
    .get()
    .cloned()
}

/// `refinedArguments e`: for `fun x y z => body`, the parameters that are scrutinees of a `match`
/// in tail position (with their reverse dependencies), the likely targets of a cases motive.
pub fn refined_arguments(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Vec<bool>> {
    let mask = lambda_telescope(m, e.clone(), |m, xs, body| {
        let mut mask = vec![false; xs.len()];
        refined_arguments_go(m, xs, &body, &mut mask)?;
        Ok(mask)
    })?;
    let mut mask = mask;
    let rev_deps = crate::elab::pre_definition::fixed_params::get_param_rev_deps(m, e.clone())?;
    if rev_deps.len() != mask.len() {
        let _: MetaResult<()> = panic_at(
            m,
            "refinedArguments",
            1347,
            2,
            "assertion violation: revDeps.size = mask.size\n  ",
        );
    }
    for i in 0..mask.len() {
        if mask[i] {
            if let Some(deps) = rev_deps.get(i) {
                for j in deps.iter() {
                    let j = crate::tactic::calls::nat_to_usize(j);
                    if j < mask.len() {
                        mask[j] = true;
                    }
                }
            }
        }
    }
    Ok(mask)
}

/// `refinedArguments.go xs e` (on open terms).
fn refined_arguments_go(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    e: &Expr,
    mask: &mut Vec<bool>,
) -> MetaResult<()> {
    let e = crate::data::vocab::expr::consume_mdata(e);
    match e.view() {
        // Not strictly tail position, but simpler and no difference in practice.
        ExprView::Lam { body, .. } => return refined_arguments_go(m, xs, body, mask),
        ExprView::LetE { body, .. } => return refined_arguments_go(m, xs, body, mask),
        _ => {}
    }
    let f = e.get_app_fn().clone();
    let args = e.get_app_args();
    if let ExprView::Const { decl_name, .. } = f.view() {
        let env = m.env();
        if let Some(info) = crate::meta::imports::get_matcher_info_q(&env, decl_name) {
            let d = crate::tactic::calls::nat_to_usize(
                &crate::meta_match::match_::matcher_info::exports::get_first_discr_pos(&info),
            );
            let a = crate::tactic::calls::nat_to_usize(
                &crate::meta_match::match_::matcher_info::exports::get_first_alt_pos(&info),
            );
            let ar = crate::tactic::calls::nat_to_usize(
                &crate::meta_match::match_::matcher_info::exports::arity(&info),
            );
            for scrut in slice(&args, d, a) {
                if let Some(i) = xs
                    .iter()
                    .position(|x| crate::tactic::calls::expr_eqv(x, scrut))
                {
                    mask[i] = true;
                }
            }
            for alt in slice(&args, a, ar) {
                refined_arguments_go(m, xs, alt, mask)?;
            }
        }
    }
    if is_const_of(&f, ITE.get()) || is_const_of(&f, DITE.get()) {
        for arg in slice(&args, 3, 5) {
            refined_arguments_go(m, xs, arg, mask)?;
        }
    }
    if is_const_of(&f, COND.get()) {
        for arg in slice(&args, 2, 4) {
            refined_arguments_go(m, xs, arg, mask)?;
        }
    }
    Ok(())
}

/// `args[a...b]` (clamped).
fn slice(args: &[Expr], a: usize, b: usize) -> &[Expr] {
    let b = b.min(args.len());
    let a = a.min(b);
    &args[a..b]
}

/// `Array.zipMasked mask xs ys`: `ys` where the mask is set, `xs` elsewhere.
fn zip_masked(m: &mut MetaM<'_>, mask: &[bool], xs: &[Expr], ys: &[Expr]) -> Vec<Expr> {
    let (mut i, mut j) = (0, 0);
    let mut zs = Vec::new();
    for &b in mask {
        if b {
            if j < ys.len() {
                zs.push(ys[j].clone());
                j += 1;
            } else {
                let _: MetaResult<()> = crate::meta::imports::panic_meta(
                    m,
                    "Lean.Array.zipMasked",
                    "Lean.Data.Array",
                    85,
                    8,
                    "zipMaskedArray: not enough elements in ys",
                );
            }
        } else if i < xs.len() {
            zs.push(xs[i].clone());
            i += 1;
        } else {
            let _: MetaResult<()> = crate::meta::imports::panic_meta(
                m,
                "Lean.Array.zipMasked",
                "Lean.Data.Array",
                91,
                8,
                "zipMaskedArray: not enough elements in xs",
            );
        }
    }
    zs
}

/// `deriveCases unfolding name`: the functional cases principle `foo.fun_cases`, which splits the
/// goal as `foo` does, without induction hypotheses; all refined parameters are targets.
pub fn derive_cases(m: &mut MetaM<'_>, unfolding: bool, name: &Name) -> MetaResult<()> {
    let cases_name = crate::tactic::meta::tactic::fun_ind_info::exports::get_fun_cases_name(
        name.clone(),
        unfolding,
    );
    let (n, cn) = (name.clone(), cases_name.clone());
    realize_const(m, name, &cases_name, move |m| {
        prepend_error(
            m,
            m!("Cannot derive functional cases principle (please report this issue)"),
            |m| derive_cases_do_realize(m, unfolding, &n, &cn),
        )
    })
}

fn derive_cases_do_realize(
    m: &mut MetaM<'_>,
    unfolding: bool,
    name: &Name,
    cases_name: &Name,
) -> MetaResult<()> {
    let info = get_const_info(m, name)?;
    let info_type = crate::data::vocab::declaration::ci_type(&info);
    let info_lps = crate::data::vocab::declaration::level_params(&info);
    let Some(unfold_eqn_name) =
        crate::meta::eqns::exports::get_unfold_eqn_for_q(m, name.clone(), true)?
            .get()
            .cloned()
    else {
        return throw(
            m,
            m!("`", name, "` has neither an unfold theorem nor a value"),
        );
    };
    let value = {
        let eq_info = get_const_info(m, &unfold_eqn_name)?;
        let ty = crate::data::vocab::declaration::ci_type(&eq_info);
        forall_telescope(m, ty, |m, xs, body| {
            let Some((_, _, rhs)) = crate::tactic::calls::eq_q(&body) else {
                return throw(
                    m,
                    m!(
                        "Type of `",
                        &unfold_eqn_name,
                        "` not an equality:",
                        crate::data::vocab::message_inline::inline_expr_trailing(
                            body.clone(),
                            Nat::small(30)
                        )
                    ),
                );
            };
            mk_lambda_fvars(m, xs, rhs)
        })?
    };
    let target_mask = refined_arguments(m, &value)?;
    let tm = target_mask.clone();
    trace(m, TRACE_FUN_IND.get(), || {
        m!(
            "targetMask: ",
            crate::core::rt::message::of_list(List::from_vec(
                tm.iter()
                    .map(|b| crate::core::rt::message::ToMessageData::to_message_data(b))
                    .collect()
            ))
        )
    })?;
    let (params_mask, e2) = lambda_telescope(m, value.clone(), |m, xs, _| {
        let params: Vec<Expr> = target_mask
            .iter()
            .zip(xs.iter())
            .filter(|(b, _)| !**b)
            .map(|(_, x)| x.clone())
            .collect();
        let targets: Vec<Expr> = target_mask
            .iter()
            .zip(xs.iter())
            .filter(|(b, _)| **b)
            .map(|(_, x)| x.clone())
            .collect();
        let sort0 = Expr::sort(Level::zero());
        let motive_type = if unfolding {
            let ty = crate::meta::basic_misc::exports::instantiate_forall(
                m,
                info_type.clone(),
                &larray(xs),
            )?;
            with_local_decl_d(m, N_R.get().clone(), ty, |m, r| {
                let mut ts = targets.clone();
                ts.push(r);
                mk_forall_fvars(m, &ts, sort0.clone())
            })?
        } else {
            mk_forall_fvars(m, &targets, sort0.clone())?
        };
        // The targets removed from the context, to be brought into scope after the motive (so that
        // the index passed to `abstractIndependentMVars` works).
        let target_ids: Vec<FVarId> = targets.iter().map(fvar_id_bang).collect();
        with_erased_fvars(m, &target_ids, |m| {
            with_local_decl_d(
                m,
                N_MOTIVE.get().clone(),
                motive_type.clone(),
                |m, motive| {
                    // The targets freshly into scope again.
                    forall_bounded_telescope(
                        m,
                        motive_type.clone(),
                        Some(targets.len()),
                        |m, targets, _| {
                            let (e2, mvars) = m2_run(m, |m, st| {
                                let args = zip_masked(m, &target_mask, &params, targets);
                                let body = beta(&value, &args);
                                let goal = targets
                                    .iter()
                                    .fold(motive.clone(), |a, x| Expr::app(a, x.clone()));
                                let goal = if unfolding {
                                    let c = mk_const_with_level_params(m, name)?;
                                    let call = args.iter().fold(c, |a, x| Expr::app(a, x.clone()));
                                    Expr::app(goal, call)
                                } else {
                                    goal
                                };
                                let names = [name.clone()];
                                with_rewritten_motive_arg(
                                    m,
                                    st,
                                    &goal,
                                    &|m, g| rw_fun(m, &names, g),
                                    |m, st, goal| {
                                        // An unused free variable as `oldIH` and `newIH`: it appears nowhere,
                                        // so `buildInductionBody` does the right thing.
                                        with_local_decl_d(
                                            m,
                                            N_FAKE_IH.get().clone(),
                                            UNIT.get().clone(),
                                            |m, fake_ih| {
                                                let is_rec_call: IsRecCall = Rc::new(|_| None);
                                                let f = fvar_id_bang(&fake_ih);
                                                build_induction_body(
                                                    m,
                                                    st,
                                                    std::slice::from_ref(&f),
                                                    &[],
                                                    &goal,
                                                    &f,
                                                    &f,
                                                    &is_rec_call,
                                                    &body,
                                                )
                                            },
                                        )
                                    },
                                )
                            })?;
                            let e2 = mk_lambda_fvars(m, targets, e2)?;
                            let decl = m.get_fvar_decl(&fvar_id_bang(&motive))?;
                            let e2 = abstract_independent_mvars(
                                m,
                                &mvars,
                                local_decl_index(&decl),
                                &e2,
                            )?;
                            let e2 = mk_lambda_fvars(m, std::slice::from_ref(&motive), e2)?;
                            mk_lambda_fvars_masked(m, &params, &e2)
                        },
                    )
                },
            )
        })
    })?;
    let e_typ = m.infer_type(e2.clone())?;
    let e_typ = elim_type_annotations(m.inner_mut(), &e_typ)?;
    let e_typ = crate::tactic::calls::let_to_have(m, e_typ)?;
    let (us_mask, us) = used_level_params(&info_lps, &e_typ);
    add_thm_decl(m, cases_name, us, e_typ, e2)?;
    // The parameter kinds from targetMask (length = arity) and paramsMask (length = params).
    let mut param_kinds = Vec::new();
    let mut j = 0usize;
    for &is_target in &target_mask {
        if is_target {
            param_kinds.push(FunIndParamKind::Target);
        } else {
            if j >= params_mask.len() {
                let _: MetaResult<()> = panic_at(
                    m,
                    "deriveCases",
                    1462,
                    8,
                    "assertion violation: j < paramsMask.size\n        ",
                );
            }
            if params_mask.get(j).copied().unwrap_or(false) {
                param_kinds.push(FunIndParamKind::Param);
            } else {
                param_kinds.push(FunIndParamKind::Dropped);
            }
            j += 1;
        }
    }
    set_fun_ind_info(m, name, cases_name, &us_mask, &param_kinds)
}

/// `deriveInduction unfolding name`: `foo.induct` for a recursive function.
pub fn derive_induction(m: &mut MetaM<'_>, unfolding: bool, name: &Name) -> MetaResult<()> {
    use lean_types::lean::elab::pre_definition::structural::eqns::EqnInfoApi as _;
    use lean_types::lean::elab::pre_definition::wf::eqns::EqnInfoApi as _;
    prepend_error(
        m,
        m!("Cannot derive functional induction principle (please report this issue)"),
        |m| {
            let wf = map_decl_find(
                crate::lean_globals::lean::elab::pre_definition::wf::eqns::INST_INHABITED_EQN_INFO
                    .get()
                    .clone(),
                crate::lean_globals::lean::elab::pre_definition::wf::eqns::EQN_INFO_EXT.get(),
                m.env(),
                name,
            );
            if let Some(eqn_info) = wf {
                let unary_induct_name =
                    derive_unary_induction(m, unfolding, eqn_info.decl_name_non_rec())?;
                let decl_names: Vec<Name> = eqn_info.decl_names().iter().cloned().collect();
                if decl_names.len() > 1 {
                    let (ei, ei2, un) = (
                        eqn_info.clone(),
                        eqn_info.clone(),
                        unary_induct_name.clone(),
                    );
                    project_mutual_induct(
                        m,
                        unfolding,
                        &decl_names,
                        Rc::new(move |m| unpack_mutual_induction(m, unfolding, &ei)),
                        // The FunIndInfo of the first induction principle, set in its realization.
                        Rc::new(move |m| {
                            if crate::meta::args_packer::exports::num_funcs(ei2.args_packer())
                                .to_small()
                                == Some(1)
                            {
                                let first = ei2
                                    .decl_names()
                                    .get(0)
                                    .cloned()
                                    .unwrap_or_else(crate::tactic_meta::ext::anonymous);
                                set_nary_fun_ind_info(
                                    m,
                                    unfolding,
                                    ei2.fixed_param_perms(),
                                    &first,
                                    &un,
                                )?;
                            }
                            Ok(())
                        }),
                    )
                } else {
                    // (`unpackMutualInduction` does `setNaryFunIndInfo` here.)
                    unpack_mutual_induction(m, unfolding, &eqn_info).map(|_| ())
                }
            } else if let Some(eqn_info) = map_decl_find(
                crate::lean_globals::lean::elab::pre_definition::structural::eqns::INST_INHABITED_EQN_INFO
                    .get()
                    .clone(),
                crate::lean_globals::lean::elab::pre_definition::structural::eqns::EQN_INFO_EXT.get(),
                m.env(),
                name,
            ) {
                let decl_names: Vec<Name> = eqn_info.decl_names().iter().cloned().collect();
                let fpp = eqn_info.fixed_param_perms().clone();
                if decl_names.len() > 1 {
                    let (dn, fp) = (decl_names.clone(), fpp.clone());
                    project_mutual_induct(
                        m,
                        unfolding,
                        &decl_names,
                        Rc::new(move |m| derive_induction_structural(m, unfolding, &dn, &fp)),
                        Rc::new(|_| Ok(())),
                    )
                } else {
                    derive_induction_structural(m, unfolding, &decl_names, &fpp).map(|_| ())
                }
            } else {
                throw(
                    m,
                    m!(
                        "constant `",
                        name,
                        "` is not structurally or well-founded recursive"
                    ),
                )
            }
        },
    )
}

/// `isFunInductName env name`: `foo.induct`, `foo.induct_unfolding`, `foo.mutual_induct`,
/// `foo.mutual_induct_unfolding` of a structurally or well-founded recursive `foo`.
pub fn is_fun_induct_name(
    env: &lean_types::lean::environment::LeanEnvironment,
    name: &Name,
) -> bool {
    use lean_types::lean::elab::pre_definition::structural::eqns::EqnInfoApi as _;
    use lean_types::lean::elab::pre_definition::wf::eqns::EqnInfoApi as _;
    let lean_types::init::prelude::NameView::Str { pre: p, str: s } = name.view() else {
        return false;
    };
    let wf = || {
        map_decl_find(
            crate::lean_globals::lean::elab::pre_definition::wf::eqns::INST_INHABITED_EQN_INFO
                .get()
                .clone(),
            crate::lean_globals::lean::elab::pre_definition::wf::eqns::EQN_INFO_EXT.get(),
            env.clone(),
            p,
        )
    };
    let structural = || {
        map_decl_find(
            crate::lean_globals::lean::elab::pre_definition::structural::eqns::INST_INHABITED_EQN_INFO
                .get()
                .clone(),
            crate::lean_globals::lean::elab::pre_definition::structural::eqns::EQN_INFO_EXT.get(),
            env.clone(),
            p,
        )
    };
    match s.as_str() {
        "induct" | "induct_unfolding" => {
            if !crate::env::environment::is_safe_definition(env.clone(), p.clone()) {
                return false;
            }
            if wf().is_some() {
                return true;
            }
            structural().is_some()
        }
        "mutual_induct" | "mutual_induct_unfolding" => {
            if !crate::env::environment::is_safe_definition(env.clone(), p.clone()) {
                return false;
            }
            if let Some(eqn_info) = wf() {
                let dn = eqn_info.decl_names();
                if dn.len() > 1 {
                    return dn
                        .get(0)
                        .is_some_and(|n| crate::tactic::calls::name_beq(n, p));
                }
            }
            if let Some(eqn_info) = structural() {
                let dn = eqn_info.decl_names();
                if dn.len() > 1 {
                    return dn
                        .get(0)
                        .is_some_and(|n| crate::tactic::calls::name_beq(n, p));
                }
            }
            false
        }
        _ => false,
    }
}

/// `isFunCasesName env name`: `foo.fun_cases` or `foo.fun_cases_unfolding` of a safe definition.
pub fn is_fun_cases_name(
    env: &lean_types::lean::environment::LeanEnvironment,
    name: &Name,
) -> bool {
    let lean_types::init::prelude::NameView::Str { pre: p, str: s } = name.view() else {
        return false;
    };
    match s.as_str() {
        "fun_cases" | "fun_cases_unfolding" => {
            crate::env::environment::is_safe_definition(env.clone(), p.clone())
        }
        _ => false,
    }
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.deriveInduction",
        boxed,
        types(ret = "()")
    )]
    pub fn derive_induction(m: &mut MetaM<'_>, unfolding: bool, name: Name) -> MetaResult<Obj> {
        crate::tactic_meta::init_ports();
        super::derive_induction(m, unfolding, &name).map(|()| Obj::boxed(0))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.deriveCases",
        boxed,
        types(ret = "()")
    )]
    pub fn derive_cases(m: &mut MetaM<'_>, unfolding: bool, name: Name) -> MetaResult<Obj> {
        crate::tactic_meta::init_ports();
        super::derive_cases(m, unfolding, &name).map(|()| Obj::boxed(0))
    }

    #[lean_obj::lean_export("Lean.Tactic.FunInd.isFunInductName", boxed)]
    pub fn is_fun_induct_name(
        env: lean_types::lean::environment::LeanEnvironment,
        name: Name,
    ) -> bool {
        crate::tactic_meta::init_ports();
        super::is_fun_induct_name(&env, &name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.isFunCasesName",
        boxed
    )]
    pub fn is_fun_cases_name(
        env: lean_types::lean::environment::LeanEnvironment,
        name: Name,
    ) -> bool {
        crate::tactic_meta::init_ports();
        super::is_fun_cases_name(&env, &name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.deriveUnaryInduction",
        boxed
    )]
    pub fn derive_unary_induction(
        m: &mut MetaM<'_>,
        unfolding: bool,
        name: Name,
    ) -> MetaResult<Name> {
        crate::tactic_meta::init_ports();
        super::derive_unary_induction(m, unfolding, &name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.refinedArguments",
        boxed
    )]
    pub fn refined_arguments(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> MetaResult<LArray<lean_types::Boxed<bool>>> {
        crate::tactic_meta::init_ports();
        super::refined_arguments(m, &e)
            .map(|v| LArray::from_vec(v.into_iter().map(lean_types::Boxed::new).collect()))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.elimTypeAnnotations",
        boxed
    )]
    pub fn elim_type_annotations(
        c: &mut lean_types::monad::CoreM<'_>,
        ty: Expr,
    ) -> crate::core::rt::core_m::CoreResult<Expr> {
        crate::tactic_meta::init_ports();
        super::elim_type_annotations(c, &ty)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.deduplicateIHs",
        boxed
    )]
    pub fn deduplicate_ihs(m: &mut MetaM<'_>, vals: &LArray<Expr>) -> MetaResult<LArray<Expr>> {
        crate::tactic_meta::init_ports();
        let v: Vec<Expr> = vals.iter().cloned().collect();
        super::deduplicate_ihs(m, &v).map(LArray::from_vec)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.assertIHs",
        boxed
    )]
    pub fn assert_ihs(m: &mut MetaM<'_>, vals: LArray<Expr>, mvarid: MVarId) -> MetaResult<MVarId> {
        crate::tactic_meta::init_ports();
        let v: Vec<Expr> = vals.iter().cloned().collect();
        super::assert_ihs(m, &v, &mvarid)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.cleanupAfter",
        boxed
    )]
    pub fn cleanup_after(m: &mut MetaM<'_>, mvar_id: MVarId, index: Nat) -> MetaResult<MVarId> {
        crate::tactic_meta::init_ports();
        super::cleanup_after(m, &mvar_id, crate::tactic::calls::nat_to_usize(&index))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.abstractIndependentMVars",
        boxed
    )]
    pub fn abstract_independent_mvars(
        m: &mut MetaM<'_>,
        mvars: LArray<MVarId>,
        index: Nat,
        e: Expr,
    ) -> MetaResult<Expr> {
        crate::tactic_meta::init_ports();
        let v: Vec<MVarId> = mvars.iter().cloned().collect();
        super::abstract_independent_mvars(m, &v, crate::tactic::calls::nat_to_usize(&index), &e)
    }

    /// v4.38's entry takes `checkTypeCorrect` and `usedFVars`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.mkLambdaFVarsMasked",
        boxed
    )]
    pub fn mk_lambda_fvars_masked(
        m: &mut MetaM<'_>,
        xs: LArray<Expr>,
        e: Expr,
        check_type_correct: bool,
        _used: &lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
    ) -> MetaResult<Prod<LArray<lean_types::Boxed<bool>>, Expr>> {
        crate::tactic_meta::init_ports();
        let v: Vec<Expr> = xs.iter().cloned().collect();
        super::mk_lambda_fvars_masked_with(m, &v, &e, check_type_correct).map(|(mask, e)| {
            Prod::new(
                LArray::from_vec(mask.into_iter().map(lean_types::Boxed::new).collect()),
                e,
            )
        })
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.rwLetWith",
        boxed
    )]
    pub fn rw_let_with(m: &mut MetaM<'_>, h: Expr, e: Expr) -> MetaResult<SimpResult> {
        crate::tactic_meta::init_ports();
        super::rw_let_with(m, &h, &e)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.rwMData", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn rw_m_data(_m: &mut MetaM<'_>, e: &Expr) -> MetaResult<SimpResult> {
        crate::tactic_meta::init_ports();
        Ok(super::rw_m_data(e))
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.rwFun", boxed)]
    pub fn rw_fun(m: &mut MetaM<'_>, names: &LArray<Name>, e: Expr) -> MetaResult<SimpResult> {
        crate::tactic_meta::init_ports();
        let v: Vec<Name> = names.iter().cloned().collect();
        super::rw_fun(m, &v, &e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.cleanPackedArgs",
        boxed
    )]
    pub fn clean_packed_args(
        m: &mut MetaM<'_>,
        eqn_info: WfEqnInfo,
        value: Expr,
    ) -> MetaResult<Expr> {
        crate::tactic_meta::init_ports();
        super::clean_packed_args(m, &eqn_info, &value)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.unpackMutualInduction",
        boxed
    )]
    pub fn unpack_mutual_induction(
        m: &mut MetaM<'_>,
        unfolding: bool,
        eqn_info: WfEqnInfo,
    ) -> MetaResult<Name> {
        crate::tactic_meta::init_ports();
        super::unpack_mutual_induction(m, unfolding, &eqn_info)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.deriveInductionStructural",
        boxed
    )]
    pub fn derive_induction_structural(
        m: &mut MetaM<'_>,
        unfolding: bool,
        names: LArray<Name>,
        fixed_param_perms: FixedParamPerms,
    ) -> MetaResult<Name> {
        crate::tactic_meta::init_ports();
        let v: Vec<Name> = names.iter().cloned().collect();
        super::derive_induction_structural(m, unfolding, &v, &fixed_param_perms)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.setNaryFunIndInfo",
        boxed,
        types(ret = "()")
    )]
    pub fn set_nary_fun_ind_info(
        m: &mut MetaM<'_>,
        unfolding: bool,
        fixed_param_perms: &FixedParamPerms,
        fun_name: Name,
        unary_induct: Name,
    ) -> MetaResult<Obj> {
        crate::tactic_meta::init_ports();
        super::set_nary_fun_ind_info(m, unfolding, fixed_param_perms, &fun_name, &unary_induct)
            .map(|()| Obj::boxed(0))
    }
}

/// `matcherApp.transform useSplitter addEqualities onParams onMotive onAlt onRemaining` at
/// `MetaM`, the callbacks Lean closures (`MetaM` actions), through slean-meta-match's Rust port.
#[allow(clippy::too_many_arguments)]
fn matcher_app_transform_meta(
    m: &mut MetaM<'_>,
    ma: &MatcherApp,
    use_splitter: bool,
    add_equalities: bool,
    on_params: &Obj,
    on_motive: &Obj,
    on_alt: &Obj,
    on_remaining: &Obj,
) -> MetaResult<MatcherApp> {
    use crate::meta_match::match_::matcher_app::transform::{TransformCallbacks, transform};
    use lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars;
    fn call(m: &mut MetaM<'_>, f: &Obj, args: Vec<Obj>) -> MetaResult<Obj> {
        Closure::from_obj(f.clone())
            .call(m, args)
            .map_err(lean_types::lean::exception::Exception::from_obj)
    }
    let p = |m: &mut MetaM<'_>, e: &Expr| -> MetaResult<Expr> {
        call(m, on_params, vec![e.clone().into_obj()]).map(Expr::from_obj)
    };
    let mo = |m: &mut MetaM<'_>, xs: &[Expr], body: &Expr| -> MetaResult<Expr> {
        call(
            m,
            on_motive,
            vec![
                LArray::from_vec(xs.to_vec()).into_obj(),
                body.clone().into_obj(),
            ],
        )
        .map(Expr::from_obj)
    };
    let al = |m: &mut MetaM<'_>,
              idx: usize,
              ty: &Expr,
              fvars: &TransformAltFVars,
              alt: &Expr|
     -> MetaResult<Expr> {
        call(
            m,
            on_alt,
            vec![
                lean_obj::Nat::from_u64(idx as u64).into_obj(),
                ty.clone().into_obj(),
                fvars.clone().into_obj(),
                alt.clone().into_obj(),
            ],
        )
        .map(Expr::from_obj)
    };
    let re = |m: &mut MetaM<'_>, xs: &[Expr]| -> MetaResult<Vec<Expr>> {
        call(
            m,
            on_remaining,
            vec![LArray::from_vec(xs.to_vec()).into_obj()],
        )
        .map(|o| LArray::<Expr>::from_obj(o).iter().cloned().collect())
    };
    transform(
        m,
        ma,
        use_splitter,
        add_equalities,
        &TransformCallbacks {
            on_params: Some(&p),
            on_motive: Some(&mo),
            on_alt: Some(&al),
            on_remaining: Some(&re),
        },
    )
}

/// One `M2` closure call from Rust: `f args cases ihs`, the state threaded through `st`
/// (`((a, cases'), ihs')`).
fn call_m2(
    m: &mut MetaM<'_>,
    st: &std::cell::RefCell<St>,
    f: &Obj,
    mut args: Vec<Obj>,
) -> MetaResult<Obj> {
    let (cases, ihs) = {
        let s = st.borrow();
        (
            LArray::from_vec(s.cases.clone()),
            LArray::from_vec(s.ihs.clone()),
        )
    };
    args.push(cases.into_obj());
    args.push(ihs.into_obj());
    let r = Closure::from_obj(f.clone())
        .call(m, args)
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    let r = Prod::<Obj, Obj>::from_obj(r);
    let inner = Prod::<Obj, Obj>::from_obj(r.fst().clone());
    let mut s = st.borrow_mut();
    s.cases = LArray::<MVarId>::from_obj(inner.snd().clone())
        .iter()
        .cloned()
        .collect();
    s.ihs = LArray::<Expr>::from_obj(r.snd().clone())
        .iter()
        .cloned()
        .collect();
    Ok(inner.fst().clone())
}

/// `matcherApp.transform …` at `M2` (`buildInductionBody`'s state of cases and hypotheses), the
/// callbacks `M2` closures, through slean-meta-match's `MetaM` port with the state threaded through
/// the callbacks in the order they run.
#[allow(clippy::too_many_arguments)]
fn matcher_app_transform_m2(
    m: &mut MetaM<'_>,
    st: &mut St,
    ma: &MatcherApp,
    use_splitter: bool,
    add_equalities: bool,
    on_params: &Obj,
    on_motive: &Obj,
    on_alt: &Obj,
    on_remaining: &Obj,
) -> MetaResult<MatcherApp> {
    use crate::meta_match::match_::matcher_app::transform::{TransformCallbacks, transform};
    use lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars;
    let cell = std::cell::RefCell::new(std::mem::take(st));
    let r = {
        let p = |m: &mut MetaM<'_>, e: &Expr| -> MetaResult<Expr> {
            call_m2(m, &cell, on_params, vec![e.clone().into_obj()]).map(Expr::from_obj)
        };
        let mo = |m: &mut MetaM<'_>, xs: &[Expr], body: &Expr| -> MetaResult<Expr> {
            call_m2(
                m,
                &cell,
                on_motive,
                vec![
                    LArray::from_vec(xs.to_vec()).into_obj(),
                    body.clone().into_obj(),
                ],
            )
            .map(Expr::from_obj)
        };
        let al = |m: &mut MetaM<'_>,
                  idx: usize,
                  ty: &Expr,
                  fvars: &TransformAltFVars,
                  alt: &Expr|
         -> MetaResult<Expr> {
            call_m2(
                m,
                &cell,
                on_alt,
                vec![
                    lean_obj::Nat::from_u64(idx as u64).into_obj(),
                    ty.clone().into_obj(),
                    fvars.clone().into_obj(),
                    alt.clone().into_obj(),
                ],
            )
            .map(Expr::from_obj)
        };
        let re = |m: &mut MetaM<'_>, xs: &[Expr]| -> MetaResult<Vec<Expr>> {
            call_m2(
                m,
                &cell,
                on_remaining,
                vec![LArray::from_vec(xs.to_vec()).into_obj()],
            )
            .map(|o| LArray::<Expr>::from_obj(o).iter().cloned().collect())
        };
        transform(
            m,
            ma,
            use_splitter,
            add_equalities,
            &TransformCallbacks {
                on_params: Some(&p),
                on_motive: Some(&mo),
                on_alt: Some(&al),
                on_remaining: Some(&re),
            },
        )
    };
    *st = cell.into_inner();
    r
}
