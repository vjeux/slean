//! Lean/Expr.lean, part 2: binder updates, free-variable replacement, beta and eta reduction,
//! type annotations, numerals, and the free/meta variable searches. Instantiation and
//! abstraction are the runtime's (`lean_expr_instantiate*`, `lean_expr_abstract*`).

use super::closed;
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, Nat, Obj, Value};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{
    BinderInfo, Expr, ExprApi, ExprStructEq, ExprView, FVarId, LiteralView, MVarId,
};
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, List};

type LOption<T> = lean_types::Option<T>;

fn nat(n: u64) -> Nat {
    Nat::from_u64(n)
}
type Lazy = lean_obj::LeanLazy<Name>;
fn is_const_of(e: &Expr, n: &'static Lazy) -> bool {
    let o = e.as_obj();
    o.tag() == Some(EXPR_CONST) && name_is(expr_field(o, 0), n)
}
fn app_fn(mut e: &Expr) -> &Expr {
    while let ExprView::App { r#fn, .. } = e.view() {
        e = r#fn;
    }
    e
}
// `Expr` constructor tags (src/Lean/Expr.lean's order), for the hot paths below that read a tag
// and a field instead of building a full view.
const EXPR_CONST: u8 = 4;
const EXPR_APP: u8 = 5;
const EXPR_MDATA: u8 = 10;

/// Object field `i` of an `Expr` constructor.
#[inline(always)]
fn expr_field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("an Expr constructor").field(i)
}

/// `e.isAppOfArity n k`: `k` applications around the constant `n`.
fn of_arity(e: &Expr, n: &'static Lazy, k: usize) -> bool {
    let mut o = e.as_obj();
    for _ in 0..k {
        if o.tag() != Some(EXPR_APP) {
            return false;
        }
        o = expr_field(o, 0);
    }
    o.tag() == Some(EXPR_CONST) && name_is(expr_field(o, 0), n)
}
fn rev_args(e: &Expr) -> Vec<Expr> {
    let mut v = Vec::new();
    let mut e = e;
    while let ExprView::App { r#fn, arg } = e.view() {
        v.push(arg.clone());
        e = r#fn;
    }
    v
}

/// `Expr.hasLooseBVarInExplicitDomain e bvarIdx considerRange`.
#[lean_obj::lean_export("Lean.Expr.hasLooseBVarInExplicitDomain", boxed)]
pub fn has_loose_bvar_in_explicit_domain(e: &Expr, bvar_idx: Nat, consider_range: bool) -> bool {
    explicit_domain(e, &bvar_idx, consider_range)
}
fn explicit_domain(e: &Expr, bvar_idx: &Nat, consider_range: bool) -> bool {
    match e.view() {
        ExprView::ForallE {
            binder_type,
            body,
            binder_info,
            ..
        } => {
            (slean_leanobj::loose_bvars::has_loose_bvar_at(binder_type, bvar_idx)
                && (binder_info == BinderInfo::Default
                    || explicit_domain(body, &nat(0), consider_range)))
                || explicit_domain(body, &bvar_idx.add(&nat(1)), consider_range)
        }
        _ => consider_range && slean_leanobj::loose_bvars::has_loose_bvar_at(e, bvar_idx),
    }
}
/// `Expr.explicitToImplicit e` (Lean v4.38.0-rc2): the explicit binders of the leading foralls
/// and lambdas of `e` made implicit.
#[lean_obj::lean_export("Lean.Expr.explicitToImplicit")]
pub fn explicit_to_implicit(e: Expr) -> Expr {
    let imp = |bi: BinderInfo| {
        if bi == BinderInfo::Default {
            BinderInfo::Implicit
        } else {
            bi
        }
    };
    match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::forall_e(
            binder_name.clone(),
            binder_type.clone(),
            explicit_to_implicit(body.clone()),
            imp(binder_info),
        ),
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => Expr::lam(
            binder_name.clone(),
            binder_type.clone(),
            explicit_to_implicit(body.clone()),
            imp(binder_info),
        ),
        _ => e,
    }
}
/// `Expr.inferImplicit e numParams considerRange`.
#[lean_obj::lean_export("Lean.Expr.inferImplicit", boxed)]
pub fn infer_implicit(e: Expr, num_params: &Nat, consider_range: bool) -> Expr {
    fn go(e: &Expr, n: u64, consider_range: bool) -> Expr {
        match e.view() {
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } if n > 0 => {
                let b = go(body, n - 1, consider_range);
                let bi = if binder_info == BinderInfo::Default
                    && explicit_domain(&b, &nat(0), consider_range)
                {
                    BinderInfo::Implicit
                } else {
                    binder_info
                };
                Expr::forall_e(binder_name.clone(), binder_type.clone(), b, bi)
            }
            _ => e.clone(),
        }
    }
    go(&e, num_params.to_u64().unwrap_or(u64::MAX), consider_range)
}
/// `Expr.updateForallBinderInfos e binderInfos?`.
#[lean_obj::lean_export("Lean.Expr.updateForallBinderInfos", boxed)]
pub fn update_forall_binder_infos(e: Expr, bis: &List<LOption<Boxed<BinderInfo>>>) -> Expr {
    fn go(e: &Expr, bis: &[LOption<Boxed<BinderInfo>>]) -> Expr {
        match (e.view(), bis.split_first()) {
            (
                ExprView::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                },
                Some((nb, rest)),
            ) => {
                let b = go(body, rest);
                let bi = match nb.get() {
                    Some(b) => b.get(),
                    None => binder_info,
                };
                Expr::forall_e(binder_name.clone(), binder_type.clone(), b, bi)
            }
            _ => e.clone(),
        }
    }
    let v: Vec<LOption<Boxed<BinderInfo>>> = bis.iter().cloned().collect();
    go(&e, &v)
}
/// `Expr.updateBinderNames e binderNames?`.
#[lean_obj::lean_export("Lean.Expr.updateBinderNames")]
pub fn update_binder_names(e: Expr, names: List<LOption<Name>>) -> Expr {
    fn go(e: &Expr, ns: &[LOption<Name>]) -> Expr {
        let Some((nn, rest)) = ns.split_first() else {
            return e.clone();
        };
        match e.view() {
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let b = go(body, rest);
                let n = nn.get().cloned().unwrap_or_else(|| binder_name.clone());
                Expr::forall_e(n, binder_type.clone(), b, binder_info)
            }
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let b = go(body, rest);
                let n = nn.get().cloned().unwrap_or_else(|| binder_name.clone());
                Expr::lam(n, binder_type.clone(), b, binder_info)
            }
            _ => e.clone(),
        }
    }
    let v: Vec<LOption<Name>> = names.iter().cloned().collect();
    go(&e, &v)
}
/// `Expr.replaceFVar e fvar v`: `(e.abstract #[fvar]).instantiate1 v`.
#[lean_obj::lean_export("Lean.Expr.replaceFVar", boxed)]
pub fn replace_fvar(e: &Expr, fvar: Expr, v: &Expr) -> Expr {
    let a = slean_leanobj::abstract_::abstract_(e, &LArray::from_vec(vec![fvar]));
    slean_leanobj::instantiate::instantiate1(&a, v)
}
/// `Expr.replaceFVarId e fvarId v`.
#[lean_obj::lean_export("Lean.Expr.replaceFVarId", boxed)]
pub fn replace_fvar_id(e: &Expr, f: FVarId, v: &Expr) -> Expr {
    replace_fvar(e, Expr::fvar(f), v)
}
/// `Expr.replaceFVars e fvars vs`.
#[lean_obj::lean_export("Lean.Expr.replaceFVars", boxed)]
pub fn replace_fvars(e: &Expr, fvars: &LArray<Expr>, vs: &LArray<Expr>) -> Expr {
    slean_leanobj::instantiate::instantiate_rev(&slean_leanobj::abstract_::abstract_(e, fvars), vs)
}
/// `Expr.isAtomic e`.
#[lean_obj::lean_export("Lean.Expr.isAtomic", boxed)]
pub fn is_atomic(e: &Expr) -> bool {
    matches!(
        e.view(),
        ExprView::Const { .. }
            | ExprView::Sort { .. }
            | ExprView::Bvar { .. }
            | ExprView::Lit { .. }
            | ExprView::Mvar { .. }
            | ExprView::Fvar { .. }
    )
}
/// `mkDecIsTrue pred proof`.
#[lean_obj::lean_export("Lean.mkDecIsTrue")]
pub fn mk_dec_is_true(p: Expr, h: Expr) -> Expr {
    Expr::app(Expr::app(closed::C_DECIDABLE_IS_TRUE.get().clone(), p), h)
}
/// `mkDecIsFalse pred proof`.
#[lean_obj::lean_export("Lean.mkDecIsFalse")]
pub fn mk_dec_is_false(p: Expr, h: Expr) -> Expr {
    Expr::app(Expr::app(closed::C_DECIDABLE_IS_FALSE.get().clone(), p), h)
}
/// `ExprStructEq.beq a b`: `Expr.equal`.
#[lean_obj::lean_export("Lean.ExprStructEq.beq", boxed)]
pub fn expr_struct_eq_beq(a: &ExprStructEq, b: &ExprStructEq) -> bool {
    slean_leanobj::expr_eq::expr_equal(Expr::cast_ref(a.as_obj()), Expr::cast_ref(b.as_obj()))
}
/// `ExprStructEq.hash e`.
#[lean_obj::lean_export("Lean.ExprStructEq.hash", boxed)]
pub fn expr_struct_eq_hash(e: &ExprStructEq) -> u64 {
    Expr::cast_ref(e.as_obj()).hash()
}

fn mk_app_rev_range_u(f: Expr, begin: usize, end: usize, rev_args: &LArray<Expr>) -> Option<Expr> {
    let mut b = f;
    let mut i = end;
    while i > begin {
        i -= 1;
        b = Expr::app(b, rev_args.get(i)?.clone());
    }
    Some(b)
}
/// `Expr.mkAppRevRangeAux revArgs start b i` (private; compiled code inlining `mkAppRevRange`
/// calls it): `b` applied to `revArgs[i-1]` down to `revArgs[start]`.
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.mkAppRevRangeAux", boxed)]
pub fn mk_app_rev_range_aux(rev_args: &LArray<Expr>, start: &Nat, b: Expr, i: Nat) -> Expr {
    mk_app_rev_range(b, start, i, rev_args)
}
/// `Expr.mkAppRevRange f beginIdx endIdx revArgs` (`mkAppRevRangeAux`): `revArgs[endIdx-1]` down
/// to `revArgs[beginIdx]` applied in turn; each index past the end panics as `revArgs[i]!` does
/// and applies the default expression.
#[lean_obj::lean_export("Lean.Expr.mkAppRevRange", boxed)]
pub fn mk_app_rev_range(f: Expr, begin: &Nat, end: Nat, rev_args: &LArray<Expr>) -> Expr {
    let (begin, mut i) = (
        begin.to_u64().unwrap_or(u64::MAX),
        end.to_u64().unwrap_or(u64::MAX),
    );
    let mut b = f;
    while i > begin {
        i -= 1;
        let a = match usize::try_from(i).ok().and_then(|i| rev_args.get(i)) {
            Some(a) => a.clone(),
            None => super::expr::expr_out_of_bounds(),
        };
        b = Expr::app(b, a);
    }
    b
}
fn beta_rev_u(f: &Expr, rev_args: &LArray<Expr>, use_zeta: bool, preserve_mdata: bool) -> Expr {
    let sz = rev_args.len();
    if sz == 0 {
        return f.clone();
    }
    let done = |e: &Expr, i: usize| {
        let n = sz - i;
        let inst = slean_leanobj::instantiate::instantiate_range(
            e,
            &nat(n as u64),
            &nat(sz as u64),
            rev_args,
        );
        mk_app_rev_range_u(inst, 0, n, rev_args).expect("in range")
    };
    let mut e = f.clone();
    let mut i = 0usize;
    loop {
        let next = match e.view() {
            ExprView::Lam { body, .. } => {
                if i + 1 < sz {
                    i += 1;
                    body.clone()
                } else {
                    return slean_leanobj::instantiate::instantiate_all(body, rev_args);
                }
            }
            ExprView::LetE { value, body, .. } if use_zeta && i < sz => {
                slean_leanobj::instantiate::instantiate1(body, value)
            }
            ExprView::Mdata { expr, .. } if !preserve_mdata => expr.clone(),
            _ => return done(&e, i),
        };
        e = next;
    }
}
/// `Expr.betaRev f revArgs useZeta preserveMData`: `f` applied to the arguments (reversed),
/// beta-reducing its head lambdas (and lets, with `useZeta`).
#[lean_obj::lean_export("Lean.Expr.betaRev", boxed)]
pub fn beta_rev(f: Expr, rev_args: &LArray<Expr>, use_zeta: bool, preserve_mdata: bool) -> Expr {
    beta_rev_u(&f, rev_args, use_zeta, preserve_mdata)
}
/// `Expr.beta f args`.
#[lean_obj::lean_export("Lean.Expr.beta")]
pub fn beta(f: Expr, args: LArray<Expr>) -> Expr {
    let mut v: Vec<Expr> = args.iter().cloned().collect();
    v.reverse();
    beta_rev_u(&f, &LArray::from_vec(v), false, false)
}
/// `Expr.getNumHeadLambdas e`: through metadata.
#[lean_obj::lean_export("Lean.Expr.getNumHeadLambdas", boxed)]
pub fn get_num_head_lambdas(e: &Expr) -> Nat {
    let mut n = 0u64;
    let mut e = e;
    loop {
        match e.view() {
            ExprView::Lam { body, .. } => {
                n += 1;
                e = body;
            }
            ExprView::Mdata { expr, .. } => e = expr,
            _ => return nat(n),
        }
    }
}
/// `Expr.getLambdaBody e`: through metadata.
#[lean_obj::lean_export("Lean.Expr.getLambdaBody", boxed)]
pub fn get_lambda_body(e: &Expr) -> Expr {
    let mut e = e;
    loop {
        match e.view() {
            ExprView::Lam { body, .. } => e = body,
            ExprView::Mdata { expr, .. } => e = expr,
            _ => return e.clone(),
        }
    }
}
fn head_beta_target_fn(use_zeta: bool, e: &Expr) -> bool {
    match e.view() {
        ExprView::Lam { .. } => true,
        ExprView::LetE { body, .. } => use_zeta && head_beta_target_fn(use_zeta, body),
        ExprView::Mdata { expr, .. } => head_beta_target_fn(use_zeta, expr),
        _ => false,
    }
}
/// `Expr.isHeadBetaTargetFn useZeta e`.
#[lean_obj::lean_export("Lean.Expr.isHeadBetaTargetFn", boxed)]
pub fn is_head_beta_target_fn(use_zeta: bool, e: &Expr) -> bool {
    head_beta_target_fn(use_zeta, e)
}
fn head_beta_u(e: &Expr) -> Expr {
    let f = app_fn(e);
    if head_beta_target_fn(false, f) {
        beta_rev_u(f, &LArray::from_vec(rev_args(e)), false, false)
    } else {
        e.clone()
    }
}
/// `Expr.headBeta e`.
#[lean_obj::lean_export("Lean.Expr.headBeta")]
pub fn head_beta(e: Expr) -> Expr {
    head_beta_u(&e)
}
fn is_head_beta_target_u(e: &Expr, use_zeta: bool) -> bool {
    matches!(e.view(), ExprView::App { .. }) && head_beta_target_fn(use_zeta, app_fn(e))
}
/// `Expr.isHeadBetaTarget e useZeta`.
#[lean_obj::lean_export("Lean.Expr.isHeadBetaTarget", boxed)]
pub fn is_head_beta_target(e: &Expr, use_zeta: bool) -> bool {
    is_head_beta_target_u(e, use_zeta)
}
/// `etaExpandedBody e n i`.
fn eta_expanded_body(e: &Expr, n: u64, i: u64) -> Option<Expr> {
    let mut e = e;
    let (mut n, mut i) = (n, i);
    loop {
        if n == 0 {
            return (e.loose_bvar_range() == 0).then(|| e.clone());
        }
        match e.view() {
            ExprView::App { r#fn, arg } => match arg.view() {
                ExprView::Bvar { de_bruijn_index } if de_bruijn_index.to_u64() == Some(i) => {
                    e = r#fn;
                    n -= 1;
                    i += 1;
                }
                _ => return None,
            },
            _ => return None,
        }
    }
}
fn eta_expanded_aux(e: &Expr, n: u64) -> Option<Expr> {
    let mut e = e;
    let mut n = n;
    while let ExprView::Lam { body, .. } = e.view() {
        e = body;
        n += 1;
    }
    eta_expanded_body(e, n, 0)
}
/// `Expr.etaExpanded? e`.
#[lean_obj::lean_export("Lean.Expr.etaExpanded?")]
pub fn eta_expanded_q(e: Expr) -> LOption<Expr> {
    LOption::from_option(eta_expanded_aux(&e, 0))
}
/// `Expr.etaExpandedAux e n` (private; compiled code inlining `etaExpanded?` calls it): past the
/// leading lambdas, counted on from `n`, the body's eta-reduced head.
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.etaExpandedAux")]
pub fn eta_expanded_aux_q(e: Expr, n: Nat) -> LOption<Expr> {
    // A count past `u64` needs as many applications in the body: the walk fails first.
    LOption::from_option(eta_expanded_aux(&e, n.to_u64().unwrap_or(u64::MAX)))
}
/// `Expr.etaExpandedStrict? e`: at least one lambda.
#[lean_obj::lean_export("Lean.Expr.etaExpandedStrict?")]
pub fn eta_expanded_strict_q(e: Expr) -> LOption<Expr> {
    LOption::from_option(match e.view() {
        ExprView::Lam { body, .. } => eta_expanded_aux(body, 1),
        _ => None,
    })
}
fn last_arg(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => unreachable!(),
    }
}
/// `Expr.getOptParamDefault? e`.
#[lean_obj::lean_export("Lean.Expr.getOptParamDefault?", boxed)]
pub fn get_opt_param_default_q(e: &Expr) -> LOption<Expr> {
    LOption::from_option(of_arity(e, &closed::OPT_PARAM, 2).then(|| last_arg(e)))
}
/// `Expr.getAutoParamTactic? e`.
#[lean_obj::lean_export("Lean.Expr.getAutoParamTactic?", boxed)]
pub fn get_auto_param_tactic_q(e: &Expr) -> LOption<Expr> {
    LOption::from_option(of_arity(e, &closed::AUTO_PARAM, 2).then(|| last_arg(e)))
}
/// `Expr.isOutParam e`.
#[lean_obj::lean_export("Lean.Expr.isOutParam", boxed)]
pub fn is_out_param(e: &Expr) -> bool {
    of_arity(e, &closed::OUT_PARAM, 1)
}
/// `Expr.isSemiOutParam e`.
#[lean_obj::lean_export("Lean.Expr.isSemiOutParam", boxed)]
pub fn is_semi_out_param(e: &Expr) -> bool {
    of_arity(e, &closed::SEMI_OUT_PARAM, 1)
}
/// `Expr.isOptParam e`.
#[lean_obj::lean_export("Lean.Expr.isOptParam", boxed)]
pub fn is_opt_param(e: &Expr) -> bool {
    of_arity(e, &closed::OPT_PARAM, 2)
}
/// `Expr.isAutoParam e`.
#[lean_obj::lean_export("Lean.Expr.isAutoParam", boxed)]
pub fn is_auto_param(e: &Expr) -> bool {
    of_arity(e, &closed::AUTO_PARAM, 2)
}
/// `Expr.isTypeAnnotation e`.
#[lean_obj::lean_export("Lean.Expr.isTypeAnnotation", boxed)]
pub fn is_type_annotation(e: &Expr) -> bool {
    let f = app_fn(e);
    [
        &closed::OUT_PARAM,
        &closed::SEMI_OUT_PARAM,
        &closed::OPT_PARAM,
        &closed::AUTO_PARAM,
    ]
    .into_iter()
    .any(|n| is_const_of(f, n))
}
/// Whether the name object `n` is the closed name `c`: the cached hashes first (a `str`/`num`
/// constructor's scalar field), so the common mismatch is one compare, then `Name.beq`.
#[inline]
fn name_is(n: &Obj, c: &'static Lazy) -> bool {
    let c = c.get();
    match (n.ctor(), c.as_obj().ctor()) {
        (Some(a), Some(b)) if a.u64(0) != b.u64(0) => false,
        _ => Name::cast_ref(n) == c,
    }
}
/// The term a type annotation at the head of `e` wraps (v4.37's `consumeTypeAnnotations` and
/// `cleanupAnnotations` patterns): `a` of `.app (.const c _) a` with `c` `outParam` or
/// `semiOutParam`, and of `.app (.app (.const c _) a) _` with `c` `optParam` or `autoParam`. Read
/// by tag, so the path every non-annotation takes touches no reference count.
fn annotation_arg(e: &Expr) -> Option<&Expr> {
    let o = e.as_obj();
    if o.tag() != Some(EXPR_APP) {
        return None;
    }
    let f = expr_field(o, 0);
    match f.tag() {
        Some(EXPR_CONST) => {
            let n = expr_field(f, 0);
            (name_is(n, &closed::OUT_PARAM) || name_is(n, &closed::SEMI_OUT_PARAM))
                .then(|| Expr::cast_ref(expr_field(o, 1)))
        }
        Some(EXPR_APP) => {
            let g = expr_field(f, 0);
            if g.tag() != Some(EXPR_CONST) {
                return None;
            }
            let n = expr_field(g, 0);
            (name_is(n, &closed::OPT_PARAM) || name_is(n, &closed::AUTO_PARAM))
                .then(|| Expr::cast_ref(expr_field(f, 1)))
        }
        _ => None,
    }
}
/// `consumeTypeAnnotations` on a borrowed term: the term it reaches through the annotations at
/// the head, borrowed from `e`.
fn consume_type_annotations_ref(mut e: &Expr) -> &Expr {
    while let Some(a) = annotation_arg(e) {
        e = a;
    }
    e
}
/// `f e` owned: `e` itself when `f` returns it (no reference count touched), else a new
/// reference to what it returns.
fn owned_via(e: Expr, f: impl for<'a> Fn(&'a Expr) -> &'a Expr) -> Expr {
    let other = {
        let r = f(&e);
        (!r.as_obj().ptr_eq(e.as_obj())).then(|| r.clone())
    };
    other.unwrap_or(e)
}
/// `Expr.consumeTypeAnnotations e` (`lean_expr_consume_type_annotations`).
#[lean_obj::lean_export(
    "Lean.Expr.consumeTypeAnnotations",
    symbol = "lean_expr_consume_type_annotations"
)]
pub fn consume_type_annotations(e: Expr) -> Expr {
    owned_via(e, consume_type_annotations_ref)
}
/// `cleanupAnnotations` on a borrowed term (v4.37: `.mdata _ b`, and the type annotations of
/// [`annotation_arg`], stripped one at a time): the term it reaches, borrowed from `e`.
pub fn cleanup_annotations_ref(mut e: &Expr) -> &Expr {
    loop {
        e = if e.as_obj().tag() == Some(EXPR_MDATA) {
            Expr::cast_ref(expr_field(e.as_obj(), 1))
        } else if let Some(a) = annotation_arg(e) {
            a
        } else {
            return e;
        };
    }
}
fn cleanup_annotations_u(e: &Expr) -> Expr {
    cleanup_annotations_ref(e).clone()
}
/// `Expr.cleanupAnnotations e`: metadata and type annotations removed at the head.
/// Borrowed from v4.37 (`&Expr`), owned up to v4.36 (`Expr`), spec 036 FR4.
#[lean_obj::lean_export(
    "Lean.Expr.cleanupAnnotations",
    boxed,
    types(x0 = "&lean_types::lean::expr::Expr")
)]
pub fn cleanup_annotations(e: impl std::borrow::Borrow<Expr>) -> Expr {
    cleanup_annotations_ref(e.borrow()).clone()
}
/// `Expr.isFalse e`.
#[lean_obj::lean_export(
    "Lean.Expr.isFalse",
    boxed,
    types(x0 = "&lean_types::lean::expr::Expr")
)]
pub fn is_false(e: impl std::borrow::Borrow<Expr>) -> bool {
    is_const_of(cleanup_annotations_ref(e.borrow()), &closed::FALSE)
}
/// `Expr.isTrue e`.
#[lean_obj::lean_export("Lean.Expr.isTrue", boxed, types(x0 = "&lean_types::lean::expr::Expr"))]
pub fn is_true(e: impl std::borrow::Borrow<Expr>) -> bool {
    is_const_of(cleanup_annotations_ref(e.borrow()), &closed::TRUE)
}
/// `Expr.isBoolFalse e`.
#[lean_obj::lean_export(
    "Lean.Expr.isBoolFalse",
    boxed,
    types(x0 = "&lean_types::lean::expr::Expr")
)]
pub fn is_bool_false(e: impl std::borrow::Borrow<Expr>) -> bool {
    is_const_of(cleanup_annotations_ref(e.borrow()), &closed::BOOL_FALSE)
}
/// `Expr.isBoolTrue e`.
#[lean_obj::lean_export(
    "Lean.Expr.isBoolTrue",
    boxed,
    types(x0 = "&lean_types::lean::expr::Expr")
)]
pub fn is_bool_true(e: impl std::borrow::Borrow<Expr>) -> bool {
    is_const_of(cleanup_annotations_ref(e.borrow()), &closed::BOOL_TRUE)
}
/// `Expr.getForallArity e`: through metadata, pending beta reductions and annotations.
#[lean_obj::lean_export("Lean.Expr.getForallArity")]
pub fn get_forall_arity(e: Expr) -> Nat {
    let mut n = 0u64;
    let mut e = e.clone();
    loop {
        match e.view() {
            ExprView::Mdata { expr, .. } => e = expr.clone(),
            ExprView::ForallE { body, .. } => {
                n += 1;
                e = body.clone();
            }
            _ => {
                if is_head_beta_target_u(&e, false) {
                    e = head_beta_u(&e);
                } else {
                    let e2 = cleanup_annotations_u(&e);
                    if slean_leanobj::expr_eq::expr_eqv(&e, &e2) {
                        return nat(n);
                    }
                    e = e2;
                }
            }
        }
    }
}
/// `let_expr head ...args := e`, as it compiles: `cleanupAnnotations` on `e`, then on each function
/// along the spine (`appFnCleanup`), the head checked last; the arguments, last first. The walk
/// borrows, so a term whose head is not `head` costs no reference count and no allocation.
fn let_expr(e: &Expr, head: &'static Lazy, nargs: usize) -> Option<Vec<Expr>> {
    let mut cur = cleanup_annotations_ref(e);
    let mut args: [Option<&Expr>; 4] = [None; 4];
    let mut more = Vec::new();
    for i in 0..nargs {
        let o = cur.as_obj();
        if o.tag() != Some(EXPR_APP) {
            return None;
        }
        let a = Expr::cast_ref(expr_field(o, 1));
        if i < args.len() {
            args[i] = Some(a);
        } else {
            more.push(a);
        }
        cur = cleanup_annotations_ref(Expr::cast_ref(expr_field(o, 0)));
    }
    if !is_const_of(cur, head) {
        return None;
    }
    Some(
        args.iter()
            .flatten()
            .chain(more.iter())
            .map(|a| (*a).clone())
            .collect(),
    )
}
fn nat_u(e: &Expr) -> Option<Nat> {
    let args = let_expr(e, &closed::OF_NAT_OF_NAT, 3)?;
    let n = &args[1];
    match n.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::NatVal { val } => Some(val.clone()),
            _ => None,
        },
        _ => None,
    }
}
/// `Expr.nat? e`: `OfNat.ofNat _ (lit n) _`.
#[lean_obj::lean_export("Lean.Expr.nat?", boxed, types(x0 = "&lean_types::lean::expr::Expr"))]
pub fn nat_q(e: impl std::borrow::Borrow<Expr>) -> LOption<Nat> {
    LOption::from_option(nat_u(e.borrow()))
}
/// `Expr.int? e`: a natural numeral, or `Neg.neg _ _ a` of a positive one.
#[lean_obj::lean_export("Lean.Expr.int?", boxed, types(x0 = "&lean_types::lean::expr::Expr"))]
pub fn int_q(e: impl std::borrow::Borrow<Expr>) -> LOption<Int> {
    let e = e.borrow();
    LOption::from_option(match let_expr(e, &closed::NEG_NEG, 3) {
        Some(args) => match nat_u(&args[0]) {
            Some(n) if !n.is_zero() => Some(n.to_int().neg()),
            _ => None,
        },
        None => nat_u(e).map(|n| n.to_int()),
    })
}
pub fn any_fvar(e: &Expr, p: &dyn Fn(&FVarId) -> bool) -> bool {
    if !e.has_fvar() {
        return false;
    }
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => any_fvar(binder_type, p) || any_fvar(body, p),
        ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => any_fvar(expr, p),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => any_fvar(r#type, p) || any_fvar(value, p) || any_fvar(body, p),
        ExprView::App { r#fn, arg } => any_fvar(r#fn, p) || any_fvar(arg, p),
        ExprView::Fvar { fvar_id } => p(fvar_id),
        _ => false,
    }
}
pub(crate) fn any_mvar(e: &Expr, p: &dyn Fn(&MVarId) -> bool) -> bool {
    if !e.has_expr_mvar() {
        return false;
    }
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => any_mvar(binder_type, p) || any_mvar(body, p),
        ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => any_mvar(expr, p),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => any_mvar(r#type, p) || any_mvar(value, p) || any_mvar(body, p),
        ExprView::App { r#fn, arg } => any_mvar(r#fn, p) || any_mvar(arg, p),
        ExprView::Mvar { mvar_id } => p(mvar_id),
        _ => false,
    }
}
/// `Expr.hasAnyFVar e p`.
#[lean_obj::lean_export("Lean.Expr.hasAnyFVar", boxed)]
pub fn has_any_fvar(e: Expr, p: Obj) -> bool {
    let p = Closure::from_obj(p);
    any_fvar(&e, &|f| p.apply1(f.clone().into_obj()).unbox() == Some(1))
}
/// `Expr.containsFVar e fvarId`.
#[lean_obj::lean_export("Lean.Expr.containsFVar", boxed)]
pub fn contains_fvar(e: &Expr, f: &FVarId) -> bool {
    any_fvar(e, &|g| g == f)
}
/// `Expr.hasAnyMVar e p`.
#[lean_obj::lean_export("Lean.Expr.hasAnyMVar", boxed)]
pub fn has_any_mvar(e: Expr, p: Obj) -> bool {
    let p = Closure::from_obj(p);
    any_mvar(&e, &|m| p.apply1(m.clone().into_obj()).unbox() == Some(1))
}
/// `Expr.containsMVar e mvarId`.
#[lean_obj::lean_export("Lean.Expr.containsMVar", boxed)]
pub fn contains_mvar(e: &Expr, m: &MVarId) -> bool {
    any_mvar(e, &|n| n == m)
}

/// `hasAnyFVar.visit p e` (the `let rec` of `Expr.hasAnyFVar`, Lean/Expr.lean, which compiled
/// code calls directly): whether `p` holds of a free variable of `e`.
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.Expr.hasAnyFVar.visit", boxed)]
pub fn has_any_fvar_visit(p: Obj, e: Expr) -> bool {
    has_any_fvar(e, p)
}
