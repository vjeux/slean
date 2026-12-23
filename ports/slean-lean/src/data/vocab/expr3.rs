//! Lean/Expr.lean, part 3: the `update*!` functions (sharing an unchanged node, as their
//! `implemented_by` versions), eta reduction, sizes, annotations, and the expression builders
//! for logic, `Nat` and `Int`.

use super::closed;
use crate::data::data::kv_map;
use lean_obj::{Int, LeanLazy, Nat, Value};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, DataValueView, KVMap};
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, Literal, LiteralApi};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::prelude::*;
use lean_types::{List, Prod, ProdApi};
use slean_base::names::NameLit;

type LOption<T> = lean_types::Option<T>;

fn nat(n: u64) -> Nat {
    Nat::from_u64(n)
}
fn apps(f: Expr, args: Vec<Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}
fn same(a: &Expr, b: &Expr) -> bool {
    a.as_obj().ptr_eq(b.as_obj())
}
use super::expr::expr_panic;

// ----- update*! -----

/// `Expr.updateFVar! e fvarIdNew`.
#[lean_obj::lean_export("Lean.Expr.updateFVar!", boxed)]
pub fn update_fvar_bang(e: &Expr, new: lean_types::lean::expr::FVarId) -> Expr {
    match e.view() {
        ExprView::Fvar { fvar_id } => {
            if *fvar_id == new {
                e.clone()
            } else {
                Expr::fvar(new)
            }
        }
        // `| _ => panic! "fvar expected"` (Expr.lean)
        _ => expr_panic("Lean.Expr.updateFVar!", 1924, 20, "fvar expected"),
    }
}
fn update_forall(e: &Expr, bi: BinderInfo, d: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            if same(binder_type, &d) && same(body, &b) && binder_info == bi {
                e.clone()
            } else {
                Expr::forall_e(binder_name.clone(), d, b, bi)
            }
        }
        _ => unreachable!(),
    }
}
fn update_lambda(e: &Expr, bi: BinderInfo, d: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            if same(binder_type, &d) && same(body, &b) && binder_info == bi {
                e.clone()
            } else {
                Expr::lam(binder_name.clone(), d, b, bi)
            }
        }
        _ => unreachable!(),
    }
}
/// `Expr.updateForallE! e newDomain newBody`.
#[lean_obj::lean_export("Lean.Expr.updateForallE!")]
pub fn update_forall_e_bang(e: Expr, d: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::ForallE { binder_info, .. } => update_forall(&e, binder_info, d, b),
        // `| _ => panic! "forall expected"` (Expr.lean)
        _ => expr_panic("Lean.Expr.updateForallE!", 1988, 24, "forall expected"),
    }
}
/// `Expr.updateLambdaE! e newDomain newBody`.
#[lean_obj::lean_export("Lean.Expr.updateLambdaE!")]
pub fn update_lambda_e_bang(e: Expr, d: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::Lam { binder_info, .. } => update_lambda(&e, binder_info, d, b),
        // `| _ => panic! "lambda expected"` (Expr.lean)
        _ => expr_panic("Lean.Expr.updateLambdaE!", 2008, 20, "lambda expected"),
    }
}
/// `Expr.updateLetE! e newType newVal newBody`.
#[lean_obj::lean_export("Lean.Expr.updateLetE!")]
pub fn update_let_e_bang(e: Expr, t: Expr, v: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            if same(r#type, &t) && same(value, &v) && same(body, &b) {
                e.clone()
            } else {
                Expr::let_e(decl_name.clone(), t, v, b, nondep)
            }
        }
        // `| _ => panic! "let expression expected"` (Expr.lean)
        _ => expr_panic("Lean.Expr.updateLetE!", 2030, 27, "let expression expected"),
    }
}
fn update_fn_u(e: &Expr, g: &Expr) -> Expr {
    match e.view() {
        ExprView::App { r#fn, arg } => {
            let f2 = update_fn_u(r#fn, g);
            if same(r#fn, &f2) {
                e.clone()
            } else {
                Expr::app(f2, arg.clone())
            }
        }
        _ => g.clone(),
    }
}
/// `Expr.updateFn e g`: the head of the application replaced by `g`.
#[lean_obj::lean_export("Lean.Expr.updateFn", boxed)]
pub fn update_fn(e: Expr, g: &Expr) -> Expr {
    update_fn_u(&e, g)
}
fn eta_u(e: &Expr) -> Expr {
    match e.view() {
        ExprView::Lam {
            binder_type,
            body,
            binder_info,
            ..
        } => {
            let b2 = eta_u(body);
            if let ExprView::App { r#fn, arg } = b2.view() {
                if matches!(arg.view(), ExprView::Bvar { de_bruijn_index } if de_bruijn_index.is_zero())
                    && !slean_leanobj::loose_bvars::has_loose_bvar_at(r#fn, &nat(0))
                {
                    return slean_leanobj::loose_bvars::lower(r#fn, &nat(1), &nat(1));
                }
            }
            update_lambda(e, binder_info, binder_type.clone(), b2)
        }
        _ => e.clone(),
    }
}
/// `Expr.eta e`: `fun x => f x` to `f`, recursively in the body.
#[lean_obj::lean_export("Lean.Expr.eta")]
pub fn eta(e: Expr) -> Expr {
    eta_u(&e)
}
/// `Expr.sizeWithoutSharing e`.
#[lean_obj::lean_export("Lean.Expr.sizeWithoutSharing", boxed)]
pub fn size_without_sharing(e: &Expr) -> Nat {
    fn go(e: &Expr) -> u64 {
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => 1 + go(binder_type) + go(body),
            ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => 1 + go(expr),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => 1 + go(r#type) + go(value) + go(body),
            ExprView::App { r#fn, arg } => 1 + go(r#fn) + go(arg),
            _ => 1,
        }
    }
    nat(go(e))
}

// ----- metadata annotations -----

fn set_bool_option(e: Expr, opt: &'static LeanLazy<Name>, flag: bool) -> Expr {
    Expr::mdata(
        kv_map::set_bool(kv_map::empty(), opt.get().clone(), flag),
        e,
    )
}
/// `Expr.setPPExplicit e flag`.
#[lean_obj::lean_export("Lean.Expr.setPPExplicit", boxed)]
pub fn set_pp_explicit(e: Expr, flag: bool) -> Expr {
    set_bool_option(e, &closed::PP_EXPLICIT, flag)
}
/// `Expr.setPPUniverses e flag`.
#[lean_obj::lean_export("Lean.Expr.setPPUniverses", boxed)]
pub fn set_pp_universes(e: Expr, flag: bool) -> Expr {
    set_bool_option(e, &closed::PP_UNIVERSES, flag)
}
/// `Expr.setPPPiBinderTypes e flag`.
#[lean_obj::lean_export("Lean.Expr.setPPPiBinderTypes", boxed)]
pub fn set_pp_pi_binder_types(e: Expr, flag: bool) -> Expr {
    set_bool_option(e, &closed::PP_PI_BINDER_TYPES, flag)
}
/// `Expr.setPPFunBinderTypes e flag`.
#[lean_obj::lean_export("Lean.Expr.setPPFunBinderTypes", boxed)]
pub fn set_pp_fun_binder_types(e: Expr, flag: bool) -> Expr {
    set_bool_option(e, &closed::PP_FUN_BINDER_TYPES, flag)
}
/// `Expr.setPPNumericTypes e flag`.
#[lean_obj::lean_export("Lean.Expr.setPPNumericTypes", boxed)]
pub fn set_pp_numeric_types(e: Expr, flag: bool) -> Expr {
    set_bool_option(e, &closed::PP_NUMERIC_TYPES, flag)
}
fn spine(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut v = Vec::new();
    let mut e = e;
    while let ExprView::App { r#fn, arg } = e.view() {
        v.push(arg.clone());
        e = r#fn;
    }
    v.reverse();
    (e.clone(), v)
}
/// `Expr.setAppPPExplicit e`.
#[lean_obj::lean_export("Lean.Expr.setAppPPExplicit")]
pub fn set_app_pp_explicit(e: Expr) -> Expr {
    if !matches!(e.view(), ExprView::App { .. }) {
        return e;
    }
    let (f, args) = spine(&e);
    let f = set_pp_explicit(f, false);
    let args = args
        .into_iter()
        .map(|a| set_pp_explicit(a, false))
        .collect();
    set_pp_explicit(apps(f, args), true)
}
/// `Expr.setAppPPExplicitForExposingMVars e`.
#[lean_obj::lean_export("Lean.Expr.setAppPPExplicitForExposingMVars")]
pub fn set_app_pp_explicit_for_exposing_mvars(e: Expr) -> Expr {
    if !matches!(e.view(), ExprView::App { .. }) {
        return e;
    }
    let (f, args) = spine(&e);
    let f = set_pp_explicit(f, false);
    let args = args
        .into_iter()
        .map(|a| {
            if a.has_expr_mvar() || a.has_level_mvar() {
                a
            } else {
                set_pp_explicit(a, false)
            }
        })
        .collect();
    set_pp_explicit(apps(f, args), true)
}
/// `mkAnnotation kind e`.
#[lean_obj::lean_export("Lean.mkAnnotation")]
pub fn mk_annotation(kind: Name, e: Expr) -> Expr {
    Expr::mdata(
        kv_map::insert(kv_map::empty(), kind, DataValue::of_bool(true)),
        e,
    )
}
/// `annotation?`'s test of a term's metadata: `kind := true` and nothing else.
pub(crate) fn is_annotation(data: &KVMap, kind: &Name) -> bool {
    kv_map::size(data) == nat(1) && kv_map::get_bool(data, kind, false)
}
fn annotation(kind: &Name, e: &Expr) -> Option<Expr> {
    match e.view() {
        ExprView::Mdata { data_0, expr } => is_annotation(data_0, kind).then(|| expr.clone()),
        _ => None,
    }
}
#[lean_obj::lean_export("Lean.annotation?", boxed)]
pub fn annotation_q(kind: &Name, e: &Expr) -> LOption<Expr> {
    LOption::from_option(annotation(kind, e))
}
/// `mkInaccessible e`.
#[lean_obj::lean_export("Lean.mkInaccessible")]
pub fn mk_inaccessible(e: Expr) -> Expr {
    mk_annotation(closed::INACCESSIBLE.get().clone(), e)
}
/// `inaccessible? e`.
#[lean_obj::lean_export("Lean.inaccessible?", boxed)]
pub fn inaccessible_q(e: &Expr) -> LOption<Expr> {
    LOption::from_option(annotation(closed::INACCESSIBLE.get(), e))
}
/// `patternWithRef?`'s part of a term's metadata: the syntax `_patWithRef` holds.
fn pattern_ref(data: &KVMap) -> Option<Syntax> {
    match kv_map::find(data, closed::PAT_WITH_REF.get()).get()?.view() {
        DataValueView::OfSyntax { v } => Some(v.clone()),
        _ => None,
    }
}
fn pattern_with_ref(p: &Expr) -> Option<(Syntax, Expr)> {
    match p.view() {
        ExprView::Mdata { data_0, expr } => pattern_ref(data_0).map(|stx| (stx, expr.clone())),
        _ => None,
    }
}
/// `patternWithRef? p`.
#[lean_obj::lean_export("Lean.patternWithRef?", boxed)]
pub fn pattern_with_ref_q(p: &Expr) -> LOption<Prod<Syntax, Expr>> {
    LOption::from_option(pattern_with_ref(p).map(|(s, e)| Prod::new(s, e)))
}
/// `isPatternWithRef p`.
#[lean_obj::lean_export("Lean.isPatternWithRef", boxed)]
pub fn is_pattern_with_ref(p: &Expr) -> bool {
    pattern_with_ref(p).is_some()
}
/// `mkPatternWithRef p stx`.
#[lean_obj::lean_export("Lean.mkPatternWithRef")]
pub fn mk_pattern_with_ref(p: Expr, stx: Syntax) -> Expr {
    if pattern_with_ref(&p).is_some() {
        p
    } else {
        Expr::mdata(
            kv_map::insert(
                kv_map::empty(),
                closed::PAT_WITH_REF.get().clone(),
                DataValue::of_syntax(stx),
            ),
            p,
        )
    }
}
/// `patternAnnotation?`'s test of a term's metadata.
pub(crate) fn is_pattern_annotation(data: &KVMap) -> bool {
    is_annotation(data, closed::INACCESSIBLE.get()) || pattern_ref(data).is_some()
}
/// `patternAnnotation? e`.
#[lean_obj::lean_export("Lean.patternAnnotation?", boxed)]
pub fn pattern_annotation_q(e: &Expr) -> LOption<Expr> {
    LOption::from_option(
        annotation(closed::INACCESSIBLE.get(), e).or_else(|| pattern_with_ref(e).map(|(_, e)| e)),
    )
}
/// `mkLHSGoalRaw e`.
#[lean_obj::lean_export("Lean.mkLHSGoalRaw")]
pub fn mk_lhs_goal_raw(e: Expr) -> Expr {
    mk_annotation(closed::LHS_GOAL.get().clone(), e)
}
fn of_arity(e: &Expr, n: &Name, k: usize) -> bool {
    match e.view() {
        ExprView::Const { decl_name, .. } => k == 0 && decl_name == n,
        ExprView::App { r#fn, .. } => k > 0 && of_arity(r#fn, n, k - 1),
        _ => false,
    }
}
/// `isLHSGoal? e`: the left-hand side of an annotated equation.
#[lean_obj::lean_export("Lean.isLHSGoal?", boxed)]
pub fn is_lhs_goal_q(e: &Expr) -> LOption<Expr> {
    LOption::from_option(annotation(closed::LHS_GOAL.get(), e).and_then(|e| {
        if of_arity(&e, closed::EQ.get(), 3) {
            match e.view() {
                ExprView::App { r#fn, .. } => match r#fn.view() {
                    ExprView::App { arg, .. } => Some(arg.clone()),
                    _ => None,
                },
                _ => None,
            }
        } else {
            None
        }
    }))
}

// ----- builders -----

/// A closed term of these builders (spec 002 FR16).
type Lazy<T> = LeanLazy<T>;
fn get(l: &'static Lazy<Expr>) -> Expr {
    l.get().clone()
}
fn levels(us: &[Level]) -> List<Level> {
    List::from_vec(us.to_vec())
}
fn cl(n: NameLit, us: &[Level]) -> Expr {
    Expr::r#const(crate::data::names::of(n), levels(us))
}
fn l0() -> Level {
    Level::zero()
}
fn one() -> Level {
    closed::LEVEL_ONE.get().clone()
}

/// `mkNot p`.
#[lean_obj::lean_export("Lean.mkNot")]
pub fn mk_not(p: Expr) -> Expr {
    Expr::app(get(&closed::C_NOT), p)
}
/// `mkOr p q`.
#[lean_obj::lean_export("Lean.mkOr")]
pub fn mk_or(p: Expr, q: Expr) -> Expr {
    apps(get(&closed::C_OR), vec![p, q])
}
/// `mkAnd p q`.
#[lean_obj::lean_export("Lean.mkAnd")]
pub fn mk_and(p: Expr, q: Expr) -> Expr {
    apps(get(&closed::C_AND), vec![p, q])
}
/// `mkAndN ps`.
#[lean_obj::lean_export("Lean.mkAndN")]
pub fn mk_and_n(ps: List<Expr>) -> Expr {
    let v: Vec<Expr> = ps.iter().cloned().collect();
    match v.len() {
        0 => get(&closed::C_TRUE),
        _ => {
            let mut it = v.into_iter().rev();
            let last = it.next().unwrap();
            it.fold(last, |acc, p| mk_and(p, acc))
        }
    }
}
/// `mkEM p`.
#[lean_obj::lean_export("Lean.mkEM")]
pub fn mk_em(p: Expr) -> Expr {
    Expr::app(get(&closed::C_CLASSICAL_EM), p)
}
/// `mkIff p q`.
#[lean_obj::lean_export("Lean.mkIff")]
pub fn mk_iff(p: Expr, q: Expr) -> Expr {
    apps(get(&closed::C_IFF), vec![p, q])
}

// `Nat.mkType`, `Int.mkType` and the instances and operator functions built from them, as the
// closed constants of Lean/Expr.lean (`natAddFn` and friends).
// The constants they share, once each (Lean's closed-term cache shares `mkConst ``Eq [1]` between
// `natEqPred`, `propEq` and `intEqPred`, and so on).
static C_INST_HADD_0: Lazy<Expr> = Lazy::new(|| cl(name!("instHAdd"), &[l0()]));
static C_INST_HSUB_0: Lazy<Expr> = Lazy::new(|| cl(name!("instHSub"), &[l0()]));
static C_INST_HMUL_0: Lazy<Expr> = Lazy::new(|| cl(name!("instHMul"), &[l0()]));
static C_INST_HDIV_0: Lazy<Expr> = Lazy::new(|| cl(name!("instHDiv"), &[l0()]));
static C_INST_HMOD_0: Lazy<Expr> = Lazy::new(|| cl(name!("instHMod"), &[l0()]));
static C_INST_POW_NAT_0: Lazy<Expr> = Lazy::new(|| cl(name!("instPowNat"), &[l0()]));
static C_INST_HPOW_00: Lazy<Expr> = Lazy::new(|| cl(name!("instHPow"), &[l0(), l0()]));
static C_HADD_000: Lazy<Expr> = Lazy::new(|| cl(name!("HAdd.hAdd"), &[l0(), l0(), l0()]));
static C_HSUB_000: Lazy<Expr> = Lazy::new(|| cl(name!("HSub.hSub"), &[l0(), l0(), l0()]));
static C_HMUL_000: Lazy<Expr> = Lazy::new(|| cl(name!("HMul.hMul"), &[l0(), l0(), l0()]));
static C_HDIV_000: Lazy<Expr> = Lazy::new(|| cl(name!("HDiv.hDiv"), &[l0(), l0(), l0()]));
static C_HMOD_000: Lazy<Expr> = Lazy::new(|| cl(name!("HMod.hMod"), &[l0(), l0(), l0()]));
static C_HPOW_000: Lazy<Expr> = Lazy::new(|| cl(name!("HPow.hPow"), &[l0(), l0(), l0()]));
static C_LE_0: Lazy<Expr> = Lazy::new(|| cl(name!("LE.le"), &[l0()]));
static C_EQ_1: Lazy<Expr> = Lazy::new(|| cl(name!("Eq"), &[one()]));
static NAT_INST_HADD: Lazy<Expr> = Lazy::new(|| {
    apps(
        get(&C_INST_HADD_0),
        vec![get(&closed::C_NAT), cl(name!("instAddNat"), &[])],
    )
});
static NAT_INST_HSUB: Lazy<Expr> = Lazy::new(|| {
    apps(
        get(&C_INST_HSUB_0),
        vec![get(&closed::C_NAT), cl(name!("instSubNat"), &[])],
    )
});
static NAT_INST_HMUL: Lazy<Expr> = Lazy::new(|| {
    apps(
        get(&C_INST_HMUL_0),
        vec![get(&closed::C_NAT), cl(name!("instMulNat"), &[])],
    )
});
static NAT_INST_HPOW: Lazy<Expr> = Lazy::new(|| {
    let pow = apps(
        get(&C_INST_POW_NAT_0),
        vec![get(&closed::C_NAT), cl(name!("instNatPowNat"), &[])],
    );
    apps(
        get(&C_INST_HPOW_00),
        vec![get(&closed::C_NAT), get(&closed::C_NAT), pow],
    )
});
static NAT_INST_HDIV: Lazy<Expr> = Lazy::new(|| {
    apps(
        get(&C_INST_HDIV_0),
        vec![get(&closed::C_NAT), cl(name!("Nat.instDiv"), &[])],
    )
});
static NAT_INST_HMOD: Lazy<Expr> = Lazy::new(|| {
    apps(
        get(&C_INST_HMOD_0),
        vec![get(&closed::C_NAT), cl(name!("Nat.instMod"), &[])],
    )
});
fn nat_binop(op: &'static Lazy<Expr>, inst: &'static Lazy<Expr>) -> Expr {
    let n = get(&closed::C_NAT);
    apps(get(op), vec![n.clone(), n.clone(), n, get(inst)])
}
static NAT_ADD_FN: Lazy<Expr> = Lazy::new(|| nat_binop(&C_HADD_000, &NAT_INST_HADD));
static NAT_SUB_FN: Lazy<Expr> = Lazy::new(|| nat_binop(&C_HSUB_000, &NAT_INST_HSUB));
static NAT_MUL_FN: Lazy<Expr> = Lazy::new(|| nat_binop(&C_HMUL_000, &NAT_INST_HMUL));
static NAT_POW_FN: Lazy<Expr> = Lazy::new(|| nat_binop(&C_HPOW_000, &NAT_INST_HPOW));
static NAT_DIV_FN: Lazy<Expr> = Lazy::new(|| nat_binop(&C_HDIV_000, &NAT_INST_HDIV));
static NAT_MOD_FN: Lazy<Expr> = Lazy::new(|| nat_binop(&C_HMOD_000, &NAT_INST_HMOD));
static NAT_LE_PRED: Lazy<Expr> = Lazy::new(|| {
    apps(
        get(&C_LE_0),
        vec![get(&closed::C_NAT), cl(name!("instLENat"), &[])],
    )
});
static NAT_EQ_PRED: Lazy<Expr> = Lazy::new(|| Expr::app(get(&C_EQ_1), get(&closed::C_NAT)));
static PROP_EQ: Lazy<Expr> = Lazy::new(|| Expr::app(get(&C_EQ_1), Expr::sort(l0())));

/// `mkNatSucc a`.
#[lean_obj::lean_export("Lean.mkNatSucc")]
pub fn mk_nat_succ(a: Expr) -> Expr {
    Expr::app(get(&closed::C_NAT_SUCC), a)
}
/// `mkNatAdd a b`.
#[lean_obj::lean_export("Lean.mkNatAdd")]
pub fn mk_nat_add(a: Expr, b: Expr) -> Expr {
    apps(get(&NAT_ADD_FN), vec![a, b])
}
/// `mkNatSub a b`.
#[lean_obj::lean_export("Lean.mkNatSub")]
pub fn mk_nat_sub(a: Expr, b: Expr) -> Expr {
    apps(get(&NAT_SUB_FN), vec![a, b])
}
/// `mkNatMul a b`.
#[lean_obj::lean_export("Lean.mkNatMul")]
pub fn mk_nat_mul(a: Expr, b: Expr) -> Expr {
    apps(get(&NAT_MUL_FN), vec![a, b])
}
/// `mkNatDiv a b` (Lean v4.37.0).
#[lean_obj::lean_export("Lean.mkNatDiv")]
pub fn mk_nat_div(a: Expr, b: Expr) -> Expr {
    apps(get(&NAT_DIV_FN), vec![a, b])
}
/// `mkNatMod a b` (Lean v4.37.0).
#[lean_obj::lean_export("Lean.mkNatMod")]
pub fn mk_nat_mod(a: Expr, b: Expr) -> Expr {
    apps(get(&NAT_MOD_FN), vec![a, b])
}
/// `mkNatPow a b`.
#[lean_obj::lean_export("Lean.mkNatPow")]
pub fn mk_nat_pow(a: Expr, b: Expr) -> Expr {
    apps(get(&NAT_POW_FN), vec![a, b])
}
/// `mkNatLE a b`.
#[lean_obj::lean_export("Lean.mkNatLE")]
pub fn mk_nat_le(a: Expr, b: Expr) -> Expr {
    apps(get(&NAT_LE_PRED), vec![a, b])
}
/// `mkNatEq a b`.
#[lean_obj::lean_export("Lean.mkNatEq")]
pub fn mk_nat_eq(a: Expr, b: Expr) -> Expr {
    apps(get(&NAT_EQ_PRED), vec![a, b])
}
/// `mkPropEq a b`.
#[lean_obj::lean_export("Lean.mkPropEq")]
pub fn mk_prop_eq(a: Expr, b: Expr) -> Expr {
    apps(get(&PROP_EQ), vec![a, b])
}

fn int_inst_h(cls: &'static Lazy<Expr>, inst: NameLit) -> Expr {
    apps(get(cls), vec![get(&closed::C_INT), cl(inst, &[])])
}
fn int_binop(op: &'static Lazy<Expr>, h_inst: Expr) -> Expr {
    let i = get(&closed::C_INT);
    apps(get(op), vec![i.clone(), i.clone(), i, h_inst])
}
static INT_NEG_FN: Lazy<Expr> = Lazy::new(|| {
    apps(
        cl(name!("Neg.neg"), &[l0()]),
        vec![get(&closed::C_INT), cl(name!("Int.instNegInt"), &[])],
    )
});
static INT_ADD_FN: Lazy<Expr> = Lazy::new(|| {
    int_binop(
        &C_HADD_000,
        int_inst_h(&C_INST_HADD_0, name!("Int.instAdd")),
    )
});
static INT_SUB_FN: Lazy<Expr> = Lazy::new(|| {
    int_binop(
        &C_HSUB_000,
        int_inst_h(&C_INST_HSUB_0, name!("Int.instSub")),
    )
});
static INT_MUL_FN: Lazy<Expr> = Lazy::new(|| {
    int_binop(
        &C_HMUL_000,
        int_inst_h(&C_INST_HMUL_0, name!("Int.instMul")),
    )
});
static INT_DIV_FN: Lazy<Expr> = Lazy::new(|| {
    int_binop(
        &C_HDIV_000,
        int_inst_h(&C_INST_HDIV_0, name!("Int.instDiv")),
    )
});
static INT_MOD_FN: Lazy<Expr> = Lazy::new(|| {
    int_binop(
        &C_HMOD_000,
        int_inst_h(&C_INST_HMOD_0, name!("Int.instMod")),
    )
});
static INT_POW_NAT_FN: Lazy<Expr> = Lazy::new(|| {
    let (i, n) = (get(&closed::C_INT), get(&closed::C_NAT));
    let pow = apps(
        get(&C_INST_POW_NAT_0),
        vec![i.clone(), cl(name!("Int.instNatPow"), &[])],
    );
    let hpow = apps(get(&C_INST_HPOW_00), vec![i.clone(), n.clone(), pow]);
    apps(get(&C_HPOW_000), vec![i.clone(), n, i, hpow])
});
static INT_NAT_CAST_FN: Lazy<Expr> = Lazy::new(|| {
    apps(
        cl(name!("NatCast.natCast"), &[l0()]),
        vec![get(&closed::C_INT), cl(name!("instNatCastInt"), &[])],
    )
});
static INT_LE_PRED: Lazy<Expr> = Lazy::new(|| {
    apps(
        get(&C_LE_0),
        vec![get(&closed::C_INT), cl(name!("Int.instLEInt"), &[])],
    )
});
static INT_LT_PRED: Lazy<Expr> = Lazy::new(|| {
    apps(
        cl(name!("LT.lt"), &[l0()]),
        vec![get(&closed::C_INT), cl(name!("Int.instLTInt"), &[])],
    )
});
static INT_EQ_PRED: Lazy<Expr> = Lazy::new(|| Expr::app(get(&C_EQ_1), get(&closed::C_INT)));
static C_DVD_DVD_0: Lazy<Expr> = Lazy::new(|| cl(name!("Dvd.dvd"), &[l0()]));
static C_INT_INST_DVD: Lazy<Expr> = Lazy::new(|| cl(name!("Int.instDvd"), &[]));
static C_INST_OF_NAT: Lazy<Expr> = Lazy::new(|| cl(name!("instOfNat"), &[]));

/// `mkIntNeg a`.
#[lean_obj::lean_export("Lean.mkIntNeg")]
pub fn mk_int_neg(a: Expr) -> Expr {
    Expr::app(get(&INT_NEG_FN), a)
}
/// `mkIntAdd a b`.
#[lean_obj::lean_export("Lean.mkIntAdd")]
pub fn mk_int_add(a: Expr, b: Expr) -> Expr {
    apps(get(&INT_ADD_FN), vec![a, b])
}
/// `mkIntSub a b`.
#[lean_obj::lean_export("Lean.mkIntSub")]
pub fn mk_int_sub(a: Expr, b: Expr) -> Expr {
    apps(get(&INT_SUB_FN), vec![a, b])
}
/// `mkIntMul a b`.
#[lean_obj::lean_export("Lean.mkIntMul")]
pub fn mk_int_mul(a: Expr, b: Expr) -> Expr {
    apps(get(&INT_MUL_FN), vec![a, b])
}
/// `mkIntDiv a b`.
#[lean_obj::lean_export("Lean.mkIntDiv")]
pub fn mk_int_div(a: Expr, b: Expr) -> Expr {
    apps(get(&INT_DIV_FN), vec![a, b])
}
/// `mkIntMod a b`.
#[lean_obj::lean_export("Lean.mkIntMod")]
pub fn mk_int_mod(a: Expr, b: Expr) -> Expr {
    apps(get(&INT_MOD_FN), vec![a, b])
}
/// `mkIntNatCast a`.
#[lean_obj::lean_export("Lean.mkIntNatCast")]
pub fn mk_int_nat_cast(a: Expr) -> Expr {
    Expr::app(get(&INT_NAT_CAST_FN), a)
}
/// `mkIntPowNat a b`.
#[lean_obj::lean_export("Lean.mkIntPowNat")]
pub fn mk_int_pow_nat(a: Expr, b: Expr) -> Expr {
    apps(get(&INT_POW_NAT_FN), vec![a, b])
}
/// `mkIntLE a b`.
#[lean_obj::lean_export("Lean.mkIntLE")]
pub fn mk_int_le(a: Expr, b: Expr) -> Expr {
    apps(get(&INT_LE_PRED), vec![a, b])
}
/// `mkIntLT a b`.
#[lean_obj::lean_export("Lean.mkIntLT")]
pub fn mk_int_lt(a: Expr, b: Expr) -> Expr {
    apps(get(&INT_LT_PRED), vec![a, b])
}
/// `mkIntEq a b`.
#[lean_obj::lean_export("Lean.mkIntEq")]
pub fn mk_int_eq(a: Expr, b: Expr) -> Expr {
    apps(get(&INT_EQ_PRED), vec![a, b])
}
/// `mkIntDvd a b`.
#[lean_obj::lean_export("Lean.mkIntDvd")]
pub fn mk_int_dvd(a: Expr, b: Expr) -> Expr {
    apps(
        get(&C_DVD_DVD_0),
        vec![get(&closed::C_INT), get(&C_INT_INST_DVD), a, b],
    )
}
/// `mkIntLit n`: `OfNat.ofNat Int |n| (instOfNat |n|)`, negated when `n < 0`.
#[lean_obj::lean_export("Lean.mkIntLit", boxed)]
pub fn mk_int_lit(n: &Int) -> Expr {
    let r = Expr::lit(Literal::nat_val(n.nat_abs()));
    let r = apps(
        get(&closed::C_OF_NAT_OF_NAT_0),
        vec![
            get(&closed::C_INT),
            r.clone(),
            Expr::app(get(&C_INST_OF_NAT), r),
        ],
    );
    if *n < Int::from_i64(0) {
        mk_int_neg(r)
    } else {
        r
    }
}
/// `Expr.replaceFn e declName`: the head constant renamed. A head that is neither an application
/// nor a constant panics, and the default expression takes its place under the applications.
#[lean_obj::lean_export("Lean.Expr.replaceFn")]
pub fn replace_fn(e: Expr, n: Name) -> Expr {
    fn go(e: &Expr, n: &Name) -> Expr {
        match e.view() {
            ExprView::App { r#fn, arg } => Expr::app(go(r#fn, n), arg.clone()),
            ExprView::Const { us, .. } => Expr::r#const(n.clone(), us.clone()),
            // `| _ => panic! "function application or constant expected"` (Expr.lean)
            _ => expr_panic(
                "Lean.Expr.replaceFn",
                2537,
                9,
                "function application or constant expected",
            ),
        }
    }
    go(&e, &n)
}
