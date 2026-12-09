//! Lean/Expr.lean, part 3: the `update*!` functions (sharing an unchanged node, as their
//! `implemented_by` versions), eta reduction, sizes, annotations, and the expression builders
//! for logic, `Nat` and `Int`.

use crate::data::kv_map;
use lean_calls::lean::expr as calls;
use lean_obj::{Int, LString, Nat, Value};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::{Name, NameApi, Syntax};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, DataValueView};
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, Literal, LiteralApi};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::prelude::*;
use lean_types::{List, Prod, ProdApi};

type LOption<T> = lean_types::Option<T>;

fn nat(n: u64) -> Nat {
    Nat::from_u64(n)
}
fn name(s: &str) -> Name {
    s.split('.')
        .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
}
fn c(n: &str) -> Expr {
    Expr::r#const(name(n), List::nil())
}
fn cl(n: &str, us: Vec<Level>) -> Expr {
    Expr::r#const(name(n), List::from_vec(us))
}
fn l0() -> Level {
    Level::zero()
}
fn l1() -> Level {
    Level::succ(Level::zero())
}
fn apps(f: Expr, args: Vec<Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}
fn same(a: &Expr, b: &Expr) -> bool {
    a.as_obj().ptr_eq(b.as_obj())
}
macro_rules! orig {
    ($f:ident($($a:expr),*)) => {
        crate::exports::lean_expr::originals::$f($($a),*)
    };
}

// ----- update*! -----

/// `Expr.updateFVar! e fvarIdNew`.
pub fn update_fvar_bang(e: &Expr, new: lean_types::lean::expr::FVarId) -> Expr {
    match e.view() {
        ExprView::Fvar { fvar_id } => {
            if *fvar_id == new {
                e.clone()
            } else {
                Expr::fvar(new)
            }
        }
        _ => orig!(update_fvar_bang(e, new)),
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
pub fn update_forall_e_bang(e: Expr, d: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::ForallE { binder_info, .. } => update_forall(&e, binder_info, d, b),
        _ => orig!(update_forall_e_bang(e, d, b)),
    }
}
/// `Expr.updateLambdaE! e newDomain newBody`.
pub fn update_lambda_e_bang(e: Expr, d: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::Lam { binder_info, .. } => update_lambda(&e, binder_info, d, b),
        _ => orig!(update_lambda_e_bang(e, d, b)),
    }
}
/// `Expr.updateLetE! e newType newVal newBody`.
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
        _ => orig!(update_let_e_bang(e, t, v, b)),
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
                    && !calls::has_loose_b_var(r#fn, &nat(0))
                {
                    return calls::lower_loose_b_vars(r#fn, &nat(1), &nat(1));
                }
            }
            update_lambda(e, binder_info, binder_type.clone(), b2)
        }
        _ => e.clone(),
    }
}
/// `Expr.eta e`: `fun x => f x` to `f`, recursively in the body.
pub fn eta(e: Expr) -> Expr {
    eta_u(&e)
}
/// `Expr.sizeWithoutSharing e`.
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

fn set_bool_option(e: Expr, opt: &str, flag: bool) -> Expr {
    Expr::mdata(kv_map::set_bool(kv_map::empty(), name(opt), flag), e)
}
/// `Expr.setPPExplicit e flag`.
pub fn set_pp_explicit(e: Expr, flag: bool) -> Expr {
    set_bool_option(e, "pp.explicit", flag)
}
/// `Expr.setPPUniverses e flag`.
pub fn set_pp_universes(e: Expr, flag: bool) -> Expr {
    set_bool_option(e, "pp.universes", flag)
}
/// `Expr.setPPPiBinderTypes e flag`.
pub fn set_pp_pi_binder_types(e: Expr, flag: bool) -> Expr {
    set_bool_option(e, "pp.piBinderTypes", flag)
}
/// `Expr.setPPFunBinderTypes e flag`.
pub fn set_pp_fun_binder_types(e: Expr, flag: bool) -> Expr {
    set_bool_option(e, "pp.funBinderTypes", flag)
}
/// `Expr.setPPNumericTypes e flag`.
pub fn set_pp_numeric_types(e: Expr, flag: bool) -> Expr {
    set_bool_option(e, "pp.numericTypes", flag)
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
pub fn mk_annotation(kind: Name, e: Expr) -> Expr {
    Expr::mdata(
        kv_map::insert(kv_map::empty(), kind, DataValue::of_bool(true)),
        e,
    )
}
fn annotation(kind: &Name, e: &Expr) -> Option<Expr> {
    match e.view() {
        ExprView::Mdata { data_0, expr } => (kv_map::size(data_0) == nat(1)
            && kv_map::get_bool(data_0, kind, false))
        .then(|| expr.clone()),
        _ => None,
    }
}
/// `annotation? kind e`.
pub fn annotation_q(kind: &Name, e: &Expr) -> LOption<Expr> {
    LOption::from_option(annotation(kind, e))
}
/// `mkInaccessible e`.
pub fn mk_inaccessible(e: Expr) -> Expr {
    mk_annotation(name("_inaccessible"), e)
}
/// `inaccessible? e`.
pub fn inaccessible_q(e: &Expr) -> LOption<Expr> {
    LOption::from_option(annotation(&name("_inaccessible"), e))
}
fn pattern_with_ref(p: &Expr) -> Option<(Syntax, Expr)> {
    match p.view() {
        ExprView::Mdata { data_0, expr } => {
            match kv_map::find(data_0, &name("_patWithRef")).get() {
                Some(v) => match v.view() {
                    DataValueView::OfSyntax { v } => Some((v.clone(), expr.clone())),
                    _ => None,
                },
                None => None,
            }
        }
        _ => None,
    }
}
/// `patternWithRef? p`.
pub fn pattern_with_ref_q(p: &Expr) -> LOption<Prod<Syntax, Expr>> {
    LOption::from_option(pattern_with_ref(p).map(|(s, e)| Prod::new(s, e)))
}
/// `isPatternWithRef p`.
pub fn is_pattern_with_ref(p: &Expr) -> bool {
    pattern_with_ref(p).is_some()
}
/// `mkPatternWithRef p stx`.
pub fn mk_pattern_with_ref(p: Expr, stx: Syntax) -> Expr {
    if pattern_with_ref(&p).is_some() {
        p
    } else {
        Expr::mdata(
            kv_map::insert(
                kv_map::empty(),
                name("_patWithRef"),
                DataValue::of_syntax(stx),
            ),
            p,
        )
    }
}
/// `patternAnnotation? e`.
pub fn pattern_annotation_q(e: &Expr) -> LOption<Expr> {
    LOption::from_option(
        annotation(&name("_inaccessible"), e).or_else(|| pattern_with_ref(e).map(|(_, e)| e)),
    )
}
/// `mkLHSGoalRaw e`.
pub fn mk_lhs_goal_raw(e: Expr) -> Expr {
    mk_annotation(name("_lhsGoal"), e)
}
fn of_arity(e: &Expr, n: &Name, k: usize) -> bool {
    match e.view() {
        ExprView::Const { decl_name, .. } => k == 0 && decl_name == n,
        ExprView::App { r#fn, .. } => k > 0 && of_arity(r#fn, n, k - 1),
        _ => false,
    }
}
/// `isLHSGoal? e`: the left-hand side of an annotated equation.
pub fn is_lhs_goal_q(e: &Expr) -> LOption<Expr> {
    LOption::from_option(annotation(&name("_lhsGoal"), e).and_then(|e| {
        if of_arity(&e, &name("Eq"), 3) {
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

/// `mkNot p`.
pub fn mk_not(p: Expr) -> Expr {
    Expr::app(c("Not"), p)
}
/// `mkOr p q`.
pub fn mk_or(p: Expr, q: Expr) -> Expr {
    apps(c("Or"), vec![p, q])
}
/// `mkAnd p q`.
pub fn mk_and(p: Expr, q: Expr) -> Expr {
    apps(c("And"), vec![p, q])
}
/// `mkAndN ps`.
pub fn mk_and_n(ps: List<Expr>) -> Expr {
    let v: Vec<Expr> = ps.iter().cloned().collect();
    match v.len() {
        0 => c("True"),
        _ => {
            let mut it = v.into_iter().rev();
            let last = it.next().unwrap();
            it.fold(last, |acc, p| mk_and(p, acc))
        }
    }
}
/// `mkEM p`.
pub fn mk_em(p: Expr) -> Expr {
    Expr::app(c("Classical.em"), p)
}
/// `mkIff p q`.
pub fn mk_iff(p: Expr, q: Expr) -> Expr {
    apps(c("Iff"), vec![p, q])
}
fn nat_ty() -> Expr {
    c("Nat")
}
fn int_ty() -> Expr {
    c("Int")
}
fn inst_h(cls: &str, ty: Expr, inst: Expr) -> Expr {
    apps(cl(cls, vec![l0()]), vec![ty, inst])
}
fn binop(op: &str, ty: Expr, h_inst: Expr) -> Expr {
    apps(
        cl(op, vec![l0(), l0(), l0()]),
        vec![ty.clone(), ty.clone(), ty, h_inst],
    )
}
/// `mkNatSucc a`.
pub fn mk_nat_succ(a: Expr) -> Expr {
    Expr::app(c("Nat.succ"), a)
}
/// `mkNatAdd a b`.
pub fn mk_nat_add(a: Expr, b: Expr) -> Expr {
    apps(
        binop(
            "HAdd.hAdd",
            nat_ty(),
            inst_h("instHAdd", nat_ty(), c("instAddNat")),
        ),
        vec![a, b],
    )
}
/// `mkNatSub a b`.
pub fn mk_nat_sub(a: Expr, b: Expr) -> Expr {
    apps(
        binop(
            "HSub.hSub",
            nat_ty(),
            inst_h("instHSub", nat_ty(), c("instSubNat")),
        ),
        vec![a, b],
    )
}
/// `mkNatMul a b`.
pub fn mk_nat_mul(a: Expr, b: Expr) -> Expr {
    apps(
        binop(
            "HMul.hMul",
            nat_ty(),
            inst_h("instHMul", nat_ty(), c("instMulNat")),
        ),
        vec![a, b],
    )
}
/// `mkNatPow a b`.
pub fn mk_nat_pow(a: Expr, b: Expr) -> Expr {
    let pow = inst_h("instPowNat", nat_ty(), c("instNatPowNat"));
    let hpow = apps(
        cl("instHPow", vec![l0(), l0()]),
        vec![nat_ty(), nat_ty(), pow],
    );
    apps(binop("HPow.hPow", nat_ty(), hpow), vec![a, b])
}
/// `mkNatLE a b`.
pub fn mk_nat_le(a: Expr, b: Expr) -> Expr {
    apps(
        cl("LE.le", vec![l0()]),
        vec![nat_ty(), c("instLENat"), a, b],
    )
}
/// `mkNatEq a b`.
pub fn mk_nat_eq(a: Expr, b: Expr) -> Expr {
    apps(cl("Eq", vec![l1()]), vec![nat_ty(), a, b])
}
/// `mkPropEq a b`.
pub fn mk_prop_eq(a: Expr, b: Expr) -> Expr {
    apps(cl("Eq", vec![l1()]), vec![Expr::sort(l0()), a, b])
}
fn int_neg_fn() -> Expr {
    apps(
        cl("Neg.neg", vec![l0()]),
        vec![int_ty(), c("Int.instNegInt")],
    )
}
fn int_bin(op: &str, cls: &str, inst: &str) -> Expr {
    binop(op, int_ty(), inst_h(cls, int_ty(), c(inst)))
}
/// `mkIntNeg a`.
pub fn mk_int_neg(a: Expr) -> Expr {
    Expr::app(int_neg_fn(), a)
}
/// `mkIntAdd a b`.
pub fn mk_int_add(a: Expr, b: Expr) -> Expr {
    apps(int_bin("HAdd.hAdd", "instHAdd", "Int.instAdd"), vec![a, b])
}
/// `mkIntSub a b`.
pub fn mk_int_sub(a: Expr, b: Expr) -> Expr {
    apps(int_bin("HSub.hSub", "instHSub", "Int.instSub"), vec![a, b])
}
/// `mkIntMul a b`.
pub fn mk_int_mul(a: Expr, b: Expr) -> Expr {
    apps(int_bin("HMul.hMul", "instHMul", "Int.instMul"), vec![a, b])
}
/// `mkIntDiv a b`.
pub fn mk_int_div(a: Expr, b: Expr) -> Expr {
    apps(int_bin("HDiv.hDiv", "instHDiv", "Int.instDiv"), vec![a, b])
}
/// `mkIntMod a b`.
pub fn mk_int_mod(a: Expr, b: Expr) -> Expr {
    apps(int_bin("HMod.hMod", "instHMod", "Int.instMod"), vec![a, b])
}
/// `mkIntNatCast a`.
pub fn mk_int_nat_cast(a: Expr) -> Expr {
    Expr::app(
        apps(
            cl("NatCast.natCast", vec![l0()]),
            vec![int_ty(), c("instNatCastInt")],
        ),
        a,
    )
}
/// `mkIntPowNat a b`.
pub fn mk_int_pow_nat(a: Expr, b: Expr) -> Expr {
    let pow = inst_h("instPowNat", int_ty(), c("Int.instNatPow"));
    let hpow = apps(
        cl("instHPow", vec![l0(), l0()]),
        vec![int_ty(), nat_ty(), pow],
    );
    let f = apps(
        cl("HPow.hPow", vec![l0(), l0(), l0()]),
        vec![int_ty(), nat_ty(), int_ty(), hpow],
    );
    apps(f, vec![a, b])
}
/// `mkIntLE a b`.
pub fn mk_int_le(a: Expr, b: Expr) -> Expr {
    apps(
        cl("LE.le", vec![l0()]),
        vec![int_ty(), c("Int.instLEInt"), a, b],
    )
}
/// `mkIntLT a b`.
pub fn mk_int_lt(a: Expr, b: Expr) -> Expr {
    apps(
        cl("LT.lt", vec![l0()]),
        vec![int_ty(), c("Int.instLTInt"), a, b],
    )
}
/// `mkIntEq a b`.
pub fn mk_int_eq(a: Expr, b: Expr) -> Expr {
    apps(cl("Eq", vec![l1()]), vec![int_ty(), a, b])
}
/// `mkIntDvd a b`.
pub fn mk_int_dvd(a: Expr, b: Expr) -> Expr {
    apps(
        cl("Dvd.dvd", vec![l0()]),
        vec![int_ty(), c("Int.instDvd"), a, b],
    )
}
/// `mkIntLit n`: `OfNat.ofNat Int |n| (instOfNat |n|)`, negated when `n < 0`.
pub fn mk_int_lit(n: &Int) -> Expr {
    let r = Expr::lit(Literal::nat_val(n.nat_abs()));
    let r = apps(
        cl("OfNat.ofNat", vec![l0()]),
        vec![int_ty(), r.clone(), Expr::app(c("instOfNat"), r)],
    );
    if *n < Int::from_i64(0) {
        mk_int_neg(r)
    } else {
        r
    }
}
/// `Expr.replaceFn e declName`: the head constant renamed; neither an application nor a
/// constant panics as the original does.
pub fn replace_fn(e: Expr, n: Name) -> Expr {
    fn go(e: &Expr, n: &Name) -> Option<Expr> {
        match e.view() {
            ExprView::App { r#fn, arg } => Some(Expr::app(go(r#fn, n)?, arg.clone())),
            ExprView::Const { us, .. } => Some(Expr::r#const(n.clone(), us.clone())),
            _ => None,
        }
    }
    match go(&e, &n) {
        Some(r) => r,
        None => orig!(replace_fn(e, n)),
    }
}
