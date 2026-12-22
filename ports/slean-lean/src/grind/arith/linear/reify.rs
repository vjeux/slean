//! Ports of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/Reify.lean` and
//! `src/Lean/Meta/Tactic/Grind/Arith/Linear/Internalize.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): linarith's
//! reification of int-module terms as linear expressions (other terms become variables), and its
//! internalization hook.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use super::linear_m::{get_struct, run, set_term_struct_id};
use super::var::mk_var;
use crate::core::rt::message::indent_expr;
use crate::grind::handles::{Res, config, meta, report_issue, throw_error, trace};
use crate::grind::meta_calls::{infer_type, is_def_eq_d};
use crate::m;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::monad::MonadHandle;
use lean_types::init::grind::ordered::linarith::Expr as LinExpr;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::arith::linear::of_nat_module::Context as NatContext;
use lean_types::lean::meta::tactic::grind::arith::linear::types::Struct;
use lean_types::lean::meta::tactic::grind::theorems::Origin;
use lean_types::lean::meta::tactic::grind::types::{EMatchDiagSource, SplitSource};
use lean_types::monad::{GoalM, LinearM, OfNatModuleM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

name! {
    HADD = "HAdd.hAdd",
    HSUB = "HSub.hSub",
    HMUL = "HMul.hMul",
    HSMUL = "HSMul.hSMul",
    NEG = "Neg.neg",
    ZERO = "Zero.zero",
    ONE = "One.one",
    OF_NAT = "OfNat.ofNat",
    NAT_CAST = "NatCast.natCast",
    INT_CAST = "IntCast.intCast",
    LT = "LT.lt",
    LE = "LE.le",
    HDIV = "HDiv.hDiv",
    HMOD = "HMod.hMod",
    TO_Q = "Lean.Grind.IntModule.OfNatModule.toQ",
    NAT_CAST_NONNEG = "Lean.Grind.OrderedRing.natCast_nonneg",
    CLS_INTERNALIZE = "grind.linarith.internalize",
}

/// `e.appArg!`, panicking as Lean does on a non-application.
fn app_arg(e: &Expr) -> Option<&Expr> {
    match e.view() {
        ExprView::App { arg, .. } => Some(arg),
        _ => None,
    }
}

fn same_arg(f: &Expr, inst: &Expr) -> bool {
    app_arg(f).is_some_and(|a| a.ptr_eq(inst))
}

/// `isAddInst struct inst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.isAddInst", boxed)]
pub fn is_add_inst(s: &Struct, inst: &Expr) -> bool {
    same_arg(s.add_fn(), inst)
}

/// `isZeroInst struct inst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.isZeroInst", boxed)]
pub fn is_zero_inst(s: &Struct, inst: &Expr) -> bool {
    same_arg(s.zero(), inst)
}

/// `isSMulIntInst struct inst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.isSMulIntInst", boxed)]
pub fn is_smul_int_inst(s: &Struct, inst: &Expr) -> bool {
    same_arg(s.zsmul_fn(), inst)
}

/// `isSMulNatInst struct inst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.isSMulNatInst", boxed)]
pub fn is_smul_nat_inst(s: &Struct, inst: &Expr) -> bool {
    same_arg(s.nsmul_fn(), inst)
}

/// `isHomoMulInst struct inst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.isHomoMulInst", boxed)]
pub fn is_homo_mul_inst(s: &Struct, inst: &Expr) -> bool {
    s.homomul_fn_q().get().is_some_and(|f| f.ptr_eq(inst))
}

/// `isHSMulIntInst struct inst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.isHSMulIntInst", boxed)]
pub fn is_hsmul_int_inst(s: &Struct, inst: &Expr) -> bool {
    s.zsmul_fn_q().get().is_some_and(|f| same_arg(f, inst))
}

/// `isHSMulNatInst struct inst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.isHSMulNatInst", boxed)]
pub fn is_hsmul_nat_inst(s: &Struct, inst: &Expr) -> bool {
    s.nsmul_fn_q().get().is_some_and(|f| same_arg(f, inst))
}

/// `isSubInst struct inst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.isSubInst", boxed)]
pub fn is_sub_inst(s: &Struct, inst: &Expr) -> bool {
    same_arg(s.sub_fn(), inst)
}

/// `isNegInst struct inst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.isNegInst", boxed)]
pub fn is_neg_inst(s: &Struct, inst: &Expr) -> bool {
    same_arg(s.neg_fn(), inst)
}

/// `reportInstIssue e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.reportInstIssue", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn report_inst_issue(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    report_issue(
        g,
        m!(
            "`grind linarith` term with unexpected instance",
            indent_expr(&e)
        ),
    )
}

fn get_bang(o: &LOption<Expr>) -> Res<Expr> {
    match o.get() {
        Some(e) => Ok(e.clone()),
        None => crate::grind::handles::panic_m(
            "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none",
        ),
    }
}

/// `assertNatCastNonneg a` (private): `0 ≤ ↑a` in an ordered ring with a lawful `<`.
fn assert_nat_cast_nonneg(m: &mut LinearM<'_>, a: Expr) -> Res<()> {
    let s = get_struct(m)?;
    let Some(lawful) = s.lawful_order_lt_inst_q().get().cloned() else {
        return Ok(());
    };
    let c = Expr::r#const(
        NAT_CAST_NONNEG.get().clone(),
        List::from_vec(vec![s.u().clone()]),
    );
    let args = [
        s.r#type().clone(),
        get_bang(s.ring_inst_q())?,
        get_bang(s.le_inst_q())?,
        get_bang(s.lt_inst_q())?,
        lawful,
        get_bang(s.is_preorder_inst_q())?,
        get_bang(s.ordered_ring_inst_q())?,
        a.clone(),
    ];
    let h = args.into_iter().fold(c, Expr::app);
    let ty = infer_type(meta(m.inner_mut()), h.clone())?;
    let generation = crate::grind::goal_types::get_generation(m.inner_mut(), &a)?;
    crate::grind::goal_limits::add_new_raw_fact(
        m.inner_mut(),
        h,
        ty,
        generation,
        SplitSource::ematch(Origin::decl(NAT_CAST_NONNEG.get().clone())),
        EMatchDiagSource::other(),
    )?;
    Ok(())
}

/// `reify?.toVar e`.
fn to_var(m: &mut LinearM<'_>, e: Expr) -> Res<LinExpr> {
    if !crate::grind::goal_types::already_internalized(m.inner_mut(), &e)? {
        return throw_error(
            m.inner_mut(),
            m!(
                "`grind` internal error, linarith term has not been internalized",
                indent_expr(&e)
            ),
        );
    }
    Ok(LinExpr::var(mk_var(m, e, true)?))
}

/// `reify?.asVar e`.
fn as_var(m: &mut LinearM<'_>, e: Expr) -> Res<LinExpr> {
    report_inst_issue(m.inner_mut(), e.clone())?;
    to_var(m, e)
}

/// `reify?.isOfNatZero e`.
fn is_of_nat_zero(m: &mut LinearM<'_>, e: &Expr) -> Res<bool> {
    let z = get_struct(m)?.of_nat_zero().clone();
    is_def_eq_d(meta(m.inner_mut()), e.clone(), z)
}

/// `reify?.processSMul i a b`.
fn process_smul(m: &mut LinearM<'_>, i: &Expr, a: &Expr, b: &Expr) -> Res<Option<LinExpr>> {
    let s = get_struct(m)?;
    if is_smul_int_inst(&s, i) {
        let Some(k) =
            crate::meta::lit_values::exports::get_int_value_q(meta(m.inner_mut()), a.clone())?
                .get()
                .cloned()
        else {
            return Ok(None);
        };
        return Ok(Some(LinExpr::int_mul(k, go(m, b.clone())?)));
    }
    if is_smul_nat_inst(&s, i) {
        let Some(k) = crate::meta::lit_values::exports::get_nat_value_q(meta(m.inner_mut()), a)?
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        return Ok(Some(LinExpr::nat_mul(k, go(m, b.clone())?)));
    }
    Ok(None)
}

/// `reify?.go e`: a subterm (an unexpected instance reported and its term made a variable).
fn go(m: &mut LinearM<'_>, e: Expr) -> Res<LinExpr> {
    let (head, args) = spine(&e);
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HADD.get(), 6) {
        let (i, a, b) = (i.clone(), a.clone(), b.clone());
        if is_add_inst(&get_struct(m)?, &i) {
            let ra = go(m, a)?;
            return Ok(LinExpr::add(ra, go(m, b)?));
        }
        return as_var(m, e);
    }
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HSUB.get(), 6) {
        let (i, a, b) = (i.clone(), a.clone(), b.clone());
        if is_sub_inst(&get_struct(m)?, &i) {
            let ra = go(m, a)?;
            return Ok(LinExpr::sub(ra, go(m, b)?));
        }
        return as_var(m, e);
    }
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HSMUL.get(), 6) {
        let (i, a, b) = (i.clone(), a.clone(), b.clone());
        return match process_smul(m, &i, &a, &b)? {
            Some(r) => Ok(r),
            None => as_var(m, e),
        };
    }
    if let Some([_, i, a]) = app_of(&head, &args, NEG.get(), 3) {
        let (i, a) = (i.clone(), a.clone());
        if is_neg_inst(&get_struct(m)?, &i) {
            return Ok(LinExpr::neg(go(m, a)?));
        }
        return as_var(m, e);
    }
    if let Some([_, i]) = app_of(&head, &args, ZERO.get(), 2) {
        let i = i.clone();
        if is_zero_inst(&get_struct(m)?, &i) {
            return Ok(LinExpr::zero());
        }
        return as_var(m, e);
    }
    if app_of(&head, &args, OF_NAT.get(), 3).is_some() {
        if is_of_nat_zero(m, &e)? {
            return Ok(LinExpr::zero());
        }
        return to_var(m, e);
    }
    if let Some([_, _, a]) = app_of(&head, &args, NAT_CAST.get(), 3) {
        let a = a.clone();
        if get_struct(m)?.ordered_ring_inst_q().get().is_some() {
            assert_nat_cast_nonneg(m, a)?;
        }
        return to_var(m, e);
    }
    to_var(m, e)
}

/// `reify? e skipVar`: `e` as a linear expression; at the top, a non-arithmetic term (or one
/// with an unexpected instance) is `none` when `skipVar`, else a variable.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.reify?", boxed)]
pub fn reify_q(m: &mut LinearM<'_>, e: Expr, skip_var: bool) -> Res<LOption<LinExpr>> {
    let to_top_var = |m: &mut LinearM<'_>, e: Expr| -> Res<LOption<LinExpr>> {
        if skip_var {
            Ok(LOption::none())
        } else {
            Ok(LOption::some(to_var(m, e)?))
        }
    };
    let as_top_var = |m: &mut LinearM<'_>, e: Expr| -> Res<LOption<LinExpr>> {
        report_inst_issue(m.inner_mut(), e.clone())?;
        if skip_var {
            Ok(LOption::none())
        } else {
            Ok(LOption::some(as_var(m, e)?))
        }
    };
    let (head, args) = spine(&e);
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HADD.get(), 6) {
        let (i, a, b) = (i.clone(), a.clone(), b.clone());
        if is_add_inst(&get_struct(m)?, &i) {
            let ra = go(m, a)?;
            return Ok(LOption::some(LinExpr::add(ra, go(m, b)?)));
        }
        return as_top_var(m, e);
    }
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HSUB.get(), 6) {
        let (i, a, b) = (i.clone(), a.clone(), b.clone());
        if is_sub_inst(&get_struct(m)?, &i) {
            let ra = go(m, a)?;
            return Ok(LOption::some(LinExpr::sub(ra, go(m, b)?)));
        }
        return as_top_var(m, e);
    }
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HSMUL.get(), 6) {
        let (i, a, b) = (i.clone(), a.clone(), b.clone());
        return match process_smul(m, &i, &a, &b)? {
            Some(r) => Ok(LOption::some(r)),
            None => as_top_var(m, e),
        };
    }
    if let Some([_, i, a]) = app_of(&head, &args, NEG.get(), 3) {
        let (i, a) = (i.clone(), a.clone());
        if is_neg_inst(&get_struct(m)?, &i) {
            return Ok(LOption::some(LinExpr::neg(go(m, a)?)));
        }
        return as_top_var(m, e);
    }
    if let Some([_, i]) = app_of(&head, &args, ZERO.get(), 2) {
        let i = i.clone();
        if is_zero_inst(&get_struct(m)?, &i) {
            return Ok(LOption::some(LinExpr::zero()));
        }
        return as_top_var(m, e);
    }
    if app_of(&head, &args, OF_NAT.get(), 3).is_some() {
        if is_of_nat_zero(m, &e)? {
            return Ok(LOption::some(LinExpr::zero()));
        }
        return as_top_var(m, e);
    }
    if let Some([_, _, a]) = app_of(&head, &args, NAT_CAST.get(), 3) {
        let a = a.clone();
        if get_struct(m)?.ordered_ring_inst_q().get().is_some() {
            assert_nat_cast_nonneg(m, a)?;
        }
        return to_top_var(m, e);
    }
    to_top_var(m, e)
}

/// `getType? e` (Internalize.lean, private): the carrier type of a linarith atom.
fn get_type_q(e: &Expr) -> Option<Expr> {
    let (head, args) = spine(e);
    for (f, n, i) in [
        (HADD.get(), 6, 2),
        (HSUB.get(), 6, 2),
        (HMUL.get(), 6, 2),
        (HSMUL.get(), 6, 2),
        (NEG.get(), 3, 0),
        (ZERO.get(), 2, 0),
        (ONE.get(), 2, 0),
        (OF_NAT.get(), 3, 0),
        (NAT_CAST.get(), 3, 0),
        (INT_CAST.get(), 3, 0),
    ] {
        if let Some(a) = app_of(&head, &args, f, n) {
            return Some(a[i].clone());
        }
    }
    None
}

<<<<<<< branch
/// `getType?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Internalize.0.Lean.Meta.Grind.Arith.Linear.getType?",
    boxed
)]
pub fn entry_get_type_q(e: &Expr) -> LOption<Expr> {
    LOption::from_option(get_type_q(e))
}

||||||| base
/// `getType?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Internalize.0.Lean.Meta.Grind.Arith.Linear.getType?"
)]
pub fn entry_get_type_q(e: Expr) -> LOption<Expr> {
    LOption::from_option(get_type_q(&e))
}

=======
>>>>>>> main
/// `isForbiddenParent parent?` (private): no parent, an arithmetic one, an order atom, `/`, `%`
/// or `OfNatModule.toQ`.
<<<<<<< branch
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Internalize.0.Lean.Meta.Grind.Arith.Linear.isForbiddenParent",
    boxed
)]
pub fn is_forbidden_parent(parent: &LOption<Expr>) -> bool {
||||||| base
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Internalize.0.Lean.Meta.Grind.Arith.Linear.isForbiddenParent",
    boxed
)]
pub fn is_forbidden_parent(parent: LOption<Expr>) -> bool {
=======
pub fn is_forbidden_parent(parent: LOption<Expr>) -> bool {
>>>>>>> main
    let Some(p) = parent.get() else {
        return true;
    };
    if get_type_q(p).is_some() {
        return true;
    }
    let (head, args) = spine(p);
    app_of(&head, &args, LT.get(), 4).is_some()
        || app_of(&head, &args, LE.get(), 4).is_some()
        || app_of(&head, &args, HDIV.get(), 6).is_some()
        || app_of(&head, &args, HMOD.get(), 6).is_some()
        || app_of(&head, &args, TO_Q.get(), 3).is_some()
}

/// `markVars.isNumeral e`.
fn is_numeral(e: &Expr) -> bool {
    let (head, args) = spine(e);
    if let Some([_, _, a]) = app_of(&head, &args, NEG.get(), 3) {
        return is_numeral(a);
    }
    if let Some([_, n, _]) = app_of(&head, &args, OF_NAT.get(), 3) {
        return crate::grind::arith::util::is_nat_num(n);
    }
    false
}

fn mark_var(m: &mut LinearM<'_>, e: Expr) -> Res<()> {
    mk_var(m, e, true).map(|_| ())
}

/// `markVars e`: the variables of an int-module term (multiplication by numerals and scalars
/// looked through).
pub fn mark_vars(m: &mut LinearM<'_>, e: Expr) -> Res<()> {
    let (head, args) = spine(&e);
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HADD.get(), 6) {
        let (i, a, b) = (i.clone(), a.clone(), b.clone());
        if is_add_inst(&get_struct(m)?, &i) {
            mark_vars(m, a)?;
            return mark_vars(m, b);
        }
        return mark_var(m, e);
    }
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HSUB.get(), 6) {
        let (i, a, b) = (i.clone(), a.clone(), b.clone());
        if is_sub_inst(&get_struct(m)?, &i) {
            mark_vars(m, a)?;
            return mark_vars(m, b);
        }
        return mark_var(m, e);
    }
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HMUL.get(), 6) {
        let (i, a, b) = (i.clone(), a.clone(), b.clone());
        if is_homo_mul_inst(&get_struct(m)?, &i) {
            if is_numeral(&a) {
                return mark_var(m, b);
            }
            if is_numeral(&b) {
                return mark_var(m, a);
            }
            mark_var(m, a)?;
            mark_var(m, b)?;
            return mark_var(m, e);
        }
        return mark_var(m, e);
    }
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HSMUL.get(), 6) {
        let (i, a, b) = (i.clone(), a.clone(), b.clone());
        let s = get_struct(m)?;
        if is_smul_int_inst(&s, &i)
            && crate::meta::lit_values::is_int_value(meta(m.inner_mut()), &a)?
        {
            return mark_var(m, b);
        }
        if is_smul_nat_inst(&s, &i)
            && crate::meta::lit_values::is_nat_value(meta(m.inner_mut()), &a)?
        {
            return mark_var(m, b);
        }
        return mark_var(m, e);
    }
    if let Some([_, _, a]) = app_of(&head, &args, NEG.get(), 3) {
        let a = a.clone();
        return mark_vars(m, a);
    }
    if app_of(&head, &args, ZERO.get(), 2).is_some()
        || app_of(&head, &args, OF_NAT.get(), 3).is_some()
    {
        return Ok(());
    }
    mark_var(m, e)
}

/// `internalize e parent?`: linarith's internalization hook.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.internalize", boxed)]
pub fn internalize(g: &mut GoalM<'_>, e: Expr, parent: &LOption<Expr>) -> Res<()> {
    if !config(g).linarith() {
        return Ok(());
    }
    if crate::grind::arith::util::is_int_module_virtual_parent(parent) {
        return Ok(());
    }
    let Some(ty) = get_type_q(&e) else {
        return Ok(());
    };
    if is_forbidden_parent(parent) {
        return Ok(());
    }
    if let Some(struct_id) = crate::grind::arith::linear::struct_id::get_struct_id_q(g, ty.clone())?
        .get()
        .cloned()
    {
        return run(g, struct_id, |m| {
            let e2 = e.clone();
            trace(m.inner_mut(), CLS_INTERNALIZE.get(), |_| Ok(m!(e2.clone())))?;
            set_term_struct_id(m, e.clone())?;
            crate::grind::solver_ext::entry_mark_term(
                m.inner_mut(),
                ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(crate::lean_globals::lean::meta::tactic::grind::arith::linear::types::LINEAR_EXT.get().clone())),
                e.clone(),
            )?;
            mark_vars(m, e.clone())
        });
    }
    let Some(nat_struct_id) = crate::grind::arith::linear::struct_id::get_nat_struct_id_q(g, ty)?
        .get()
        .cloned()
    else {
        return Ok(());
    };
    let ctx = NatContext::mk(nat_struct_id);
    let mut m = OfNatModuleM::new(&ctx, g.reborrow());
    let e2 = crate::grind::arith::linear::of_nat_module::of_nat_module(&mut m, e.clone())?
        .fst()
        .clone();
    let e3 = e.clone();
    trace(m.inner_mut(), CLS_INTERNALIZE.get(), |_| {
        Ok(m!(e3.clone(), " ==> ", e2.clone()))
    })?;
    crate::grind::solver_ext::entry_mark_term(
        m.inner_mut(),
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            crate::lean_globals::lean::meta::tactic::grind::arith::linear::types::LINEAR_EXT
                .get()
                .clone(),
        )),
        e,
    )?;
    Ok(())
}

#[allow(dead_code)]
fn _n(_: Name) {}
