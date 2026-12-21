//! Ports of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/Arith/Linear/Model.lean` and `src/Lean/Meta/Tactic/Grind/Arith/Linear/MBTC.lean`
//! (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0), in part: the values linarith's
//! candidate assignment gives terms (variables, and the int-module terms over them), and the
//! classifiers of model-based theory combination. `mkModel` (`finalizeModel` takes a closure) and
//! `mbtc` (a structure of closures) stay Lean's.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use super::linear_m::get_prime;
use super::reify::{
    is_add_inst, is_homo_mul_inst, is_neg_inst, is_smul_int_inst, is_smul_nat_inst, is_sub_inst,
    is_zero_inst,
};
use crate::grind::arith::model_util::is_interpreted_term;
use crate::grind::handles::Res;
use crate::grind::meta_calls::{infer_type, is_def_eq};
use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Int, Nat, Value};
use lean_types::init::data::rat::basic::Rat;
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView, LiteralView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::linear::types::{State, Struct};
use lean_types::lean::meta::tactic::grind::types::{ENode, Goal};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{GoalM, MetaM};
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_init::arith::init::data::rat::basic as rat;
use slean_rt::containers::{HashMapExt, PersistentArrayExt, PersistentHashMapExt};

name! {
    NEG = "Neg.neg",
    HADD = "HAdd.hAdd",
    HSUB = "HSub.hSub",
    HMUL = "HMul.hMul",
    HSMUL = "HSMul.hSMul",
    HDIV = "HDiv.hDiv",
    ZERO = "Zero.zero",
    ONE = "One.one",
    OF_NAT = "OfNat.ofNat",
    TO_Q = "Lean.Grind.IntModule.OfNatModule.toQ",
    LE = "LE.le",
    LT = "LT.lt",
    DVD = "Dvd.dvd",
}

/// `getAssignment? s e`: the value of `e`'s variable in `s`'s assignment.
pub fn get_assignment_q(s: &Struct, e: &Expr) -> LOption<Rat> {
    let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.var_map());
    let Some(x) = map.find(&ExprPtr::mk(e.clone())) else {
        return LOption::none();
    };
    let a = PersistentArray::<Rat>::cast_ref(s.assignment());
    LOption::from_option(x.to_small().and_then(|i| a.get(i)).cloned())
}

/// `getAssignment?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getAssignment?", boxed)]
pub fn entry_get_assignment_q(s: &Struct, e: &Expr) -> LOption<Rat> {
    get_assignment_q(s, e)
}

/// `hasType type n` (private): `n`'s term has type `type` (at default transparency).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Model.0.Lean.Meta.Grind.Arith.Linear.hasType",
    boxed
)]
pub fn has_type(m: &mut MetaM<'_>, ty: Expr, n: ENode) -> Res<bool> {
    m.with_transparency(TransparencyMode::Default, |m| {
        let t = infer_type(m, n.self_().clone())?;
        is_def_eq(m, t, ty)
    })
}

/// `toQ? e` (private).
fn to_q(e: &Expr) -> Option<Expr> {
    let (head, args) = spine(e);
    app_of(&head, &args, TO_Q.get(), 3).map(|a| a[2].clone())
}

/// `toQ?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Model.0.Lean.Meta.Grind.Arith.Linear.toQ?",
    boxed
)]
pub fn entry_to_q_q(e: &Expr) -> LOption<Expr> {
    LOption::from_option(to_q(e))
}

/// `evalTermWith?.go e`: the value of a linear term built from `+`, `-`, numeral products and
/// scalar multiplications, its atoms valued by `val`; `None` is `failure`.
fn eval_go(
    m: &mut MetaM<'_>,
    e: &Expr,
    s: &Struct,
    val: &dyn Fn(&Expr) -> Option<Rat>,
) -> Res<Option<Rat>> {
    if let Some(v) = val(e) {
        return Ok(Some(v));
    }
    let (head, args) = spine(e);
    if let Some([_, i, a]) = app_of(&head, &args, NEG.get(), 3) {
        if !is_neg_inst(s, i) {
            return Ok(None);
        }
        let a = a.clone();
        return Ok(eval_go(m, &a, s, val)?.map(rat::neg));
    }
    let bin = |m: &mut MetaM<'_>, a: &Expr, b: &Expr, f: fn(Rat, Rat) -> Rat| -> Res<Option<Rat>> {
        let Some(va) = eval_go(m, a, s, val)? else {
            return Ok(None);
        };
        let Some(vb) = eval_go(m, b, s, val)? else {
            return Ok(None);
        };
        Ok(Some(f(va, vb)))
    };
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HADD.get(), 6) {
        if !is_add_inst(s, i) {
            return Ok(None);
        }
        let (a, b) = (a.clone(), b.clone());
        return bin(m, &a, &b, rat::add);
    }
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HSUB.get(), 6) {
        if !is_sub_inst(s, i) {
            return Ok(None);
        }
        let (a, b) = (a.clone(), b.clone());
        return bin(m, &a, &b, rat::sub);
    }
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HMUL.get(), 6) {
        if !is_homo_mul_inst(s, i) {
            return Ok(None);
        }
        let (a, b) = (a.clone(), b.clone());
        return bin(m, &a, &b, |x, y| rat::mul(&x, y));
    }
    if let Some([_, _, _, i, a, b]) = app_of(&head, &args, HSMUL.get(), 6) {
        let (i, a, b) = (i.clone(), a.clone(), b.clone());
        let k = if is_smul_int_inst(s, &i) {
            let Some(k) = crate::meta::lit_values::exports::get_int_value_q(m, a)?
                .get()
                .cloned()
            else {
                return Ok(None);
            };
            rat::of_int(k)
        } else if is_smul_nat_inst(s, &i) {
            let Some(k) = crate::meta::lit_values::exports::get_nat_value_q(m, &a)?
                .get()
                .cloned()
            else {
                return Ok(None);
            };
            rat::of_int(k.to_int())
        } else {
            return Ok(None);
        };
        let Some(vb) = eval_go(m, &b, s, val)? else {
            return Ok(None);
        };
        return Ok(Some(rat::mul(&k, vb)));
    }
    if let Some([_, i]) = app_of(&head, &args, ZERO.get(), 2) {
        return Ok(if is_zero_inst(s, i) {
            Some(rat::of_int(Int::from_i64(0)))
        } else {
            None
        });
    }
    if let Some([_, n, _]) = app_of(&head, &args, OF_NAT.get(), 3) {
        let n = n.clone();
        return Ok(crate::meta::lit_values::exports::get_nat_value_q(m, &n)?
            .get()
            .map(|k| rat::of_int(k.to_int())));
    }
    Ok(None)
}

/// `evalTermAt? e s model` (private): a term processed by `internalize` but not added to any
/// constraint, evaluated over the model.
pub fn eval_term_at_q(
    m: &mut MetaM<'_>,
    e: &Expr,
    s: &Struct,
    model: &HashMap<Expr, Rat>,
) -> Res<LOption<Rat>> {
    Ok(LOption::from_option(eval_go(m, e, s, &|e| {
        model.get(e).cloned()
    })?))
}

/// `evalTerm? s e`: `e` evaluated over the current assignment of the linarith variables.
pub fn eval_term_q(m: &mut MetaM<'_>, s: &Struct, e: &Expr) -> Res<Option<Rat>> {
    eval_go(m, e, s, &|e| get_assignment_q(s, e).get().cloned())
}

fn state_of_goal(goal: &Goal) -> Option<State> {
    let id = crate::lean_globals::lean::meta::tactic::grind::arith::linear::types::LINEAR_EXT
        .get()
        .id()
        .to_small()?;
    goal.to_goal_state()
        .sstates()
        .get(id)
        .map(|o| State::from_obj(o.clone()))
}

/// `assignTerms goal structId model` (private): the structure's other terms evaluated over the
/// model.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Model.0.Lean.Meta.Grind.Arith.Linear.assignTerms",
    boxed
)]
pub fn assign_terms(
    m: &mut MetaM<'_>,
    goal: &Goal,
    struct_id: &Nat,
    model: HashMap<Expr, Rat>,
) -> Res<HashMap<Expr, Rat>> {
    let Some(s) = state_of_goal(goal) else {
        return crate::grind::handles::panic_m(
            "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
        );
    };
    let Some(st) = struct_id
        .to_small()
        .and_then(|i| s.structs().get(i))
        .cloned()
    else {
        return crate::grind::handles::panic_m(
            "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
        );
    };
    let entries = PersistentArray::<Prod<Expr, Nat>>::cast_ref(s.expr_to_struct_id_entries());
    let entries: Vec<(Expr, Nat)> = entries.foldl(Vec::new(), |mut v, p| {
        v.push((p.fst().clone(), p.snd().clone()));
        v
    });
    let mut model = model;
    for (e, sid) in entries {
        if *struct_id == sid && model.get(&e).is_none() {
            if let Some(v) = eval_term_at_q(m, &e, &st, &model)?.get().cloned() {
                model = crate::grind::arith::model_util::assign_eqc(goal, &e, &v, model);
            }
        }
    }
    Ok(model)
}

/// `toRatValue? a` (private): the value of a numeral (`0`, `1`, literals, negation and division
/// of numerals).
fn to_rat_value(a: &Expr) -> Option<Rat> {
    // `isAppOfArity` and `getArg!`: the spine as it is, no `cleanupAnnotations`.
    let (head, args) = {
        use crate::core::rt::views::ExprExt;
        (a.get_app_fn().clone(), a.get_app_args())
    };
    if app_of(&head, &args, ZERO.get(), 2).is_some() {
        return Some(rat::of_int(Int::from_i64(0)));
    }
    if app_of(&head, &args, ONE.get(), 2).is_some() {
        return Some(rat::of_int(Int::from_i64(1)));
    }
    if let Some([_, n, _]) = app_of(&head, &args, OF_NAT.get(), 3) {
        return to_rat_value(n);
    }
    if let Some([_, _, x]) = app_of(&head, &args, NEG.get(), 3) {
        return to_rat_value(x).map(rat::neg);
    }
    if let Some([_, _, _, _, x, y]) = app_of(&head, &args, HDIV.get(), 6) {
        let vx = to_rat_value(x)?;
        let vy = to_rat_value(y)?;
        return Some(rat::div(&vx, vy));
    }
    if let ExprView::Lit { a0 } = a.view()
        && let LiteralView::NatVal { val } = a0.view()
    {
        return Some(rat::mk_rat(val.to_int(), Nat::small(1)));
    }
    None
}

/// `toRatValue?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.MBTC.0.Lean.Meta.Grind.Arith.Linear.toRatValue?"
)]
pub fn entry_to_rat_value_q(a: Expr) -> LOption<Rat> {
    LOption::from_option(to_rat_value(&a))
}

/// `getAssignmentExt? s a` (private).
fn get_assignment_ext(m: &mut MetaM<'_>, s: &Struct, a: &Expr) -> Res<Option<Rat>> {
    if let Some(v) = to_rat_value(a) {
        return Ok(Some(v));
    }
    // `a` may be a linear term such as `2 * x`, which is not a variable.
    eval_term_q(m, s, a)
}

/// `hasTheoryVar e` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.MBTC.0.Lean.Meta.Grind.Arith.Linear.hasTheoryVar", boxed, red_arg(x0, x1 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn has_theory_var(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    Ok(crate::grind::solver_ext::entry_has_term_at_root(
        g,
        ::lean_obj::Value::cast_ref(::lean_obj::Value::as_obj(
            crate::lean_globals::lean::meta::tactic::grind::arith::linear::types::LINEAR_EXT.get(),
        )),
        e.clone(),
    )? || to_rat_value(&e).is_some())
}

/// `isInterpreted e` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.MBTC.0.Lean.Meta.Grind.Arith.Linear.isInterpreted",
    boxed,
    red_arg(x0 borrowed, void),
    red_arg_boxed
)]
pub fn is_interpreted(_g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    if is_interpreted_term(e) {
        return Ok(true);
    }
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    Ok(matches!(f.view(), ExprView::Const { decl_name, .. }
        if decl_name == LE.get() || decl_name == LT.get() || decl_name == DVD.get()))
}

/// `eqAssignment a b` (private): equal values in the (linearly ordered) structure of `a` or `b`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.MBTC.0.Lean.Meta.Grind.Arith.Linear.eqAssignment", boxed, red_arg(x0, x1, x2 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn eq_assignment(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<bool> {
    let st = get_prime(g)?;
    let ids = PersistentHashMap::<ExprPtr, Nat>::cast_ref(st.expr_to_struct_id());
    let id1 = ids.find(&ExprPtr::mk(a.clone())).cloned();
    let st2 = get_prime(g)?;
    let ids2 = PersistentHashMap::<ExprPtr, Nat>::cast_ref(st2.expr_to_struct_id());
    let id2 = ids2.find(&ExprPtr::mk(b.clone())).cloned();
    let Some(sid) = id1.or(id2) else {
        return Ok(false);
    };
    let st3 = get_prime(g)?;
    let Some(s) = sid.to_small().and_then(|i| st3.structs().get(i)).cloned() else {
        return crate::grind::handles::panic_m(
            "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
        );
    };
    if s.is_linear_inst_q().get().is_none() {
        return Ok(false);
    }
    let Some(v1) = get_assignment_ext(crate::grind::handles::meta(g), &s, &a)? else {
        return Ok(false);
    };
    let Some(v2) = get_assignment_ext(crate::grind::handles::meta(g), &s, &b)? else {
        return Ok(false);
    };
    Ok(
        ::lean_types::init::data::rat::basic::inst_decidable_eq_rat_dec_eq::<
            crate::data::derive_rt::Rt,
        >(&v1, &v2),
    )
}

/// `evalTermAt?`'s C entry signature (`e` owned).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Model.0.Lean.Meta.Grind.Arith.Linear.evalTermAt?",
    boxed
)]
pub fn entry_eval_term_at_q(
    m: &mut MetaM<'_>,
    e: Expr,
    s: &Struct,
    model: HashMap<Expr, Rat>,
) -> Res<LOption<Rat>> {
    let model = &model;
    eval_term_at_q(m, &e, s, model)
}

crate::name! {
    CLS_LINARITH_MODEL = "grind.linarith.model",
}

/// `mkModel goal structId`: a model of the structure's constraints (its variables' assignment over
/// the roots of its type, the terms used only as markers, the `toQ a` terms), finalized over the
/// structure's type and traced.
pub fn mk_model(
    m: &mut MetaM<'_>,
    goal: &Goal,
    struct_id: &Nat,
) -> Res<lean_obj::LArray<Prod<Expr, Rat>>> {
    use lean_types::lean::meta::tactic::grind::arith::linear::types::StructApi;
    use lean_types::lean::meta::tactic::grind::types::{ENodeApi, GoalApi, GoalStateApi};
    let Some(s) = state_of_goal(goal).and_then(|st| {
        struct_id
            .to_small()
            .and_then(|i| st.structs().get(i))
            .cloned()
    }) else {
        return crate::grind::handles::panic_m(
            "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
        );
    };
    let exprs: Vec<Expr> = PersistentArray::<Expr>::cast_ref(goal.to_goal_state().exprs()).foldl(
        Vec::new(),
        |mut v, e| {
            v.push(e.clone());
            v
        },
    );
    let mut model = HashMap::<Expr, Rat>::empty();
    for e in &exprs {
        let node = crate::grind::goal_types::goal_get_enode(m, goal, e.clone())?;
        if !lean_obj::Obj::ptr_eq(node.self_().obj(), node.root().obj()) {
            continue;
        }
        if has_type(m, s.r#type().clone(), node.clone())? {
            if let Some(v) = get_assignment_q(&s, node.self_()).get() {
                model = crate::grind::arith::model_util::assign_eqc(goal, node.self_(), v, model);
            }
        }
    }
    let mut model = assign_terms(m, goal, struct_id, model)?;
    for e in &exprs {
        let node = crate::grind::goal_types::goal_get_enode(m, goal, e.clone())?;
        let i = node.self_().clone();
        let Some(n) = to_q(&i) else { continue };
        if model.get(&n).is_none() {
            if let Some(v) = model.get(&i).cloned() {
                model = crate::grind::arith::model_util::assign_eqc(goal, &n, &v, model);
            }
        }
    }
    let ty = s.r#type().clone();
    let mut is_target =
        |m: &mut MetaM<'_>, n: &lean_types::lean::meta::tactic::grind::types::ENode| {
            has_type(m, ty.clone(), n.clone())
        };
    let r = crate::grind::arith::model_util::finalize_model(m, goal, &mut is_target, model)?;
    crate::grind::arith::model_util::trace_model(m, CLS_LINARITH_MODEL.get(), &r)?;
    Ok(r)
}

/// `mkModel`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkModel", boxed)]
pub fn entry_mk_model(
    m: &mut MetaM<'_>,
    goal: &Goal,
    struct_id: &Nat,
) -> Res<lean_obj::LArray<Prod<Expr, Rat>>> {
    mk_model(m, goal, struct_id)
}

/// `getAssignmentExt?`'s C entry signature (v4.38 runs in `MetaM`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.MBTC.0.Lean.Meta.Grind.Arith.Linear.getAssignmentExt?",
    boxed
)]
pub fn entry_get_assignment_ext(
    m: &mut lean_types::monad::MetaM<'_>,
    s: Struct,
    a: Expr,
) -> Result<LOption<Rat>, lean_types::lean::exception::Exception> {
    Ok(LOption::from_option(get_assignment_ext(m, &s, &a)?))
}
