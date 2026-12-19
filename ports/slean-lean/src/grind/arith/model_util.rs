//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/ModelUtil.lean`: the counterexample
//! helpers of `linarith` and `cutsat` (`assignEqc`, `pickUnusedValue`, the unassigned targets'
//! values, `finalizeModel`'s sorted model). `isInterpretedTerm` and `traceModel` stay Lean's.
//!
//! Safe code over the `MetaM` handle, lean-types views and lean-containers; entries from export!.

use crate::grind::handles::Res;
use crate::meta::expr_match::safe::app_args;
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, Obj, Value};
use lean_types::Prod;
use lean_types::init::data::rat::basic::{Rat, RatApi};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::types::{
    ENode, ENodeApi, Goal, GoalApi, GoalStateApi, ParentSet,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_rt::containers::{HashMapExt, PersistentArrayExt, PersistentHashMapExt};

crate::name! {
    EQ = "Eq",
    FALSE = "False",
}

type Model = HashMap<Expr, Rat>;

fn rat_is_int(v: &Rat, i: &Int) -> bool {
    *v.den() == lean_obj::Nat::small(1) && v.num() == i
}

/// `satisfyDiseqs goal a e v` (private): no asserted disequality on `e` is falsified by `e := v`.
fn satisfy_diseqs(goal: &Goal, a: &Model, e: &Expr, v: &Int) -> bool {
    let parents_owned: ParentSet;
    let parents = if let Some(ps) = crate::grind::egraph_store::goal_get_parents(goal, e) {
        parents_owned = ps;
        &parents_owned
    } else {
        let map = PersistentHashMap::<ExprPtr, ParentSet>::cast_ref(goal.to_goal_state().parents());
        let Some(ps) = map.find(&ExprPtr::mk(e.clone())) else {
            return true;
        };
        ps
    };
    let check = |other: &Expr| match a.get(other) {
        Some(v2) => !rat_is_int(v2, v),
        None => true,
    };
    for parent in crate::grind::types_misc::parent_set_elems(parents).iter() {
        let Some(args) = app_args(parent, EQ.get(), 3) else {
            continue;
        };
        let Some(root) = crate::grind::goal_types::goal_get_root_q(goal, parent)
            .get()
            .cloned()
        else {
            continue;
        };
        if !crate::data::vocab::expr::is_const_of(&root, FALSE.get()) {
            continue;
        }
        let Some(lhs_root) = crate::grind::goal_types::goal_get_root_q(goal, &args[1])
            .get()
            .cloned()
        else {
            continue;
        };
        let Some(rhs_root) = crate::grind::goal_types::goal_get_root_q(goal, &args[2])
            .get()
            .cloned()
        else {
            continue;
        };
        if slean_leanobj::expr_eq::expr_eqv(&lhs_root, e) && !check(&rhs_root) {
            return false;
        }
        if slean_leanobj::expr_eq::expr_eqv(&rhs_root, e) && !check(&lhs_root) {
            return false;
        }
    }
    true
}

/// `pickUnusedValue goal a e next alreadyUsed`: the first integer from `next` not used and not
/// falsifying a disequality on `e`.
pub fn pick_unused_value(goal: &Goal, a: &Model, e: &Expr, next: Int, already_used: &[Int]) -> Int {
    let mut next = next;
    loop {
        if !already_used.contains(&next) && satisfy_diseqs(goal, a, e, &next) {
            return next;
        }
        next = next.add(&Int::from_i64(1));
    }
}

/// `assignEqc goal e v a`: `e' := v` for each `e'` of `e`'s equivalence class.
pub fn assign_eqc(goal: &Goal, e: &Expr, v: &Rat, a: Model) -> Model {
    let mut a = a;
    for x in crate::grind::split_info::goal_get_eqc(goal, e, false).iter() {
        a = a.insert(x.clone(), v.clone());
    }
    a
}

/// `assignUnassigned goal isTarget model` (private): unused integers for the targets' roots the
/// model misses.
fn assign_unassigned(
    m: &mut MetaM<'_>,
    goal: &Goal,
    is_target: &mut dyn FnMut(&mut MetaM<'_>, &ENode) -> Res<bool>,
    model: Model,
) -> Res<Model> {
    let mut next_val = Int::from_i64(0);
    let mut used: Vec<Int> = Vec::new();
    slean_rt::containers::hash_map::raw::fold(model.obj(), (), |(), _, v| {
        let v = Rat::cast_ref(v);
        if *v.den() == lean_obj::Nat::small(1) && !used.contains(v.num()) {
            used.push(v.num().clone());
        }
    });
    let mut model = model;
    let exprs: Vec<Expr> = crate::grind::egraph_store::goal_exprs_vec(goal).unwrap_or_else(|| {
        PersistentArray::<Expr>::cast_ref(goal.to_goal_state().exprs()).foldl(
            Vec::new(),
            |mut v, e| {
                v.push(e.clone());
                v
            },
        )
    });
    for e in exprs {
        let node = crate::grind::goal_types::goal_get_enode(m, goal, e)?;
        if !Obj::ptr_eq(node.self_().obj(), node.root().obj()) {
            continue;
        }
        if !is_target(m, &node)? {
            continue;
        }
        if model.get(node.self_()).is_none() {
            let v = pick_unused_value(goal, &model, node.self_(), next_val.clone(), &used);
            let r = Rat::mk(v.clone(), lean_obj::Nat::small(1));
            model = assign_eqc(goal, node.self_(), &r, model);
            if !used.contains(&v) {
                used.push(v.clone());
            }
            next_val = v.add(&Int::from_i64(1));
        }
    }
    Ok(model)
}

/// `finalizeModel goal isTarget model`: the unassigned targets valued, the non-interpreted
/// assignments sorted by generation then `Expr.lt` (`sortModel`).
pub fn finalize_model(
    m: &mut MetaM<'_>,
    goal: &Goal,
    is_target: &mut dyn FnMut(&mut MetaM<'_>, &ENode) -> Res<bool>,
    model: Model,
) -> Res<LArray<Prod<Expr, Rat>>> {
    let model = assign_unassigned(m, goal, is_target, model)?;
    let mut r: Vec<(Expr, Rat)> =
        slean_rt::containers::hash_map::raw::fold(model.obj(), Vec::new(), |mut acc, e, v| {
            let (e, v) = (Expr::cast_ref(e), Rat::cast_ref(v));
            if !is_interpreted_term(e) {
                acc.push((e.clone(), v.clone()));
            }
            acc
        });
    crate::grind::main_result::lean_qsort(&mut r, &|a: &(Expr, Rat), b: &(Expr, Rat)| {
        let (g1, g2) = (
            crate::grind::goal_types::goal_get_generation(goal, &a.0),
            crate::grind::goal_types::goal_get_generation(goal, &b.0),
        );
        if g1 != g2 {
            g1 < g2
        } else {
            slean_leanobj::expr_lt::lt(&a.0, &b.0)
        }
    });
    Ok(r.into_iter().map(|(e, v)| Prod::new(e, v)).collect())
}

// C entry signatures (the target test a Lean `ENode → MetaM Bool`).

/// `pickUnusedValue`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.pickUnusedValue", boxed)]
pub fn entry_pick_unused_value(
    goal: &Goal,
    a: &Model,
    e: &Expr,
    next: Int,
    already_used: &lean_types::lean_std::data::hash_set::basic::HashSet<Int>,
) -> Int {
    let used: Vec<Int> =
        slean_rt::containers::hash_map::raw::fold(already_used.obj(), Vec::new(), |mut v, k, _| {
            v.push(Int::cast_ref(k).clone());
            v
        });
    pick_unused_value(goal, a, e, next, &used)
}

/// `assignEqc`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.assignEqc", boxed)]
pub fn entry_assign_eqc(goal: &Goal, e: Expr, v: Rat, a: Model) -> Model {
    assign_eqc(goal, &e, &v, a)
}

/// `finalizeModel`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.finalizeModel", boxed)]
pub fn entry_finalize_model(
    m: &mut MetaM<'_>,
    goal: &Goal,
    is_target: Obj,
    model: Model,
) -> Res<LArray<Prod<Expr, Rat>>> {
    let f = Closure::cast_ref(&is_target).clone();
    let mut test = |m: &mut MetaM<'_>, n: &ENode| -> Res<bool> {
        let r = f
            .call(m, vec![n.clone().into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
        Ok(lean_types::Boxed::<bool>::cast_ref(&r).get())
    };
    finalize_model(m, goal, &mut test, model)
}

crate::name! {
    IT_HADD = "HAdd.hAdd",
    IT_HMUL = "HMul.hMul",
    IT_HSUB = "HSub.hSub",
    IT_HSMUL = "HSMul.hSMul",
    IT_NEG = "Neg.neg",
    IT_HDIV = "HDiv.hDiv",
    IT_HMOD = "HMod.hMod",
    IT_ONE = "One.one",
    IT_ZERO = "Zero.zero",
    IT_INV = "Inv.inv",
    IT_NATCAST = "NatCast.natCast",
    IT_ITE = "ite",
    IT_DITE = "dite",
    IT_OFNAT = "OfNat.ofNat",
    IT_FIN_VAL = "Fin.val",
    IT_TOQ = "Lean.Grind.IntModule.OfNatModule.toQ",
    IT_BV_TONAT = "BitVec.toNat",
    IT_BV_TOINT = "BitVec.toInt",
}

/// `isInterpretedTerm e`: `e` is a numeral or an application of an arithmetic, cast, `ite`/`dite`
/// or `BitVec` conversion head the models interpret.
pub fn is_interpreted_term(e: &Expr) -> bool {
    use lean_types::lean::expr::ExprView;
    if crate::grind::arith::util::is_nat_num(e.clone())
        || crate::grind::arith::util::is_int_num(e.clone())
    {
        return true;
    }
    // `Expr.isAppOf` (any arity) and `isIte` / `isDIte` (`isAppOfArity _ 5`).
    let mut f = e;
    let mut n = 0usize;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
        n += 1;
    }
    if let ExprView::Const { decl_name, .. } = f.view() {
        let heads = [
            IT_HADD.get(),
            IT_HMUL.get(),
            IT_HSUB.get(),
            IT_HSMUL.get(),
            IT_NEG.get(),
            IT_HDIV.get(),
            IT_HMOD.get(),
            IT_ONE.get(),
            IT_ZERO.get(),
            IT_INV.get(),
            IT_NATCAST.get(),
        ];
        if heads.iter().any(|h| *h == decl_name) {
            return true;
        }
        if n == 5 && (decl_name == IT_ITE.get() || decl_name == IT_DITE.get()) {
            return true;
        }
        if decl_name == IT_OFNAT.get() || decl_name == IT_FIN_VAL.get() || decl_name == IT_TOQ.get()
        {
            return true;
        }
    }
    if let ExprView::Lit { a0 } = e.view()
        && matches!(
            a0.view(),
            lean_types::lean::expr::LiteralView::NatVal { .. }
        )
    {
        return true;
    }
    if let ExprView::Const { decl_name, .. } = f.view() {
        return decl_name == IT_BV_TONAT.get() || decl_name == IT_BV_TOINT.get();
    }
    false
}

/// `isInterpretedTerm`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.isInterpretedTerm", boxed)]
pub fn entry_is_interpreted_term(e: Expr) -> bool {
    let e = &e;
    is_interpreted_term(e)
}

/// `traceModel traceClass model`: one `x := v` trace per assignment (`quoteIfArithTerm x`; the
/// rational as `num` or `num/den`, as the compiled `toString` prints it).
pub fn trace_model(
    m: &mut lean_types::monad::MetaM<'_>,
    trace_class: &lean_types::init::prelude::Name,
    model: &LArray<Prod<Expr, Rat>>,
) -> Res<()> {
    use lean_types::ProdApi;
    if !crate::core::rt::trace::is_tracing_enabled_for(m.inner_mut(), trace_class) {
        return Ok(());
    }
    for p in model.iter() {
        let (x, v) = (p.fst().clone(), p.snd().clone());
        let s = if *v.den() == lean_obj::Nat::small(1) {
            v.num().to_string()
        } else {
            format!("{}/{}", v.num(), v.den())
        };
        let msg = crate::m!(crate::grind::arith::util::quote_if_arith_term(x), " := ", s);
        crate::core::rt::trace::add_trace(m, trace_class, msg)?;
    }
    Ok(())
}

/// `traceModel`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.traceModel", boxed)]
pub fn entry_trace_model(
    m: &mut lean_types::monad::MetaM<'_>,
    trace_class: lean_types::init::prelude::Name,
    model: &LArray<Prod<Expr, Rat>>,
) -> Res<()> {
    let trace_class = &trace_class;
    trace_model(m, trace_class, model)
}
