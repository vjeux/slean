//! Ports of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Model.lean` and
//! `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/MBTC.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0), in part: the values
//! cutsat assigns to terms (`embeddingArg?`, `getAssignment?`, `getModelValue?` and their
//! helpers, `getCutsatAssignment?` reading the solver state from the goal), `mkModel` and the term
//! classifiers of model-based theory combination. `mbtc` (a structure of closures) stays Lean's.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use crate::grind::arith::model_util::is_interpreted_term;
use crate::grind::handles::{Res, get_goal, meta};
use crate::grind::meta_calls::{infer_type, is_def_eq};
use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::Int;
use lean_types::init::data::rat::basic::Rat;
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::types::{ENode, Goal};
use lean_types::monad::{GoalM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_init::arith::init::data::rat::basic as rat;

name! {
    FIN_VAL = "Fin.val",
    BV_TO_NAT = "BitVec.toNat",
    BV_TO_INT = "BitVec.toInt",
    U8_TO_BV = "UInt8.toBitVec",
    U16_TO_BV = "UInt16.toBitVec",
    U32_TO_BV = "UInt32.toBitVec",
    U64_TO_BV = "UInt64.toBitVec",
    USIZE_TO_BV = "USize.toBitVec",
    I8_TO_BV = "Int8.toBitVec",
    I16_TO_BV = "Int16.toBitVec",
    I32_TO_BV = "Int32.toBitVec",
    I64_TO_BV = "Int64.toBitVec",
    ISIZE_TO_BV = "ISize.toBitVec",
    NAT_CAST = "NatCast.natCast",
    INST_NAT_CAST_INT = "instNatCastInt",
    INT = "Int",
    NAT = "Nat",
    INT8 = "Int8",
    INT16 = "Int16",
    INT32 = "Int32",
    INT64 = "Int64",
    OF_NAT = "OfNat.ofNat",
    NEG = "Neg.neg",
    HMUL = "HMul.hMul",
    HDIV = "HDiv.hDiv",
    HMOD = "HMod.hMod",
    LE = "LE.le",
    DVD = "Dvd.dvd",
    LT = "LT.lt",
}

fn last_arg_of(e: &Expr, f: &lean_types::init::prelude::Name, n: usize) -> Option<Expr> {
    let (head, args) = spine(e);
    app_of(&head, &args, f, n).map(|a| a[n - 1].clone())
}

/// `embeddingArg? e`: `a` when `e` is one embedding step (`Fin.val a`, `BitVec.toNat a`,
/// `BitVec.toInt a`, `a.toBitVec`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.embeddingArg?", boxed)]
pub fn embedding_arg_q(e: &Expr) -> LOption<Expr> {
    LOption::from_option(embedding_arg(e))
}

fn embedding_arg(e: &Expr) -> Option<Expr> {
    let two = [FIN_VAL.get(), BV_TO_NAT.get(), BV_TO_INT.get()];
    for f in two {
        if let Some(a) = last_arg_of(e, f, 2) {
            return Some(a);
        }
    }
    let one = [
        U8_TO_BV.get(),
        U16_TO_BV.get(),
        U32_TO_BV.get(),
        U64_TO_BV.get(),
        USIZE_TO_BV.get(),
        I8_TO_BV.get(),
        I16_TO_BV.get(),
        I32_TO_BV.get(),
        I64_TO_BV.get(),
        ISIZE_TO_BV.get(),
    ];
    for f in one {
        if let Some(a) = last_arg_of(e, f, 1) {
            return Some(a);
        }
    }
    None
}

/// `natCastToInt? e` (private): `a` of `(↑a : Int)`, else an embedding step's argument.
fn nat_cast_to_int(e: &Expr) -> Option<Expr> {
    let (head, args) = spine(e);
    if let Some([_, inst, a]) = app_of(&head, &args, NAT_CAST.get(), 3) {
        let (ih, iargs) = spine(inst);
        return app_of(&ih, &iargs, INST_NAT_CAST_INT.get(), 0).map(|_| a.clone());
    }
    embedding_arg(e)
}

fn int_type() -> Expr {
    Expr::r#const(INT.get().clone(), List::nil())
}

fn nat_type() -> Expr {
    Expr::r#const(NAT.get().clone(), List::nil())
}

/// `isIntNatENode n` (private): `n`'s term is an `Int` or a `Nat` (at default transparency).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Model.0.Lean.Meta.Grind.Arith.Cutsat.isIntNatENode",
    boxed
)]
pub fn is_int_nat_enode(m: &mut MetaM<'_>, n: ENode) -> Res<bool> {
    m.with_transparency(TransparencyMode::Default, |m| {
        let ty = infer_type(m, n.self_().clone())?;
        if is_def_eq(m, ty.clone(), int_type())? {
            return Ok(true);
        }
        is_def_eq(m, ty, nat_type())
    })
}

/// `getAssignment? goal e`: `e`'s value: cutsat's assignment of its class's root, else the
/// root's integer or natural literal.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.getAssignment?", boxed)]
pub fn get_assignment_q(m: &mut MetaM<'_>, goal: &Goal, e: Expr) -> Res<LOption<Rat>> {
    let root = crate::grind::goal_types::goal_get_root(m, goal, e)?;
    let node = crate::grind::goal_types::goal_get_enode(m, goal, root)?;
    let cutsat = get_cutsat_assignment_q(goal, &node)?;
    if let Some(v) = cutsat.get().cloned() {
        return Ok(LOption::some(v));
    }
    if let Some(v) = crate::meta::lit_values::exports::get_int_value_q(m, node.self_().clone())?
        .get()
        .cloned()
    {
        return Ok(LOption::some(rat::of_int(v)));
    }
    if let Some(v) = crate::meta::lit_values::exports::get_nat_value_q(m, node.self_())?
        .get()
        .cloned()
    {
        return Ok(LOption::some(rat::of_int(v.to_int())));
    }
    Ok(LOption::none())
}

fn is_signed_type(alpha: &Expr) -> bool {
    matches!(alpha.view(), ExprView::Const { decl_name, .. }
        if decl_name == INT8.get() || decl_name == INT16.get() || decl_name == INT32.get() || decl_name == INT64.get())
}

/// `getEmbeddedLitValue? e` (private): the embedded value of a numeral of an embedded type.
fn get_embedded_lit_value_q(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<Rat>> {
    let value = |g: &mut GoalM<'_>, alpha: &Expr, k: &Expr, neg: bool| -> Res<Option<Rat>> {
        let Some(k) = crate::meta::lit_values::exports::get_nat_value_q(meta(g), k)?
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        let Some(mdl) =
            crate::meta::lit_values::exports::get_lit_value_modulus_q(meta(g), alpha.clone())?
                .get()
                .cloned()
        else {
            return Ok(None);
        };
        let mdl = mdl.to_int();
        let k = if neg { k.to_int().neg() } else { k.to_int() };
        let v = k.emod(&mdl);
        let v = if is_signed_type(alpha) && v >= mdl.ediv(&Int::from_i64(2)) {
            v.sub(&mdl)
        } else {
            v
        };
        Ok(Some(rat::of_int(v)))
    };
    let (head, args) = spine(e);
    if let Some([alpha, k, _]) = app_of(&head, &args, OF_NAT.get(), 3) {
        let (alpha, k) = (alpha.clone(), k.clone());
        return value(g, &alpha, &k, false);
    }
    if let Some([alpha, _, a]) = app_of(&head, &args, NEG.get(), 3) {
        let (alpha, a) = (alpha.clone(), a.clone());
        let (ah, aargs) = spine(&a);
        let Some([_, k, _]) = app_of(&ah, &aargs, OF_NAT.get(), 3) else {
            return Ok(None);
        };
        let k = k.clone();
        return value(g, &alpha, &k, true);
    }
    Ok(None)
}

fn assignment_of(g: &mut GoalM<'_>, e: Expr) -> Res<Option<Rat>> {
    let goal = get_goal(g);
    Ok(get_assignment_q(meta(g), &goal, e)?.get().cloned())
}

/// `getAssignmentExt? e` (private): `e`'s value, through embeddings and natural casts.
fn get_assignment_ext_q(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<Rat>> {
    if let Some(v) = get_embedded_lit_value_q(g, e)? {
        return Ok(Some(v));
    }
    if let Some(v) = assignment_of(g, e.clone())? {
        return Ok(Some(v));
    }
    let ty = infer_type(meta(g), e.clone())?;
    let eqv = |a: &Expr, b: &Expr| lean_glue::instances::lean_expr_eqv(a.obj(), b.obj());
    if eqv(&ty, &int_type()) {
        return Ok(None);
    }
    if eqv(&ty, &nat_type()) {
        let parents = crate::grind::goal_types::get_parents(g, e)?;
        let elems: Vec<Expr> = parents_elems(&parents);
        for parent in elems {
            let (ph, pargs) = spine(&parent);
            let Some([_, inst, _]) = app_of(&ph, &pargs, NAT_CAST.get(), 3) else {
                continue;
            };
            let (ih, iargs) = spine(inst);
            if app_of(&ih, &iargs, INST_NAT_CAST_INT.get(), 0).is_none() {
                continue;
            }
            return assignment_of(g, parent.clone());
        }
        return Ok(None);
    }
    let root = crate::grind::goal_types::entry_get_root(g, e.clone())?;
    let parents = crate::grind::goal_types::get_parents(g, &root)?;
    for parent in parents_elems(&parents) {
        if let Some(a) = embedding_arg(&parent)
            && crate::grind::goal_types::is_eqv(g, &a, e)?
        {
            let pr = crate::grind::goal_types::entry_get_root(g, parent.clone())?;
            if let Some(v) = get_assignment_ext_q(g, &pr)? {
                return Ok(Some(v));
            }
        }
    }
    Ok(None)
}

/// `ParentSet.elems`.
fn parents_elems(p: &lean_types::lean::meta::tactic::grind::types::ParentSet) -> Vec<Expr> {
    crate::grind::types_misc::parent_set_elems(p)
        .iter()
        .cloned()
        .collect()
}

/// `hasTheoryVar e` (private).
pub fn has_theory_var(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    crate::grind::solver_ext::entry_has_term_at_root(
        g,
        ::lean_obj::Value::cast_ref(::lean_obj::Value::as_obj(
            crate::lean_globals::lean::meta::tactic::grind::arith::cutsat::types::CUTSAT_EXT.get(),
        )),
        e,
    )
}

/// `isNonlinearTerm.isNumeral e` (private): `isIntValue e <||> isNatValue e`.
fn is_numeral(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    Ok(crate::meta::lit_values::is_int_value(meta(g), e)?
        || crate::meta::lit_values::is_nat_value(meta(g), e)?)
}

/// `isNonlinearTerm e` (private): a multiplication, division or modulo by a non-numeral.
fn is_nonlinear_term(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    let (head, args) = spine(e);
    if let Some([_, _, _, _, a, b]) = app_of(&head, &args, HMUL.get(), 6) {
        let (a, b) = (a.clone(), b.clone());
        return Ok(!is_numeral(g, &a)? && !is_numeral(g, &b)?);
    }
    for f in [HDIV.get(), HMOD.get()] {
        if let Some([_, _, _, _, _, b]) = app_of(&head, &args, f, 6) {
            let b = b.clone();
            return Ok(!is_numeral(g, &b)?);
        }
    }
    Ok(false)
}

/// `isInterpreted e` (private).
<<<<<<< branch
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.MBTC.0.Lean.Meta.Grind.Arith.Cutsat.isInterpreted", boxed, red_arg(x0 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn is_interpreted(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    // cutsat interprets `NatCast.natCast` only into the types it supports (e.g., not into
    // `ZMod n`), and never interprets `IntCast.intCast`, which is not in `isInterpretedTerm`.
    let (head, args) = spine(e);
    if let Some([ty, _, _]) = app_of(&head, &args, NAT_CAST.get(), 3) {
        let ty = ty.clone();
        return crate::grind::arith::cutsat::util::is_supported_type(g, ty);
||||||| base
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.MBTC.0.Lean.Meta.Grind.Arith.Cutsat.isInterpreted", boxed, red_arg(x0, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn is_interpreted(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    if is_interpreted_term(&e) {
        return Ok(!is_nonlinear_term(g, &e)?);
=======
pub fn is_interpreted(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    if is_interpreted_term(&e) {
        return Ok(!is_nonlinear_term(g, &e)?);
>>>>>>> main
    }
    if is_interpreted_term(e) {
        return Ok(!is_nonlinear_term(g, e)?);
    }
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    Ok(matches!(f.view(), ExprView::Const { decl_name, .. }
        if decl_name == LE.get() || decl_name == DVD.get() || decl_name == LT.get()))
}

/// `eqAssignment a b` (private).
pub fn eq_assignment(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<bool> {
    let Some(v1) = get_assignment_ext_q(g, &a)? else {
        return Ok(false);
    };
    let Some(v2) = get_assignment_ext_q(g, &b)? else {
        return Ok(false);
    };
    Ok(
        ::lean_types::init::data::rat::basic::inst_decidable_eq_rat_dec_eq::<
            crate::data::derive_rt::Rt,
        >(&v1, &v2),
    )
}

/// `natCastToInt?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Model.0.Lean.Meta.Grind.Arith.Cutsat.natCastToInt?",
    boxed
)]
pub fn entry_nat_cast_to_int_q(e: &Expr) -> LOption<Expr> {
    LOption::from_option(nat_cast_to_int(e))
}

crate::name! {
    CLS_LIA_MODEL = "grind.lia.model",
}

/// `mkModel goal`: a model of cutsat's constraints (the assignment over the roots of `Int` / `Nat`
/// type, then the `natCast` and embedding chains in reverse internalization order), finalized and
/// traced.
pub fn mk_model(
    m: &mut MetaM<'_>,
    goal: &Goal,
) -> Res<lean_obj::LArray<lean_types::Prod<Expr, Rat>>> {
    use crate::grind::arith::model_util::trace_model;

    use lean_types::lean::meta::tactic::grind::types::ENodeApi;
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    use slean_rt::containers::{HashMapExt, PersistentArrayExt};
    let exprs = crate::grind::egraph_store::goal_exprs(goal);
    let mut model = HashMap::<Expr, Rat>::empty();
    for e in &exprs {
        let node = crate::grind::goal_types::goal_get_enode(m, goal, e.clone())?;
        if !lean_obj::Obj::ptr_eq(node.self_().obj(), node.root().obj()) {
            continue;
        }
        if is_int_nat_enode(m, node.clone())? {
            if let Some(v) = get_assignment_q(m, goal, node.self_().clone())?.get() {
                model = crate::grind::arith::model_util::assign_eqc(goal, node.self_(), v, model);
            }
        }
    }
    for e in exprs.iter().rev() {
        let node = crate::grind::goal_types::goal_get_enode(m, goal, e.clone())?;
        let i = node.self_().clone();
        let Some(n) = nat_cast_to_int(&i) else {
            continue;
        };
        if model.get(&n).is_none() {
            if let Some(v) = model.get(&i).cloned() {
                model = crate::grind::arith::model_util::assign_eqc(goal, &n, &v, model);
            }
        }
    }
    let mut is_target = |m: &mut MetaM<'_>, n: &ENode| is_int_nat_enode(m, n.clone());
    let r = crate::grind::arith::model_util::finalize_model(m, goal, &mut is_target, model)?;
    trace_model(m, CLS_LIA_MODEL.get(), &r)?;
    Ok(r)
}

/// `mkModel`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.mkModel", boxed)]
pub fn entry_mk_model(
    m: &mut MetaM<'_>,
    goal: &Goal,
) -> Res<lean_obj::LArray<lean_types::Prod<Expr, Rat>>> {
    mk_model(m, goal)
}

/// `getCutsatAssignment? goal node` (private): cutsat's assignment of the root `node`'s term
/// (the solver state read from the goal, `getStateCore`).
pub fn get_cutsat_assignment_q(goal: &Goal, node: &ENode) -> Res<LOption<Rat>> {
    use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
    use lean_types::lean::meta::tactic::grind::types::{
        GoalApi, GoalStateApi, SolverExtension, SolverExtensionApi,
    };
    use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};
    if !node.self_().ptr_eq(node.root()) {
        let unit = lean_types::init::prelude::Inhabited::mk(lean_obj::Obj::boxed(0));
        let _ = slean_init::core_data::init::prelude::panic(
            &unit,
            lean_obj::LString::new(
                "PANIC at _private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Model.0.Lean.Meta.Grind.Arith.Cutsat.getCutsatAssignment? Lean.Meta.Tactic.Grind.Arith.Cutsat.Model:21:2: assertion violation: isSameExpr node.self node.root\n  ",
            ),
        );
    }
    let ext = SolverExtension::<lean_obj::Obj>::from_obj(
        crate::lean_globals::lean::meta::tactic::grind::arith::cutsat::types::CUTSAT_EXT
            .get()
            .clone()
            .into_obj(),
    );
    let Some(e) = crate::grind::solver_ext::solver_extension_get_term(&ext, node)
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let Some(st) = ext
        .id()
        .to_small()
        .and_then(|i| goal.to_goal_state().sstates().get(i).cloned())
    else {
        return crate::grind::handles::panic_m(
            "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
        );
    };
    let s = lean_types::lean::meta::tactic::grind::arith::cutsat::types::State::from_obj(st);
    let Some(x) = crate::grind::arith::cutsat::util::var_map(&s)
        .find(&ExprPtr::mk(e))
        .cloned()
    else {
        return Ok(LOption::none());
    };
    // The constraints of an inactive variable are not asserted, so its assignment is meaningless.
    let active = crate::grind::arith::cutsat::util::at(
        <lean_types::lean::data::persistent_array::PersistentArray<lean_types::Boxed<bool>> as lean_obj::Value>::cast_ref(
            s.active(),
        ),
        crate::grind::arith::cutsat::util::idx(&x),
    );
    if !active.get() {
        return Ok(LOption::none());
    }
    let a = crate::grind::arith::cutsat::util::assignment(&s);
    match x.to_small().and_then(|i| a.get(i).cloned()) {
        Some(v) => Ok(LOption::some(v)),
        None => Ok(LOption::none()),
    }
}

/// `getCutsatAssignment?`'s C entry signature (`IO`; it does not fail).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Model.0.Lean.Meta.Grind.Arith.Cutsat.getCutsatAssignment?",
    io,
    boxed
)]
pub fn entry_get_cutsat_assignment_q(
    goal: &Goal,
    node: &ENode,
) -> Result<LOption<Rat>, lean_types::init::system::io_error::Error> {
    // not a Lean exception: pure, its error a `panic!`'s default.
    Ok(get_cutsat_assignment_q(goal, node).unwrap_or_else(|_| LOption::none()))
}
<<<<<<< branch

/// `isSignedType`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.MBTC.0.Lean.Meta.Grind.Arith.Cutsat.isSignedType",
    boxed
)]
pub fn entry_is_signed_type(alpha: &Expr) -> bool {
    is_signed_type(alpha)
}

/// `getEmbeddedLitValue?`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.MBTC.0.Lean.Meta.Grind.Arith.Cutsat.getEmbeddedLitValue?", boxed, red_arg(x0, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_get_embedded_lit_value_q(g: &mut GoalM<'_>, e: Expr) -> Res<LOption<Rat>> {
    Ok(LOption::from_option(get_embedded_lit_value_q(g, &e)?))
}

/// `getAssignmentExt?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.MBTC.0.Lean.Meta.Grind.Arith.Cutsat.getAssignmentExt?",
    boxed
)]
pub fn entry_get_assignment_ext_q(g: &mut GoalM<'_>, e: Expr) -> Res<LOption<Rat>> {
    Ok(LOption::from_option(get_assignment_ext_q(g, &e)?))
}

/// `isNonlinearTerm`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.MBTC.0.Lean.Meta.Grind.Arith.Cutsat.isNonlinearTerm", boxed, red_arg(x0 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_is_nonlinear_term(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    is_nonlinear_term(g, e)
}
||||||| base

/// `isSignedType`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.MBTC.0.Lean.Meta.Grind.Arith.Cutsat.isSignedType",
    boxed
)]
pub fn entry_is_signed_type(alpha: &Expr) -> bool {
    is_signed_type(alpha)
}

/// `getEmbeddedLitValue?`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.MBTC.0.Lean.Meta.Grind.Arith.Cutsat.getEmbeddedLitValue?", boxed, red_arg(x0, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_get_embedded_lit_value_q(g: &mut GoalM<'_>, e: Expr) -> Res<LOption<Rat>> {
    Ok(LOption::from_option(get_embedded_lit_value_q(g, &e)?))
}

/// `getAssignmentExt?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.MBTC.0.Lean.Meta.Grind.Arith.Cutsat.getAssignmentExt?",
    boxed
)]
pub fn entry_get_assignment_ext_q(g: &mut GoalM<'_>, e: Expr) -> Res<LOption<Rat>> {
    Ok(LOption::from_option(get_assignment_ext_q(g, &e)?))
}

/// `isNonlinearTerm`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.MBTC.0.Lean.Meta.Grind.Arith.Cutsat.isNonlinearTerm", boxed, red_arg(x0, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_is_nonlinear_term(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    is_nonlinear_term(g, &e)
}
=======
>>>>>>> main
