//! v4.37: the compiled originals of the ports that v4.37 changed (port-drift) and that live Rust in
//! this crate still calls directly (`cargo xtask port-drift --callers --crate slean-grind`). Their
//! ports are held there (ports-compat.txt); the Rust functions dispatch here on v4.37 (spec 036
//! FR4).

#![forbid(unsafe_code)]

use crate::handles::Res;
use lean_obj::{LArray, Nat, Obj};
use lean_types::Option as LOption;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::order::types::Weight;
use lean_types::lean::meta::tactic::grind::theorems::{TheoremLike, Theorems};
use lean_types::lean::meta::tactic::grind::types::SolverExtension;
use lean_types::lean::meta::tactic::simp::types::Result as SimpResult;
use lean_types::monad::{GoalM, GrindM, MetaM, OrderM};

type R<T> = core::result::Result<T, Exception>;

lean_obj::import! {
    fn get_anchor_c(m: &mut GrindM<'_>, e0: Expr) -> R<u64> = "l_Lean_Meta_Grind_getAnchor"(e0, m..9);
    fn try_to_prove_false_c(m: &mut GoalM<'_>, e0: Expr) -> R<Obj> = "l_Lean_Meta_Grind_tryToProveFalse"(e0, m..10);
    fn mk_inj_eq_c(m: &mut GoalM<'_>, e0: Expr) -> R<Obj> = "l_Lean_Meta_Grind_mkInjEq"(e0, m..10);
    fn order_add_edge_c(m: &mut OrderM<'_>, u0: Nat, v1: Nat, k2: Weight, h3: Expr) -> R<Obj> = "l_Lean_Meta_Grind_Order_addEdge"(u0, v1, k2, h3, m..11);
    fn linear_propagate_ineq_c(m: &mut GoalM<'_>, e0: Expr, eq_true1: bool) -> R<Obj> = "l_Lean_Meta_Grind_Arith_Linear_propagateIneq"(e0, eq_true1, m..10);
    fn push_eq_heq_c(m: &mut GoalM<'_>, lhs0: Expr, rhs1: Expr, proof2: Expr) -> R<Obj> = "l_Lean_Meta_Grind_pushEqHEq"(lhs0, rhs1, proof2, m..10);
    fn solver_extension_mark_term_c(m: &mut GoalM<'_>, ext1: SolverExtension<Obj>, e2: Expr) -> R<Obj> = "l_Lean_Meta_Grind_SolverExtension_markTerm"(_, ext1, e2, m..10);
    fn process_to_do_c(m: &mut GoalM<'_>) -> R<Obj> = "lean_grind_process_to_do"(m..10 owned(0, 1, 2, 3, 4, 5, 6, 7, 8, 9));
    fn internalize_impl_c(m: &mut GoalM<'_>, e0: Expr, generation1: Nat, parent2: LOption<Expr>) -> R<Obj> = "lean_grind_internalize"(e0, generation1, parent2, m..10);
    fn solvers_internalize_c(m: &mut GoalM<'_>, e0: Expr, parent1: LOption<Expr>) -> R<Obj> = "l_Lean_Meta_Grind_Solvers_internalize"(e0, parent1, m..10);
    fn solvers_check_q_c(m: &mut GoalM<'_>) -> R<LOption<LArray<Nat>>> = "l_Lean_Meta_Grind_Solvers_check_x3f"(m..10);
    fn solvers_propagate_diseqs_c(m: &mut GoalM<'_>, lhs0: Expr, rhs1: Expr) -> R<Obj> = "l_Lean_Meta_Grind_Solvers_propagateDiseqs"(lhs0, rhs1, m..10);
    fn solvers_mk_action_core_c() -> core::result::Result<Obj, lean_types::init::system::io_error::Error> = "l_Lean_Meta_Grind_Solvers_mkActionCore";
    fn is_interpreted_c(m: &mut MetaM<'_>, e0: Expr) -> R<bool> = "l_Lean_Meta_Grind_isInterpreted"(e0, m..4);
    fn preprocess_hypothesis_c(m: &mut GoalM<'_>, e0: Expr) -> R<SimpResult> = "l_Lean_Meta_Grind_preprocessHypothesis"(e0, m..10);
    fn theorems_insert_c(inst1: TheoremLike<Obj>, s2: Theorems<Obj>, thm3: Obj) -> Theorems<Obj> = "l_Lean_Meta_Grind_Theorems_insert"(_, inst1, s2, thm3);
    fn is_morally_iff_c(e0: &Expr) -> bool = "l_Lean_Meta_Grind_isMorallyIff";
}

/// `getAnchor e`.
pub fn get_anchor(g: &mut GrindM<'_>, e: Expr) -> Res<u64> {
    get_anchor_c(g, e)
}

/// `tryToProveFalse e`.
pub fn try_to_prove_false(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    try_to_prove_false_c(g, e).map(drop)
}

/// `mkInjEq e`.
pub fn mk_inj_eq(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    mk_inj_eq_c(g, e).map(drop)
}

/// `Order.addEdge u v k h`.
pub fn order_add_edge(m: &mut OrderM<'_>, u: Nat, v: Nat, k: Weight, h: Expr) -> Res<()> {
    order_add_edge_c(m, u, v, k, h).map(drop)
}

/// `Arith.Linear.propagateIneq e eqTrue`.
pub fn linear_propagate_ineq(g: &mut GoalM<'_>, e: Expr, eq_true: bool) -> Res<()> {
    linear_propagate_ineq_c(g, e, eq_true).map(drop)
}

/// `pushEqHEq lhs rhs proof`.
pub fn push_eq_heq(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr) -> Res<()> {
    push_eq_heq_c(g, lhs, rhs, proof).map(drop)
}

/// `SolverExtension.markTerm ext e`.
pub fn solver_extension_mark_term(g: &mut GoalM<'_>, ext: SolverExtension<Obj>, e: Expr) -> Res<()> {
    solver_extension_mark_term_c(g, ext, e).map(drop)
}

/// `processToDo`.
pub fn process_to_do(g: &mut GoalM<'_>) -> Res<()> {
    process_to_do_c(g).map(drop)
}

/// `internalizeImpl e generation parent?`.
pub fn internalize_impl(g: &mut GoalM<'_>, e: Expr, generation: Nat, parent: LOption<Expr>) -> Res<()> {
    internalize_impl_c(g, e, generation, parent).map(drop)
}

/// `Solvers.internalize e parent?`.
pub fn solvers_internalize(g: &mut GoalM<'_>, e: Expr, parent: LOption<Expr>) -> Res<()> {
    solvers_internalize_c(g, e, parent).map(drop)
}

/// `Solvers.check?`.
pub fn solvers_check_q(g: &mut GoalM<'_>) -> Res<LOption<LArray<Nat>>> {
    solvers_check_q_c(g)
}

/// `Solvers.propagateDiseqs lhs rhs`.
pub fn solvers_propagate_diseqs(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr) -> Res<()> {
    solvers_propagate_diseqs_c(g, lhs, rhs).map(drop)
}

/// `Solvers.mkActionCore`.
pub fn solvers_mk_action_core() -> core::result::Result<Obj, lean_types::init::system::io_error::Error> {
    solvers_mk_action_core_c()
}

/// `isInterpreted e`.
pub fn is_interpreted(m: &mut MetaM<'_>, e: Expr) -> Res<bool> {
    is_interpreted_c(m, e)
}

/// `preprocessHypothesis e`.
pub fn preprocess_hypothesis(g: &mut GoalM<'_>, e: Expr) -> Res<SimpResult> {
    preprocess_hypothesis_c(g, e)
}

/// `Theorems.insert s thm` with the `TheoremLike` instance `inst`.
pub fn theorems_insert(inst: TheoremLike<Obj>, s: Theorems<Obj>, thm: Obj) -> Theorems<Obj> {
    theorems_insert_c(inst, s, thm)
}

/// `isMorallyIff e`.
pub fn is_morally_iff(e: &Expr) -> bool {
    is_morally_iff_c(e)
}

lean_obj::import! {
    fn order_mk_node_c(m: &mut OrderM<'_>, e0: Expr) -> R<Nat> = "l___private_Lean_Meta_Tactic_Grind_Order_Internalize_0__Lean_Meta_Grind_Order_mkNode"(e0, m..11);
    fn add_split_candidates_for_ext_c(m: &mut GoalM<'_>, arg0: Expr, generation1: Nat, parent2: LOption<Expr>) -> R<Obj> = "l___private_Lean_Meta_Tactic_Grind_Internalize_0__Lean_Meta_Grind_addSplitCandidatesForExt"(arg0, generation1, parent2, m..10);
    fn is_cast_like_decl_name_c(decl_name0: &lean_types::init::prelude::Name) -> bool = "l_Lean_Meta_Grind_isCastLikeDeclName";
    fn mk_grind_attr_c(attr_name0: lean_types::init::prelude::Name, min_indexable1: bool, show_info2: bool, ext3: Obj, ref4: lean_types::init::prelude::Name) -> core::result::Result<Obj, lean_types::init::system::io_error::Error> = "l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr";
}

/// `Order.mkNode e` (private).
pub fn order_mk_node(m: &mut OrderM<'_>, e: Expr) -> Res<Nat> {
    order_mk_node_c(m, e)
}

/// `addSplitCandidatesForExt arg generation parent?` (private).
pub fn add_split_candidates_for_ext(g: &mut GoalM<'_>, arg: Expr, generation: Nat, parent: LOption<Expr>) -> Res<()> {
    add_split_candidates_for_ext_c(g, arg, generation, parent).map(drop)
}

/// `isCastLikeDeclName declName`.
pub fn is_cast_like_decl_name(decl_name: &lean_types::init::prelude::Name) -> bool {
    is_cast_like_decl_name_c(decl_name)
}

/// `mkGrindAttr attrName minIndexable showInfo ext ref` (private).
pub fn mk_grind_attr(
    attr_name: lean_types::init::prelude::Name,
    min_indexable: bool,
    show_info: bool,
    ext: Obj,
    r#ref: lean_types::init::prelude::Name,
) -> core::result::Result<(), lean_types::init::system::io_error::Error> {
    mk_grind_attr_c(attr_name, min_indexable, show_info, ext, r#ref).map(drop)
}

lean_obj::import! {
    fn add_eq_step_c(m: &mut GoalM<'_>, lhs0: Expr, rhs1: Expr, proof2: Expr, is_heq3: bool) -> R<Obj> = "l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep"(lhs0, rhs1, proof2, is_heq3, m..10);
}

/// `addEqStep lhs rhs proof isHEq` (private).
pub fn add_eq_step(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr, is_heq: bool) -> Res<()> {
    add_eq_step_c(g, lhs, rhs, proof, is_heq).map(drop)
}
