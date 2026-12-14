//! v4.37: the compiled originals of the ports that v4.37 changed (port-drift) and that live Rust in
//! this crate still calls directly (`cargo xtask port-drift --callers --crate slean-grind`). Their
//! ports are held there (ports-compat.txt); the Rust functions dispatch here on v4.37 (spec 036
//! FR4).

#![forbid(unsafe_code)]

use crate::handles::Res;
use lean_obj::Obj;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::simp::types::Result as SimpResult;
use lean_types::monad::GoalM;

type R<T> = core::result::Result<T, Exception>;

lean_obj::import! {
    fn linear_propagate_ineq_c(m: &mut GoalM<'_>, e0: Expr, eq_true1: bool) -> R<Obj> = "l_Lean_Meta_Grind_Arith_Linear_propagateIneq"(e0, eq_true1, m..10);
    fn solvers_mk_action_core_c() -> core::result::Result<Obj, lean_types::init::system::io_error::Error> = "l_Lean_Meta_Grind_Solvers_mkActionCore";
    fn preprocess_hypothesis_c(m: &mut GoalM<'_>, e0: Expr) -> R<SimpResult> = "l_Lean_Meta_Grind_preprocessHypothesis"(e0, m..10);
    fn is_morally_iff_c(e0: &Expr) -> bool = "l_Lean_Meta_Grind_isMorallyIff";
}





/// `Arith.Linear.propagateIneq e eqTrue`.
pub fn linear_propagate_ineq(g: &mut GoalM<'_>, e: Expr, eq_true: bool) -> Res<()> {
    linear_propagate_ineq_c(g, e, eq_true).map(drop)
}








/// `Solvers.mkActionCore`.
pub fn solvers_mk_action_core() -> core::result::Result<Obj, lean_types::init::system::io_error::Error> {
    solvers_mk_action_core_c()
}


/// `preprocessHypothesis e`.
pub fn preprocess_hypothesis(g: &mut GoalM<'_>, e: Expr) -> Res<SimpResult> {
    preprocess_hypothesis_c(g, e)
}


/// `isMorallyIff e`.
pub fn is_morally_iff(e: &Expr) -> bool {
    is_morally_iff_c(e)
}

lean_obj::import! {
    fn mk_grind_attr_c(attr_name0: lean_types::init::prelude::Name, min_indexable1: bool, show_info2: bool, ext3: Obj, ref4: lean_types::init::prelude::Name) -> core::result::Result<Obj, lean_types::init::system::io_error::Error> = "l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr";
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
}

