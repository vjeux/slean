//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/Formula.lean`
//! (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): common consequences of `And`/`Or`
//! formulas (`Summary.find?`, `foldCachedM`, `foldM`, `foldRelevantM`, `prove`).

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use lean_obj::{Obj, Value as _};
use lean_types::Option as LOption;

/// `Summary.find? s e`: `s.entries[e]?` where `s` is `Summary σ` (`ctor 0: [root, entries]`)
/// and `entries` is `ExprStructMap σ` (`Std.HashMap ExprStructEq σ`).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Formula.Summary.find?",
    erased = [0],
    boxed,
    red_arg(x1 borrowed, x2 borrowed),
    red_arg_boxed
)]
pub fn summary_find_q(s: &Obj, e: &Expr) -> LOption<Obj> {
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    use slean_rt::containers::hash_map::HashMapExt as _;
    let entries_obj = s.ctor().expect("Formula.Summary").field(1).clone();
    let map: HashMap<lean_types::lean::expr::ExprStructEq, Obj> = HashMap::from_obj(entries_obj);
    let key = lean_types::lean::expr::ExprStructEq::from_obj(e.clone().into_obj());
    LOption::from_option(map.get(&key).cloned())
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::ctor;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.Formula.instInhabitedAdmission.default", module = "Lean.Meta.Tactic.Grind.Formula")] pub c_l_lean_meta_grind_formula_instinhabitedadmission_default "Lean.Meta.Grind.Formula.instInhabitedAdmission.default" = {
        let x_1 = c_l_lean_meta_grind_formula_instinhabitedadmission_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_formula_instinhabitedadmission_default_closed_0 "Lean.Meta.Grind.Formula.instInhabitedAdmission.default._closed_0" = {
        let x_1 = 2u8;
        let x_2 = 0u8;
        let x_3 = ctor(0, [], 2).u8(0, x_2).u8(1, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Formula.0.Lean.Meta.Grind.Formula.instInhabitedAdmission", module = "Lean.Meta.Tactic.Grind.Formula")] pub c_l_private_lean_meta_tactic_grind_formula_0_lean_meta_grind_formula_instinhabitedadmission "_private.Lean.Meta.Tactic.Grind.Formula.0.Lean.Meta.Grind.Formula.instInhabitedAdmission" = {
        let x_1 = c_l_lean_meta_grind_formula_instinhabitedadmission_default();
        x_1
    } }
}
