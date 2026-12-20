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
