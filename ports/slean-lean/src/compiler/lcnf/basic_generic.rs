//! Basic.lean's `Purity.withAssertPurity` (`src/Lean/Compiler/LCNF/Basic.lean`, Copyright Lean
//! FRO, Apache 2.0).

use crate::compiler::lcnf::monad_dict::erased;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Inhabited;
use lean_types::lean::compiler::lcnf::basic::Purity;

/// `Purity.withAssertPurity is should k`: `k` applied to the (erased) proof of `is = should`, or
/// the panic and the `Inhabited` default.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Purity.withAssertPurity", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4), red_arg_boxed, repr(x2 = u8, x3 = u8))]
pub fn purity_with_assert_purity(
    inhabited: &Inhabited<Obj>,
    is: Purity,
    should: Purity,
    k: Obj,
) -> Obj {
    if is == should {
        return Closure::from_obj(k).into_apply1(erased());
    }
    let name = |p: Purity| match p {
        Purity::Pure => "pure",
        Purity::Impure => "impure",
    };
    crate::compiler::panic_at(
        inhabited.as_obj().clone(),
        "Lean.Compiler.LCNF.Purity.withAssertPurity",
        "Lean.Compiler.LCNF.Basic",
        61,
        4,
        &format!(
            "Purity should be {} but is {}, this is a bug",
            name(should),
            name(is)
        ),
    )
}
