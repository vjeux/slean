//! Port of Lean v4.37.0's `Lean.Meta.Tactic.Grind.AC.DenoteExpr`
//! (Lean/Meta/Tactic/Grind/AC/DenoteExpr.lean): the expressions an AC sequence, expression or
//! (dis)equality constraint denotes, at any monad with `MonadGetStruct` (its `getStruct` action is
//! the dictionary), with the binds compiled Lean runs: each `(← getStruct)` a bind of its own.

use lean_obj::{Nat, Obj, Value};
use lean_types::lean::expr::Expr;

lean_obj::import! {
    // `outOfBounds` and `PersistentArray.get!` (`vars[x]!` with `instInhabitedExpr`).
    fn out_of_bounds(inh: &Obj) -> Expr = "l_outOfBounds___redArg"(inh);
    fn pa_get_bang(inh: &Obj, pa: &Obj, i: &Obj) -> Expr = "l_Lean_PersistentArray_get_x21___redArg"(inh, pa, i);
}

lean_obj::global! {
    /// `instInhabitedExpr`.
    pub static INST_INHABITED_EXPR: Obj = "l_Lean_instInhabitedExpr";
}

/// `vars[x]!` over a `PersistentArray Expr` (`instInhabitedExpr`; `outOfBounds`' panic past the
/// end), shared by the solvers' variable lookups.
pub(crate) fn vars_get_bang(vars: &Obj, x: &Nat) -> Expr {
    use lean_types::lean::data::persistent_array::{PersistentArray, PersistentArrayApi};
    let size = PersistentArray::<Obj>::cast_ref(vars).size();
    if x < size {
        pa_get_bang(INST_INHABITED_EXPR.get(), vars, &x.clone().into_obj())
    } else {
        out_of_bounds(INST_INHABITED_EXPR.get())
    }
}
