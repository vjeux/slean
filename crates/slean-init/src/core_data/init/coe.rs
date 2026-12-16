//! Init/Coe.lean (Lean 4, Apache 2.0): the lambda the coercion chain's instances
//! (`instCoeTCOfCoe_1` and the others) are partial applications of (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

/// `instCoeTCOfCoe_1._redArg._lam_0 coe a`: `coe a` (untyped, as compiled lambdas are).
pub fn coe_apply_lam(coe: Obj, a: Obj) -> Obj {
    Closure::cast_ref(&coe).apply1(a)
}
