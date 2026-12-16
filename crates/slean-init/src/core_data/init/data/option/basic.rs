//! Init/Data/Option/Basic.lean (Lean 4, Apache 2.0): `Option.isNone` (spec 002 FR29).

use lean_obj::Obj;
use lean_types::prelude::*;

/// `Option.isNone o`.
pub fn option_is_none(o: &lean_types::Option<Obj>) -> bool {
    o.get().is_none()
}
