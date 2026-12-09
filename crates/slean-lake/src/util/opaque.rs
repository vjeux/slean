//! Port of Lake's `Lake.Util.Opaque` (`src/lake/Lake/Util/Opaque.lean`): opaque values, which are
//! the value itself at runtime (`unsafeCast`). `POpaque.nonemptyType` is the original
//! initializer's global (export!'s globals). Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::Obj;

/// `Lake.POpaque.mk`: the value itself.
pub fn popaque_mk(a: &Obj) -> Obj {
    a.clone()
}

/// `Lake.Opaque.mk`: the value itself.
pub fn opaque_mk(a: &Obj) -> Obj {
    a.clone()
}

/// `Lake.POpaque.cast`: the value itself.
pub fn cast(a: &Obj) -> Obj {
    a.clone()
}

/// `Lake.POpaque.castTo`: the value itself.
pub fn cast_to(a: &Obj) -> Obj {
    a.clone()
}
