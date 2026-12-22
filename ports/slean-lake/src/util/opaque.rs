//! Port of Lake's `Lake.Util.Opaque` (`src/lake/Lake/Util/Opaque.lean`): opaque values, which are
//! the value itself at runtime (`unsafeCast`). `POpaque.nonemptyType` is the original
//! initializer's global (export!'s globals). Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::Obj;

/// `Lake.POpaque.mk`: the value itself.
#[lean_obj::lean_export("Lake.POpaque.mk", erased = [0], boxed)]
pub fn popaque_mk(a: &Obj) -> Obj {
    a.clone()
}

/// `Lake.Opaque.mk`: the value itself.
#[lean_obj::lean_export("Lake.Opaque.mk", erased = [0], boxed)]
pub fn opaque_mk(a: &Obj) -> Obj {
    a.clone()
}

/// `Lake.POpaque.cast`: the value itself.
#[lean_obj::lean_export("Lake.POpaque.cast", erased = [0], boxed)]
pub fn cast(a: &Obj) -> Obj {
    a.clone()
}

/// `Lake.POpaque.castTo`: the value itself.
#[lean_obj::lean_export("Lake.POpaque.castTo", erased = [0], boxed)]
pub fn cast_to(a: &Obj) -> Obj {
    a.clone()
}

/// `Lake.POpaque.mk._redArg`: [`popaque_mk`] without the erased type.
#[lean_obj::lean_export("Lake.POpaque.mk._redArg", boxed)]
pub fn popaque_mk_red_arg(a: &Obj) -> Obj {
    popaque_mk(a)
}

/// `Lake.Opaque.mk._redArg`: [`opaque_mk`] without the erased type.
#[lean_obj::lean_export("Lake.Opaque.mk._redArg", boxed)]
pub fn opaque_mk_red_arg(a: &Obj) -> Obj {
    opaque_mk(a)
}

/// `Lake.POpaque.cast._redArg`: [`cast`] without the erased type.
#[lean_obj::lean_export("Lake.POpaque.cast._redArg", boxed)]
pub fn cast_red_arg(a: &Obj) -> Obj {
    cast(a)
}

/// `Lake.POpaque.castTo._redArg`: [`cast_to`] without the erased type.
#[lean_obj::lean_export("Lake.POpaque.castTo._redArg", boxed)]
pub fn cast_to_red_arg(a: &Obj) -> Obj {
    cast_to(a)
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

/// `Lake.POpaque.nonemptyType` (private): a proof, nothing at run time.
#[lean_obj::lean_export(
    "_private.Lake.Util.Opaque.0.Lake.POpaque.nonemptyType",
    module = "Lake.Util.Opaque"
)]
pub fn p_opaque_nonempty_type() -> Obj {
    Obj::boxed(0)
}
