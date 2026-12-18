//! Port of Lean v4.34.1's `src/Lean/Runtime.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! the runtime's limits and library versions, as Lean constants.

use lean_obj::{Nat, Obj};

/// `closureMaxArgs := closureMaxArgsFn ()`
#[lean_obj::lean_export("Lean.closureMaxArgs", module = "Lean.Runtime")]
pub fn closure_max_args() -> Nat {
    lean_types::externs::lean::runtime::closure_max_args_fn(Obj::boxed(0))
}

/// `maxSmallNat := maxSmallNatFn ()`
#[lean_obj::lean_export("Lean.maxSmallNat", module = "Lean.Runtime")]
pub fn max_small_nat() -> Nat {
    lean_types::externs::lean::runtime::max_small_nat_fn(Obj::boxed(0))
}

/// `libUVVersion := libUVVersionFn ()`
#[lean_obj::lean_export("Lean.libUVVersion", module = "Lean.Runtime")]
pub fn lib_uv_version() -> Nat {
    lean_types::externs::lean::runtime::lib_uv_version_fn(Obj::boxed(0))
}

/// `openSSLVersion := openSSLVersionFn ()`
#[lean_obj::lean_export("Lean.openSSLVersion", module = "Lean.Runtime")]
pub fn open_ssl_version() -> Nat {
    lean_types::externs::lean::runtime::open_ssl_version_fn(Obj::boxed(0))
}
