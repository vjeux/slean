//! Port of Lean v4.37.0's `src/Lean/Runtime.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! the runtime's limits and library versions, as Lean constants. Each `…Fn`/`get…` is an
//! `@[extern]` runtime function; the constants are their values. The `get…` ones are `static
//! inline` in lean.h (no symbol to call), so their values are the runtime's own constants.

use lean_obj::{Nat, Obj};
use slean_rt::lean::{LEAN_MAX_CTOR_NUM_OBJS, LEAN_MAX_CTOR_SCALARS_SIZE, LeanMaxCtorTag};

/// `maxCtorNumObjs := getMaxCtorNumObjs ()` (`lean_get_max_ctor_num_objs`)
#[lean_obj::lean_export("Lean.maxCtorNumObjs", module = "Lean.Runtime")]
pub fn max_ctor_num_objs() -> Nat {
    Nat::from_u64(LEAN_MAX_CTOR_NUM_OBJS as u64)
}

/// `maxCtorScalarsSize := getMaxCtorScalarsSize ()` (`lean_get_max_ctor_scalars_size`)
#[lean_obj::lean_export("Lean.maxCtorScalarsSize", module = "Lean.Runtime")]
pub fn max_ctor_scalars_size() -> Nat {
    Nat::from_u64(LEAN_MAX_CTOR_SCALARS_SIZE as u64)
}

/// `maxCtorTag := getMaxCtorTag ()` (`lean_get_max_ctor_tag`)
#[lean_obj::lean_export("Lean.maxCtorTag", module = "Lean.Runtime")]
pub fn max_ctor_tag() -> Nat {
    Nat::from_u64(LeanMaxCtorTag as u64)
}

/// `usizeSize := getUSizeSize ()` (`lean_get_usize_size`: `sizeof(size_t)`)
#[lean_obj::lean_export("Lean.usizeSize", module = "Lean.Runtime")]
pub fn usize_size() -> Nat {
    Nat::from_u64(std::mem::size_of::<usize>() as u64)
}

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

/// `openSSLLinkedVersion := openSSLLinkedVersionFn ()` (`OpenSSL_version_num()` of the OpenSSL the
/// runtime is linked against: slean links none, and reports the version Lean v4.37.0 bundles)
#[lean_obj::lean_export("Lean.openSSLLinkedVersion", module = "Lean.Runtime")]
pub fn open_ssl_linked_version() -> Nat {
    lean_types::externs::lean::runtime::open_ssl_linked_version_fn(Obj::boxed(0))
}

/// `getMaxCtorNumObjs ()` (`@[extern "lean_get_max_ctor_num_objs"]`, `static inline` in lean.h):
/// the native and the boxed form compiled code calls.
#[lean_obj::lean_export("Lean.getMaxCtorNumObjs", symbol = "lean_get_max_ctor_num_objs", boxed)]
pub fn get_max_ctor_num_objs(_: Obj) -> Nat {
    max_ctor_num_objs()
}

/// `getMaxCtorScalarsSize ()` (`lean_get_max_ctor_scalars_size`).
#[lean_obj::lean_export(
    "Lean.getMaxCtorScalarsSize",
    symbol = "lean_get_max_ctor_scalars_size",
    boxed
)]
pub fn get_max_ctor_scalars_size(_: Obj) -> Nat {
    max_ctor_scalars_size()
}

/// `getMaxCtorTag ()` (`lean_get_max_ctor_tag`).
#[lean_obj::lean_export("Lean.getMaxCtorTag", symbol = "lean_get_max_ctor_tag", boxed)]
pub fn get_max_ctor_tag(_: Obj) -> Nat {
    max_ctor_tag()
}

/// `getUSizeSize ()` (`lean_get_usize_size`).
#[lean_obj::lean_export("Lean.getUSizeSize", symbol = "lean_get_usize_size", boxed)]
pub fn get_usize_size(_: Obj) -> Nat {
    usize_size()
}
