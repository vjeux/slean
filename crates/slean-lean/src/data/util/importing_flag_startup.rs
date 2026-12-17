//! Lean/ImportingFlag.lean's startup code: its two `builtin_initialize … : IO.Ref Bool ←
//! IO.mkRef false` blocks, `importingRef` and `runInitializersRef` (the all-Rust binary has no
//! compiled initFns to run).

use lean_obj::Obj;
use lean_obj::monad::LeanRef;
use lean_types::init::system::io_error::Error as IoError;

/// `builtin_initialize importingRef : IO.Ref Bool ← IO.mkRef false`.
#[lean_obj::lean_export(
    "_private.Lean.ImportingFlag.0.Lean.initFn._@.Lean.ImportingFlag.1124607303._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_importing_ref() -> Result<Obj, IoError> {
    Ok(LeanRef::<Obj>::alloc(Obj::boxed(0)).as_obj().clone())
}

/// `builtin_initialize runInitializersRef : IO.Ref Bool ← IO.mkRef false`.
#[lean_obj::lean_export(
    "_private.Lean.ImportingFlag.0.Lean.initFn._@.Lean.ImportingFlag.2251799370._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_run_initializers_ref() -> Result<Obj, IoError> {
    Ok(LeanRef::<Obj>::alloc(Obj::boxed(0)).as_obj().clone())
}
