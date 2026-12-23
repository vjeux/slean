//! Port of Lean v4.36.0's `src/Lean/ImportingFlag.lean` (Copyright (c) 2019 Microsoft
//! Corporation, Apache 2.0; author Leonardo de Moura): the "importing" and "run initializers"
//! flags, over the module's `IO.Ref Bool`s (`importingRef`, `runInitializersRef`).

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::monad::LeanRef;
use lean_obj::{Obj, Value};

type IoError = lean_types::init::system::io_error::Error;

fn importing_ref() -> LeanRef<Obj> {
    LeanRef::new(
        crate::lean_globals::lean::importing_flag::IMPORTING_REF
            .get()
            .clone(),
    )
    .expect("importingRef: an IO.Ref")
}

fn run_initializers_ref() -> LeanRef<Obj> {
    LeanRef::new(
        crate::lean_globals::lean::importing_flag::RUN_INITIALIZERS_REF
            .get()
            .clone(),
    )
    .expect("runInitializersRef: an IO.Ref")
}

fn get_bool(r: &LeanRef<Obj>) -> bool {
    r.get().unbox() == Some(1)
}

fn set_bool(r: &LeanRef<Obj>, b: bool) {
    r.set(Obj::boxed(b as usize));
}

/// `enableInitializersExecution` (`lean_enable_initializer_execution`): `initialize` code runs
/// when importing .olean files from now on.
#[lean_obj::lean_export(
    "Lean.enableInitializersExecution",
    symbol = "lean_enable_initializer_execution",
    world,
    boxed
)]
pub fn enable_initializers_execution() -> Obj {
    set_bool(&run_initializers_ref(), true);
    Obj::boxed(0)
}

/// `isInitializerExecutionEnabled`.
#[lean_obj::lean_export("Lean.isInitializerExecutionEnabled", world, boxed)]
pub fn is_initializer_execution_enabled() -> bool {
    get_bool(&run_initializers_ref())
}

/// `initializing`: executing `builtin_initialize` declarations (`IO.initializing`) or importing
/// modules.
#[lean_obj::lean_export("Lean.initializing", world, boxed)]
pub fn initializing() -> bool {
    lean_types::externs::init::system::io::initializing() || get_bool(&importing_ref())
}

/// `withImporting x`: `x` with the "importing" flag on, both flags off afterwards.
#[lean_obj::lean_export("Lean.withImporting", erased = [0], io, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn with_importing(x: Obj) -> Result<Obj, IoError> {
    set_bool(&importing_ref(), true);
    let r = decode_est_out(Closure::from_obj(x).into_apply1(Obj::boxed(0)));
    // `finally`
    set_bool(&importing_ref(), false);
    set_bool(&run_initializers_ref(), false);
    r.map_err(IoError::from_obj)
}

/// `setInitializing initializing` (private, `lean_set_initializing`): the "importing" flag.
#[lean_obj::lean_export(
    "_private.Lean.ImportingFlag.0.Lean.setInitializing",
    symbol = "lean_set_initializing",
    world,
    boxed
)]
pub fn set_initializing(initializing: bool) -> Obj {
    set_bool(&importing_ref(), initializing);
    Obj::boxed(0)
}
