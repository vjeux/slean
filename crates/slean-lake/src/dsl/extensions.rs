//! Startup code of `Lake.DSL.Extensions` (`src/lake/Lake/DSL/Extensions.lean`, Copyright Lean FRO,
//! Apache 2.0): the `initFn`s of its three `builtin_initialize` declarations, which register the
//! environment extensions a lakefile's elaboration reads (`nameExt`, `dirExt`, `optsExt`; the
//! module's compiled initializer stores each result in its global), and their `_lam_0`s, the
//! `pure initial` each passes as `mkInitial`. Ported per Space slean/startup-code-recipe.md: the
//! lambdas are passed as paps of their `___boxed` symbols, and everything the registration keeps
//! goes through `Shared`.

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Shared, Value};
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
use lean_types::prelude::*;

/// `Lake.<s>`: the extension's `decl_name%`.
fn lake_name(s: &str) -> Name {
    Name::str(
        Name::str(Name::anonymous(), LString::new("Lake")),
        LString::new(s),
    )
}

/// `registerEnvExtension mkInitial` with the defaults spelled out: no `replay?`,
/// `asyncMode := .mainOnly`, `name := decl_name%`, `trackGen := false`, `logWrites := false`.
fn register(mk_initial: Closure, name: &str) -> Result<Obj, IoError> {
    slean_lean::env::environment::register_env_extension(
        Shared::new(mk_initial.into_obj()).into_inner(),
        lean_types::Option::none(),
        AsyncMode::main_only(),
        Shared::new(lake_name(name)).into_inner(),
        false,
        false,
    )
    .map(Value::into_obj)
}

/// `builtin_initialize nameExt : EnvExtension (Nat × Name) ← registerEnvExtension (pure ⟨0,
/// .anonymous⟩)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.Extensions.0.Lake.initFn._@.Lake.DSL.Extensions.855666303._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_name_ext() -> Result<Obj, IoError> {
    let initial = Prod::<Nat, Name>::new(Nat::small(0), Name::anonymous());
    register(
        name_ext_mk_initial(Shared::new(initial.into_obj()).into_inner()),
        "nameExt",
    )
}

/// `builtin_initialize dirExt : EnvExtension (Option System.FilePath) ← registerEnvExtension
/// (pure none)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.Extensions.0.Lake.initFn._@.Lake.DSL.Extensions.4018895451._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_dir_ext() -> Result<Obj, IoError> {
    register(dir_ext_mk_initial(Obj::boxed(0)), "dirExt")
}

/// `builtin_initialize optsExt : EnvExtension (Option (NameMap String)) ← registerEnvExtension
/// (pure none)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.Extensions.0.Lake.initFn._@.Lake.DSL.Extensions.3376486231._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_opts_ext() -> Result<Obj, IoError> {
    register(opts_ext_mk_initial(Obj::boxed(0)), "optsExt")
}

/// nameExt's `initFn._lam_0`: `pure initial`, the IO action's result (`EST.Out.ok initial`).
#[lean_obj::lean_export(
    "_private.Lake.DSL.Extensions.0.Lake.initFn._lam_0._@.Lake.DSL.Extensions.855666303._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn name_ext_lam_0(initial: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(initial))
}

/// dirExt's `initFn._lam_0`: `pure none`'s result.
#[lean_obj::lean_export(
    "_private.Lake.DSL.Extensions.0.Lake.initFn._lam_0._@.Lake.DSL.Extensions.4018895451._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn dir_ext_lam_0(initial: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(initial))
}

/// optsExt's `initFn._lam_0`: `pure none`'s result.
#[lean_obj::lean_export(
    "_private.Lake.DSL.Extensions.0.Lake.initFn._lam_0._@.Lake.DSL.Extensions.3376486231._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn opts_ext_lam_0(initial: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(initial))
}

lean_obj::import! {
    pap fn name_ext_mk_initial(initial: Obj) -> Closure = "l___private_Lake_DSL_Extensions_0__Lake_initFn___lam__0_00___x40_Lake_DSL_Extensions_855666303____hygCtx___hyg_2____boxed" / 2;
    pap fn dir_ext_mk_initial(initial: Obj) -> Closure = "l___private_Lake_DSL_Extensions_0__Lake_initFn___lam__0_00___x40_Lake_DSL_Extensions_4018895451____hygCtx___hyg_2____boxed" / 2;
    pap fn opts_ext_mk_initial(initial: Obj) -> Closure = "l___private_Lake_DSL_Extensions_0__Lake_initFn___lam__0_00___x40_Lake_DSL_Extensions_3376486231____hygCtx___hyg_2____boxed" / 2;
}
