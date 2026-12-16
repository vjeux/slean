//! Port of Lake's `LakeMain` (`src/lake/LakeMain.lean`, Copyright Microsoft Corporation; Apache
//! 2.0, authors Gabriel Ebner, Sebastian Ullrich, Mac Malone): `lake`'s `main`, which slean's
//! `lake` binary (`src/main.rs`) runs as Lean's generated C `main` does
//! (`lean_obj::lean_main::run_lean_main_with_args`: the module initializers, the end of
//! initialization, the task manager, `lean_run_main`'s thread). The module initializer is Rust too
//! (spec 002 FR30): `LakeMain`'s imports', in order; nothing of the `LakeMain` module's compiled
//! code (C or `.ir`) is linked.
#![forbid(unsafe_code)]

use lean_obj::Obj;

lean_obj::import! {
    /// `Lake.cli args` (`BaseIO ExitCode`).
    fn lake_cli(args: Obj) -> u32 = "l_Lake_cli";
    /// `runtime_initialize_Init_System_IO builtin`.
    fn runtime_initialize_init_system_io(builtin: u8) -> Obj = "runtime_initialize_Init_System_IO";
    /// `runtime_initialize_Lake_DSL builtin` (`Lake.DSL` registers Lake's builtins).
    fn runtime_initialize_lake_dsl(builtin: u8) -> Obj = "runtime_initialize_Lake_DSL";
    /// `runtime_initialize_Lake_CLI_Main builtin`.
    fn runtime_initialize_lake_cli_main(builtin: u8) -> Obj = "runtime_initialize_Lake_CLI_Main";
}

/// `main args : IO UInt32`: `Lake.cli args`, its exit code (a boxed `UInt32`).
pub fn main(args: Obj) -> Result<Obj, Obj> {
    Ok(Obj::boxed(lake_cli(args) as usize))
}

/// `runtime_initialize_LakeMain builtin` as Lean's compiler generates it (`LakeMain` is a
/// `module`): `lean_initialize()` (the runtime and `Init`, `Std` and `Lean`, so that `Lean`'s
/// builtin elaborators are registered; in v4.33 the generated C `main` runs it first, spec 036
/// FR4), then the imports' runtime initializers, `Init.System.IO`, `Lake.DSL` and `Lake.CLI.Main`;
/// `LakeMain`'s own `main` is [`main`].
fn initialize(builtin: u8) -> Obj {
    lean_obj::lean_main::lean_initialize(false);
    lean_obj::lean_main::initialize_imports(
        builtin,
        &[
            runtime_initialize_init_system_io,
            runtime_initialize_lake_dsl,
            runtime_initialize_lake_cli_main,
        ],
    )
}

/// `lake` on the command line `args` (the program name first): `main`'s exit code, or 1 with the
/// `IO` error shown, as the generated C `main` returns it.
pub fn run(args: Vec<std::ffi::CString>) -> i32 {
    lean_obj::lean_main::run_lean_main_with_args(args, initialize, main)
}

/// [`run`] with `main` in place of `Lake.cli`: Lake's modules initialized as for `lake`, then
/// `main` (slean-lake-runner's entry, spec 031 FR25).
pub fn run_with(args: Vec<std::ffi::CString>, main: fn(Obj) -> Result<Obj, Obj>) -> i32 {
    lean_obj::lean_main::run_lean_main_with_args(args, initialize, main)
}
