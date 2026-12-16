//! Port of Lake's `LakeMain` (`src/lake/LakeMain.lean`, Copyright Microsoft Corporation; Apache
//! 2.0, authors Gabriel Ebner, Sebastian Ullrich, Mac Malone): `lake`'s `main`, which slean's
//! `lake` binary (`src/main.rs`) runs as Lean's generated C `main` does
//! (`lean_obj::lean_main::run_lean_main_with_args`: the module initializers, the end of
//! initialization, the task manager, `lean_run_main`'s thread). The compiled C of `LakeMain`
//! supplies the module initializer only (its C `main` is renamed `slean_lake_main` and unused).
#![forbid(unsafe_code)]

use lean_obj::Obj;

lean_obj::import! {
    /// `Lake.cli args` (`BaseIO ExitCode`).
    fn lake_cli(args: Obj) -> u32 = "l_Lake_cli";
    /// `LakeMain`'s initializer: its imports' and its own, for every phase (the generated `main`
    /// calls it with `builtin` = 1).
    fn runtime_initialize_lake_main(builtin: u8) -> Obj = "runtime_initialize_LakeMain";
}

/// `main args : IO UInt32`: `Lake.cli args`, its exit code (a boxed `UInt32`).
pub fn main(args: Obj) -> Result<Obj, Obj> {
    Ok(Obj::boxed(lake_cli(args) as usize))
}

/// `lake` on the command line `args` (the program name first): `main`'s exit code, or 1 with the
/// `IO` error shown, as the generated C `main` returns it.
pub fn run(args: Vec<std::ffi::CString>) -> i32 {
    lean_obj::lean_main::run_lean_main_with_args(
        args,
        |b| {
            // spec 036 FR4: in v4.33, `LakeMain.c` calls `lean_initialize()` before
            // `runtime_initialize_LakeMain(1)` so `Lean`'s builtin elaborators are registered.
            slean_version::if_lt_4_34! {
                lean_obj::lean_main::lean_initialize(false);
            }
            runtime_initialize_lake_main(b)
        },
        main,
    )
}

/// [`run`] with `main` in place of `Lake.cli`: Lake's modules initialized as for `lake`, then
/// `main` (slean-lake-runner's entry, spec 031 FR25).
pub fn run_with(args: Vec<std::ffi::CString>, main: fn(Obj) -> Result<Obj, Obj>) -> i32 {
    lean_obj::lean_main::run_lean_main_with_args(args, runtime_initialize_lake_main, main)
}
