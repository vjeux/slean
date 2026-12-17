//! Lean module `Lean.Server.FileWorker.SetupFile`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Server.FileWorker.FileSetupResult")]
pub enum FileSetupResult {
    Success {
        setup: crate::lean::setup::ModuleSetup,
    },
    NoLakefile,
    ImportsOutOfDate,
    Error {
        msg: lean_obj::LString,
    },
}

#[lean_obj::lean_struct("Lean.Server.FileWorker.LakeSetupFileOutput")]
pub struct LakeSetupFileOutput {
    spawn_args: crate::init::system::io::SpawnArgs,
    exit_code: u32,
    stdout: lean_obj::LString,
    stderr: lean_obj::LString,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FileSetupResult;
    pub struct LakeSetupFileOutput;
}
