//! Lean module `Lake.CLI.Error`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lake.CliError")]
#[derive(LeanInhabited, LeanRepr)]
#[lean(default = <CliError as CliErrorApi>::missing_command())]
pub enum CliError {
    MissingCommand,
    UnknownCommand {
        cmd: lean_obj::LString,
    },
    MissingArg {
        arg: lean_obj::LString,
    },
    MissingOptArg {
        opt: lean_obj::LString,
        arg: lean_obj::LString,
    },
    InvalidOptArg {
        opt: lean_obj::LString,
        arg: lean_obj::LString,
    },
    UnknownShortOption {
        #[lean(char)]
        opt: u32,
    },
    UnknownLongOption {
        opt: lean_obj::LString,
    },
    UnexpectedArguments {
        args: crate::List<lean_obj::LString>,
    },
    UnexpectedPlus,
    UnknownTemplate {
        spec: lean_obj::LString,
    },
    UnknownConfigLang {
        spec: lean_obj::LString,
    },
    UnknownModule {
        r#mod: crate::init::prelude::Name,
    },
    UnknownModulePath {
        path: crate::init::system::file_path::FilePath,
    },
    UnknownPackage {
        spec: lean_obj::LString,
    },
    UnknownFacet {
        r#type: lean_obj::LString,
        facet: crate::init::prelude::Name,
    },
    UnknownTarget {
        target: crate::init::prelude::Name,
    },
    MissingModule {
        pkg: crate::init::prelude::Name,
        r#mod: crate::init::prelude::Name,
    },
    MissingTarget {
        pkg: crate::init::prelude::Name,
        spec: lean_obj::LString,
    },
    InvalidBuildTarget {
        key: lean_obj::LString,
    },
    InvalidTargetSpec {
        spec: lean_obj::LString,
        #[lean(char)]
        too_many: u32,
    },
    InvalidFacet {
        target: crate::init::prelude::Name,
        facet: crate::init::prelude::Name,
    },
    UnknownExe {
        spec: lean_obj::LString,
    },
    UnknownScript {
        script: lean_obj::LString,
    },
    MissingScriptDoc {
        script: lean_obj::LString,
    },
    InvalidScriptSpec {
        spec: lean_obj::LString,
    },
    OutputConfigExists {
        path: crate::init::system::file_path::FilePath,
    },
    UnknownLeanInstall,
    UnknownLakeInstall,
    LeanRevMismatch {
        expected: lean_obj::LString,
        actual: lean_obj::LString,
    },
    InvalidEnv {
        msg: lean_obj::LString,
    },
    MissingRootDir {
        path: crate::init::system::file_path::FilePath,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CliError;
}
