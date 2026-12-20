//! Lean module `Lean.Fmt.FmtM.Error`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "Lean.Fmt.ElaborationError",
    ctor = "Lean.Fmt.ElaborationError.malformedInputSyntax"
)]
#[derive(LeanInhabited)]
#[lean(default =<ElaborationError as ElaborationErrorApi>:: mk (< crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>:: missing (), lean_obj::LString::new (""), lean_obj::LString::new ("")))]
pub struct ElaborationError {
    stx: crate::init::prelude::Syntax,
    reason: lean_obj::LString,
    msg: lean_obj::LString,
}

#[lean_obj::lean_enum("Lean.Fmt.Error")]
#[derive(LeanInhabited)]
#[lean(default =<Error as ErrorApi>:: internal (< InternalError as crate::derive::Inhabited>:: default_value ()))]
pub enum Error {
    Internal {
        #[lean(scalar = u8)]
        err: InternalError,
    },
    Input {
        err: InputError,
    },
    Elaboration {
        err: ElaborationError,
    },
    #[lean(fn = fmt_)]
    Fmt {
        err: FmtError,
    },
}

#[lean_obj::lean_enum("Lean.Fmt.FmtError")]
#[derive(LeanInhabited)]
#[lean(default =<FmtError as FmtErrorApi>:: formatting_failure (< crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>:: missing (), lean_obj::LString::new ("")))]
pub enum FmtError {
    FormattingFailure {
        stx: crate::init::prelude::Syntax,
        msg: lean_obj::LString,
    },
    ReparseFailure {
        stx: crate::init::prelude::Syntax,
        msg: lean_obj::LString,
    },
    ReparseStopMismatch {
        stx: crate::init::prelude::Syntax,
        msg: lean_obj::LString,
    },
    ReparseStructureMismatch {
        stx: crate::init::prelude::Syntax,
        msg: lean_obj::LString,
    },
    TaintedFormatting {
        stx: crate::init::prelude::Syntax,
        msg: lean_obj::LString,
    },
}

#[lean_obj::lean_enum("Lean.Fmt.InputError")]
#[derive(LeanInhabited)]
#[lean(default =<InputError as InputErrorApi>:: parse_error (lean_obj::LString::new ("")))]
pub enum InputError {
    ParseError {
        msg: lean_obj::LString,
    },
    EarlyTerminationCommand {
        stx: crate::init::prelude::Syntax,
        msg: lean_obj::LString,
    },
    ImportError {
        stx: crate::init::prelude::Syntax,
        msg: lean_obj::LString,
    },
}

#[lean_obj::lean_enum("Lean.Fmt.InternalError")]
#[derive(LeanInhabited)]
#[lean(default = InternalError::PartialFormatter)]
pub enum InternalError {
    PartialFormatter,
    Cancelled,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ElaborationError;
    pub struct Error;
    pub struct FmtError;
    pub struct InputError;
}
