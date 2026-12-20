//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/FmtM/Error.lean`
//! (Copyright Lean FRO, Apache 2.0): formatter error types and helpers.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::init::prelude::Syntax;
use lean_types::lean::fmt::core::formatter::FormattingError;
use lean_types::lean::fmt::fmt_m::error::{
    ElaborationError, ElaborationErrorApi as _, Error, ErrorApi as _, ErrorView, FmtError,
    FmtErrorApi as _, FmtErrorView, InputError, InputErrorApi as _, InputErrorView, InternalError,
};
use lean_types::{Option as LOption, OptionApi as _};

/// Result type in `FmtM`.
pub type R<T> = Result<T, Error>;

/// `Error.partialFormatter`: `.internal .partialFormatter`.
#[lean_obj::lean_export("Lean.Fmt.Error.partialFormatter", module = "Lean.Fmt.FmtM.Error")]
pub fn partial_formatter() -> Error {
    Error::internal(InternalError::PartialFormatter)
}

pub fn input_error_to_string(err: &InputError) -> LString {
    match err.view() {
        InputErrorView::ParseError { msg }
        | InputErrorView::EarlyTerminationCommand { msg, .. }
        | InputErrorView::ImportError { msg, .. } => msg.clone(),
    }
}

#[lean_obj::lean_export("Lean.Fmt.InputError.ref?", boxed)]
pub fn input_error_ref_q(err: &InputError) -> LOption<Syntax> {
    match err.view() {
        InputErrorView::ParseError { .. } => LOption::none(),
        InputErrorView::EarlyTerminationCommand { stx, .. }
        | InputErrorView::ImportError { stx, .. } => LOption::some(stx.clone()),
    }
}

#[lean_obj::lean_export("Lean.Fmt.ElaborationError.ref", boxed)]
pub fn elaboration_error_ref(err: &ElaborationError) -> Syntax {
    err.stx().clone()
}

pub fn fmt_error_to_string(err: &FmtError) -> LString {
    match err.view() {
        FmtErrorView::FormattingFailure { msg, .. }
        | FmtErrorView::ReparseFailure { msg, .. }
        | FmtErrorView::ReparseStopMismatch { msg, .. }
        | FmtErrorView::ReparseStructureMismatch { msg, .. }
        | FmtErrorView::TaintedFormatting { msg, .. } => msg.clone(),
    }
}

#[lean_obj::lean_export("Lean.Fmt.FmtError.ref", boxed)]
pub fn fmt_error_ref(err: &FmtError) -> Syntax {
    match err.view() {
        FmtErrorView::FormattingFailure { stx, .. }
        | FmtErrorView::ReparseFailure { stx, .. }
        | FmtErrorView::ReparseStopMismatch { stx, .. }
        | FmtErrorView::ReparseStructureMismatch { stx, .. }
        | FmtErrorView::TaintedFormatting { stx, .. } => stx.clone(),
    }
}

pub fn error_to_string(err: &Error) -> LString {
    match err.view() {
        ErrorView::Internal { .. } => LString::new("Internal error."),
        ErrorView::Input { err } => input_error_to_string(err),
        ErrorView::Elaboration { err } => err.msg().clone(),
        ErrorView::Fmt { err } => fmt_error_to_string(err),
    }
}

#[lean_obj::lean_export("Lean.Fmt.Error.ref?")]
pub fn error_ref_q(err: Error) -> LOption<Syntax> {
    match err.view() {
        ErrorView::Internal { .. } => LOption::none(),
        ErrorView::Input { err } => input_error_ref_q(err),
        ErrorView::Elaboration { err } => LOption::some(elaboration_error_ref(err)),
        ErrorView::Fmt { err } => LOption::some(fmt_error_ref(err)),
    }
}

#[lean_obj::lean_export("Lean.Fmt.Error.ofFormattingError", boxed, repr(x1 = u8))]
pub fn error_of_formatting_error(stx: Syntax, err: FormattingError) -> Error {
    match err {
        FormattingError::Failure => Error::fmt_(FmtError::formatting_failure(
            stx,
            LString::new(
                "Formatting of the document produced by the current set of `[fmt]` \
                 annotations has failed. This issue is commonly caused by `Doc.failure` or attempting to \
                 flatten a document with hard newlines.",
            ),
        )),
        FormattingError::Tainted => Error::fmt_(FmtError::tainted_formatting(
            stx,
            LString::new(
                "Formatting of the document produced by the current set of `[fmt]` \
                 annotations contains a part that always exceeds the maximum column width within which \
                 the formatter attempts to find optimal configurations (200). This issue is commonly caused \
                 by syntax in the document that is not formatted (e.g. because there is no `[fmt]` \
                 attribute \
                 for it) and is also very long in the input document. To format the parts of the document \
                 that are formatteable, either break up the document that is not formatted or write a \
                 formatter for it.",
            ),
        )),
    }
}

pub fn malformed_input_syntax(stx: Syntax, reason: &str) -> Error {
    Error::elaboration(ElaborationError::mk(
        stx,
        LString::new(reason),
        LString::new(&format!(
            "Input syntax to the formatter is malformed: {reason}."
        )),
    ))
}
