//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/FmtM/Error.lean`
//! (Copyright Lean FRO, Apache 2.0): formatter error types and helpers.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj};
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
// ---- `ToString` instances (their lambdas; the instances are closed constants) ----

/// Field `i` of the constructor object `o`.
fn ctor_field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("a constructor").field(i).clone()
}

/// `Lean.Fmt.instToStringInputError._lam_0`: the error's message, field 0 of `parseError` and
/// field 1 of the other constructors.
#[lean_obj::lean_export("Lean.Fmt.instToStringInputError._lam_0", boxed)]
pub fn inst_to_string_input_error_lam_0(e: &Obj) -> Obj {
    let parse_error = e.ctor().expect("an InputError").tag() == 0;
    ctor_field(e, if parse_error { 0 } else { 1 })
}

/// `Lean.Fmt.instToStringElaborationError._lam_0`: `malformedInputSyntax`'s message, its field 2.
#[lean_obj::lean_export("Lean.Fmt.instToStringElaborationError._lam_0", boxed)]
pub fn inst_to_string_elaboration_error_lam_0(e: &Obj) -> Obj {
    ctor_field(e, 2)
}

/// `Lean.Fmt.instToStringFmtError._lam_0`: the error's message, field 1 of every constructor.
#[lean_obj::lean_export("Lean.Fmt.instToStringFmtError._lam_0", boxed)]
pub fn inst_to_string_fmt_error_lam_0(e: &Obj) -> Obj {
    ctor_field(e, 1)
}

/// `Lean.Fmt.instToStringError._lam_0`: `"Internal error."` for `internal`, else the message of the
/// input, elaboration or formatting error it wraps.
#[lean_obj::lean_export("Lean.Fmt.instToStringError._lam_0", boxed)]
pub fn inst_to_string_error_lam_0(e: &Obj) -> Obj {
    match e.ctor().expect("an Error").tag() {
        0 => lean_obj::Value::into_obj(LString::new("Internal error.")),
        1 => inst_to_string_input_error_lam_0(&ctor_field(e, 0)),
        2 => inst_to_string_elaboration_error_lam_0(&ctor_field(e, 0)),
        _ => inst_to_string_fmt_error_lam_0(&ctor_field(e, 0)),
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        pap fn p_l_lean_fmt_insttostringelaborationerror_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_instToStringElaborationError___lam__0___boxed" / 1;
        pap fn p_l_lean_fmt_insttostringerror_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_instToStringError___lam__0___boxed" / 1;
        pap fn p_l_lean_fmt_insttostringfmterror_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_instToStringFmtError___lam__0___boxed" / 1;
        pap fn p_l_lean_fmt_insttostringinputerror_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Fmt_instToStringInputError___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedElaborationError", module = "Lean.Fmt.FmtM.Error")] pub c_l_lean_fmt_instinhabitedelaborationerror "Lean.Fmt.instInhabitedElaborationError" = {
        let x_1 = c_l_lean_fmt_instinhabitedelaborationerror_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedElaborationError.default", module = "Lean.Fmt.FmtM.Error")] pub c_l_lean_fmt_instinhabitedelaborationerror_default "Lean.Fmt.instInhabitedElaborationError.default" = {
        let x_1 = c_l_lean_fmt_instinhabitedelaborationerror_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedelaborationerror_default_closed_0 "Lean.Fmt.instInhabitedElaborationError.default._closed_0" = {
        let x_1 = c_l_lean_fmt_instinhabitedinputerror_default_closed_0();
        let x_2 = boxed(0);
        let x_3 = ctor(0, [x_2.clone(), x_1.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedError", module = "Lean.Fmt.FmtM.Error")] pub c_l_lean_fmt_instinhabitederror "Lean.Fmt.instInhabitedError" = {
        let x_1 = c_l_lean_fmt_instinhabitederror_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedError.default", module = "Lean.Fmt.FmtM.Error")] pub c_l_lean_fmt_instinhabitederror_default "Lean.Fmt.instInhabitedError.default" = {
        let x_1 = c_l_lean_fmt_instinhabitederror_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitederror_default_closed_0 "Lean.Fmt.instInhabitedError.default._closed_0" = {
        let x_1 = 0u8;
        let x_2 = ctor(0, [], 1).u8(0, x_1).finish();
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedFmtError", module = "Lean.Fmt.FmtM.Error")] pub c_l_lean_fmt_instinhabitedfmterror "Lean.Fmt.instInhabitedFmtError" = {
        let x_1 = c_l_lean_fmt_instinhabitedfmterror_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedFmtError.default", module = "Lean.Fmt.FmtM.Error")] pub c_l_lean_fmt_instinhabitedfmterror_default "Lean.Fmt.instInhabitedFmtError.default" = {
        let x_1 = c_l_lean_fmt_instinhabitedfmterror_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedfmterror_default_closed_0 "Lean.Fmt.instInhabitedFmtError.default._closed_0" = {
        let x_1 = c_l_lean_fmt_instinhabitedinputerror_default_closed_0();
        let x_2 = boxed(0);
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedInputError", module = "Lean.Fmt.FmtM.Error")] pub c_l_lean_fmt_instinhabitedinputerror "Lean.Fmt.instInhabitedInputError" = {
        let x_1 = c_l_lean_fmt_instinhabitedinputerror_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedInputError.default", module = "Lean.Fmt.FmtM.Error")] pub c_l_lean_fmt_instinhabitedinputerror_default "Lean.Fmt.instInhabitedInputError.default" = {
        let x_1 = c_l_lean_fmt_instinhabitedinputerror_default_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedinputerror_default_closed_0 "Lean.Fmt.instInhabitedInputError.default._closed_0" = {
        let x_1 = s("");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedinputerror_default_closed_1 "Lean.Fmt.instInhabitedInputError.default._closed_1" = {
        let x_1 = c_l_lean_fmt_instinhabitedinputerror_default_closed_0();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instToStringElaborationError", module = "Lean.Fmt.FmtM.Error")] pub c_l_lean_fmt_insttostringelaborationerror "Lean.Fmt.instToStringElaborationError" = {
        let x_1 = c_l_lean_fmt_insttostringelaborationerror_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_insttostringelaborationerror_closed_0 "Lean.Fmt.instToStringElaborationError._closed_0" = {
        let x_1 = obj(p_l_lean_fmt_insttostringelaborationerror_lam_0_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instToStringError", module = "Lean.Fmt.FmtM.Error")] pub c_l_lean_fmt_insttostringerror "Lean.Fmt.instToStringError" = {
        let x_1 = c_l_lean_fmt_insttostringerror_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_insttostringerror_closed_0 "Lean.Fmt.instToStringError._closed_0" = {
        let x_1 = obj(p_l_lean_fmt_insttostringerror_lam_0_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instToStringFmtError", module = "Lean.Fmt.FmtM.Error")] pub c_l_lean_fmt_insttostringfmterror "Lean.Fmt.instToStringFmtError" = {
        let x_1 = c_l_lean_fmt_insttostringfmterror_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_insttostringfmterror_closed_0 "Lean.Fmt.instToStringFmtError._closed_0" = {
        let x_1 = obj(p_l_lean_fmt_insttostringfmterror_lam_0_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instToStringInputError", module = "Lean.Fmt.FmtM.Error")] pub c_l_lean_fmt_insttostringinputerror "Lean.Fmt.instToStringInputError" = {
        let x_1 = c_l_lean_fmt_insttostringinputerror_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_insttostringinputerror_closed_0 "Lean.Fmt.instToStringInputError._closed_0" = {
        let x_1 = obj(p_l_lean_fmt_insttostringinputerror_lam_0_boxed_0());
        x_1
    } }
}
