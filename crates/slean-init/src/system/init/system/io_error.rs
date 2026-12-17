//! `Init.System.IOError` (src/Init/System/IOError.lean): the constructors the runtime raises
//! `IO.Error`s with (`@[export lean_mk_io_error_*]`) and `IO.Error.toString`
//! (`@[export lean_io_error_to_string]`).

use lean_obj::LString;
use lean_types::init::system::io_error::{Error, ErrorApi as _, ErrorView};
use lean_types::{Option, OptionApi as _};

/// `IO.userError s` (`@[export lean_mk_io_user_error]`).
#[lean_obj::lean_export("IO.userError", symbol = "lean_mk_io_user_error")]
pub fn user_error(s: LString) -> Error {
    Error::user_error(s)
}

/// `IO.Error.mkAlreadyExistsFile` (`@[export lean_mk_io_error_already_exists_file]`):
/// `alreadyExists ∘ some`.
#[lean_obj::lean_export(
    "IO.Error.mkAlreadyExistsFile",
    symbol = "lean_mk_io_error_already_exists_file",
    boxed
)]
pub fn mk_already_exists_file(filename: LString, os_code: u32, details: LString) -> Error {
    Error::already_exists(Option::some(filename), os_code, details)
}

/// `IO.Error.mkEofError` (`@[export lean_mk_io_error_eof]`).
#[lean_obj::lean_export(
    "IO.Error.mkEofError",
    symbol = "lean_mk_io_error_eof",
    red_arg(void),
    red_arg_boxed
)]
pub fn mk_eof_error(_unit: lean_obj::Obj) -> Error {
    Error::unexpected_eof()
}

/// `IO.Error.mkInappropriateTypeFile` (`@[export lean_mk_io_error_inappropriate_type_file]`).
#[lean_obj::lean_export(
    "IO.Error.mkInappropriateTypeFile",
    symbol = "lean_mk_io_error_inappropriate_type_file",
    boxed
)]
pub fn mk_inappropriate_type_file(filename: LString, os_code: u32, details: LString) -> Error {
    Error::inappropriate_type(Option::some(filename), os_code, details)
}

/// `IO.Error.mkInterrupted` (`@[export lean_mk_io_error_interrupted]`).
#[lean_obj::lean_export(
    "IO.Error.mkInterrupted",
    symbol = "lean_mk_io_error_interrupted",
    boxed
)]
pub fn mk_interrupted(filename: LString, os_code: u32, details: LString) -> Error {
    Error::interrupted(filename, os_code, details)
}

/// `IO.Error.mkInvalidArgumentFile` (`@[export lean_mk_io_error_invalid_argument_file]`).
#[lean_obj::lean_export(
    "IO.Error.mkInvalidArgumentFile",
    symbol = "lean_mk_io_error_invalid_argument_file",
    boxed
)]
pub fn mk_invalid_argument_file(filename: LString, os_code: u32, details: LString) -> Error {
    Error::invalid_argument(Option::some(filename), os_code, details)
}

/// `IO.Error.mkNoFileOrDirectory` (`@[export lean_mk_io_error_no_file_or_directory]`).
#[lean_obj::lean_export(
    "IO.Error.mkNoFileOrDirectory",
    symbol = "lean_mk_io_error_no_file_or_directory",
    boxed
)]
pub fn mk_no_file_or_directory(filename: LString, os_code: u32, details: LString) -> Error {
    Error::no_file_or_directory(filename, os_code, details)
}

/// `IO.Error.mkNoSuchThingFile` (`@[export lean_mk_io_error_no_such_thing_file]`).
#[lean_obj::lean_export(
    "IO.Error.mkNoSuchThingFile",
    symbol = "lean_mk_io_error_no_such_thing_file",
    boxed
)]
pub fn mk_no_such_thing_file(filename: LString, os_code: u32, details: LString) -> Error {
    Error::no_such_thing(Option::some(filename), os_code, details)
}

/// `IO.Error.mkPermissionDeniedFile` (`@[export lean_mk_io_error_permission_denied_file]`).
#[lean_obj::lean_export(
    "IO.Error.mkPermissionDeniedFile",
    symbol = "lean_mk_io_error_permission_denied_file",
    boxed
)]
pub fn mk_permission_denied_file(filename: LString, os_code: u32, details: LString) -> Error {
    Error::permission_denied(Option::some(filename), os_code, details)
}

/// `IO.Error.mkResourceExhaustedFile` (`@[export lean_mk_io_error_resource_exhausted_file]`).
#[lean_obj::lean_export(
    "IO.Error.mkResourceExhaustedFile",
    symbol = "lean_mk_io_error_resource_exhausted_file",
    boxed
)]
pub fn mk_resource_exhausted_file(filename: LString, os_code: u32, details: LString) -> Error {
    Error::resource_exhausted(Option::some(filename), os_code, details)
}

/// `IO.Error.mkUnsupportedOperation` (`@[export lean_mk_io_error_unsupported_operation]`).
#[lean_obj::lean_export(
    "IO.Error.mkUnsupportedOperation",
    symbol = "lean_mk_io_error_unsupported_operation",
    boxed
)]
pub fn mk_unsupported_operation(os_code: u32, details: LString) -> Error {
    Error::unsupported_operation(os_code, details)
}

/// `IO.Error.mkResourceExhausted` (`@[export lean_mk_io_error_resource_exhausted]`):
/// `resourceExhausted none`.
#[lean_obj::lean_export(
    "IO.Error.mkResourceExhausted",
    symbol = "lean_mk_io_error_resource_exhausted",
    boxed
)]
pub fn mk_resource_exhausted(os_code: u32, details: LString) -> Error {
    Error::resource_exhausted(Option::none(), os_code, details)
}

/// `IO.Error.mkAlreadyExists` (`@[export lean_mk_io_error_already_exists]`).
#[lean_obj::lean_export(
    "IO.Error.mkAlreadyExists",
    symbol = "lean_mk_io_error_already_exists",
    boxed
)]
pub fn mk_already_exists(os_code: u32, details: LString) -> Error {
    Error::already_exists(Option::none(), os_code, details)
}

/// `IO.Error.mkInappropriateType` (`@[export lean_mk_io_error_inappropriate_type]`).
#[lean_obj::lean_export(
    "IO.Error.mkInappropriateType",
    symbol = "lean_mk_io_error_inappropriate_type",
    boxed
)]
pub fn mk_inappropriate_type(os_code: u32, details: LString) -> Error {
    Error::inappropriate_type(Option::none(), os_code, details)
}

/// `IO.Error.mkNoSuchThing` (`@[export lean_mk_io_error_no_such_thing]`).
#[lean_obj::lean_export(
    "IO.Error.mkNoSuchThing",
    symbol = "lean_mk_io_error_no_such_thing",
    boxed
)]
pub fn mk_no_such_thing(os_code: u32, details: LString) -> Error {
    Error::no_such_thing(Option::none(), os_code, details)
}

/// `IO.Error.mkResourceVanished` (`@[export lean_mk_io_error_resource_vanished]`).
#[lean_obj::lean_export(
    "IO.Error.mkResourceVanished",
    symbol = "lean_mk_io_error_resource_vanished",
    boxed
)]
pub fn mk_resource_vanished(os_code: u32, details: LString) -> Error {
    Error::resource_vanished(os_code, details)
}

/// `IO.Error.mkResourceBusy` (`@[export lean_mk_io_error_resource_busy]`).
#[lean_obj::lean_export(
    "IO.Error.mkResourceBusy",
    symbol = "lean_mk_io_error_resource_busy",
    boxed
)]
pub fn mk_resource_busy(os_code: u32, details: LString) -> Error {
    Error::resource_busy(os_code, details)
}

/// `IO.Error.mkInvalidArgument` (`@[export lean_mk_io_error_invalid_argument]`).
#[lean_obj::lean_export(
    "IO.Error.mkInvalidArgument",
    symbol = "lean_mk_io_error_invalid_argument",
    boxed
)]
pub fn mk_invalid_argument(os_code: u32, details: LString) -> Error {
    Error::invalid_argument(Option::none(), os_code, details)
}

/// `IO.Error.mkOtherError` (`@[export lean_mk_io_error_other_error]`).
#[lean_obj::lean_export(
    "IO.Error.mkOtherError",
    symbol = "lean_mk_io_error_other_error",
    boxed
)]
pub fn mk_other_error(os_code: u32, details: LString) -> Error {
    Error::other_error(os_code, details)
}

/// `IO.Error.mkPermissionDenied` (`@[export lean_mk_io_error_permission_denied]`).
#[lean_obj::lean_export(
    "IO.Error.mkPermissionDenied",
    symbol = "lean_mk_io_error_permission_denied",
    boxed
)]
pub fn mk_permission_denied(os_code: u32, details: LString) -> Error {
    Error::permission_denied(Option::none(), os_code, details)
}

/// `IO.Error.mkHardwareFault` (`@[export lean_mk_io_error_hardware_fault]`).
#[lean_obj::lean_export(
    "IO.Error.mkHardwareFault",
    symbol = "lean_mk_io_error_hardware_fault",
    boxed
)]
pub fn mk_hardware_fault(os_code: u32, details: LString) -> Error {
    Error::hardware_fault(os_code, details)
}

/// `IO.Error.mkUnsatisfiedConstraints` (`@[export lean_mk_io_error_unsatisfied_constraints]`).
#[lean_obj::lean_export(
    "IO.Error.mkUnsatisfiedConstraints",
    symbol = "lean_mk_io_error_unsatisfied_constraints",
    boxed
)]
pub fn mk_unsatisfied_constraints(os_code: u32, details: LString) -> Error {
    Error::unsatisfied_constraints(os_code, details)
}

/// `IO.Error.mkIllegalOperation` (`@[export lean_mk_io_error_illegal_operation]`).
#[lean_obj::lean_export(
    "IO.Error.mkIllegalOperation",
    symbol = "lean_mk_io_error_illegal_operation",
    boxed
)]
pub fn mk_illegal_operation(os_code: u32, details: LString) -> Error {
    Error::illegal_operation(os_code, details)
}

/// `IO.Error.mkProtocolError` (`@[export lean_mk_io_error_protocol_error]`).
#[lean_obj::lean_export(
    "IO.Error.mkProtocolError",
    symbol = "lean_mk_io_error_protocol_error",
    boxed
)]
pub fn mk_protocol_error(os_code: u32, details: LString) -> Error {
    Error::protocol_error(os_code, details)
}

/// `IO.Error.mkTimeExpired` (`@[export lean_mk_io_error_time_expired]`).
#[lean_obj::lean_export(
    "IO.Error.mkTimeExpired",
    symbol = "lean_mk_io_error_time_expired",
    boxed
)]
pub fn mk_time_expired(os_code: u32, details: LString) -> Error {
    Error::time_expired(os_code, details)
}

/// `IO.Error.downCaseFirst s` (private): `s.decapitalize`, the first character lowered
/// (`Char.toLower` lowers ASCII letters only); the string itself when nothing changes.
#[lean_obj::lean_export("_private.Init.System.IOError.0.IO.Error.downCaseFirst")]
pub fn down_case_first(s: LString) -> LString {
    match s.as_str().chars().next() {
        Some(c) if c.is_ascii_uppercase() => LString::new(&down_case_first_str(s.as_str())),
        _ => s,
    }
}

/// [`down_case_first`] on a Rust string.
fn down_case_first_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    if let Some(c) = chars.next() {
        out.push(c.to_ascii_lowercase());
        out.push_str(chars.as_str());
    }
    out
}

/// `IO.Error.fopenErrorToString gist fn code details?`.
#[lean_obj::lean_export("IO.Error.fopenErrorToString", boxed)]
pub fn fopen_error_to_string(
    gist: LString,
    file: &LString,
    code: u32,
    details: Option<LString>,
) -> LString {
    let gist = down_case_first_str(gist.as_str());
    let file = file.as_str();
    LString::new(&match details.get() {
        Some(d) => format!(
            "{gist} (error code: {code}, {})\n  file: {file}",
            down_case_first_str(d.as_str())
        ),
        None => format!("{gist} (error code: {code})\n  file: {file}"),
    })
}

/// `IO.Error.otherErrorToString gist code details?`.
#[lean_obj::lean_export("IO.Error.otherErrorToString", boxed)]
pub fn other_error_to_string(gist: LString, code: u32, details: Option<LString>) -> LString {
    let gist = down_case_first_str(gist.as_str());
    LString::new(&match details.get() {
        Some(d) => format!(
            "{gist} (error code: {code}, {})",
            down_case_first_str(d.as_str())
        ),
        None => format!("{gist} (error code: {code})"),
    })
}

/// `IO.Error.toString` (`@[export lean_io_error_to_string]`).
#[lean_obj::lean_export("IO.Error.toString", symbol = "lean_io_error_to_string")]
pub fn to_string(e: Error) -> LString {
    let s = LString::new;
    let some = |d: &LString| Option::some(d.clone());
    match e.view() {
        ErrorView::UnexpectedEof => s("end of file"),
        ErrorView::InappropriateType {
            filename,
            os_code,
            details,
        } => match filename.get() {
            Some(f) => fopen_error_to_string(s("inappropriate type"), f, os_code, some(details)),
            None => other_error_to_string(s("inappropriate type"), os_code, some(details)),
        },
        ErrorView::Interrupted {
            filename,
            os_code,
            details,
        } => fopen_error_to_string(
            s("interrupted system call"),
            filename,
            os_code,
            some(details),
        ),
        ErrorView::InvalidArgument {
            filename,
            os_code,
            details,
        } => match filename.get() {
            Some(f) => fopen_error_to_string(s("invalid argument"), f, os_code, some(details)),
            None => other_error_to_string(s("invalid argument"), os_code, some(details)),
        },
        ErrorView::NoFileOrDirectory {
            filename, os_code, ..
        } => fopen_error_to_string(
            s("no such file or directory"),
            filename,
            os_code,
            Option::none(),
        ),
        ErrorView::NoSuchThing {
            filename,
            os_code,
            details,
        } => match filename.get() {
            Some(f) => fopen_error_to_string(s("no such thing"), f, os_code, some(details)),
            None => other_error_to_string(s("no such thing"), os_code, some(details)),
        },
        ErrorView::PermissionDenied {
            filename,
            os_code,
            details,
        } => match filename.get() {
            Some(f) => fopen_error_to_string(details.clone(), f, os_code, Option::none()),
            None => other_error_to_string(details.clone(), os_code, Option::none()),
        },
        ErrorView::ResourceExhausted {
            filename,
            os_code,
            details,
        } => match filename.get() {
            Some(f) => fopen_error_to_string(s("resource exhausted"), f, os_code, some(details)),
            None => other_error_to_string(s("resource exhausted"), os_code, some(details)),
        },
        ErrorView::AlreadyExists {
            filename,
            os_code,
            details,
        } => match filename.get() {
            None => other_error_to_string(s("already exists"), os_code, some(details)),
            Some(f) => fopen_error_to_string(s("already exists"), f, os_code, some(details)),
        },
        ErrorView::OtherError { os_code, details } => {
            other_error_to_string(details.clone(), os_code, Option::none())
        }
        ErrorView::ResourceBusy { os_code, details } => {
            other_error_to_string(s("resource busy"), os_code, some(details))
        }
        ErrorView::ResourceVanished { os_code, details } => {
            other_error_to_string(s("resource vanished"), os_code, some(details))
        }
        ErrorView::HardwareFault { os_code, .. } => {
            other_error_to_string(s("hardware fault"), os_code, Option::none())
        }
        ErrorView::IllegalOperation { os_code, details } => {
            other_error_to_string(s("illegal operation"), os_code, some(details))
        }
        ErrorView::ProtocolError { os_code, details } => {
            other_error_to_string(s("protocol error"), os_code, some(details))
        }
        ErrorView::TimeExpired { os_code, details } => {
            other_error_to_string(s("time expired"), os_code, some(details))
        }
        ErrorView::UnsatisfiedConstraints { os_code, .. } => {
            other_error_to_string(s("directory not empty"), os_code, Option::none())
        }
        ErrorView::UnsupportedOperation { os_code, details } => {
            other_error_to_string(s("unsupported operation"), os_code, some(details))
        }
        ErrorView::UserError { msg } => msg.clone(),
    }
}

#[cfg(test)]
mod tests {
    /// `downCaseFirst` lowers an ASCII capital only, leaves the empty string as is.
    #[test]
    fn down_case_first_lowers_an_ascii_capital_only() {
        assert_eq!(
            super::down_case_first_str("Permission denied"),
            "permission denied"
        );
        assert_eq!(super::down_case_first_str("Éclair"), "Éclair");
        assert_eq!(super::down_case_first_str(""), "");
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        pap fn p_lean_io_error_to_string_0() -> lean_obj::closure::Closure = "lean_io_error_to_string" / 1;
        pap fn p_lean_mk_io_user_error_0() -> lean_obj::closure::Closure = "lean_mk_io_user_error" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instCoeStringError", module = "Init.System.IOError")] pub c_l_instcoestringerror "instCoeStringError" = { obj(p_lean_mk_io_user_error_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instInhabitedError", module = "Init.System.IOError")] pub c_l_instinhabitederror "instInhabitedError" = { let v391_x_1 = s("(`Inhabited.default` for `IO.Error`)"); ctor(18, [v391_x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("IO.Error.instToString", module = "Init.System.IOError")] pub c_l_io_error_insttostring "IO.Error.instToString" = { obj(p_lean_io_error_to_string_0()) } }
}
