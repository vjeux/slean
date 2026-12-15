//! `Init.System.IOError` (src/Init/System/IOError.lean): the constructors the runtime raises
//! `IO.Error`s with (`@[export lean_mk_io_error_*]`) and `IO.Error.toString`
//! (`@[export lean_io_error_to_string]`).

use lean_obj::LString;
use lean_types::init::system::io_error::{Error, ErrorApi as _, ErrorView};
use lean_types::{Option, OptionApi as _};

/// `IO.userError s` (`@[export lean_mk_io_user_error]`).
pub fn user_error(s: LString) -> Error {
    Error::user_error(s)
}

/// `IO.Error.mkAlreadyExistsFile` (`@[export lean_mk_io_error_already_exists_file]`):
/// `alreadyExists ∘ some`.
pub fn mk_already_exists_file(filename: LString, os_code: u32, details: LString) -> Error {
    Error::already_exists(Option::some(filename), os_code, details)
}

/// `IO.Error.mkEofError` (`@[export lean_mk_io_error_eof]`).
pub fn mk_eof_error(_unit: lean_obj::Obj) -> Error {
    Error::unexpected_eof()
}

/// `IO.Error.mkInappropriateTypeFile` (`@[export lean_mk_io_error_inappropriate_type_file]`).
pub fn mk_inappropriate_type_file(filename: LString, os_code: u32, details: LString) -> Error {
    Error::inappropriate_type(Option::some(filename), os_code, details)
}

/// `IO.Error.mkInterrupted` (`@[export lean_mk_io_error_interrupted]`).
pub fn mk_interrupted(filename: LString, os_code: u32, details: LString) -> Error {
    Error::interrupted(filename, os_code, details)
}

/// `IO.Error.mkInvalidArgumentFile` (`@[export lean_mk_io_error_invalid_argument_file]`).
pub fn mk_invalid_argument_file(filename: LString, os_code: u32, details: LString) -> Error {
    Error::invalid_argument(Option::some(filename), os_code, details)
}

/// `IO.Error.mkNoFileOrDirectory` (`@[export lean_mk_io_error_no_file_or_directory]`).
pub fn mk_no_file_or_directory(filename: LString, os_code: u32, details: LString) -> Error {
    Error::no_file_or_directory(filename, os_code, details)
}

/// `IO.Error.mkNoSuchThingFile` (`@[export lean_mk_io_error_no_such_thing_file]`).
pub fn mk_no_such_thing_file(filename: LString, os_code: u32, details: LString) -> Error {
    Error::no_such_thing(Option::some(filename), os_code, details)
}

/// `IO.Error.mkPermissionDeniedFile` (`@[export lean_mk_io_error_permission_denied_file]`).
pub fn mk_permission_denied_file(filename: LString, os_code: u32, details: LString) -> Error {
    Error::permission_denied(Option::some(filename), os_code, details)
}

/// `IO.Error.mkResourceExhaustedFile` (`@[export lean_mk_io_error_resource_exhausted_file]`).
pub fn mk_resource_exhausted_file(filename: LString, os_code: u32, details: LString) -> Error {
    Error::resource_exhausted(Option::some(filename), os_code, details)
}

/// `IO.Error.mkUnsupportedOperation` (`@[export lean_mk_io_error_unsupported_operation]`).
pub fn mk_unsupported_operation(os_code: u32, details: LString) -> Error {
    Error::unsupported_operation(os_code, details)
}

/// `IO.Error.mkResourceExhausted` (`@[export lean_mk_io_error_resource_exhausted]`):
/// `resourceExhausted none`.
pub fn mk_resource_exhausted(os_code: u32, details: LString) -> Error {
    Error::resource_exhausted(Option::none(), os_code, details)
}

/// `IO.Error.mkAlreadyExists` (`@[export lean_mk_io_error_already_exists]`).
pub fn mk_already_exists(os_code: u32, details: LString) -> Error {
    Error::already_exists(Option::none(), os_code, details)
}

/// `IO.Error.mkInappropriateType` (`@[export lean_mk_io_error_inappropriate_type]`).
pub fn mk_inappropriate_type(os_code: u32, details: LString) -> Error {
    Error::inappropriate_type(Option::none(), os_code, details)
}

/// `IO.Error.mkNoSuchThing` (`@[export lean_mk_io_error_no_such_thing]`).
pub fn mk_no_such_thing(os_code: u32, details: LString) -> Error {
    Error::no_such_thing(Option::none(), os_code, details)
}

/// `IO.Error.mkResourceVanished` (`@[export lean_mk_io_error_resource_vanished]`).
pub fn mk_resource_vanished(os_code: u32, details: LString) -> Error {
    Error::resource_vanished(os_code, details)
}

/// `IO.Error.mkResourceBusy` (`@[export lean_mk_io_error_resource_busy]`).
pub fn mk_resource_busy(os_code: u32, details: LString) -> Error {
    Error::resource_busy(os_code, details)
}

/// `IO.Error.mkInvalidArgument` (`@[export lean_mk_io_error_invalid_argument]`).
pub fn mk_invalid_argument(os_code: u32, details: LString) -> Error {
    Error::invalid_argument(Option::none(), os_code, details)
}

/// `IO.Error.mkOtherError` (`@[export lean_mk_io_error_other_error]`).
pub fn mk_other_error(os_code: u32, details: LString) -> Error {
    Error::other_error(os_code, details)
}

/// `IO.Error.mkPermissionDenied` (`@[export lean_mk_io_error_permission_denied]`).
pub fn mk_permission_denied(os_code: u32, details: LString) -> Error {
    Error::permission_denied(Option::none(), os_code, details)
}

/// `IO.Error.mkHardwareFault` (`@[export lean_mk_io_error_hardware_fault]`).
pub fn mk_hardware_fault(os_code: u32, details: LString) -> Error {
    Error::hardware_fault(os_code, details)
}

/// `IO.Error.mkUnsatisfiedConstraints` (`@[export lean_mk_io_error_unsatisfied_constraints]`).
pub fn mk_unsatisfied_constraints(os_code: u32, details: LString) -> Error {
    Error::unsatisfied_constraints(os_code, details)
}

/// `IO.Error.mkIllegalOperation` (`@[export lean_mk_io_error_illegal_operation]`).
pub fn mk_illegal_operation(os_code: u32, details: LString) -> Error {
    Error::illegal_operation(os_code, details)
}

/// `IO.Error.mkProtocolError` (`@[export lean_mk_io_error_protocol_error]`).
pub fn mk_protocol_error(os_code: u32, details: LString) -> Error {
    Error::protocol_error(os_code, details)
}

/// `IO.Error.mkTimeExpired` (`@[export lean_mk_io_error_time_expired]`).
pub fn mk_time_expired(os_code: u32, details: LString) -> Error {
    Error::time_expired(os_code, details)
}

/// `IO.Error.downCaseFirst s` (private): `s.decapitalize`, the first character lowered
/// (`Char.toLower` lowers ASCII letters only); the string itself when nothing changes.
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
