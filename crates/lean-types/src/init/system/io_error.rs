//! Lean module `Init.System.IOError`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("IO.Error")]
#[lean(skip(Elim))]
pub enum Error {
    AlreadyExists {
        filename: crate::Option<lean_obj::LString>,
        os_code: u32,
        details: lean_obj::LString,
    },
    OtherError {
        os_code: u32,
        details: lean_obj::LString,
    },
    ResourceBusy {
        os_code: u32,
        details: lean_obj::LString,
    },
    ResourceVanished {
        os_code: u32,
        details: lean_obj::LString,
    },
    UnsupportedOperation {
        os_code: u32,
        details: lean_obj::LString,
    },
    HardwareFault {
        os_code: u32,
        details: lean_obj::LString,
    },
    UnsatisfiedConstraints {
        os_code: u32,
        details: lean_obj::LString,
    },
    IllegalOperation {
        os_code: u32,
        details: lean_obj::LString,
    },
    ProtocolError {
        os_code: u32,
        details: lean_obj::LString,
    },
    TimeExpired {
        os_code: u32,
        details: lean_obj::LString,
    },
    Interrupted {
        filename: lean_obj::LString,
        os_code: u32,
        details: lean_obj::LString,
    },
    NoFileOrDirectory {
        filename: lean_obj::LString,
        os_code: u32,
        details: lean_obj::LString,
    },
    InvalidArgument {
        filename: crate::Option<lean_obj::LString>,
        os_code: u32,
        details: lean_obj::LString,
    },
    PermissionDenied {
        filename: crate::Option<lean_obj::LString>,
        os_code: u32,
        details: lean_obj::LString,
    },
    ResourceExhausted {
        filename: crate::Option<lean_obj::LString>,
        os_code: u32,
        details: lean_obj::LString,
    },
    InappropriateType {
        filename: crate::Option<lean_obj::LString>,
        os_code: u32,
        details: lean_obj::LString,
    },
    NoSuchThing {
        filename: crate::Option<lean_obj::LString>,
        os_code: u32,
        details: lean_obj::LString,
    },
    UnexpectedEof,
    UserError {
        msg: lean_obj::LString,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Error;
}
