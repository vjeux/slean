//! Names the ports build: simple names (`` `foo ``).

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi};

/// `` `s ``: `Name.str .anonymous s`.
pub fn simple(s: &str) -> Name {
    Name::str(Name::anonymous(), LString::new(s))
}

/// `Name.anonymous`.
pub fn anonymous() -> Name {
    Name::anonymous()
}
