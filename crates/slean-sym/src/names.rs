//! Lean names built once from Rust (closed terms of the compiled modules): `name!`.

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi};

/// The name with these dot-separated string components (`Name.mkStr` of each).
pub fn make(s: &str) -> Name {
    s.split('.')
        .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c)))
}

/// `name!(OF_NAT = "OfNat.ofNat")`: a `LeanLazy<Name>` built on first use.
#[macro_export]
macro_rules! name {
    ($($id:ident = $s:literal),* $(,)?) => {$(
        static $id: lean_obj::statics::LeanLazy<lean_types::init::prelude::Name> =
            lean_obj::statics::LeanLazy::new(|| $crate::names::make($s));
    )*};
}
