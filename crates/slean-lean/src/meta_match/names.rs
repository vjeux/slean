//! Lean names and other closed terms built once from Rust (spec 002 FR16): `meta_match_name!` and
//! `closed!`.

use lean_obj::{LString, Nat, Obj};
use lean_types::init::prelude::{Name, NameApi};

/// The name with these dot-separated components: string components through `Name.mkStr`, and a
/// component that is a decimal numeral through `Name.mkNum` (`_private.Lean.X.0.y`).
pub fn make(s: &str) -> Name {
    // `Name.anonymous` is the scalar 0 (lean-glue's `Name::anonymous()` calls a data symbol).
    let anonymous = Name::from_obj(Obj::boxed(0));
    s.split('.').fold(anonymous, |n, c| {
        if !c.is_empty() && c.bytes().all(|b| b.is_ascii_digit()) {
            Name::num(n, Nat::small(c.parse().expect("a small numeral")))
        } else {
            Name::str(n, LString::new(c))
        }
    })
}

/// The name with exactly these string components (`Name.mkStr` of each, digits included).
pub fn make_strs(parts: &[&str]) -> Name {
    let anonymous = Name::from_obj(Obj::boxed(0));
    parts
        .iter()
        .fold(anonymous, |n, c| Name::str(n, LString::new(c)))
}

/// `Name.anonymous`.
pub fn anonymous() -> Name {
    Name::from_obj(Obj::boxed(0))
}

/// `meta_match_name!(FALSE = "False")`: a `LeanLazy<Name>` built on first use.
#[macro_export]
macro_rules! meta_match_name {
    ($($id:ident = $s:literal),* $(,)?) => {$(
        static $id: lean_obj::statics::LeanLazy<lean_types::init::prelude::Name> =
            lean_obj::statics::LeanLazy::new(|| $crate::meta_match::names::make($s));
    )*};
}

/// `closed!(T, X = expr)`: a `LeanLazy<T>` holding a closed term, built once on first use.
#[macro_export]
macro_rules! closed {
    ($t:ty, $($id:ident = $e:expr),* $(,)?) => {$(
        static $id: lean_obj::statics::LeanLazy<$t> = lean_obj::statics::LeanLazy::new(|| $e);
    )*};
}
