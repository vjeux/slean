//! Lean names and other closed terms built once from Rust (spec 002 FR16): `closed!`.

use lean_obj::Obj;
use lean_types::init::prelude::Name;

/// `Name.anonymous`.
pub fn anonymous() -> Name {
    Name::from_obj(Obj::boxed(0))
}

/// `closed!(T, X = expr)`: a `LeanLazy<T>` holding a closed term, built once on first use.
#[macro_export]
macro_rules! closed {
    ($t:ty, $($id:ident = $e:expr),* $(,)?) => {$(
        static $id: lean_obj::statics::LeanLazy<$t> = lean_obj::statics::LeanLazy::new(|| $e);
    )*};
}
