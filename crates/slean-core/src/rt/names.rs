//! Constant names the runtime and its ports use (trace classes, options, tags), each built once
//! on first use outside the heartbeat budget (`lean_obj::LeanLazy`), as Lean's closed terms are.

use super::views::*;

/// The name with these string components (`a.b.c` is `&["a", "b", "c"]`).
pub fn name(parts: &[&str]) -> Name {
    let mut n = Name::anonymous();
    for p in parts {
        n = Name::str(n, LString::new(p));
    }
    n
}

/// `static_name!(NAME = "a.b.c")`: a [`lean_obj::LeanLazy`] name (components split at dots).
#[macro_export]
macro_rules! static_name {
    ($($id:ident = $s:literal;)*) => {$(
        pub static $id: lean_obj::LeanLazy<$crate::rt::views::Name> = lean_obj::LeanLazy::new(|| {
            let parts: Vec<&str> = $s.split('.').collect();
            $crate::rt::names::name(&parts)
        });
    )*};
}
