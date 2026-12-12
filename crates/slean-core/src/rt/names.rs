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

/// A private declaration's name: `_private.<module>.0.<name>` (a `register_builtin_option` in a
/// `module` file without `public`, for instance).
pub fn private_name(module: &[&str], name: &[&str]) -> Name {
    use lean_obj::Nat;
    let mut n = Name::str(Name::anonymous(), LString::new("_private"));
    for p in module {
        n = Name::str(n, LString::new(p));
    }
    n = Name::num(n, Nat::from_u64(0));
    for p in name {
        n = Name::str(n, LString::new(p));
    }
    n
}

/// The name of a hygienic `initFn` (a `builtin_initialize` block's, or an option's):
/// `_private.<module>.0.<name>._@.<module>.<ctx>._hygCtx._hyg.<hyg>`, multi-threaded, as the
/// `decl_name%` a registration keeps in a global table every thread reads. `ctx` and `hyg` come
/// from the compiled declaration's name (`cargo xtask abi-gen --ir <module> ''`).
pub fn hygienic_private_name(module: &[&str], name: &[&str], ctx: u64, hyg: u64) -> Name {
    use lean_obj::Nat;
    let mut n = Name::str(Name::anonymous(), LString::new("_private"));
    for p in module {
        n = Name::str(n, LString::new(p));
    }
    n = Name::num(n, Nat::from_u64(0));
    for p in name {
        n = Name::str(n, LString::new(p));
    }
    n = Name::str(n, LString::new("_@"));
    for p in module {
        n = Name::str(n, LString::new(p));
    }
    n = Name::num(n, Nat::from_u64(ctx));
    n = Name::str(n, LString::new("_hygCtx"));
    n = Name::str(n, LString::new("_hyg"));
    lean_obj::Shared::new(Name::num(n, Nat::from_u64(hyg))).into_inner()
}
