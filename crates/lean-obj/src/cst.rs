//! spec 016 FR70: the compact form of generated constants (`src/gen/constants.rs`): each is a
//! [`lean_const!`](crate::lean_const) whose body builds the value with the short constructors
//! below, computed once on first use and kept persistent (a [`LeanLazy`](crate::LeanLazy)), as a
//! compiled module's closed term is. Pure Rust: no constant is read from a `.olean` file.

use crate::containers::{LString, Nat};
use crate::obj::{CtorInit, Obj, Value};

/// A string object.
#[inline]
pub fn s(v: &str) -> Obj {
    LString::new(v).into_obj()
}

/// A natural number object.
#[inline]
pub fn nat(n: u64) -> Obj {
    Nat::from_u64(n).into_obj()
}

/// Any value as an object.
#[inline]
pub fn obj<T: Value>(v: T) -> Obj {
    v.into_obj()
}

/// A constructor object with owned fields and `scalar_size` bytes of scalars, set through the
/// returned [`CtorInit`] ([`Obj::new_ctor`]).
#[inline]
pub fn ctor<const N: usize>(tag: u8, fields: [Obj; N], scalar_size: usize) -> CtorInit {
    Obj::new_ctor(tag, fields, scalar_size)
}

/// A scalar boxed in an object ([`Obj::boxed`]).
#[inline]
pub fn boxed(n: usize) -> Obj {
    Obj::boxed(n)
}

/// A generated constant (spec 016 FR70): `lean_const! { pub c_name "Lean.Name" = { ... } }`
/// defines `pub fn c_name() -> Obj`, documented with the Lean name, whose value the block computes
/// once, on first use, and keeps persistent (a [`LeanLazy`](crate::LeanLazy)). Attributes written
/// before its visibility go on the function (an attributed crate's `#[lean_export]`, spec 016
/// FR67).
#[macro_export]
macro_rules! lean_const {
    ($(#[$m:meta])* $vis:vis $name:ident $lean:literal = $body:expr) => {
        $(#[$m])*
        #[doc = concat!("`", $lean, "`")]
        $vis fn $name() -> $crate::Obj {
            static V: $crate::LeanLazy<$crate::Obj> = $crate::LeanLazy::new(|| $body);
            V.get().clone()
        }
    };
    ($(#[$m:meta])* $vis:vis $name:ident = $body:expr) => {
        $(#[$m])*
        $vis fn $name() -> $crate::Obj {
            static V: $crate::LeanLazy<$crate::Obj> = $crate::LeanLazy::new(|| $body);
            V.get().clone()
        }
    };
}

#[cfg(test)]
mod tests {
    /// spec 016 FR70: the compact constructors build what the expanded calls build.
    #[test]
    fn compact_constructors_build_the_expanded_objects() {
        use super::*;
        assert_eq!(boxed(3).unbox(), Some(3));
        let c = ctor(1, [boxed(7)], 0).finish();
        assert_eq!(c.tag(), Some(1));
        let _ = (s("x"), nat(5), obj(LString::new("y")));
    }
}
