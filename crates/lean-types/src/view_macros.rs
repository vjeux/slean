//! spec 016 FR61: the declarative macros lean-abi-gen's safe views expand from. The generator
//! writes one `lean_structure!`, `lean_inductive!` or `lean_enum!` invocation per Lean type, with
//! its layout (constructor indices, shapes, and where each field lives), instead of the expanded
//! view, kind, handle and API; these macros expand each into exactly what the generator wrote
//! before (`safe_views.rs`'s `safe_structure`, `safe_inductive`, `safe_enum`).
//!
//! A field is written `"<lean name>" <ident>: <place>(..)`, its place one of:
//! - `obj(T, i)`: object field `i` holding a `T` (a handle, a container, a `lean_obj::Obj`);
//! - `boxed(F, T, i)`: object field `i` holding a boxed scalar `T` (`crate::Boxed<F>`) of type `F`;
//! - `scalar(F, acc, off)`: a scalar of type `F` stored at byte `off` of the scalar area, read
//!   and written with lean-obj's `acc` accessor (`u8`, `u16`, `u32`, `u64`, `f32`, `f64`);
//! - `bool(acc, off)`: a `Bool` stored as a byte;
//! - `enm(F, R, acc, off)`: an enumeration `F` stored as its `R` index;
//! - `usize(i, byte)`: the `usize` field `i` (counted from the scalar area's start), at `byte`.

/// The type of a field in a view: objects borrowed for `'a`, scalars by value.
macro_rules! lean_view_ty {
    (obj($t:ty, $i:literal)) => { &'a $t };
    (boxed($f:ty, $t:ty, $i:literal)) => { $f };
    (scalar($f:ty, $acc:ident, $off:literal)) => { $f };
    (bool($acc:ident, $off:literal)) => { bool };
    (enm($f:ty, $r:ty, $acc:ident, $off:literal)) => { $f };
    (usize($i:literal, $b:literal)) => { usize };
}

/// The type a getter returns: objects borrowed from the handle, scalars by value.
macro_rules! lean_ret_ty {
    (obj($t:ty, $i:literal)) => {
        &$t
    };
    (boxed($f:ty, $t:ty, $i:literal)) => {
        $f
    };
    (scalar($f:ty, $acc:ident, $off:literal)) => {
        $f
    };
    (bool($acc:ident, $off:literal)) => {
        bool
    };
    (enm($f:ty, $r:ty, $acc:ident, $off:literal)) => {
        $f
    };
    (usize($i:literal, $b:literal)) => {
        usize
    };
}

/// The type of a field in a constructor and an update: scalars unboxed, the rest handles.
macro_rules! lean_arg_ty {
    (obj($t:ty, $i:literal)) => {
        $t
    };
    (boxed($f:ty, $t:ty, $i:literal)) => {
        $f
    };
    (scalar($f:ty, $acc:ident, $off:literal)) => {
        $f
    };
    (bool($acc:ident, $off:literal)) => {
        bool
    };
    (enm($f:ty, $r:ty, $acc:ident, $off:literal)) => {
        $f
    };
    (usize($i:literal, $b:literal)) => {
        usize
    };
}

/// Reading a field from the checked constructor `c` (borrowing `c`'s object).
macro_rules! lean_read {
    ($c:ident, obj($t:ty, $i:literal)) => {
        <$t as lean_obj::Value>::cast_ref($c.field($i))
    };
    ($c:ident, boxed($f:ty, $t:ty, $i:literal)) => {
        <$t as lean_obj::Value>::cast_ref($c.field($i)).view()
    };
    ($c:ident, scalar($f:ty, $acc:ident, $off:literal)) => {
        $c.$acc($off)
    };
    ($c:ident, bool($acc:ident, $off:literal)) => {
        $c.$acc($off) != 0
    };
    ($c:ident, enm($f:ty, $r:ty, $acc:ident, $off:literal)) => {
        <$f>::from_repr($c.$acc($off))
    };
    ($c:ident, usize($i:literal, $b:literal)) => {
        $c.usize($i)
    };
}

/// The functional update's write of `v` into the exclusive constructor `m`.
macro_rules! lean_set {
    ($m:ident, $v:ident, obj($t:ty, $i:literal)) => {
        $m.set($i, lean_obj::Value::into_obj($v))
    };
    ($m:ident, $v:ident, boxed($f:ty, $t:ty, $i:literal)) => {
        $m.set($i, lean_obj::Value::into_obj(<$t as crate::BoxedApi<_>>::new($v)))
    };
    ($m:ident, $v:ident, scalar($f:ty, $acc:ident, $off:literal)) => {
        lean_set!(@scalar $m, $acc, $off, $v)
    };
    ($m:ident, $v:ident, bool($acc:ident, $off:literal)) => {
        lean_set!(@scalar $m, $acc, $off, $v as u8)
    };
    ($m:ident, $v:ident, enm($f:ty, $r:ty, $acc:ident, $off:literal)) => {
        lean_set!(@scalar $m, $acc, $off, $v as $r)
    };
    ($m:ident, $v:ident, usize($i:literal, $b:literal)) => {
        $m.set_u64($b, $v as u64)
    };
    (@scalar $m:ident, u8, $off:literal, $e:expr) => { $m.set_u8($off, $e) };
    (@scalar $m:ident, u16, $off:literal, $e:expr) => { $m.set_u16($off, $e) };
    (@scalar $m:ident, u32, $off:literal, $e:expr) => { $m.set_u32($off, $e) };
    (@scalar $m:ident, u64, $off:literal, $e:expr) => { $m.set_u64($off, $e) };
    (@scalar $m:ident, f32, $off:literal, $e:expr) => { $m.set_f32($off, $e) };
    (@scalar $m:ident, f64, $off:literal, $e:expr) => { $m.set_f64($off, $e) };
}

/// A constructor's object argument: `x` into its object field (a scalar boxed).
macro_rules! lean_obj_arg {
    ($x:ident) => {
        lean_obj::Value::into_obj($x)
    };
    ($x:ident boxed $t:ty) => {
        lean_obj::Value::into_obj(<$t as crate::BoxedApi<_>>::new($x))
    };
}

/// A constructor's scalar argument: `x` stored into the constructor being built `b`.
macro_rules! lean_scalar_arg {
    ($b:expr, $x:ident, $acc:ident, $off:literal) => {
        $b.$acc($off, $x)
    };
    ($b:expr, $x:ident bool, $acc:ident, $off:literal) => {
        $b.$acc($off, $x as u8)
    };
    ($b:expr, $x:ident as $r:ty, $acc:ident, $off:literal) => {
        $b.$acc($off, $x as $r)
    };
    ($b:expr, $x:ident usize, $i:literal) => {
        $b.usize($i, $x)
    };
}

/// A constructor function's body: the boxed scalar of a constructor without stored fields, or a
/// new constructor object with its object fields (`[..]`, in their order) and scalars.
macro_rules! lean_new {
    (boxed $tag:literal) => {
        lean_obj::Lean::from_obj(lean_obj::Obj::boxed($tag))
    };
    ($tag:literal [$($o:ident $($ob:ident $ot:ty)?),*] $ss:literal [$($s:tt)*]) => {
        lean_obj::Lean::from_obj(lean_new!(@sets
            lean_obj::Obj::new_ctor($tag, [$(lean_obj_arg!($o $($ob $ot)?)),*], $ss);
            $($s)*
        ).finish())
    };
    (@sets $b:expr; ) => { $b };
    (@sets $b:expr; ($($a:tt)*) $($rest:tt)*) => {
        lean_new!(@sets lean_scalar_arg!($b, $($a)*); $($rest)*)
    };
}

/// A structure's functional update `with_<field>` (`decl`: its declaration in the API trait;
/// `impl`: its implementation), when the generator lists it.
macro_rules! lean_with {
    (decl $flean:literal, $kind:ident($($k:tt)*)) => {};
    (impl $flean:literal, $kind:ident($($k:tt)*)) => {};
    (decl $flean:literal, $kind:ident($($k:tt)*), $with:ident) => {
        #[doc = concat!("`{ self with ", $flean, " := v }`")]
        fn $with(self, v: lean_arg_ty!($kind($($k)*))) -> Self;
    };
    (impl $flean:literal, $kind:ident($($k:tt)*), $with:ident) => {
        fn $with(self, v: lean_arg_ty!($kind($($k)*))) -> Self {
            let mut o = self.into_obj();
            {
                let mut m = o.make_mut().expect("a constructor");
                lean_set!(m, v, $kind($($k)*));
            }
            lean_obj::Lean::from_obj(o)
        }
    };
}

/// A structure's in-place update `update_<field>` of object field `i` (spec 016 FR49), when the
/// generator lists it: the field is taken out of the object (exclusive, copied first only when
/// shared), `f` applied to it, and set back.
macro_rules! lean_update {
    (decl $flean:literal, $kind:ident($($k:tt)*)) => {};
    (impl $flean:literal, $kind:ident($($k:tt)*)) => {};
    (decl $flean:literal, $kind:ident($($k:tt)*), $upd:ident $i:literal) => {
        #[doc = concat!("`{ self with ", $flean, " := f self.", $flean, " }`, in place: the field is taken out of the object")]
        /// (copied first only when shared), so `f` gets it exclusive when nothing else holds it.
        fn $upd(
            self,
            f: impl FnOnce(lean_arg_ty!($kind($($k)*))) -> lean_arg_ty!($kind($($k)*)),
        ) -> Self;
    };
    (impl $flean:literal, $kind:ident($($k:tt)*), $upd:ident $i:literal) => {
        fn $upd(
            self,
            f: impl FnOnce(lean_arg_ty!($kind($($k)*))) -> lean_arg_ty!($kind($($k)*)),
        ) -> Self {
            let mut o = self.into_obj();
            let v = o.make_mut().expect("a constructor").take($i);
            let v = lean_obj::Value::into_obj(f(lean_obj::Value::from_obj(v)));
            o.make_mut().expect("a constructor").set($i, v);
            lean_obj::Lean::from_obj(o)
        }
    };
}

/// One Lean structure (one constructor with stored fields): its view `<N>View`, its kind, its
/// handle `N`, and `NApi` with the constructor `mk`, a getter per field, and the functional
/// updates `with_<field>` (and in-place `update_<field>`) the generator lists.
macro_rules! lean_structure {
    (
        $lean:literal $name:ident $view:ident $api:ident [$($g:ident),*]
        tag $tag:literal shape($no:literal, $ss:literal)
        mk $ctor:literal [$($mk:tt)*]
        { $($flean:literal $f:ident: $kind:ident($($k:tt)*)
            $(with $with:ident)? $(update $upd:ident $ui:literal)?;)* }
    ) => {
        #[doc = concat!("The fields of [`", stringify!($name), "`] (`", $lean, "`), borrowed.")]
        pub struct $view<'a, $($g),*> {
            $(
                #[doc = concat!("`", $flean, "`")]
                pub $f: lean_view_ty!($kind($($k)*)),
            )*
            #[doc(hidden)]
            pub _p: core::marker::PhantomData<&'a ($($g,)*)>,
        }

        impl<$($g: lean_obj::Value),*> lean_obj::Kind for kinds::$name<$($g),*> {
            type View<'a> = $view<'a, $($g),*>;
            fn view(o: &lean_obj::Obj) -> $view<'_, $($g),*> {
                let c = o
                    .ctor()
                    .filter(|c| c.tag() == $tag && c.has_shape($no, $ss))
                    .unwrap_or_else(|| {
                        panic!(
                            concat!(stringify!($name), ": not a ", stringify!($name), ": {:?}"),
                            o
                        )
                    });
                lean_structure!(@view $view c [$($f: $kind($($k)*);)*])
            }
            fn matches(o: &lean_obj::Obj) -> bool {
                o.ctor().is_some_and(|c| c.tag() == $tag && c.has_shape($no, $ss))
            }
        }

        #[doc = concat!("`", $lean, "`")]
        pub type $name<$($g),*> = lean_obj::Lean<kinds::$name<$($g),*>>;

        #[doc = concat!("Constructor, fields and updates of [`", stringify!($name), "`].")]
        pub trait $api<$($g),*>: Sized {
            #[doc = concat!("`", $ctor, "`")]
            fn mk($($f: lean_arg_ty!($kind($($k)*))),*) -> Self;
            $(
                #[doc = concat!("`", $flean, "`")]
                fn $f(&self) -> lean_ret_ty!($kind($($k)*));
                lean_with!(decl $flean, $kind($($k)*) $(, $with)?);
                lean_update!(decl $flean, $kind($($k)*) $(, $upd $ui)?);
            )*
        }

        impl<$($g: lean_obj::Value),*> $api<$($g),*> for $name<$($g),*> {
            fn mk($($f: lean_arg_ty!($kind($($k)*))),*) -> Self {
                lean_new!($($mk)*)
            }
            $(
                fn $f(&self) -> lean_ret_ty!($kind($($k)*)) {
                    let c = self
                        .obj()
                        .ctor()
                        .filter(|c| c.tag() == $tag && c.has_shape($no, $ss))
                        .unwrap_or_else(|| {
                            panic!(
                                concat!(stringify!($name), ": not a ", stringify!($name), ": {:?}"),
                                self.obj()
                            )
                        });
                    lean_read!(c, $kind($($k)*))
                }
                lean_with!(impl $flean, $kind($($k)*) $(, $with)?);
                lean_update!(impl $flean, $kind($($k)*) $(, $upd $ui)?);
            )*
        }
    };
    (@view $view:ident $c:ident []) => {
        $view { _p: { let _ = $c; core::marker::PhantomData } }
    };
    (@view $view:ident $c:ident [$($f:ident: $kind:ident($($k:tt)*);)+]) => {
        $view { $($f: lean_read!($c, $kind($($k)*)),)+ _p: core::marker::PhantomData }
    };
}

/// One Lean inductive type of several constructors (or one without stored fields): its view enum
/// `<N>View`, its kind (constructors without stored fields are boxed scalars), its handle `N`, and
/// `NApi` with a function per constructor.
macro_rules! lean_inductive {
    (
        $lean:literal $name:ident $view:ident $api:ident [$($g:ident),*]
        boxed { $($blean:literal $bv:ident $bfn:ident $btag:literal;)* }
        units { $($ulean:literal $uv:ident $ufn:ident $utag:literal shape($uno:literal, $uss:literal)
            [$($umk:tt)*];)* }
        objs { $($olean:literal $ov:ident $ofn:ident $otag:literal shape($ono:literal, $oss:literal)
            { $($flean:literal $f:ident: $kind:ident($($k:tt)*);)* } [$($mk:tt)*];)* }
    ) => {
        #[doc = concat!("The constructors of [`", stringify!($name), "`] (`", $lean, "`), fields borrowed.")]
        pub enum $view<'a, $($g),*> {
            $(
                #[doc = concat!("`", $blean, "`")]
                $bv,
            )*
            $(
                #[doc = concat!("`", $ulean, "`")]
                $uv,
            )*
            $(
                #[doc = concat!("`", $olean, "`")]
                $ov { $($f: lean_view_ty!($kind($($k)*))),* },
            )*
            #[doc(hidden)]
            _Phantom(core::convert::Infallible, core::marker::PhantomData<&'a ($($g,)*)>),
        }

        impl<$($g: lean_obj::Value),*> lean_obj::Kind for kinds::$name<$($g),*> {
            type View<'a> = $view<'a, $($g),*>;
            #[allow(unreachable_code)]
            fn view(o: &lean_obj::Obj) -> $view<'_, $($g),*> {
                if let Some(i) = o.unbox() {
                    return match i {
                        $($btag => $view::$bv,)*
                        _ => panic!(concat!(stringify!($name), ": invalid boxed constructor {}"), i),
                    };
                }
                let c = o.ctor().unwrap_or_else(|| {
                    panic!(concat!(stringify!($name), ": not a constructor: {:?}"), o)
                });
                match c.tag() {
                    $($utag if c.has_shape($uno, $uss) => $view::$uv,)*
                    $($otag if c.has_shape($ono, $oss) => $view::$ov {
                        $($f: lean_read!(c, $kind($($k)*)),)*
                    },)*
                    t => panic!(
                        concat!(stringify!($name), ": constructor {} with {} fields"),
                        t,
                        c.num_objs()
                    ),
                }
            }
            fn matches(o: &lean_obj::Obj) -> bool {
                match o.unbox() {
                    Some(i) => [$($btag),*].contains(&i),
                    None => o.ctor().is_some_and(|c| match c.tag() {
                        $($utag => c.has_shape($uno, $uss),)*
                        $($otag => c.has_shape($ono, $oss),)*
                        _ => false,
                    }),
                }
            }
        }

        #[doc = concat!("`", $lean, "`")]
        pub type $name<$($g),*> = lean_obj::Lean<kinds::$name<$($g),*>>;

        #[doc = concat!("Constructors of [`", stringify!($name), "`].")]
        pub trait $api<$($g),*>: Sized {
            $(
                #[doc = concat!("`", $blean, "`")]
                fn $bfn() -> Self;
            )*
            $(
                #[doc = concat!("`", $ulean, "`")]
                fn $ufn() -> Self;
            )*
            $(
                #[doc = concat!("`", $olean, "`")]
                fn $ofn($($f: lean_arg_ty!($kind($($k)*))),*) -> Self;
            )*
        }

        impl<$($g: lean_obj::Value),*> $api<$($g),*> for $name<$($g),*> {
            $(
                fn $bfn() -> Self {
                    lean_new!(boxed $btag)
                }
            )*
            $(
                fn $ufn() -> Self {
                    lean_new!($($umk)*)
                }
            )*
            $(
                fn $ofn($($f: lean_arg_ty!($kind($($k)*))),*) -> Self {
                    lean_new!($($mk)*)
                }
            )*
        }
    };
}

/// One enumeration (an inductive of constructors without fields, passed unboxed as `R`), with the
/// derives and variant attributes lean-derive asks for.
macro_rules! lean_enum {
    (
        $lean:literal $name:ident $r:ident $(#[$attr:meta])*
        { $($clean:literal $v:ident = $i:literal $(#[$vattr:meta])*;)* }
    ) => {
        #[doc = concat!("`", $lean, "` (an enumeration, passed unboxed as `", stringify!($r), "`).")]
        #[repr($r)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        $(#[$attr])*
        pub enum $name {
            $(
                #[doc = concat!("`", $clean, "`")]
                $(#[$vattr])*
                $v = $i,
            )*
        }

        impl $name {
            pub fn from_repr(v: $r) -> $name {
                match v {
                    $($i => $name::$v,)*
                    _ => panic!(concat!(stringify!($name), ": invalid constructor index {}"), v),
                }
            }
        }

        impl crate::BoxedScalar for $name {
            const BIG: bool = false;
            fn to_bits(self) -> u64 {
                self as u64
            }
            fn from_bits(b: u64) -> Self {
                $name::from_repr(b as $r)
            }
        }
    };
}

#[cfg(test)]
mod tests {
    use lean_obj::{LString, Nat, Value};

    mod kinds {
        pub struct Pt;
        pub struct Shape;
    }

    lean_enum! {
        "Test.Color" Color u8
        {
            "Test.Color.red" Red = 0;
            "Test.Color.green" Green = 1;
        }
    }

    lean_structure! {
        "Test.Pt" Pt PtView PtApi []
        tag 0 shape(1, 14)
        mk "Test.Pt.mk" [0 [name] 14 [(n usize, 0)(count, u32, 8)(flag bool, u8, 12)(color as u8, u8, 13)]]
        {
            "name" name: obj(lean_obj::LString, 0) with with_name update update_name 0;
            "n" n: usize(0, 0) with with_n;
            "count" count: scalar(u32, u32, 8) with with_count;
            "flag" flag: bool(u8, 12) with with_flag;
            "color" color: enm(Color, u8, u8, 13);
        }
    }

    lean_inductive! {
        "Test.Shape" Shape ShapeView ShapeApi []
        boxed {
            "Test.Shape.none" None none 0;
        }
        units {
        }
        objs {
            "Test.Shape.circle" Circle circle 1 shape(1, 0) { "r" r: obj(lean_obj::Nat, 0); } [1 [r] 0 []];
        }
    }

    /// spec 016 FR61: a structure, an inductive type and an enumeration written as `view_macros`
    /// invocations get the constructor, getters, views, updates and checks the generator wrote
    /// expanded: every kind of field place round-trips.
    #[test]
    fn macro_views_round_trip() {
        let p = Pt::mk(LString::new("a"), 7, 40_000, true, Color::Green);
        assert_eq!(p.name().as_str(), "a");
        assert_eq!(
            (p.n(), p.count(), p.flag(), p.color()),
            (7, 40_000, true, Color::Green)
        );
        let v = p.view();
        assert_eq!(
            (v.name.as_str(), v.n, v.count, v.flag, v.color),
            ("a", 7, 40_000, true, Color::Green)
        );
        let q = p
            .clone()
            .with_name(LString::new("b"))
            .with_n(8)
            .with_count(9)
            .with_flag(false)
            .update_name(|s| LString::new(&format!("{}c", s.as_str())));
        assert_eq!(
            (q.name().as_str(), q.n(), q.count(), q.flag()),
            ("bc", 8, 9, false)
        );
        assert_eq!(
            (p.name().as_str(), p.n()),
            ("a", 7),
            "the update copied a shared object"
        );
        assert!(<kinds::Pt as lean_obj::Kind>::matches(p.obj()));
        assert!(!<kinds::Pt as lean_obj::Kind>::matches(
            &lean_obj::Obj::boxed(0)
        ));
        let c = Shape::circle(Nat::from_u64(3));
        assert!(matches!(c.view(), ShapeView::Circle { r } if r.to_u64() == Some(3)));
        assert!(matches!(Shape::none().view(), ShapeView::None));
        assert!(<kinds::Shape as lean_obj::Kind>::matches(c.obj()));
        assert!(<kinds::Shape as lean_obj::Kind>::matches(
            Shape::none().obj()
        ));
        assert!(!<kinds::Shape as lean_obj::Kind>::matches(
            &lean_obj::Obj::boxed(1)
        ));
        assert_eq!(Color::from_repr(1), Color::Green);
        assert_eq!(<Color as crate::BoxedScalar>::from_bits(0), Color::Red);
        let _ = Value::into_obj(c);
    }
}
