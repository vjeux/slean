//! Lean's own containers (`List`, `Option`, `Prod`) and boxed scalars, written by hand over
//! lean-obj's checked core (no `unsafe`). The generated views refer to them as `crate::List<T>`,
//! `crate::Option<T>`, `crate::Prod<A, B>` and `crate::Boxed<T>`.

use lean_obj::states::{leave_fields, leaves};
use lean_obj::{CtorMut, Kind, Lean, Obj, Value};
use std::marker::PhantomData;

/// The markers of the hand-written kinds.
pub mod kinds {
    use std::marker::PhantomData;
    pub struct List<T>(PhantomData<fn() -> T>);
    pub struct Option<T>(PhantomData<fn() -> T>);
    pub struct Prod<A, B>(PhantomData<fn() -> (A, B)>);
    pub struct Boxed<T>(PhantomData<fn() -> T>);
}

// ----- List -----

/// `List T`: `nil` is `box(0)`, `cons head tail` constructor 1.
pub type List<T> = Lean<kinds::List<T>>;

/// The constructors of a [`List`], fields borrowed.
pub enum ListView<'a, T> {
    Nil,
    Cons { head: &'a T, tail: &'a List<T> },
}

impl<T: Value> Kind for kinds::List<T> {
    type View<'a> = ListView<'a, T>;
    fn view(o: &Obj) -> ListView<'_, T> {
        if o.unbox() == Some(0) {
            return ListView::Nil;
        }
        let c = o
            .ctor()
            .filter(|c| c.tag() == 1 && c.has_shape(2, 0))
            .unwrap_or_else(|| panic!("List: not a list: {o:?}"));
        ListView::Cons {
            head: T::cast_ref(c.field(0)),
            tail: List::<T>::cast_ref(c.field(1)),
        }
    }
    fn matches(o: &Obj) -> bool {
        o.unbox() == Some(0) || o.ctor().is_some_and(|c| c.tag() == 1 && c.has_shape(2, 0))
    }
    const CARRIES: bool = T::CARRIES;
    fn for_lean(o: Obj) -> Obj {
        let elements: Vec<T> = List::<T>::cast_ref(&o).iter().cloned().collect();
        drop(o);
        List::from_vec(elements.into_iter().map(T::for_lean).collect()).into_obj()
    }
}

/// Constructors and traversal of [`List`].
pub trait ListApi<T: Value>: Sized {
    fn nil() -> Self;
    fn cons(head: T, tail: Self) -> Self;
    fn is_nil(&self) -> bool;
    fn iter(&self) -> ListIter<'_, T>;
    fn len(&self) -> usize;
    fn from_vec(v: Vec<T>) -> Self;
    /// The head and the tail, the list let go of: as in compiled code, what runs next holds the
    /// element alone when nothing else holds the list.
    fn uncons(self) -> std::option::Option<(T, Self)>;
    /// `List.reverseAux self acc`: `self` turned round, before `acc`, in its own cells as far as no
    /// one else holds them (Lean's compiled code uses such cells again).
    fn reverse_onto(self, acc: Self) -> Self;
    /// `self.filterMap f ++ tail`, `f` applied in order, in `self`'s own cells as far as no one
    /// else holds them.
    fn filter_map_onto<U: Value>(
        self,
        f: impl FnMut(T) -> std::option::Option<U>,
        tail: List<U>,
    ) -> List<U>;
}

/// The cell at `at`, which is no one else's.
#[inline]
fn own_cell(at: &mut Obj) -> CtorMut<'_> {
    at.make_mut().expect("List: a cell")
}

impl<T: Value> ListApi<T> for List<T> {
    fn nil() -> Self {
        Lean::from_obj(Obj::boxed(0))
    }
    fn cons(head: T, tail: Self) -> Self {
        Lean::from_obj(Obj::new_ctor(1, [head.into_obj(), tail.into_obj()], 0).finish())
    }
    fn is_nil(&self) -> bool {
        matches!(self.view(), ListView::Nil)
    }
    fn iter(&self) -> ListIter<'_, T> {
        ListIter { cur: self }
    }
    fn len(&self) -> usize {
        self.iter().count()
    }
    fn from_vec(v: Vec<T>) -> Self {
        v.into_iter()
            .rev()
            .fold(Self::nil(), |l, x| Self::cons(x, l))
    }
    fn uncons(self) -> std::option::Option<(T, Self)> {
        match self.view() {
            ListView::Nil => None,
            ListView::Cons { head, tail } => Some((head.clone(), tail.clone())),
        }
    }
    fn reverse_onto(self, acc: Self) -> Self {
        let mut l = self.into_obj();
        let mut acc = acc.into_obj();
        while l.is_likely_unshared() {
            let mut cell = own_cell(&mut l);
            let tail = cell.take(1);
            cell.set(1, acc);
            acc = std::mem::replace(&mut l, tail);
        }
        List::<T>::cast_ref(&l)
            .iter()
            .fold(Lean::from_obj(acc), |acc, a| Self::cons(a.clone(), acc))
    }
    fn filter_map_onto<U: Value>(
        self,
        mut f: impl FnMut(T) -> std::option::Option<U>,
        tail: List<U>,
    ) -> List<U> {
        let mut l = self.into_obj();
        // where the next cell goes: the slot after the last one kept
        let mut at = &mut l;
        while at.is_likely_unshared() {
            match f(T::from_obj(own_cell(at).take(0))) {
                Some(b) => {
                    let mut cell = own_cell(at);
                    cell.set(0, b.into_obj());
                    at = cell.field_mut(1);
                }
                None => {
                    let rest = own_cell(at).take(1);
                    *at = rest;
                }
            }
        }
        let shared = std::mem::replace(at, Obj::boxed(0));
        for a in List::<T>::cast_ref(&shared).iter() {
            if let Some(b) = f(a.clone()) {
                *at = List::<U>::cons(b, List::nil()).into_obj();
                at = own_cell(at).field_mut(1);
            }
        }
        *at = tail.into_obj();
        Lean::from_obj(l)
    }
}

/// The elements of a [`List`], borrowed.
pub struct ListIter<'a, T: Value> {
    cur: &'a List<T>,
}

impl<'a, T: Value> Iterator for ListIter<'a, T> {
    type Item = &'a T;
    fn next(&mut self) -> std::option::Option<&'a T> {
        match self.cur.view() {
            ListView::Nil => None,
            ListView::Cons { head, tail } => {
                self.cur = tail;
                Some(head)
            }
        }
    }
}

// ----- Option -----

/// `Option T`: `none` is `box(0)`, `some v` constructor 1.
pub type Option<T> = Lean<kinds::Option<T>>;

impl<T: Value> Kind for kinds::Option<T> {
    type View<'a> = std::option::Option<&'a T>;
    fn view(o: &Obj) -> std::option::Option<&T> {
        if o.unbox() == Some(0) {
            return None;
        }
        let c = o
            .ctor()
            .filter(|c| c.tag() == 1 && c.has_shape(1, 0))
            .unwrap_or_else(|| panic!("Option: not an option: {o:?}"));
        Some(T::cast_ref(c.field(0)))
    }
    fn matches(o: &Obj) -> bool {
        o.unbox() == Some(0) || o.ctor().is_some_and(|c| c.tag() == 1 && c.has_shape(1, 0))
    }
    const CARRIES: bool = T::CARRIES;
    fn for_lean(o: Obj) -> Obj {
        match o.unbox() {
            Some(_) => o,
            None => leave_fields(o, &[(0, leaves::<T>())]),
        }
    }
}

/// Constructors of [`Option`]; `view()` gives a Rust option of the borrowed value.
pub trait OptionApi<T: Value>: Sized {
    fn none() -> Self;
    fn some(v: T) -> Self;
    fn from_option(v: std::option::Option<T>) -> Self;
    fn get(&self) -> std::option::Option<&T>;
    /// The value taken out, the option let go of: what `T` is then no one else's is the caller's to
    /// update in place.
    fn into_option(self) -> std::option::Option<T>;
}

impl<T: Value> OptionApi<T> for Option<T> {
    fn none() -> Self {
        Lean::from_obj(Obj::boxed(0))
    }
    fn some(v: T) -> Self {
        Lean::from_obj(Obj::new_ctor(1, [v.into_obj()], 0).finish())
    }
    fn from_option(v: std::option::Option<T>) -> Self {
        v.map_or_else(Self::none, Self::some)
    }
    fn get(&self) -> std::option::Option<&T> {
        self.view()
    }
    fn into_option(self) -> std::option::Option<T> {
        self.get().cloned()
    }
}

// ----- Prod -----

/// `A × B`: constructor 0 with two fields.
pub type Prod<A, B> = Lean<kinds::Prod<A, B>>;

impl<A: Value, B: Value> Kind for kinds::Prod<A, B> {
    type View<'a> = (&'a A, &'a B);
    fn view(o: &Obj) -> (&A, &B) {
        let c = o
            .ctor()
            .filter(|c| c.tag() == 0 && c.has_shape(2, 0))
            .unwrap_or_else(|| panic!("Prod: not a pair: {o:?}"));
        (A::cast_ref(c.field(0)), B::cast_ref(c.field(1)))
    }
    fn matches(o: &Obj) -> bool {
        o.ctor().is_some_and(|c| c.tag() == 0 && c.has_shape(2, 0))
    }
    const CARRIES: bool = A::CARRIES || B::CARRIES;
    fn for_lean(o: Obj) -> Obj {
        leave_fields(o, &[(0, leaves::<A>()), (1, leaves::<B>())])
    }
}

/// Constructor and projections of [`Prod`].
pub trait ProdApi<A: Value, B: Value>: Sized {
    fn new(a: A, b: B) -> Self;
    fn fst(&self) -> &A;
    fn snd(&self) -> &B;
    /// Both, the pair let go of ([`OptionApi::into_option`]).
    fn into_pair(self) -> (A, B);
}

impl<A: Value, B: Value> ProdApi<A, B> for Prod<A, B> {
    fn new(a: A, b: B) -> Self {
        Lean::from_obj(Obj::new_ctor(0, [a.into_obj(), b.into_obj()], 0).finish())
    }
    fn fst(&self) -> &A {
        self.view().0
    }
    fn snd(&self) -> &B {
        self.view().1
    }
    fn into_pair(self) -> (A, B) {
        let (a, b) = self.view();
        (a.clone(), b.clone())
    }
}

// ----- Boxed scalars -----

/// A scalar stored in an object position: small ones (`Bool`, `UInt8/16/32`, `Char`,
/// enumerations) as `box(n)`, big ones (`UInt64`, `USize`, `Float`, `Float32`) as a constructor
/// object holding the bits.
pub trait BoxedScalar: Copy + 'static {
    /// Stored in a constructor object rather than as `box(n)`.
    const BIG: bool;
    /// The size of the stored bits in the big form (8, or 4 for `Float32`).
    const BYTES: usize = 8;
    fn to_bits(self) -> u64;
    fn from_bits(b: u64) -> Self;
}

macro_rules! small {
    ($($t:ty),*) => {$(
        impl BoxedScalar for $t {
            const BIG: bool = false;
            fn to_bits(self) -> u64 { self as u64 }
            fn from_bits(b: u64) -> Self { b as $t }
        }
    )*};
}
small!(u8, u16, u32);

impl BoxedScalar for bool {
    const BIG: bool = false;
    fn to_bits(self) -> u64 {
        self as u64
    }
    fn from_bits(b: u64) -> Self {
        b != 0
    }
}
impl BoxedScalar for u64 {
    const BIG: bool = true;
    fn to_bits(self) -> u64 {
        self
    }
    fn from_bits(b: u64) -> Self {
        b
    }
}
impl BoxedScalar for usize {
    const BIG: bool = true;
    fn to_bits(self) -> u64 {
        self as u64
    }
    fn from_bits(b: u64) -> Self {
        b as usize
    }
}
impl BoxedScalar for f64 {
    const BIG: bool = true;
    fn to_bits(self) -> u64 {
        f64::to_bits(self)
    }
    fn from_bits(b: u64) -> Self {
        f64::from_bits(b)
    }
}
impl BoxedScalar for f32 {
    const BIG: bool = true;
    const BYTES: usize = 4;
    fn to_bits(self) -> u64 {
        f32::to_bits(self) as u64
    }
    fn from_bits(b: u64) -> Self {
        f32::from_bits(b as u32)
    }
}

/// A boxed scalar of type `T`.
pub type Boxed<T> = Lean<kinds::Boxed<T>>;

impl<T: BoxedScalar> Kind for kinds::Boxed<T> {
    type View<'a> = T;
    fn view(o: &Obj) -> T {
        if !T::BIG {
            return T::from_bits(
                o.unbox()
                    .unwrap_or_else(|| panic!("Boxed: not a boxed scalar: {o:?}"))
                    as u64,
            );
        }
        let c = o
            .ctor()
            .filter(|c| c.num_objs() == 0 && c.scalar_size() >= T::BYTES)
            .unwrap_or_else(|| panic!("Boxed: not a boxed number: {o:?}"));
        T::from_bits(if T::BYTES == 4 {
            c.u32(0) as u64
        } else {
            c.u64(0)
        })
    }
    fn matches(o: &Obj) -> bool {
        if T::BIG {
            o.ctor()
                .is_some_and(|c| c.num_objs() == 0 && c.scalar_size() >= T::BYTES)
        } else {
            o.is_scalar()
        }
    }
}

/// Boxing and unboxing of [`Boxed`].
pub trait BoxedApi<T: BoxedScalar>: Sized {
    fn new(v: T) -> Self;
    fn get(&self) -> T;
}

/// `instance : Hashable UInt64 where hash n := n` (Init/Data/Hashable.lean) and `UInt64.decEq`: hash
/// sets of `UInt64` (grind's `CollectDecVars.State.visited`).
impl lean_obj::HashEq for kinds::Boxed<u64> {
    fn lean_hash(o: &Obj) -> u64 {
        <Self as Kind>::view(o)
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        <Self as Kind>::view(a) == <Self as Kind>::view(b)
    }
}

impl<T: BoxedScalar> BoxedApi<T> for Boxed<T> {
    fn new(v: T) -> Self {
        if !T::BIG {
            return Lean::from_obj(Obj::boxed(v.to_bits() as usize));
        }
        let o = if T::BYTES == 4 {
            Obj::new_ctor(0, [], 4).u32(0, v.to_bits() as u32)
        } else {
            Obj::new_ctor(0, [], 8).u64(0, v.to_bits())
        };
        Lean::from_obj(o.finish())
    }
    fn get(&self) -> T {
        self.view()
    }
}

#[doc(hidden)]
pub struct _Unused(PhantomData<()>);

// ----- Runtime objects without a view yet -----

/// The markers of runtime objects lean-types does not destructure yet.
pub mod opaque {
    use std::marker::PhantomData;
    pub struct Task<T>(PhantomData<fn() -> T>);
    pub struct Thunk<T>(PhantomData<fn() -> T>);
    pub struct ByteArray;
    pub struct FloatArray;
    pub struct Float32Array;
    pub struct Empty;
}

macro_rules! opaque_kind {
    ($($name:ident $(<$t:ident>)?),*) => {$(
        impl$(<$t: Value>)? Kind for opaque::$name$(<$t>)? {
            type View<'a> = &'a Obj;
            fn view(o: &Obj) -> &Obj {
                o
            }
            fn matches(o: &Obj) -> bool {
                !o.is_scalar()
            }
        }
    )*};
}
opaque_kind!(Thunk<T>, ByteArray, FloatArray, Float32Array);

/// `Task T`: lean-obj's typed task handle (`get`, `pure`).
pub type Task<T> = lean_obj::LTask<T>;
/// `Thunk T` (opaque for now).
pub type Thunk<T> = Lean<opaque::Thunk<T>>;
/// `ByteArray` (opaque for now).
pub type ByteArray = Lean<opaque::ByteArray>;

/// Lean's `Empty`: it has no value, so a field generic over it (`Part ElabInline ElabBlock
/// Empty`) never holds one. Its instances are never called; abi-gen reads such a field as this
/// type for its derived ones (`cast`).
pub type Empty = Lean<opaque::Empty>;

impl lean_obj::Kind for opaque::Empty {
    type View<'a> = std::convert::Infallible;
    fn view(_: &Obj) -> std::convert::Infallible {
        unreachable!("`Empty` has no value")
    }
    fn matches(_: &Obj) -> bool {
        false
    }
}

/// `instance : Repr Empty` (Init/Data/Repr.lean: `nomatch`).
impl crate::derive::Repr for Empty {
    fn repr_prec<R: crate::derive::ReprRt>(
        &self,
        _: u64,
    ) -> crate::init::data::format::basic::Format {
        unreachable!("`Empty` has no value")
    }
}
/// `FloatArray` (opaque for now).
pub type FloatArray = Lean<opaque::FloatArray>;
/// `Float32Array` (opaque for now).
pub type Float32Array = Lean<opaque::Float32Array>;
