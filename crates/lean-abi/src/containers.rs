//! The types every view uses that are not generated: `Unit`, numbers, strings, the generic
//! containers (`Array`, `List`, `Option`, `Prod`), closures and boxed scalars.

use crate::handle;
use crate::obj::{Handle, Obj};
use slean_rt::lean::*;

handle! {
    /// `Unit`/`PUnit`: `box(0)`.
    pub struct Unit;
}

impl Unit {
    pub fn unit() -> Unit {
        Unit(Obj::boxed(0))
    }
}

handle! {
    /// `Nat`: a boxed scalar or a big number.
    pub struct Nat;
}

impl Nat {
    pub fn from_u64(n: u64) -> Nat {
        unsafe { Nat::from_raw(lean_uint64_to_nat(n)) }
    }
    /// The value when it fits in a `usize` boxed scalar.
    pub fn small(&self) -> core::option::Option<usize> {
        self.0.is_scalar().then(|| self.0.unbox())
    }
    /// The value, or `usize::MAX` for a big number.
    pub fn to_usize_saturating(&self) -> usize {
        self.small().unwrap_or(usize::MAX)
    }
    pub fn le(&self, other: &Nat) -> bool {
        unsafe { lean_nat_dec_le(self.as_raw(), other.as_raw()) != 0 }
    }
    pub fn lt(&self, other: &Nat) -> bool {
        unsafe { lean_nat_dec_lt(self.as_raw(), other.as_raw()) != 0 }
    }
}

impl PartialEq for Nat {
    fn eq(&self, other: &Nat) -> bool {
        unsafe { lean_nat_dec_eq(self.as_raw(), other.as_raw()) != 0 }
    }
}

impl Eq for Nat {}

handle! {
    /// `Int`: a boxed scalar or a big number.
    pub struct Int;
}

handle! {
    /// `String`.
    pub struct Str;
}

impl Str {
    pub fn new(s: &str) -> Str {
        unsafe {
            Str::from_raw(lean_mk_string_from_bytes(
                s.as_ptr() as *const core::ffi::c_char,
                s.len(),
            ))
        }
    }
    pub fn as_str(&self) -> &str {
        unsafe {
            let p = self.as_raw();
            let bytes = core::slice::from_raw_parts(
                lean_string_cstr(p) as *const u8,
                lean_string_size(p) - 1,
            );
            core::str::from_utf8_unchecked(bytes)
        }
    }
}

handle! {
    /// A Lean closure.
    pub struct Closure;
}

handle! {
    /// `Array Î±`.
    pub struct Array<T>;
}

impl<T: Handle> Array<T> {
    pub fn empty() -> Array<T> {
        unsafe { Array::from_raw(lean_mk_empty_array()) }
    }
    pub fn len(&self) -> usize {
        unsafe { lean_array_size(self.as_raw()) }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// Element `i`, borrowed.
    pub fn get(&self, i: usize) -> core::option::Option<&T> {
        if i < self.len() {
            Some(unsafe { &*(lean_array_cptr(self.as_raw()).add(i) as *const T) })
        } else {
            None
        }
    }
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        (0..self.len())
            .map(move |i| unsafe { &*(lean_array_cptr(self.as_raw()).add(i) as *const T) })
    }
    /// `as.push v` (in place when exclusive).
    pub fn push(self, v: T) -> Array<T> {
        unsafe { Array::from_raw(lean_array_push(self.into_raw(), v.into_raw())) }
    }
    /// The last element, borrowed.
    pub fn back(&self) -> core::option::Option<&T> {
        self.len().checked_sub(1).and_then(|i| self.get(i))
    }
    /// `as.pop` (in place when exclusive; an empty array stays empty).
    pub fn pop(self) -> Array<T> {
        if self.is_empty() {
            self
        } else {
            unsafe { Array::from_raw(lean_array_pop(self.into_raw())) }
        }
    }
    /// `as.shrink n`: the first `n` elements.
    pub fn shrink(mut self, n: usize) -> Array<T> {
        while self.len() > n {
            self = self.pop();
        }
        self
    }
    /// `as.extract start stop`: the elements in `[start, stop)`, clamped to the array.
    pub fn extract(&self, start: usize, stop: usize) -> Array<T> {
        let stop = stop.min(self.len());
        let mut out = Array::empty();
        for i in start..stop {
            out = out.push(self.get(i).unwrap().clone());
        }
        out
    }
    /// `as ++ bs`.
    pub fn append(self, other: &Array<T>) -> Array<T> {
        let mut out = self;
        for x in other.iter() {
            out = out.push(x.clone());
        }
        out
    }
    pub fn from_vec(v: Vec<T>) -> Array<T> {
        v.into_iter().fold(Array::empty(), Array::push)
    }
}

handle! {
    /// `List Î±`: `nil` is `box(0)`, `cons` tag 1.
    pub struct List<T>;
}

impl<T: Handle> List<T> {
    pub fn nil() -> List<T> {
        List(Obj::boxed(0), core::marker::PhantomData)
    }
    pub fn cons(head: T, tail: List<T>) -> List<T> {
        let o = Obj::ctor(1, [crate::obj::into_obj(head), tail.0], 0);
        List(o, core::marker::PhantomData)
    }
    /// `some (head, tail)` for a `cons`, borrowed.
    pub fn view(&self) -> core::option::Option<(&T, &List<T>)> {
        if self.0.is_scalar() {
            None
        } else {
            Some(unsafe { (self.0.field::<T>(0), self.0.field::<List<T>>(1)) })
        }
    }
    pub fn iter(&self) -> ListIter<'_, T> {
        ListIter(self)
    }
    pub fn is_nil(&self) -> bool {
        self.0.is_scalar()
    }
    pub fn from_vec(v: Vec<T>) -> List<T> {
        v.into_iter()
            .rev()
            .fold(List::nil(), |tl, hd| List::cons(hd, tl))
    }
    /// `as ++ bs`.
    pub fn append(&self, other: List<T>) -> List<T> {
        let heads: Vec<T> = self.iter().cloned().collect();
        heads
            .into_iter()
            .rev()
            .fold(other, |tl, hd| List::cons(hd, tl))
    }
}

/// The elements of a [`List`], borrowed.
pub struct ListIter<'a, T>(&'a List<T>);

impl<'a, T: Handle> Iterator for ListIter<'a, T> {
    type Item = &'a T;
    fn next(&mut self) -> core::option::Option<&'a T> {
        let (h, t) = self.0.view()?;
        self.0 = t;
        Some(h)
    }
}

handle! {
    /// `Option Î±`: `none` is `box(0)`, `some` tag 1.
    pub struct Option<T>;
}

impl<T: Handle> Option<T> {
    pub fn none() -> Option<T> {
        Option(Obj::boxed(0), core::marker::PhantomData)
    }
    pub fn some(v: T) -> Option<T> {
        Option(
            Obj::ctor(1, [crate::obj::into_obj(v)], 0),
            core::marker::PhantomData,
        )
    }
    /// The value of a `some`, borrowed.
    pub fn get(&self) -> core::option::Option<&T> {
        if self.0.is_scalar() {
            None
        } else {
            Some(unsafe { self.0.field::<T>(0) })
        }
    }
}

handle! {
    /// `Î± Ã Î²`.
    pub struct Prod<A, B>;
}

impl<A: Handle, B: Handle> Prod<A, B> {
    pub fn new(a: A, b: B) -> Prod<A, B> {
        let o = Obj::ctor(0, [crate::obj::into_obj(a), crate::obj::into_obj(b)], 0);
        Prod(o, core::marker::PhantomData)
    }
    pub fn fst(&self) -> &A {
        unsafe { self.0.field(0) }
    }
    pub fn snd(&self) -> &B {
        unsafe { self.0.field(1) }
    }
}

/// A scalar that containers hold boxed.
pub trait BoxScalar: Copy {
    /// Boxes `self` (an owned object).
    fn box_obj(self) -> *mut lean_object;
    /// Reads a boxed value.
    ///
    /// # Safety
    /// `p` must box a value of this type.
    unsafe fn unbox_obj(p: *mut lean_object) -> Self;
}

macro_rules! small_scalar {
    ($($t:ty),*) => {$(
        impl BoxScalar for $t {
            fn box_obj(self) -> *mut lean_object { lean_box(self as usize) }
            unsafe fn unbox_obj(p: *mut lean_object) -> $t { lean_unbox(p) as $t }
        }
    )*};
}
small_scalar!(u8, u16, u32);

impl BoxScalar for bool {
    fn box_obj(self) -> *mut lean_object {
        lean_box(self as usize)
    }
    unsafe fn unbox_obj(p: *mut lean_object) -> bool {
        lean_unbox(p) != 0
    }
}

impl BoxScalar for u64 {
    fn box_obj(self) -> *mut lean_object {
        unsafe { lean_box_uint64(self) }
    }
    unsafe fn unbox_obj(p: *mut lean_object) -> u64 {
        unsafe { lean_unbox_uint64(p) }
    }
}

impl BoxScalar for usize {
    fn box_obj(self) -> *mut lean_object {
        unsafe { lean_box_usize(self) }
    }
    unsafe fn unbox_obj(p: *mut lean_object) -> usize {
        unsafe { lean_unbox_usize(p) }
    }
}

impl BoxScalar for f64 {
    fn box_obj(self) -> *mut lean_object {
        unsafe { lean_box_float(self) }
    }
    unsafe fn unbox_obj(p: *mut lean_object) -> f64 {
        unsafe { lean_unbox_float(p) }
    }
}

/// A scalar stored boxed (an element of a container, a polymorphic field).
#[repr(transparent)]
pub struct Boxed<T>(pub Obj, core::marker::PhantomData<T>);

impl<T: BoxScalar> Boxed<T> {
    pub fn new(v: T) -> Boxed<T> {
        Boxed(
            unsafe { Obj::from_raw(v.box_obj()) },
            core::marker::PhantomData,
        )
    }
    pub fn get(&self) -> T {
        unsafe { T::unbox_obj(self.0.as_raw()) }
    }
}

impl<T> Clone for Boxed<T> {
    fn clone(&self) -> Self {
        Boxed(self.0.clone(), core::marker::PhantomData)
    }
}

unsafe impl<T> Handle for Boxed<T> {
    unsafe fn from_raw(p: *mut lean_object) -> Self {
        Boxed(unsafe { Obj::from_raw(p) }, core::marker::PhantomData)
    }
    fn into_raw(self) -> *mut lean_object {
        self.0.into_raw()
    }
    fn as_raw(&self) -> *mut lean_object {
        self.0.as_raw()
    }
}

handle! {
    /// `ByteArray`: a scalar array of bytes.
    pub struct ByteArray;
}

impl ByteArray {
    pub fn as_bytes(&self) -> &[u8] {
        unsafe {
            core::slice::from_raw_parts(
                lean_sarray_cptr(self.as_raw()),
                lean_sarray_size(self.as_raw()),
            )
        }
    }
}

handle! {
    /// `FloatArray`: a scalar array of `Float`s.
    pub struct FloatArray;
}

impl FloatArray {
    pub fn as_slice(&self) -> &[f64] {
        unsafe {
            core::slice::from_raw_parts(
                lean_float_array_cptr(self.as_raw()),
                lean_sarray_size(self.as_raw()),
            )
        }
    }
}

handle! {
    /// `Thunk Î±`.
    pub struct Thunk<T>;
}

impl<T: Handle> Thunk<T> {
    /// The value, forced (borrowed: the thunk caches it in its value slot for its whole life).
    pub fn get(&self) -> &T {
        unsafe {
            lean_thunk_get(self.as_raw());
            &*(core::ptr::addr_of!((*(self.as_raw() as *mut lean_thunk_object)).m_value)
                as *const T)
        }
    }
}

handle! {
    /// `Task α`.
    pub struct Task<T>;
}

impl<T: Handle> Task<T> {
    /// The value, waiting for it (borrowed: the task keeps it in its value slot).
    pub fn get(&self) -> &T {
        unsafe {
            slean_rt::task::lean_task_get(self.as_raw());
            &*(core::ptr::addr_of!((*lean_to_task(self.as_raw())).m_value) as *const T)
        }
    }
}

impl Closure {
    /// `f a`: Lean's apply consumes the closure and the argument, so the closure is cloned.
    pub fn apply1(&self, a: Obj) -> Obj {
        unsafe {
            lean_inc(self.as_raw());
            Obj::from_raw(lean_apply_1(self.as_raw(), a.into_raw()))
        }
    }
    /// `f a b`.
    pub fn apply2(&self, a: Obj, b: Obj) -> Obj {
        unsafe {
            lean_inc(self.as_raw());
            Obj::from_raw(lean_apply_2(self.as_raw(), a.into_raw(), b.into_raw()))
        }
    }
}

impl Nat {
    /// `self % k`.
    pub fn rem_u64(&self, k: u64) -> u64 {
        if let Some(n) = self.small() {
            return n as u64 % k;
        }
        unsafe {
            let k = Nat::from_u64(k);
            let r = Nat::from_raw(lean_nat_mod(self.as_raw(), k.as_raw()));
            r.small().map_or(0, |v| v as u64)
        }
    }
}
