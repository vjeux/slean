//! Typed runtime values: [`LArray`], [`LString`], [`Nat`].

use crate::obj::{Obj, Value, sealed};
use slean_rt::lean::{
    lean_alloc_array, lean_alloc_string, lean_array_capacity, lean_array_cptr, lean_array_pop,
    lean_array_push, lean_array_size, lean_box, lean_dec, lean_inc, lean_mk_empty_array,
    lean_string_capacity, lean_string_cstr, lean_string_len, lean_string_size, lean_string_wcstr,
    lean_to_string,
};
use std::marker::PhantomData;

/// A Lean `Array T` (a runtime array object of `T`s).
#[repr(transparent)]
pub struct LArray<T> {
    obj: Obj,
    _t: PhantomData<fn() -> T>,
}

impl<T: Value> sealed::Sealed for LArray<T> {}
impl<T: Value> Value for LArray<T> {
    fn from_obj(o: Obj) -> Self {
        LArray {
            obj: o,
            _t: PhantomData,
        }
    }
    fn as_obj(&self) -> &Obj {
        &self.obj
    }
    fn into_obj(self) -> Obj {
        self.obj
    }
}

impl<T: Value> Clone for LArray<T> {
    fn clone(&self) -> Self {
        LArray {
            obj: self.obj.clone(),
            _t: PhantomData,
        }
    }
}

impl<T: Value> LArray<T> {
    pub fn new() -> Self {
        // SAFETY: a fresh empty array, owned.
        Self::from_obj(unsafe { Obj::from_raw(lean_mk_empty_array()) })
    }

    fn check(&self) {
        assert!(self.obj.is_array(), "not an array");
    }

    pub fn len(&self) -> usize {
        self.check();
        // SAFETY: checked to be an array object.
        unsafe { lean_array_size(self.obj.as_raw()) }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Element `i` (borrowed), `None` out of bounds.
    pub fn get(&self, i: usize) -> Option<&T> {
        (i < self.len()).then(|| {
            // SAFETY: an array object with `i` in bounds; its slot holds a valid element owned by
            // the array, which `&self` keeps alive; `T` and `Obj` are `repr(transparent)` over
            // the pointer.
            unsafe { T::cast_ref(&*(lean_array_cptr(self.obj.as_raw()).add(i) as *const Obj)) }
        })
    }

    pub fn iter(&self) -> impl Iterator<Item = &T> + '_ {
        (0..self.len()).map(|i| self.get(i).expect("in bounds"))
    }

    /// `a.push v` (in place when exclusive).
    pub fn push(self, v: T) -> Self {
        self.check();
        // SAFETY: lean_array_push consumes the array and the element (copying a shared array).
        Self::from_obj(unsafe {
            Obj::from_raw(lean_array_push(
                self.obj.into_raw(),
                v.into_obj().into_raw(),
            ))
        })
    }

    pub fn from_vec(v: Vec<T>) -> Self {
        v.into_iter().fold(Self::new(), |a, x| a.push(x))
    }

    /// `mkArray n v` (`Array.replicate`): `n` references to `v`.
    pub fn replicate(n: usize, v: T) -> Self {
        let p = v.into_obj().into_raw();
        // SAFETY: a fresh array object of size and capacity `n`; each slot takes one reference to
        // `p` (retained `n` times; the reference given up by `v` is released when `n` is 0).
        Self::from_obj(unsafe {
            let a = lean_alloc_array(n, n);
            let slots = lean_array_cptr(a);
            for i in 0..n {
                lean_inc(p);
                *slots.add(i) = p;
            }
            lean_dec(p);
            Obj::from_raw(a)
        })
    }

    /// The array for in-place update: `self` itself when exclusive, else a copy (elements
    /// retained) that replaces `self`, as Lean's `Array.set!` does.
    pub fn make_mut(&mut self) -> ArrayMut<'_, T> {
        self.check();
        if !self.obj.is_exclusive() {
            // SAFETY: an array object (checked); the copy is a fresh array of the same size and
            // capacity holding one more reference to each element.
            let copy = unsafe {
                let p = self.obj.as_raw();
                let n = lean_array_size(p);
                let a = lean_alloc_array(n, lean_array_capacity(p));
                let (src, dst) = (lean_array_cptr(p), lean_array_cptr(a));
                for i in 0..n {
                    let e = *src.add(i);
                    lean_inc(e);
                    *dst.add(i) = e;
                }
                Obj::from_raw(a)
            };
            self.obj = copy;
        }
        ArrayMut { arr: self }
    }

    /// `a.set! i v`: in place when exclusive, a copy otherwise. Panics out of bounds.
    pub fn set(mut self, i: usize, v: T) -> Self {
        self.make_mut().set(i, v);
        self
    }

    /// The same array with its elements read as untyped objects.
    pub fn as_objs(&self) -> &LArray<Obj> {
        LArray::<Obj>::cast_ref(&self.obj)
    }
}

impl LArray<Obj> {
    /// The same array with its elements read as `U`s: sound memory-wise, since every typed read
    /// checks the element's shape (spec 026 FR3).
    pub fn assume_elems<U: Value>(self) -> LArray<U> {
        LArray::from_obj(self.obj)
    }
}

/// An exclusive array being updated in place ([`LArray::make_mut`]).
pub struct ArrayMut<'a, T: Value> {
    arr: &'a mut LArray<T>,
}

impl<T: Value> ArrayMut<'_, T> {
    pub fn len(&self) -> usize {
        self.arr.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn slot(&self, i: usize) -> *mut *mut slean_rt::lean::lean_object {
        let n = self.len();
        assert!(i < n, "index {i} of an array of {n} elements");
        // SAFETY: in bounds of the array object.
        unsafe { lean_array_cptr(self.arr.obj.as_raw()).add(i) }
    }

    /// Takes element `i` out, leaving `box(0)` (for updating it in place in turn).
    pub fn take(&mut self, i: usize) -> T {
        let s = self.slot(i);
        // SAFETY: the array is exclusive (make_mut), so no one else reads the slot; the element's
        // reference moves out and box(0) owns nothing.
        T::from_obj(unsafe {
            let v = *s;
            *s = lean_box(0);
            Obj::from_raw(v)
        })
    }

    /// Replaces element `i` (the old one is released).
    pub fn set(&mut self, i: usize, v: T) {
        let s = self.slot(i);
        // SAFETY: exclusive, as for `take`; the old element's reference is released, the new one
        // taken over.
        unsafe {
            drop(Obj::from_raw(*s));
            *s = v.into_obj().into_raw();
        }
    }

    /// Appends `v` (growing the array as Lean's `Array.push` does).
    pub fn push(&mut self, v: T) {
        let a = std::mem::replace(&mut self.arr.obj, Obj::boxed(0));
        // SAFETY: lean_array_push consumes the exclusive array and the element and returns the
        // (possibly moved) array, still exclusive.
        self.arr.obj =
            unsafe { Obj::from_raw(lean_array_push(a.into_raw(), v.into_obj().into_raw())) };
    }

    /// Removes and returns the last element, `None` when empty.
    pub fn pop(&mut self) -> Option<T> {
        let n = self.len();
        if n == 0 {
            return None;
        }
        let last = self.take(n - 1);
        let a = std::mem::replace(&mut self.arr.obj, Obj::boxed(0));
        // SAFETY: lean_array_pop consumes the exclusive array, releases its last slot (box(0)
        // after `take`) and shrinks it in place.
        self.arr.obj = unsafe { Obj::from_raw(lean_array_pop(a.into_raw())) };
        Some(last)
    }
}

impl<T: Value> Default for LArray<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// A Lean `String`.
#[repr(transparent)]
#[derive(Clone)]
pub struct LString {
    obj: Obj,
}

impl sealed::Sealed for LString {}
impl Value for LString {
    fn from_obj(o: Obj) -> Self {
        LString { obj: o }
    }
    fn as_obj(&self) -> &Obj {
        &self.obj
    }
    fn into_obj(self) -> Obj {
        self.obj
    }
}

impl LString {
    pub fn new(s: &str) -> LString {
        let n = s.len();
        // SAFETY: a fresh string object (lean_alloc_string, the layout primitive) with room for
        // the bytes and the NUL; the bytes are valid UTF-8 (from `&str`), and size (bytes + NUL),
        // capacity and length (characters) are set to match.
        unsafe {
            let o = lean_alloc_string(n + 1, n + 1, s.chars().count());
            let d = lean_string_wcstr(o);
            std::ptr::copy_nonoverlapping(s.as_ptr(), d, n);
            *d.add(n) = 0;
            LString {
                obj: Obj::from_raw(o),
            }
        }
    }

    /// An empty string with room for `bytes` bytes.
    pub fn with_capacity(bytes: usize) -> LString {
        // SAFETY: a fresh string object of size 1 (the NUL) and the given capacity plus the NUL.
        unsafe {
            let o = lean_alloc_string(1, bytes + 1, 0);
            *lean_string_wcstr(o) = 0;
            LString {
                obj: Obj::from_raw(o),
            }
        }
    }

    fn check(&self) {
        assert!(self.obj.is_string(), "not a string");
    }

    pub fn as_str(&self) -> &str {
        // SAFETY: a string object holds valid UTF-8 (Lean's invariant).
        unsafe { std::str::from_utf8_unchecked(self.as_bytes()) }
    }

    /// The UTF-8 bytes (without the NUL).
    pub fn as_bytes(&self) -> &[u8] {
        self.check();
        // SAFETY: a string object holds `size - 1` bytes then a NUL; they live as long as the
        // object, which `&self` keeps alive.
        unsafe {
            let p = self.obj.as_raw();
            std::slice::from_raw_parts(lean_string_cstr(p), lean_string_size(p) - 1)
        }
    }

    /// The length in characters (`String.length`).
    pub fn utf8_len(&self) -> usize {
        self.check();
        // SAFETY: a string object's header field.
        unsafe { lean_string_len(self.obj.as_raw()) }
    }

    /// `s.push c`: in place when exclusive and the capacity allows, else a copy.
    pub fn push(self, c: char) -> LString {
        let mut buf = [0u8; 4];
        self.append(c.encode_utf8(&mut buf))
    }

    /// `s ++ t`: in place when exclusive and the capacity allows, else a copy whose capacity at
    /// least doubles.
    pub fn append(self, t: &str) -> LString {
        self.check();
        if t.is_empty() {
            return self;
        }
        let p = self.obj.as_raw();
        // SAFETY: a string object's header fields.
        let (size, cap, len) = unsafe {
            (
                lean_string_size(p),
                lean_string_capacity(p),
                lean_string_len(p),
            )
        };
        let new_size = size + t.len();
        let new_len = len + t.chars().count();
        if self.obj.is_exclusive() && new_size <= cap {
            // SAFETY: the only reference, with room for the new bytes and the NUL after the old
            // bytes (`size - 1` of them); size and length are updated to match, keeping UTF-8.
            unsafe {
                let d = lean_string_wcstr(p);
                std::ptr::copy_nonoverlapping(t.as_ptr(), d.add(size - 1), t.len());
                *d.add(new_size - 1) = 0;
                let s = lean_to_string(p);
                (*s).m_size = new_size;
                (*s).m_length = new_len;
            }
            return self;
        }
        let new_cap = new_size.max(2 * cap);
        // SAFETY: a fresh string object with room for the old bytes, the new ones and the NUL;
        // both parts are valid UTF-8; `self` is released when it drops.
        unsafe {
            let o = lean_alloc_string(new_size, new_cap, new_len);
            let d = lean_string_wcstr(o);
            std::ptr::copy_nonoverlapping(lean_string_cstr(p), d, size - 1);
            std::ptr::copy_nonoverlapping(t.as_ptr(), d.add(size - 1), t.len());
            *d.add(new_size - 1) = 0;
            LString {
                obj: Obj::from_raw(o),
            }
        }
    }
}

/// A Lean `Nat`: a boxed small number or a big number object.
#[repr(transparent)]
#[derive(Clone)]
pub struct Nat {
    obj: Obj,
}

impl sealed::Sealed for Nat {}
impl Value for Nat {
    fn from_obj(o: Obj) -> Self {
        Nat { obj: o }
    }
    fn as_obj(&self) -> &Obj {
        &self.obj
    }
    fn into_obj(self) -> Obj {
        self.obj
    }
}

impl Nat {
    pub fn small(n: usize) -> Nat {
        Nat { obj: Obj::boxed(n) }
    }

    /// The value when it fits a boxed scalar.
    pub fn to_small(&self) -> Option<usize> {
        self.obj.unbox()
    }
}

impl std::fmt::Debug for LString {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", self.as_str())
    }
}
