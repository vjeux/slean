//! Typed runtime values: [`LArray`], [`LString`], [`Nat`].

use crate::obj::{Obj, Value, sealed};
use slean_rt::lean::{
    lean_array_cptr, lean_array_push, lean_array_size, lean_mk_empty_array,
    lean_mk_string_from_bytes, lean_string_cstr, lean_string_size,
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
        // SAFETY: Lean copies the bytes into a fresh string object (valid UTF-8 from `&str`).
        LString {
            obj: unsafe {
                Obj::from_raw(lean_mk_string_from_bytes(s.as_ptr() as *const _, s.len()))
            },
        }
    }

    pub fn as_str(&self) -> &str {
        assert!(self.obj.is_string(), "not a string");
        // SAFETY: a string object holds `size - 1` bytes of valid UTF-8 (Lean's invariant) then a
        // NUL; they live as long as the object, which `&self` keeps alive.
        unsafe {
            let p = self.obj.as_raw();
            let n = lean_string_size(p) - 1;
            std::str::from_utf8_unchecked(std::slice::from_raw_parts(
                lean_string_cstr(p) as *const u8,
                n,
            ))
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
