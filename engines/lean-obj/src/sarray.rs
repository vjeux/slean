//! Lean's scalar arrays: `ByteArray` ([`LByteArray`]), `FloatArray` ([`LFloatArray`]) and
//! `Float32Array` ([`LFloat32Array`]), one generic [`LScalarArray`] over the element type.

use crate::obj::{Obj, Value, sealed};
use slean_rt::lean::{
    lean_alloc_sarray, lean_sarray_capacity, lean_sarray_cptr, lean_sarray_ensure_exclusive,
    lean_sarray_size, lean_to_sarray,
};
use slean_rt::object::lean_sarray_ensure_capacity;
use std::marker::PhantomData;

/// An element type of a scalar array, with its size in bytes as the array header records it.
pub trait ScalarElem: Copy + sealed::Sealed + 'static {
    const SIZE: u32;
}
impl sealed::Sealed for u8 {}
impl ScalarElem for u8 {
    const SIZE: u32 = 1;
}
impl sealed::Sealed for f64 {}
impl ScalarElem for f64 {
    const SIZE: u32 = 8;
}
impl sealed::Sealed for f32 {}
impl ScalarElem for f32 {
    const SIZE: u32 = 4;
}

/// A Lean scalar array of `E`.
#[repr(transparent)]
pub struct LScalarArray<E: ScalarElem> {
    obj: Obj,
    _e: PhantomData<E>,
}

pub type LByteArray = LScalarArray<u8>;
pub type LFloatArray = LScalarArray<f64>;
pub type LFloat32Array = LScalarArray<f32>;

impl<E: ScalarElem> Clone for LScalarArray<E> {
    fn clone(&self) -> Self {
        LScalarArray {
            obj: self.obj.clone(),
            _e: PhantomData,
        }
    }
}

impl<E: ScalarElem> sealed::Sealed for LScalarArray<E> {}
impl<E: ScalarElem> Value for LScalarArray<E> {
    fn from_obj(o: Obj) -> Self {
        LScalarArray {
            obj: o,
            _e: PhantomData,
        }
    }
    fn as_obj(&self) -> &Obj {
        &self.obj
    }
    fn into_obj(self) -> Obj {
        self.obj
    }
}

impl<E: ScalarElem> LScalarArray<E> {
    /// An empty array with room for `n` elements.
    pub fn with_capacity(n: usize) -> Self {
        // SAFETY: a fresh scalar array of `E`-sized elements, size 0.
        Self::from_obj(unsafe { Obj::from_raw(lean_alloc_sarray(E::SIZE, 0, n)) })
    }

    pub fn new() -> Self {
        Self::with_capacity(0)
    }

    pub fn from_slice(v: &[E]) -> Self {
        let a = Self::with_capacity(v.len());
        // SAFETY: the fresh array has capacity for `v.len()` elements; its size is set after.
        unsafe {
            let p = a.obj.as_raw();
            std::ptr::copy_nonoverlapping(v.as_ptr(), lean_sarray_cptr(p) as *mut E, v.len());
            (*lean_to_sarray(p)).m_size = v.len();
        }
        a.check();
        a
    }

    fn check(&self) {
        // SAFETY: the header's tag and element size are read only after the object is known to
        // be a scalar array.
        let ok = !self.obj.is_scalar()
            && unsafe {
                slean_rt::lean::lean_is_sarray(self.obj.as_raw())
                    && slean_rt::lean::lean_sarray_elem_size(self.obj.as_raw()) == E::SIZE
            };
        assert!(
            ok,
            "not a scalar array of {}-byte elements: {:?}",
            E::SIZE,
            self.obj
        );
    }

    pub fn len(&self) -> usize {
        self.check();
        // SAFETY: a scalar array's header field.
        unsafe { lean_sarray_size(self.obj.as_raw()) }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn as_slice(&self) -> &[E] {
        let n = self.len();
        // SAFETY: a scalar array of `E` (checked) holds `size` initialized elements; they live as
        // long as the object, which `&self` keeps alive.
        unsafe { std::slice::from_raw_parts(lean_sarray_cptr(self.obj.as_raw()) as *const E, n) }
    }

    /// The elements for in-place update: `self` itself when exclusive, else a copy that
    /// replaces it (`lean_sarray_ensure_exclusive`: the same capacity, the linear mark kept, whose
    /// array may not be copied under `LEAN_ABORT_ON_NONLINEAR`).
    pub fn make_mut(&mut self) -> &mut [E] {
        let n = self.len();
        if !self.obj.is_exclusive() {
            let a = std::mem::replace(&mut self.obj, Obj::boxed(0)).into_raw();
            // SAFETY: an owned scalar array (checked), which the call takes; its result is owned.
            self.obj = unsafe { Obj::from_raw(lean_sarray_ensure_exclusive(a)) };
        }
        // SAFETY: the only reference to a scalar array of `E` holding `n` elements; the slice
        // borrows `self` mutably, so nothing else reads or resizes it meanwhile.
        unsafe { std::slice::from_raw_parts_mut(lean_sarray_cptr(self.obj.as_raw()) as *mut E, n) }
    }

    /// `a.push x`: in place when exclusive and the capacity allows, else a copy with the runtime's
    /// capacity (`lean_sarray_ensure_capacity`, as `lean_byte_array_push`): the same capacity when
    /// the array is only shared, twice the new size when it is full. Growing from the size keeps
    /// repeated pushes onto shared copies from doubling the capacity each time.
    pub fn push(mut self, x: E) -> Self {
        let n = self.len();
        // SAFETY: a scalar array's header field.
        let cap = unsafe { lean_sarray_capacity(self.obj.as_raw()) };
        if !self.obj.is_exclusive() || n == cap {
            let a = std::mem::replace(&mut self.obj, Obj::boxed(0)).into_raw();
            // SAFETY: an owned scalar array (checked), which the calls take in turn; the last
            // result is owned.
            self.obj = unsafe {
                Obj::from_raw(lean_sarray_ensure_exclusive(lean_sarray_ensure_capacity(
                    a,
                    n + 1,
                    false,
                )))
            };
        }
        // SAFETY: the only reference, with capacity for one more element; the size is updated
        // after the element is written.
        unsafe {
            let p = self.obj.as_raw();
            *(lean_sarray_cptr(p) as *mut E).add(n) = x;
            (*lean_to_sarray(p)).m_size = n + 1;
        }
        self
    }
}

impl Obj {
    /// A new scalar array of elements of `size` bytes each, which `data` are one after the other: an object read back from storage whole, what its elements are known only when it is
    /// read (spec 017 DEC-9: a pack's value rows).
    pub fn new_sarray_from(size: u8, data: &[u8]) -> Obj {
        assert!(matches!(size, 1 | 2 | 4 | 8) && data.len().is_multiple_of(size.into()));
        let n = data.len() / usize::from(size);
        // SAFETY: the allocation has room for `n` elements of `size` bytes, which are all of `data` (checked above), and all written here.
        unsafe {
            let o = lean_alloc_sarray(size.into(), n, n);
            std::ptr::copy_nonoverlapping(data.as_ptr(), lean_sarray_cptr(o), data.len());
            Obj::from_raw(o)
        }
    }
}

impl<E: ScalarElem> Default for LScalarArray<E> {
    fn default() -> Self {
        Self::new()
    }
}

impl<E: ScalarElem + std::fmt::Debug> std::fmt::Debug for LScalarArray<E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.as_slice()).finish()
    }
}
