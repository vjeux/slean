//! Owned references to Lean objects, with C++ `object_ref` semantics: cloning increments the
//! reference count, dropping decrements it. A borrowed `&Obj` is a C++ `object_ref const &`.

use slean_rt::lean::*;

/// An owned reference to a Lean object (possibly a boxed scalar).
#[repr(transparent)]
pub struct Obj(*mut lean_object);

impl Obj {
    /// Takes ownership of `o` (C++ `object_ref(obj_arg)`).
    ///
    /// # Safety
    /// `o` is a valid owned Lean object or boxed scalar.
    #[inline]
    pub unsafe fn from_owned(o: *mut lean_object) -> Obj {
        Obj(o)
    }

    /// Increments `o` and owns the new reference (C++ `object_ref(b_obj_arg, true)`).
    ///
    /// # Safety
    /// `o` is a valid Lean object or boxed scalar.
    #[inline]
    pub unsafe fn from_borrowed(o: *mut lean_object) -> Obj {
        unsafe { lean_inc(o) };
        Obj(o)
    }

    /// A boxed scalar (`box(n)`).
    #[inline]
    pub fn boxed(n: usize) -> Obj {
        Obj(lean_box(n))
    }

    /// `List.nil`, `Option.none`, `Name.anonymous`, ... (`box(0)`).
    #[inline]
    pub fn nil() -> Obj {
        Obj::boxed(0)
    }

    /// The raw pointer (borrowed).
    #[inline]
    pub fn raw(&self) -> *mut lean_object {
        self.0
    }

    /// Gives up ownership (C++ `steal`).
    #[inline]
    pub fn into_raw(self) -> *mut lean_object {
        let o = self.0;
        std::mem::forget(self);
        o
    }

    /// A new owned reference to pass to a function that consumes its argument (C++
    /// `to_obj_arg`).
    #[inline]
    pub fn to_obj_arg(&self) -> *mut lean_object {
        unsafe { lean_inc(self.0) };
        self.0
    }

    /// Whether this is a boxed scalar.
    #[inline]
    pub fn is_scalar(&self) -> bool {
        lean_is_scalar(self.0)
    }

    /// The constructor tag (`obj_tag`: the unboxed value for scalars).
    #[inline]
    pub fn tag(&self) -> u32 {
        unsafe { lean_obj_tag(self.0) }
    }

    /// Field `i` of a constructor object, borrowed (C++ `cnstr_get_ref`).
    #[inline]
    pub fn field(&self, i: usize) -> &Obj {
        // SAFETY: constructor fields are `lean_object *` slots, which `Obj` is
        // `repr(transparent)` over; the reference lives as long as `self`.
        unsafe { &*(lean_ctor_obj_cptr(self.0).add(i) as *const Obj) }
    }

    /// The number of object fields of a constructor object.
    #[inline]
    pub fn num_objs(&self) -> usize {
        unsafe { lean_ctor_num_objs(self.0) as usize }
    }

    /// A scalar `u8` field at byte `offset` past the object fields' start.
    #[inline]
    pub fn get_u8(&self, offset: usize) -> u8 {
        unsafe { lean_ctor_get_uint8(self.0, offset as u32) }
    }

    /// A scalar `u64` field at byte `offset` past the object fields' start.
    #[inline]
    pub fn get_u64(&self, offset: usize) -> u64 {
        unsafe { lean_ctor_get_uint64(self.0, offset as u32) }
    }

    /// Pointer equality (C++ `is_eqp`).
    #[inline]
    pub fn ptr_eq(&self, o: &Obj) -> bool {
        self.0 == o.0
    }

    /// Whether this is the only reference (`is_exclusive`).
    #[inline]
    pub fn is_exclusive(&self) -> bool {
        !self.is_scalar() && unsafe { lean_is_exclusive(self.0) }
    }

    /// The reference count (`lean_internal_get_rc`).
    #[inline]
    pub fn rc(&self) -> i32 {
        if self.is_scalar() {
            0
        } else {
            unsafe { lean_internal_get_rc(self.0) }
        }
    }

    /// `mark_persistent`.
    pub fn mark_persistent(&self) {
        if !self.is_scalar() {
            unsafe { lean_mark_persistent(self.0) };
        }
    }

    /// `mark_mt`: the object graph's reference counts become atomic, so other threads may share
    /// it (objects already multi-threaded or persistent are left as they are).
    pub fn mark_mt(&self) {
        if !self.is_scalar() {
            unsafe { lean_mark_mt(self.0) };
        }
    }

    /// Whether other threads may share this object: a scalar, a multi-threaded object (negative
    /// count) or a persistent one (count 0).
    #[inline]
    pub fn is_shareable(&self) -> bool {
        self.rc() <= 0
    }

    /// Allocates a constructor object with tag `tag` and the given object fields (C++
    /// `mk_cnstr(tag, ...)`, which copies each field).
    pub fn mk_cnstr(tag: u32, fields: &[&Obj]) -> Obj {
        unsafe {
            let o = lean_alloc_ctor(tag, fields.len() as u32, 0);
            for (i, f) in fields.iter().enumerate() {
                lean_ctor_set(o, i as u32, f.to_obj_arg());
            }
            Obj(o)
        }
    }
}

impl Clone for Obj {
    #[inline]
    fn clone(&self) -> Obj {
        unsafe { lean_inc(self.0) };
        Obj(self.0)
    }
}

impl Drop for Obj {
    #[inline]
    fn drop(&mut self) {
        unsafe { lean_dec(self.0) };
    }
}

/// A Lean `String` object from a Rust string.
pub fn mk_string(s: &str) -> Obj {
    unsafe { Obj::from_owned(lean_mk_string_from_bytes(s.as_ptr().cast(), s.len())) }
}

/// The contents of a Lean `String` object.
pub fn string_to_str(o: &Obj) -> &str {
    unsafe {
        let p = lean_string_cstr(o.raw());
        let n = lean_string_size(o.raw()) - 1;
        std::str::from_utf8_unchecked(std::slice::from_raw_parts(p, n))
    }
}

// ---------------------------------------------------------------------------------------
// Lists (`list_ref<T>`): `List.nil` is `box(0)`, `List.cons` has tag 1 and fields head,
// tail.

/// `is_nil`.
#[inline]
pub fn list_is_nil(l: &Obj) -> bool {
    l.is_scalar()
}

/// `head`.
#[inline]
pub fn list_head(l: &Obj) -> &Obj {
    l.field(0)
}

/// `tail`.
#[inline]
pub fn list_tail(l: &Obj) -> &Obj {
    l.field(1)
}

/// `length`.
pub fn list_length(l: &Obj) -> usize {
    let mut n = 0;
    let mut c = l;
    while !list_is_nil(c) {
        n += 1;
        c = list_tail(c);
    }
    n
}

/// Iterates over the elements of a list, borrowed.
pub fn list_iter(l: &Obj) -> impl Iterator<Item = &Obj> {
    let mut c = l;
    std::iter::from_fn(move || {
        if list_is_nil(c) {
            None
        } else {
            let h = list_head(c);
            c = list_tail(c);
            Some(h)
        }
    })
}

/// `List.cons h t` (C++ `list_ref(h, t)`: copies both).
pub fn list_cons(h: &Obj, t: &Obj) -> Obj {
    Obj::mk_cnstr(1, &[h, t])
}

/// A list of the given elements, built from the back like C++ `list_ref(buffer)`.
pub fn list_of(xs: &[Obj]) -> Obj {
    let mut r = Obj::nil();
    for x in xs.iter().rev() {
        r = list_cons(x, &r);
    }
    r
}
