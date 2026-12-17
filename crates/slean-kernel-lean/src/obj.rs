//! Owned references to Lean objects, with C++ `object_ref` semantics, on lean-obj's safe API
//! (spec 003 DEC-4): cloning increments the reference count, dropping decrements it. A borrowed
//! `&Obj` is a C++ `object_ref const &`.

pub use lean_obj::Obj;
use lean_obj::{LString, Value};

/// The C++ `object_ref` operations the kernel uses that lean-obj's [`Obj`] spells differently.
pub(crate) trait ObjExt {
    /// `List.nil`, `Option.none`, `Name.anonymous`, ... (`box(0)`).
    fn nil() -> Obj;
    /// The constructor tag (`obj_tag`: the unboxed value for scalars).
    fn obj_tag(&self) -> u32;
    /// Field `i` of a constructor object, borrowed (C++ `cnstr_get_ref`).
    fn field(&self, i: usize) -> &Obj;
    /// The number of object fields of a constructor object.
    fn num_objs(&self) -> usize;
    /// A scalar `u8` field at byte `offset` past the object fields' start.
    fn get_u8(&self, offset: usize) -> u8;
    /// A scalar `u64` field at byte `offset` past the object fields' start.
    fn get_u64(&self, offset: usize) -> u64;
    /// Whether other threads may share this object: a scalar, a multi-threaded object (negative
    /// count) or a persistent one (count 0).
    fn is_shareable(&self) -> bool;
    /// Allocates a constructor object with tag `tag` and the given object fields (C++
    /// `mk_cnstr(tag, ...)`, which copies each field).
    fn mk_cnstr<const N: usize>(tag: u32, fields: &[&Obj; N]) -> Obj;
}

impl ObjExt for Obj {
    #[inline]
    fn nil() -> Obj {
        Obj::boxed(0)
    }
    #[inline]
    fn obj_tag(&self) -> u32 {
        match self.tag() {
            Some(t) => u32::from(t),
            None => self.unbox().expect("a scalar") as u32,
        }
    }
    #[inline]
    fn field(&self, i: usize) -> &Obj {
        self.ctor().expect("a constructor object").field(i)
    }
    #[inline]
    fn num_objs(&self) -> usize {
        self.ctor().expect("a constructor object").num_objs()
    }
    #[inline]
    fn get_u8(&self, offset: usize) -> u8 {
        let c = self.ctor().expect("a constructor object");
        c.u8(offset - 8 * c.num_objs())
    }
    #[inline]
    fn get_u64(&self, offset: usize) -> u64 {
        let c = self.ctor().expect("a constructor object");
        c.u64(offset - 8 * c.num_objs())
    }
    #[inline]
    fn is_shareable(&self) -> bool {
        self.rc() <= 0
    }
    fn mk_cnstr<const N: usize>(tag: u32, fields: &[&Obj; N]) -> Obj {
        Obj::new_ctor(tag as u8, fields.map(|f| f.clone()), 0).finish()
    }
}

/// A Lean `String` object from a Rust string.
pub(crate) fn mk_string(s: &str) -> Obj {
    LString::new(s).into_obj()
}

/// The contents of a Lean `String` object.
pub(crate) fn string_to_str(o: &Obj) -> &str {
    LString::cast_ref(o).as_str()
}

// ---------------------------------------------------------------------------------------
// Lists (`list_ref<T>`): `List.nil` is `box(0)`, `List.cons` has tag 1 and fields head,
// tail.

/// `is_nil`.
#[inline]
pub(crate) fn list_is_nil(l: &Obj) -> bool {
    l.is_scalar()
}

/// `head`.
#[inline]
pub(crate) fn list_head(l: &Obj) -> &Obj {
    l.field(0)
}

/// `tail`.
#[inline]
pub(crate) fn list_tail(l: &Obj) -> &Obj {
    l.field(1)
}

/// `length`.
pub(crate) fn list_length(l: &Obj) -> usize {
    let mut n = 0;
    let mut c = l;
    while !list_is_nil(c) {
        n += 1;
        c = list_tail(c);
    }
    n
}

/// Iterates over the elements of a list, borrowed.
pub(crate) fn list_iter(l: &Obj) -> impl Iterator<Item = &Obj> {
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
pub(crate) fn list_cons(h: &Obj, t: &Obj) -> Obj {
    Obj::mk_cnstr(1, &[h, t])
}

/// A list of the given elements, built from the back like C++ `list_ref(buffer)`.
pub(crate) fn list_of(xs: &[Obj]) -> Obj {
    let mut r = Obj::nil();
    for x in xs.iter().rev() {
        r = list_cons(x, &r);
    }
    r
}
