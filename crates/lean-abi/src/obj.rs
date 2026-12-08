//! Object handles: [`Obj`], the [`Handle`] trait every typed view implements, field borrowing,
//! scalar access and functional updates.

use core::ptr::NonNull;
use slean_rt::lean::*;

/// An owned reference to a Lean object or boxed scalar. `Clone` takes a new reference, `Drop`
/// releases it.
#[repr(transparent)]
pub struct Obj(NonNull<lean_object>);

/// A typed owned reference (every generated view, container and [`Obj`]). Implementors are
/// `#[repr(transparent)]` over one object pointer, so a reference to a field slot inside a Lean
/// object can be borrowed as `&T` ([`Obj::field`]).
///
/// # Safety
/// Implementors must be `#[repr(transparent)]` over [`Obj`] (or over another `Handle`).
pub unsafe trait Handle: Sized + Clone {
    /// Takes ownership of one reference to `p`.
    ///
    /// # Safety
    /// `p` must be a valid object of this type (or a boxed scalar where the type allows it), and
    /// the caller gives up one reference.
    unsafe fn from_raw(p: *mut lean_object) -> Self;
    /// Gives up ownership: the caller now holds the reference.
    fn into_raw(self) -> *mut lean_object;
    /// The pointer, borrowed (no reference count change).
    fn as_raw(&self) -> *mut lean_object;
}

impl Obj {
    /// Takes ownership of one reference to `p`.
    ///
    /// # Safety
    /// `p` must be a valid object or boxed scalar (never null).
    #[inline]
    pub unsafe fn from_raw(p: *mut lean_object) -> Obj {
        Obj(unsafe { NonNull::new_unchecked(p) })
    }

    #[inline]
    pub fn into_raw(self) -> *mut lean_object {
        let p = self.0.as_ptr();
        core::mem::forget(self);
        p
    }

    #[inline]
    pub fn as_raw(&self) -> *mut lean_object {
        self.0.as_ptr()
    }

    /// A boxed scalar.
    #[inline]
    pub fn boxed(n: usize) -> Obj {
        unsafe { Obj::from_raw(lean_box(n)) }
    }

    #[inline]
    pub fn is_scalar(&self) -> bool {
        lean_is_scalar(self.as_raw())
    }

    /// The value of a boxed scalar.
    #[inline]
    pub fn unbox(&self) -> usize {
        lean_unbox(self.as_raw())
    }

    /// The constructor index (a boxed scalar's value for nullary constructors).
    #[inline]
    pub fn tag(&self) -> u32 {
        unsafe { lean_obj_tag(self.as_raw()) }
    }

    /// Whether this is the only reference (so it can be updated in place).
    #[inline]
    pub fn is_exclusive(&self) -> bool {
        !self.is_scalar() && unsafe { lean_is_exclusive(self.as_raw()) }
    }

    /// Object field `i`, borrowed.
    ///
    /// # Safety
    /// `self` must be a constructor object with more than `i` object fields, field `i` of type
    /// `T`.
    #[inline]
    pub unsafe fn field<T: Handle>(&self, i: usize) -> &T {
        unsafe { &*(lean_ctor_obj_cptr(self.as_raw()).add(i) as *const T) }
    }

    /// The scalar at byte `off` of the constructor's data (object slots first: `off` counts from
    /// the first object slot, as `lean_ctor_get_uint8` does).
    ///
    /// # Safety
    /// `self` must be a constructor object with a `T` at `off`.
    #[inline]
    pub unsafe fn scalar<T: Copy>(&self, off: usize) -> T {
        unsafe {
            core::ptr::read_unaligned(
                (lean_ctor_obj_cptr(self.as_raw()) as *const u8).add(off) as *const T
            )
        }
    }

    /// This object, made exclusive: itself when it is, else a copy of the constructor (tag,
    /// `num_objs` object fields with new references, `scalar_sz` bytes of `usize` and scalar
    /// fields).
    ///
    /// # Safety
    /// `self` must be a constructor object of that shape.
    pub unsafe fn exclusive(self, num_objs: u32, scalar_sz: u32) -> Obj {
        if self.is_exclusive() {
            return self;
        }
        unsafe {
            let p = self.as_raw();
            let q = lean_alloc_ctor(lean_ptr_tag(p) as u32, num_objs, scalar_sz);
            for i in 0..num_objs {
                let f = lean_ctor_get(p, i);
                lean_inc(f);
                lean_ctor_set(q, i, f);
            }
            core::ptr::copy_nonoverlapping(
                lean_ctor_scalar_cptr(p),
                lean_ctor_scalar_cptr(q),
                scalar_sz as usize,
            );
            Obj::from_raw(q)
        }
    }

    /// `{ self with field i := v }` (in place when exclusive).
    ///
    /// # Safety
    /// As [`Obj::exclusive`], with `i < num_objs`.
    pub unsafe fn with_field(self, i: u32, v: Obj, num_objs: u32, scalar_sz: u32) -> Obj {
        unsafe {
            let o = self.exclusive(num_objs, scalar_sz);
            let p = o.as_raw();
            lean_dec(lean_ctor_get(p, i));
            lean_ctor_set(p, i, v.into_raw());
            o
        }
    }

    /// `{ self with <scalar at off> := v }` (in place when exclusive).
    ///
    /// # Safety
    /// As [`Obj::exclusive`], with a `T` at byte `off`.
    pub unsafe fn with_scalar<T: Copy>(
        self,
        off: usize,
        v: T,
        num_objs: u32,
        scalar_sz: u32,
    ) -> Obj {
        unsafe {
            let o = self.exclusive(num_objs, scalar_sz);
            core::ptr::write_unaligned(
                (lean_ctor_obj_cptr(o.as_raw()) as *mut u8).add(off) as *mut T,
                v,
            );
            o
        }
    }

    /// A new constructor object with tag `tag`, the given object fields (owned) and `scalar_sz`
    /// zeroed bytes of `usize` and scalar fields, for the caller to fill with [`Obj::set_scalar`].
    pub fn ctor(tag: u32, objs: &[Obj], scalar_sz: u32) -> Obj {
        unsafe {
            let p = lean_alloc_ctor(tag, objs.len() as u32, scalar_sz);
            for (i, o) in objs.iter().enumerate() {
                lean_ctor_set(p, i as u32, o.as_raw());
            }
            for o in objs {
                core::mem::forget(core::ptr::read(o));
            }
            core::ptr::write_bytes(lean_ctor_scalar_cptr(p), 0, scalar_sz as usize);
            Obj::from_raw(p)
        }
    }

    /// Writes the scalar at byte `off` of a constructor this code just built.
    ///
    /// # Safety
    /// `self` must be exclusive, with a `T` at `off`.
    pub unsafe fn set_scalar<T: Copy>(&mut self, off: usize, v: T) {
        unsafe {
            core::ptr::write_unaligned(
                (lean_ctor_obj_cptr(self.as_raw()) as *mut u8).add(off) as *mut T,
                v,
            )
        }
    }
}

impl Clone for Obj {
    #[inline]
    fn clone(&self) -> Obj {
        unsafe { lean_inc(self.as_raw()) };
        Obj(self.0)
    }
}

impl Drop for Obj {
    #[inline]
    fn drop(&mut self) {
        unsafe { lean_dec(self.as_raw()) }
    }
}

unsafe impl Handle for Obj {
    #[inline]
    unsafe fn from_raw(p: *mut lean_object) -> Obj {
        unsafe { Obj::from_raw(p) }
    }
    #[inline]
    fn into_raw(self) -> *mut lean_object {
        Obj::into_raw(self)
    }
    #[inline]
    fn as_raw(&self) -> *mut lean_object {
        Obj::as_raw(self)
    }
}

impl core::fmt::Debug for Obj {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        if self.is_scalar() {
            write!(f, "box({})", self.unbox())
        } else {
            write!(f, "obj@{:p}(tag {})", self.0, self.tag())
        }
    }
}

/// Declares a typed handle: `#[repr(transparent)]` over [`Obj`], with `Clone`, [`Handle`] and
/// `Debug`; generic parameters are phantom (the element types of containers, the type arguments
/// of polymorphic Lean types).
#[macro_export]
macro_rules! handle {
    ($(#[$m:meta])* $v:vis struct $name:ident;) => {
        $(#[$m])*
        #[repr(transparent)]
        $v struct $name(pub $crate::Obj);
        impl Clone for $name {
            #[inline]
            fn clone(&self) -> Self { $name(self.0.clone()) }
        }
        unsafe impl $crate::Handle for $name {
            #[inline]
            unsafe fn from_raw(p: *mut $crate::lean_object) -> Self { $name(unsafe { $crate::Obj::from_raw(p) }) }
            #[inline]
            fn into_raw(self) -> *mut $crate::lean_object { self.0.into_raw() }
            #[inline]
            fn as_raw(&self) -> *mut $crate::lean_object { self.0.as_raw() }
        }
        impl core::fmt::Debug for $name {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                write!(f, "{}({:?})", stringify!($name), self.0)
            }
        }
    };
    ($(#[$m:meta])* $v:vis struct $name:ident<$($p:ident),+>;) => {
        $(#[$m])*
        #[repr(transparent)]
        $v struct $name<$($p),+>(pub $crate::Obj, core::marker::PhantomData<($($p,)+)>);
        impl<$($p),+> Clone for $name<$($p),+> {
            #[inline]
            fn clone(&self) -> Self { $name(self.0.clone(), core::marker::PhantomData) }
        }
        unsafe impl<$($p),+> $crate::Handle for $name<$($p),+> {
            #[inline]
            unsafe fn from_raw(p: *mut $crate::lean_object) -> Self {
                $name(unsafe { $crate::Obj::from_raw(p) }, core::marker::PhantomData)
            }
            #[inline]
            fn into_raw(self) -> *mut $crate::lean_object { self.0.into_raw() }
            #[inline]
            fn as_raw(&self) -> *mut $crate::lean_object { self.0.as_raw() }
        }
        impl<$($p),+> core::fmt::Debug for $name<$($p),+> {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                write!(f, "{}({:?})", stringify!($name), self.0)
            }
        }
    };
}

/// `x` as an untyped [`Obj`] (the same reference).
#[inline]
pub fn into_obj<T: Handle>(x: T) -> Obj {
    unsafe { Obj::from_raw(x.into_raw()) }
}
