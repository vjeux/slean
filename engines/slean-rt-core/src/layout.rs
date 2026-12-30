//! Lean's objects as `lean.h` has them: the header, the layout of each kind and the numbers that go with them. One
//! definition for the runtime (`lean`) and for a program that runs Lean's code on whichever runtime it loads
//! (slean-ir's `abi`); no function, so that it needs none of either.

use core::ffi::c_void;
use core::sync::atomic::{AtomicI32, AtomicPtr, AtomicU8, Ordering};

#[cfg(target_endian = "big")]
compile_error!("slean-rt assumes a little-endian target (lean_object bitfield layout)");

pub const LEAN_CLOSURE_MAX_ARGS: usize = 16;
pub const LEAN_OBJECT_SIZE_DELTA: usize = 8;
/// The largest object that slean's small-object allocator takes (spec 015 FR59).
pub const LEAN_MAX_SMALL_OBJECT_SIZE: usize = 4096;
/// The largest one that Lean's own takes: mimalloc's `MI_SMALL_SIZE_MAX`.
pub const LEAN_SMALL_OBJECT_CORE_MAX: usize = 128 * core::mem::size_of::<*const u8>();

pub const LeanMaxCtorTag: u8 = 243;
pub const LeanPromise: u8 = 244;
pub const LeanClosure: u8 = 245;
pub const LeanArray: u8 = 246;
pub const LeanStructArray: u8 = 247;
pub const LeanScalarArray: u8 = 248;
pub const LeanString: u8 = 249;
pub const LeanMPZ: u8 = 250;
pub const LeanThunk: u8 = 251;
pub const LeanTask: u8 = 252;
pub const LeanRef: u8 = 253;
pub const LeanExternal: u8 = 254;
pub const LeanReserved: u8 = 255;

pub const LEAN_MAX_CTOR_NUM_OBJS: u32 = 255;
pub const LEAN_MAX_CTOR_SCALARS_SIZE: u32 = 1023;
pub const LEAN_LINEAR_MARK_MASK: u8 = 0x80;

pub const LEAN_RC_STICKY: i32 = i32::MIN + 0x1000_0000;
pub const LEAN_RC_STICKY_DROP: i32 = i32::MIN + 0x2000_0000;
pub const LEAN_RC_INC_MAX: usize = 0x10000;
pub const LEAN_RC_STUCK_ST: i32 = i32::MIN + LEAN_RC_INC_MAX as i32;

pub const LEAN_MAX_SMALL_NAT: usize = usize::MAX >> 1;
pub const LEAN_MAX_SMALL_INT: i64 = i32::MAX as i64;
pub const LEAN_MIN_SMALL_INT: i64 = i32::MIN as i64;

/// spec 043 FR20: the bit of a string's `m_other` that says that it's the text of a file whose commands' reads are noted: a piece of such a one says where something stands in the
/// file, and one of any other string doesn't. (Nothing that Lean code can see goes by it, and no other string gets it.)
pub const STRING_IS_A_FILES: u8 = 0x20;

/// The same bit where there are such texts without it, in this process, so that any string may be one; else 0.
pub static ANY_MAY_BE_A_FILES: AtomicU8 = AtomicU8::new(0);

/// Whether the string `o` may be the text of a file ([`STRING_IS_A_FILES`]).
///
/// # Safety
/// `o` is a live string object.
#[inline(always)]
pub unsafe fn string_may_be_a_files(o: b_lean_obj_arg) -> bool {
    // SAFETY: the function's contract: its header is readable. Another thread may set or take away another mark at the same time.
    let marks = unsafe { AtomicU8::from_ptr(&raw mut (*o).m_other) };
    (marks.load(Ordering::Relaxed) | ANY_MAY_BE_A_FILES.load(Ordering::Relaxed)) & STRING_IS_A_FILES
        != 0
}

/// Object header: `int m_rc; unsigned m_cs_sz:16, m_other:8, m_tag:8`.
#[repr(C)]
pub struct lean_object {
    pub m_rc: i32,
    pub m_cs_sz: u16,
    pub m_other: u8,
    pub m_tag: u8,
}

pub type lean_obj_arg = *mut lean_object;
pub type b_lean_obj_arg = *mut lean_object;
pub type u_lean_obj_arg = *mut lean_object;
pub type lean_obj_res = *mut lean_object;
pub type b_lean_obj_res = *mut lean_object;

/// What the object field `field` of a constructor's object holds: an object whose tag is from `first` to `last`, or a number in the word
/// itself, where `boxed` takes it. (By this one structure is told from others of its shape.)
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Held {
    pub field: u8,
    pub first: u8,
    pub last: u8,
    pub boxed: Boxed,
    /// Whether that's a string that may be the text of a file ([`string_may_be_a_files`]), and no other.
    pub a_files: bool,
}

/// Which words that are no address a field may hold ([`Held`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Boxed {
    None,
    /// `box(0)`: the first constructor of a type, which has no fields.
    Zero,
    Any,
}

impl Held {
    /// Whether `o` holds that.
    ///
    /// # Safety
    /// `o` is a live constructor's object with that field, which holds what's live.
    pub unsafe fn is_in(&self, o: b_lean_obj_arg) -> bool {
        // SAFETY: the caller's contract; an odd word is a number and no object.
        unsafe {
            let fields = std::ptr::addr_of!((*o.cast::<lean_ctor_object>()).m_objs);
            let held = *fields.cast::<*mut lean_object>().add(self.field.into());
            match held.addr() & 1 {
                1 => match self.boxed {
                    Boxed::None => false,
                    Boxed::Zero => held.addr() == 1,
                    Boxed::Any => true,
                },
                _ => {
                    (self.first..=self.last).contains(&(*held).m_tag)
                        && (!self.a_files || string_may_be_a_files(held))
                }
            }
        }
    }
}

#[repr(C)]
pub struct lean_ctor_object {
    pub m_header: lean_object,
    pub m_objs: [*mut lean_object; 0],
}

#[repr(C)]
pub struct lean_array_object {
    pub m_header: lean_object,
    pub m_size: usize,
    pub m_capacity: usize,
    pub m_data: [*mut lean_object; 0],
}

#[repr(C)]
pub struct lean_sarray_object {
    pub m_header: lean_object,
    pub m_size: usize,
    pub m_capacity: usize,
    pub m_data: [u8; 0],
}

#[repr(C)]
pub struct lean_string_object {
    pub m_header: lean_object,
    /// byte length including the '\0' terminator
    pub m_size: usize,
    pub m_capacity: usize,
    /// UTF-8 length
    pub m_length: usize,
    pub m_data: [u8; 0],
}

#[repr(C)]
pub struct lean_closure_object {
    pub m_header: lean_object,
    pub m_fun: *mut c_void,
    pub m_arity: u16,
    pub m_num_fixed: u16,
    pub m_objs: [*mut lean_object; 0],
}

/// A big number: GMP's `mpz_t`, the number's sign in `m_size`, whose magnitude says how many of its 64-bit words are in use.
#[repr(C)]
pub struct mpz_object {
    pub m_header: lean_object,
    pub m_alloc: i32,
    pub m_size: i32,
    pub m_digits: *mut u64,
}

#[repr(C)]
pub struct lean_ref_object {
    pub m_header: lean_object,
    pub m_value: *mut lean_object,
}

#[repr(C)]
pub struct lean_thunk_object {
    pub m_header: lean_object,
    pub m_value: AtomicPtr<lean_object>,
    pub m_closure: AtomicPtr<lean_object>,
}

#[repr(C)]
pub struct lean_task_imp {
    pub m_closure: AtomicPtr<lean_object>,
    pub m_head_dep: *mut lean_task_object,
    pub m_next_dep: *mut lean_task_object,
    pub m_prio: u32,
    pub m_canceled: AtomicU8,
    pub m_keep_alive: u8,
    pub m_deleted: u8,
}

#[repr(C)]
pub struct lean_task_object {
    pub m_header: lean_object,
    pub m_value: AtomicPtr<lean_object>,
    pub m_imp: AtomicPtr<lean_task_imp>,
}

#[repr(C)]
pub struct lean_promise_object {
    pub m_header: lean_object,
    pub m_result: *mut lean_task_object,
}

pub type lean_external_finalize_proc = Option<unsafe extern "C-unwind" fn(*mut c_void)>;
pub type lean_external_foreach_proc =
    Option<unsafe extern "C-unwind" fn(*mut c_void, b_lean_obj_arg)>;

#[repr(C)]
pub struct lean_external_class {
    pub m_finalize: lean_external_finalize_proc,
    pub m_foreach: lean_external_foreach_proc,
}

#[repr(C)]
pub struct lean_external_object {
    pub m_header: lean_object,
    pub m_class: *mut lean_external_class,
    pub m_data: *mut c_void,
}

#[repr(C)]
pub struct lean_once_cell_t {
    pub state: AtomicI32,
    pub lock: AtomicI32,
}

const _: () = {
    assert!(core::mem::size_of::<lean_object>() == 8);
    assert!(core::mem::size_of::<lean_closure_object>() == 24);
    assert!(core::mem::size_of::<lean_array_object>() == 24);
    assert!(core::mem::size_of::<lean_string_object>() == 32);
    assert!(core::mem::size_of::<mpz_object>() == 24);
    assert!(core::mem::size_of::<lean_thunk_object>() == 24);
    assert!(core::mem::size_of::<lean_task_object>() == 24);
    assert!(core::mem::size_of::<lean_task_imp>() == 32);
    assert!(core::mem::size_of::<lean_external_object>() == 24);
};
