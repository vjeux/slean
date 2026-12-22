//! spec 043 FR20: the reads that Lean code makes itself of some fields of one shape of object. A field's
//! read is a load: nothing tells of it, as a call would. The kernel's environment is an object where
//! that matters to whoever records what a command read: every proof and every extension's state are in
//! its fields, and code that gets hold of one (`open private`, `import all Lean.Environment`, a
//! kernel error, which holds one) reads them with no function of Lean's library in between.
//!
//! [`watch`] names the shape and the fields, in a process that records. The interpreter then asks at
//! each read, and just-in-time code compiled from then on tests the object's header where it reads
//! such a field. Code that is not compiled here never asks: whoever records does not count on a
//! process with some ([`slean_base::natives::foreign_code`]). Elsewhere, no code has the test.

use crate::abi::{self, Obj};
use slean_base::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering};

/// The objects' number of fields and tag, as their header holds them.
static SHAPE: AtomicU32 = AtomicU32::new(0);

/// The fields whose reads are told, a bit each: none before [`watch`].
static FIELDS: AtomicU32 = AtomicU32::new(0);

/// The fields, a bit each, that code compiled before [`watch`] reads without the test.
static UNTOLD: AtomicU32 = AtomicU32::new(0);

/// Who is told: the object, borrowed, and the field.
static TOLD: OnceLock<fn(Obj, u32)> = OnceLock::new();

/// Tells `told` from now on of the reads of the fields `fields` (a bit each) of the objects of tag 0
/// with `objs` object fields: once per process. Whether all of them are: not when code compiled
/// before reads such a field.
pub fn watch(objs: u8, fields: u32, told: fn(Obj, u32)) -> bool {
    let _ = TOLD.set(told);
    SHAPE.store(u32::from(objs), Ordering::Release);
    FIELDS.store(fields, Ordering::SeqCst);
    UNTOLD.load(Ordering::SeqCst) & fields == 0
}

fn watched(i: u32) -> bool {
    i < 32 && FIELDS.load(Ordering::SeqCst) & (1 << i) != 0
}

/// For code about to be compiled that reads field `i` of an object: the number of fields and tag of the
/// objects whose read it tells ([`tell`]), if any.
pub(crate) fn shape_to_test(i: u32) -> Option<u32> {
    if !watched(i) {
        UNTOLD.fetch_or(1u32.checked_shl(i).unwrap_or(0), Ordering::SeqCst);
        // `watch` may have come between: it sees the mark, or this sees its fields.
        if !watched(i) {
            return None;
        }
    }
    Some(SHAPE.load(Ordering::Acquire))
}

/// Tells of the read of field `i` of `o`, an object of the shape asked for.
pub(crate) extern "C-unwind" fn tell(o: Obj, i: u32) {
    if let Some(told) = TOLD.get() {
        told(o, i);
    }
}

/// Field `i` of the object `o`, read by the interpreter.
///
/// # Safety
/// `o` is a live constructor object with more than `i` object fields.
#[inline(always)]
pub(crate) unsafe fn field(o: Obj, i: u32) -> Obj {
    let fields = FIELDS.load(Ordering::Relaxed);
    // SAFETY: a live object (the caller's contract): its header is readable.
    unsafe {
        if fields != 0
            && i < 32
            && fields & (1 << i) != 0
            && u32::from((*o).m_other) | u32::from((*o).m_tag) << 8 == SHAPE.load(Ordering::Relaxed)
        {
            tell(o, i);
        }
        abi::lean_ctor_get(o, i as usize)
    }
}
