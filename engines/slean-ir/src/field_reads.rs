//! spec 043 FR20, spec 017 FR59: the reads that Lean code makes itself of some fields of a few shapes of
//! object. A field's read is a load: nothing tells of it, as a call would. The environment is an
//! object where that matters. Whoever records what a command read misses what code read of it with
//! no function of Lean's library in between (`open private`, `import all Lean.Environment`, a kernel
//! error, which holds an environment): every proof and every extension's state are in its fields.
//! And whoever left something in a field to be made when it is first read has to make it now.
//!
//! [`watch`] names the fields and the shapes. The interpreter asks at each read, and just-in-time
//! code compiled from then on tests the object's header where it reads such a field: the size, the
//! number of fields and the tag, so that few other objects pass. Code that is not compiled here never
//! asks, nor does an object file's: a process with native code of the kind has nothing left to be
//! made, and records nothing ([`slean_base::natives::foreign_code`]).

use crate::abi::{self, Obj};
use crate::jit::constructor_header_rest;
use crate::types::CtorInfo;
use slean_base::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering};

/// The shapes whose field `i` is watched, by the second half of their objects' header: 0 for none, and
/// after the last.
static HEADERS: [[AtomicU32; SHAPES]; 16] = [const { [const { AtomicU32::new(0) }; SHAPES] }; 16];

/// How many shapes of a field can be watched.
const SHAPES: usize = 8;

/// The fields, a bit each, that code compiled so far reads.
static COMPILED: AtomicU32 = AtomicU32::new(0);

/// Who is told: the object, borrowed, and the field.
static TOLD: OnceLock<fn(Obj, u32)> = OnceLock::new();

/// The second half of the header of an object of the constructor `cidx` of its type (a structure's is 0), with `objs` object
/// fields and `scalars` bytes of others.
pub fn header(cidx: u8, objs: u8, scalars: usize) -> u32 {
    let size = 8 + 8 * objs as usize + scalars.next_multiple_of(8);
    constructor_header_rest(u32::from(cidx), u32::from(objs), size)
}

/// The second half of the header of an object of the constructor `i`.
pub(crate) fn header_of(i: &CtorInfo) -> u32 {
    let size = 8 + 8 * (i.size + i.usize) as usize + (i.ssize as usize).next_multiple_of(8);
    constructor_header_rest(i.cidx, i.size, size)
}

/// Tells `told`, the same at each call, from now on of the reads of each field of `reads` (one of the first
/// 16, of [`SHAPES`] at most) of the objects with the header beside it ([`header`]). Whether all of
/// them are: not when code compiled before reads such a field.
pub fn watch(reads: &[(u32, u32)], told: fn(Obj, u32)) -> bool {
    let _ = TOLD.set(told);
    let mut all = true;
    for &(i, header) in reads {
        let shapes = &HEADERS[i as usize];
        if shapes.iter().any(|s| s.load(Ordering::SeqCst) == header) {
            continue;
        }
        let set = |s: &AtomicU32| s.compare_exchange(0, header, Ordering::SeqCst, Ordering::SeqCst);
        assert!(
            shapes.iter().any(|s| set(s).is_ok()),
            "{SHAPES} shapes a field"
        );
        all &= COMPILED.load(Ordering::SeqCst) & (1 << i) == 0;
    }
    all
}

/// For code about to be compiled that reads field `i` of an object: the headers of the objects whose
/// read it tells ([`tell`]).
pub(crate) fn headers_to_test(i: u32) -> impl Iterator<Item = u32> {
    // (noted before the shapes are read: `watch` sees the mark, or this sees its shape)
    COMPILED.fetch_or(1u32.checked_shl(i).unwrap_or(0), Ordering::SeqCst);
    let shapes = HEADERS.get(i as usize).into_iter().flatten();
    shapes
        .map(|s| s.load(Ordering::SeqCst))
        .filter(|&header| header != 0)
}

/// Tells of the read of field `i` of `o`, an object with a header asked for.
#[cold]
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
    // SAFETY: a live object (the caller's contract): its header is readable.
    unsafe {
        if let Some(shapes) = HEADERS.get(i as usize)
            && shapes[0].load(Ordering::Relaxed) != 0
        {
            let header = constructor_header_rest(
                u32::from((*o).m_tag),
                u32::from((*o).m_other),
                (*o).m_cs_sz as usize,
            );
            if shapes.iter().any(|s| s.load(Ordering::Relaxed) == header) {
                tell(o, i);
            }
        }
        abi::lean_ctor_get(o, i)
    }
}
