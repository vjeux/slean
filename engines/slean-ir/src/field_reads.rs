//! spec 043 FR20, spec 017 FR59: the reads that Lean code makes itself of some fields of a few shapes of
//! object. A field's read is a load: nothing tells of it, as a call would. The environment is an
//! object where that matters. Whoever records what a command read misses what code read of it with
//! no function of Lean's library in between (`open private`, `import all Lean.Environment`, a kernel
//! error, which holds an environment): every proof and every extension's state are in its fields.
//! And whoever left something in a field to be made when it is first read has to make it now.
//!
//! [`watch`] names the fields and the shapes. The interpreter asks at each read, and just-in-time
//! code compiled from then on tests the object's header where it reads such a field: the size, the
//! number of fields and the tag, so that few other objects pass. The object files slean compiles do so
//! for the fields that every process watches ([`objects_tell`]), and say it ([`mark`]). Other code
//! never tells: a process with such code has nothing left to be made
//! ([`slean_base::natives::silent_code`]), and one with any native code records nothing
//! ([`slean_base::natives::foreign_code`]).

use crate::abi::{self, Obj};
use crate::jit::constructor_header_rest;
use crate::types::CtorInfo;
use slean_base::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering};

/// The shapes whose field `i` is watched, by the second half of their objects' header: 0 for none, and
/// after the last.
static HEADERS: [[AtomicU32; 4]; 16] = [const { [const { AtomicU32::new(0) }; 4] }; 16];

/// The fields, a bit each, that code compiled so far reads.
static COMPILED: AtomicU32 = AtomicU32::new(0);

/// Who is told: the object, borrowed, and the field.
static TOLD: OnceLock<fn(Obj, u32)> = OnceLock::new();

/// The second half of the header of a structure's object with `objs` object fields and `scalars` bytes
/// of others.
pub fn header(objs: u8, scalars: usize) -> u32 {
    let size = 8 + 8 * objs as usize + scalars.next_multiple_of(8);
    constructor_header_rest(0, u32::from(objs), size)
}

/// The second half of the header of an object of the constructor `i`.
pub(crate) fn header_of(i: &CtorInfo) -> u32 {
    let size = 8 + 8 * (i.size + i.usize) as usize + (i.ssize as usize).next_multiple_of(8);
    constructor_header_rest(i.cidx, i.size, size)
}

/// Tells `told`, the same at each call, from now on of the reads of each field of `reads` (one of the first
/// 16, of four shapes at most) of the objects with the header beside it ([`header`]). Whether all of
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
        assert!(shapes.iter().any(|s| set(s).is_ok()), "four shapes a field");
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

/// The fields object code tells of, each with a header of the objects whose read it tells ([`header`]).
static IN_OBJECTS: OnceLock<Vec<(u32, u32)>> = OnceLock::new();

/// spec 017 FR72: has the objects compiled from now on tell of the reads of `reads`, as [`watch`] has
/// just-in-time code: what every process that loads them watches from its start.
pub fn objects_tell(reads: &[(u32, u32)]) {
    let _ = IN_OBJECTS.set(reads.to_vec());
}

/// The headers object code tests before it reads field `i` of an object.
pub(crate) fn headers_in_objects(i: u32) -> impl Iterator<Item = u32> {
    let reads = IN_OBJECTS.get().into_iter().flatten();
    reads
        .filter(move |(field, _)| *field == i)
        .map(|&(_, header)| header)
}

/// spec 017 FR72: the symbol by which an object file, or a library, says that all code in it tells of the
/// reads of these fields; another name for other fields. None in a process that names no fields.
pub fn mark() -> Option<&'static str> {
    static MARK: OnceLock<Option<String>> = OnceLock::new();
    let named = MARK.get_or_init(|| {
        let mut fields = blake3::Hasher::new();
        for (field, header) in IN_OBJECTS.get()? {
            fields.update(&field.to_le_bytes());
            fields.update(&header.to_le_bytes());
        }
        let fields = fields.finalize().to_hex();
        Some(format!("slean_tells_{}", &fields[..16]))
    });
    named.as_deref()
}

/// [`tell`] for object code, which imports it weakly: a program without slean's interpreter has nothing to
/// be told.
///
/// # Safety
/// `o` is a live object with more than `i` object fields.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn slean_ir_field_read(o: Obj, i: u32) {
    tell(o, i);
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
        abi::lean_ctor_get(o, i as usize)
    }
}
