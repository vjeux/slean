//! What somebody asks for by itself, once an import is done: a constant by its name, an entry of a module's (spec 003 FR33, spec 010 FR64).
//!
//! Nobody may write into it once anybody else has it. An import closes the pages on which it made its objects ([`crate::alloc::close`]), and nothing more can be made there afterwards. Done for each
//! question, that left more memory unused at the pages' ends in a `lake build` than the objects took, and all of the process's threads waited for each closing. So who's asked for one thing makes it in
//! memory of his own, as any other object, and once it's whole it comes here ([`put`]): behind the one before, into memory that the process has twice ([`slean_os::twice`]). Its address is the one
//! where it's read, and there nobody can write, from the start on. So there's nothing to close. (Who stores it where other threads find it is on the list of makers until he has: [`crate::making`].)
//!
//! What's here stays as it is, unlike what an import makes and somebody fills later ([`crate::given`]). So a process that comes out of this one by a `fork` needs no copy: it has all that anybody knew
//! of, whole, in the same memory. What it makes itself lies elsewhere.

use crate::alloc::Pages;
use crate::given::{STRETCH, Taken};
use crate::lean::*;
use core::ptr::null_mut;
use slean_os::fork::Mark;
use slean_os::twice::{Twice, twice};
use std::sync::atomic::AtomicPtr;
use std::sync::atomic::Ordering::{Acquire, Release};

/// Memory for objects one behind the other. None ever goes.
struct Stretch {
    its: Twice,
    taken: Taken,
    /// The process whose it is.
    whose: Mark,
    /// The one that was there before it.
    before: Option<&'static Stretch>,
}

/// The last one, where the next objects go.
static LAST: AtomicPtr<Stretch> = AtomicPtr::new(null_mut());

/// This process's, the last one first. (Those of the process that it came out of are behind them.)
fn all() -> impl Iterator<Item = &'static Stretch> {
    // SAFETY: null, or a stretch that never goes ([`take`]).
    let last: Option<&'static Stretch> = unsafe { LAST.load(Acquire).as_ref() };
    std::iter::successors(last, |its| its.before).take_while(|its| its.whose.is_there())
}

/// `size` new bytes, a multiple of 8, both where they're read and where they're written: nobody else's. `None` where the system refuses that the process has memory twice.
fn take(size: usize) -> Option<Twice> {
    let of = |its: &'static Stretch| {
        let at = its.taken.next(size)?;
        Some(Twice {
            reads: its.its.reads + at,
            writes: its.its.writes + at,
        })
    };
    if let Some(its) = all().next().and_then(of) {
        return Some(its);
    }
    // (before the lock: on a Mac the first mark has the C library call a function at each `fork`, which waits for one that's under way, and that one waits for this lock)
    let whose = Mark::new()?;
    let _alone = crate::given::alone();
    // (another thread may have made one meanwhile)
    let before = all().next();
    if let Some(its) = before.and_then(of) {
        return Some(its);
    }
    let len = size.max(STRETCH).next_multiple_of(slean_os::page_size());
    let new = Stretch {
        whose,
        its: twice(len)?,
        taken: Taken::none_of(len),
        before,
    };
    let new: &'static Stretch = slean_base::mem::for_the_process(|| Box::leak(Box::new(new)));
    // (before anybody else can take of it)
    let its = of(new);
    LAST.store(core::ptr::from_ref(new).cast_mut(), Release);
    if let Some(full) = before {
        // SAFETY: whole pages of it. (The system counts them once from now on, not at both places. What another thread writes there still is written into the file.)
        unsafe { full.its.rests(0, full.taken.len()) };
    }
    its
}

/// How many bytes the objects have that this process has put here (spec 010 FR34).
pub(crate) fn bytes() -> usize {
    all().map(|its| its.taken.bytes()).sum()
}

/// Whether what the calling thread makes can come here: not in [`crate::alloc::persistent`], whose objects are closed at its end, and not where the system refuses the memory. (Who's asked for one
/// thing makes it in there then, as an import does.)
pub fn is_there() -> bool {
    !crate::alloc::is_persistent_here() && (all().next().is_some() || take(0).is_some())
}

/// The object `o` where nobody can write, with all that it has but what's never freed: that stays where it is, and nobody looks into it. (What's in it twice is there twice.)
///
/// # Safety
/// `o` is a number, or a live object that the caller gives up. A term that isn't there until somebody reads it (`slean_os::late`) may be in it: it isn't read here.
pub unsafe fn put(o: *mut lean_object) -> *mut lean_object {
    let goes = |o: *mut lean_object| {
        let is_none = lean_is_scalar(o) || slean_os::late::is_late(o.addr());
        // SAFETY: a live object: the function's contract, and what a live one has.
        !is_none && !unsafe { crate::object::is_kept(o) }
    };
    if !goes(o) {
        return o;
    }
    let mut first = o;
    // (each a place that has an object which is to go there, and gets the address where that is then)
    let mut places = vec![&raw mut first];
    // (pages of their own for those for which the system refuses the other)
    let mut own: Vec<Pages> = Vec::new();
    while let Some(place) = places.pop() {
        // SAFETY: as above. What's written is `first`, or memory that nobody else has.
        unsafe {
            let o = *place;
            let (size, its) = parts(o);
            let to = take(size.next_multiple_of(8)).unwrap_or_else(|| {
                let mut pages = Pages::new(size);
                let at = pages.take(size).addr();
                own.push(pages);
                Twice {
                    reads: at,
                    writes: at,
                }
            });
            *place = to.reads as *mut lean_object;
            let new = to.writes as *mut lean_object;
            core::ptr::copy_nonoverlapping(o.cast::<u8>(), new.cast(), size);
            (*new).m_rc = 0;
            let tag = lean_ptr_tag(new);
            match tag {
                // (what its maker had left room for isn't there any more)
                LeanArray => (*lean_to_array(new)).m_capacity = lean_array_size(new),
                LeanScalarArray => (*lean_to_sarray(new)).m_capacity = lean_sarray_size(new),
                LeanString => (*lean_to_string(new)).m_capacity = lean_string_size(new),
                LeanMPZ => {
                    let new = new.cast::<mpz_object>();
                    (*new).m_digits = (to.reads + size_of::<mpz_object>()) as *mut u64;
                    (*new).m_alloc = (*new).m_size.abs();
                }
                // (what's behind the value is about how it came to be)
                LeanTask => *(*lean_to_task(new)).m_imp.get_mut() = null_mut(),
                _ => {}
            }
            let its = its.step_by(8).map(|at| new.byte_add(at).cast());
            if lean_is_exclusive(o) && tag != LeanTask {
                // (its memory alone: the new one has what it had)
                lean_free_object(o);
            } else {
                let its = its.clone().map(|its: *mut *mut lean_object| *its);
                its.filter(|its| goes(*its)).for_each(|its| lean_inc(its));
                lean_dec(o);
            }
            // (the first one is the next, so what one has stands behind it)
            places.extend(its.rev().filter(|its| goes(**its)));
        }
    }
    own.into_iter().for_each(Pages::close);
    first
}

/// How many bytes the object `o` has, without what its maker had left room for, and which of them say what it has.
///
/// # Safety
/// `o` is a live object.
unsafe fn parts(o: *mut lean_object) -> (usize, core::ops::Range<usize>) {
    let from = |place: *const u8, n: usize| {
        let first = place.addr() - o.addr();
        first..first + 8 * n
    };
    // SAFETY: the caller's: its tag picks its layout.
    unsafe {
        let (value, size) = match lean_ptr_tag(o) {
            LeanArray => {
                let its = from(lean_array_cptr(o).cast(), lean_array_size(o));
                return (lean_array_data_byte_size(o), its);
            }
            LeanScalarArray => return (lean_sarray_data_byte_size(o), 0..0),
            LeanString => return (lean_string_data_byte_size(o), 0..0),
            LeanMPZ => return (size_of::<mpz_object>() + 8 * mpz_limbs(o).len(), 0..0),
            LeanThunk => (&(*lean_to_thunk(o)).m_value, size_of::<lean_thunk_object>()),
            // (one that ran says of itself that it has no bytes: `task::set_task_header`)
            LeanTask => (&(*lean_to_task(o)).m_value, size_of::<lean_task_object>()),
            tag => {
                assert!(
                    tag <= LeanMaxCtorTag,
                    "an object that changes (its tag is {tag}) is about to be made read-only (spec 003 FR33)"
                );
                let its = from(lean_ctor_obj_cptr(o).cast(), lean_ctor_num_objs(o) as usize);
                return (usize::from((*o).m_cs_sz), its);
            }
        };
        assert!(
            !value.load(Acquire).is_null(),
            "a value that isn't there yet is about to be made read-only (spec 003 FR33)"
        );
        let its = from(core::ptr::from_ref(value).cast(), 1);
        (size, its)
    }
}
