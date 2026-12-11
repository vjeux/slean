//! Check mode's state cells (spec 016 FR5): placeholders that compiled callers pass for state
//! slots the callee does not use, and restored cells that are owned slots.

use slean_leanobj::crosscheck_m::{compare, monadic_cells};
use slean_rt::lean::*;

unsafe extern "C" {
    fn lean_st_mk_ref(v: *mut lean_object) -> *mut lean_object;
}

/// Defined by Lean's `Init`, which these tests do not link; slean-rt's references to it are never
/// reached here.
#[unsafe(no_mangle)]
extern "C-unwind" fn lean_io_eprintln(_: *mut lean_object) -> *mut lean_object {
    panic!("lean_io_eprintln is defined by Lean's Init, not linked into these tests")
}

/// Defined by Lean's compiled code; `monadic_cells` reads it only for an error result, which
/// these tests' runs never return.
#[unsafe(no_mangle)]
static mut l_Lean_interruptExceptionId: *mut lean_object = std::ptr::null_mut();

/// A state `{ n : Nat }` (a 1-field constructor).
unsafe fn state(n: usize) -> *mut lean_object {
    unsafe {
        let s = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(s, 0, lean_box(n));
        s
    }
}

/// `modify fun s => { n := s.n + 1 }; return s.n` on the cell `r` (borrowed), as an `EStateM`
/// result.
unsafe fn step(r: *mut lean_object) -> *mut lean_object {
    unsafe {
        let s = lean_st_ref_get(r);
        let n = lean_unbox(lean_ctor_get(s, 0));
        lean_dec(s);
        lean_dec(lean_st_ref_put(r, state(n + 1)));
        let res = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(res, 0, lean_box(n));
        res
    }
}

/// spec 016 FR5: a compiled caller passes a placeholder for a state slot the callee does not use
/// (`box(0)`, a small unboxed value such as 2, or a static object); check mode neither reads,
/// snapshots, compares nor restores it.
#[test]
fn placeholder_cells_are_skipped() {
    unsafe {
        let r = lean_st_mk_ref(state(5));
        let c = compare(
            &[lean_box(0), 2usize as *mut lean_object, r],
            &[8usize as *mut lean_object],
            || step(r),
            || step(r),
        );
        assert!(c.mismatches.is_empty(), "{:?}", c.mismatches);
        assert_eq!(lean_unbox(lean_ctor_get(c.result, 0)), 5);
        lean_dec(c.result);
        lean_dec(r);
    }
}

/// spec 016 FR5: a restored cell that is an owned slot (an `@[export]` entry compiled under
/// `compiler.ignoreBorrowAnnotation`) is consumed exactly once by the checked call, ends as
/// Lean's run left it, and stays live until that final state is stored back (a placeholder in a
/// restored slot is skipped too).
#[test]
fn owned_restored_cells_end_with_leans_state() {
    // SAFETY: set before the first `port::checked` call of this test binary.
    unsafe { std::env::set_var("SLEAN_RUST_CHECK", "Test.Cells") };
    // Check mode compares calls once a command has begun (spec 002 FR13).
    slean_record::note_command_begin();
    unsafe {
        let r = lean_st_mk_ref(state(5));
        // The test's own reference, to inspect the cell afterwards.
        lean_inc(r);
        let res = monadic_cells(
            "Test.Cells",
            "f",
            &[],
            &[r, lean_box(0)],
            &[r],
            || {
                // The port consumes its reference to the owned cell.
                let res = step(r);
                lean_dec(r);
                res
            },
            || {
                // So does Lean's original, after two steps.
                lean_dec(step(r));
                let res = step(r);
                lean_dec(r);
                res
            },
        );
        assert_eq!(lean_unbox(lean_ctor_get(res, 0)), 6);
        lean_dec(res);
        // Exactly the caller's reference was consumed: the test's is the only one left.
        assert!(lean_is_exclusive(r));
        let s = lean_st_ref_get(r);
        assert_eq!(lean_unbox(lean_ctor_get(s, 0)), 7);
        lean_dec(s);
        lean_dec(r);
    }
}
