//! spec 017 FR72: a cell that does not hold yet what Lean code should find in it holds it before compiled
//! code reads or writes it; slean's own code finds it as it is. Its own process: who settles a cell is
//! the process's.
#![cfg(feature = "abi")]

use slean_rt_core::cell_reads::{Keeper, is_unsettled, settled, unsettled};
use slean_rt_core::lean::*;
use slean_rt_core::object::{cell_get, cell_put};
use std::sync::atomic::{AtomicUsize, Ordering};

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

static SETTLED: AtomicUsize = AtomicUsize::new(0);

/// Puts 7 in the cell.
fn settle(by: Keeper, r: b_lean_obj_arg) {
    assert_eq!(by, Keeper::RealizedValues);
    SETTLED.fetch_add(1, Ordering::SeqCst);
    // SAFETY: the live cell compiled code reads or writes.
    unsafe {
        cell_put(r, lean_box(7));
        settled(r, by);
    }
}

#[test]
fn a_cell_is_settled_before_compiled_code_reads_it() {
    // SAFETY: live cells throughout, whose values are scalars.
    unsafe {
        let accesses: [unsafe fn(*mut lean_object) -> usize; 5] = [
            |r| lean_unbox(lean_st_ref_get(r)),
            |r| lean_unbox(lean_st_ref_swap(r, lean_box(8))),
            |r| {
                let v = lean_st_ref_take(r);
                lean_st_ref_put(r, v);
                lean_unbox(v)
            },
            |r| {
                lean_st_ref_put(r, lean_box(7));
                lean_unbox(cell_get(r))
            },
            |r| {
                lean_st_ref_set(r, lean_box(7));
                lean_unbox(cell_get(r))
            },
        ];
        for persistent in [false, true] {
            for access in accesses {
                let r = lean_st_mk_ref(lean_box(1));
                if persistent {
                    lean_mark_persistent(r);
                }
                unsettled(r, Keeper::RealizedValues, settle);
                assert_eq!(
                    lean_unbox(cell_get(r)),
                    1,
                    "slean's own code finds it as it is"
                );
                SETTLED.store(0, Ordering::SeqCst);
                assert!(is_unsettled(r, Keeper::RealizedValues));
                assert!(!is_unsettled(r, Keeper::BuiltinEntries));
                assert_eq!(access(r), 7);
                assert!(!is_unsettled(r, Keeper::RealizedValues));
                // Once: the next accesses find a cell like any other.
                lean_st_ref_get(r);
                assert_eq!(SETTLED.load(Ordering::SeqCst), 1);
            }
        }
        let other = lean_st_mk_ref(lean_box(1));
        assert_eq!(lean_unbox(lean_st_ref_get(other)), 1);
        assert_eq!(SETTLED.load(Ordering::SeqCst), 1);
    }
}
