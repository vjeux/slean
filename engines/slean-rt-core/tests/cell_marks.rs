//! spec 003 FR27, spec 017 FR72, spec 044 FR2: one byte of a reference cell's header holds each mark the
//! runtime puts on it: that it is a global cell, that a keeper has yet to put in it what Lean code should
//! find, and in whose form a state in it is. None is mistaken for another. Its own process: who settles a
//! cell, and how a state passes from form to form, is the process's.
#![cfg(feature = "abi")]

use slean_rt_core::cell_reads::{Keeper, is_unsettled, settled, unsettled};
use slean_rt_core::lean::*;
use slean_rt_core::object::{cell_get, cell_put, lean_mark_mt, lean_mark_persistent};
use slean_rt_core::states;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

/// Puts 7 in the cell.
fn settle(by: Keeper, r: b_lean_obj_arg) {
    // SAFETY: the live cell compiled code reads or writes.
    unsafe {
        cell_put(r, lean_box(7));
        settled(r, by);
    }
}

#[test]
fn a_cell_s_marks_are_told_apart() {
    const KEEPERS: [Keeper; 2] = [Keeper::BuiltinEntries, Keeper::RealizedValues];
    // A number in slean's form is 10 more than Lean code left it, one in Lean's 100 more than slean did.
    let form = states::Form {
        fill: |v| lean_box(lean_unbox(v) + 100),
        take_up: |v| lean_box(lean_unbox(v) + 10),
    };
    let kinds = 1..=states::KINDS as u8;
    kinds.clone().for_each(|kind| states::register(kind, form));
    // SAFETY: live cells throughout, whose values are scalars.
    unsafe {
        let shares: [unsafe fn(*mut lean_object); 3] =
            [|_| (), |r| lean_mark_mt(r), |r| lean_mark_persistent(r)];
        for by in KEEPERS {
            for share in shares {
                let r = lean_st_mk_ref(lean_box(1));
                unsettled(r, by, settle);
                share(r);
                assert_eq!(lean_unbox(cell_get(r)), 1, "{by:?}: no state to fill");
                assert!(is_unsettled(r, by), "{by:?}");
                assert_eq!(lean_unbox(lean_st_ref_get(r)), 7, "{by:?}: settled");
            }
        }
        for kind in kinds {
            let r = lean_st_mk_ref(lean_box(1));
            states::own(r, kind);
            assert_eq!(lean_unbox(cell_get(r)), 11, "{kind}: taken up");
            assert!(!KEEPERS.iter().any(|&by| is_unsettled(r, by)), "{kind}");
            assert_eq!(lean_unbox(lean_st_ref_get(r)), 111, "{kind}: filled");
            states::own(r, kind);
            lean_mark_mt(r);
            assert_eq!(lean_unbox(cell_get(r)), 221, "{kind}: filled when shared");
        }
    }
}
