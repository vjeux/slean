//! spec 016 FR22: a constant's C global, defined next to its `#[lean_export]` function and
//! registered in the binary's link section (`lean_obj::lean_export::GlobalPort`): stored by its
//! module's initializer, in its schedule's order for the scheduled ones, or forced by the first
//! Rust reader that comes before it.

use lean_obj::lean_export::{ExportEntry, GlobalPort, GlobalSlot};
use std::sync::atomic::{AtomicUsize, Ordering};

static mut CONST_A: usize = 0;
static mut CONST_B: usize = 0;
static FORCED_A: AtomicUsize = AtomicUsize::new(0);
static FORCED_B: AtomicUsize = AtomicUsize::new(0);

fn force_a() {
    FORCED_A.fetch_add(1, Ordering::SeqCst);
    // SAFETY: the test's own global, written by its forcer only.
    unsafe { CONST_A = 1 };
}

fn force_b() {
    FORCED_B.fetch_add(1, Ordering::SeqCst);
    // SAFETY: as `force_a`.
    unsafe { CONST_B = 2 };
}

static GLOBAL_A: GlobalPort = GlobalPort {
    symbol: "slean_const_test_a",
    module: "Test.Constants",
    slot: GlobalSlot(&raw const CONST_A as *const ()),
    force: force_a,
};
static GLOBAL_B: GlobalPort = GlobalPort {
    symbol: "slean_const_test_b",
    module: "Test.Constants",
    slot: GlobalSlot(&raw const CONST_B as *const ()),
    force: force_b,
};
lean_obj::lean_export_entry!(
    ENTRY_A = ExportEntry {
        symbol: "slean_const_test_a",
        slot: &(),
        global: Some(&GLOBAL_A),
        keep: &[],
    }
);
lean_obj::lean_export_entry!(
    ENTRY_B = ExportEntry {
        symbol: "slean_const_test_b",
        slot: &(),
        global: Some(&GLOBAL_B),
        keep: &[],
    }
);

/// spec 016 FR22: the module's initializer stores its constants, but the scheduled ones, which
/// its schedule stores at their place (`store_constant`); another module's are left alone.
#[test]
fn a_module_stores_its_constants_the_scheduled_ones_in_order() {
    lean_obj::lean_export::store_module_constants("Test.Other", &[]);
    assert_eq!(FORCED_A.load(Ordering::SeqCst), 0);
    lean_obj::lean_export::store_module_constants("Test.Constants", &["slean_const_test_b"]);
    assert_eq!(FORCED_A.load(Ordering::SeqCst), 1);
    assert_eq!(
        FORCED_B.load(Ordering::SeqCst),
        0,
        "scheduled: stored by its step"
    );
    lean_obj::lean_export::store_constant("slean_const_test_b");
    assert_eq!(FORCED_B.load(Ordering::SeqCst), 1);
    // SAFETY: the forcers ran on this thread.
    assert_eq!(unsafe { (CONST_A, CONST_B) }, (1, 2));
}

static mut CONST_C: *mut lean_obj::ffi::lean_object = std::ptr::null_mut();

fn force_c() {
    // SAFETY: the test's own global; a boxed scalar (`5`), persistent by nature.
    unsafe { CONST_C = ((5usize << 1) | 1) as *mut lean_obj::ffi::lean_object };
}

static GLOBAL_C: GlobalPort = GlobalPort {
    symbol: "slean_const_test_c",
    module: "Test.Unscheduled",
    slot: GlobalSlot(&raw const CONST_C as *const ()),
    force: force_c,
};
lean_obj::lean_export_entry!(
    ENTRY_C = ExportEntry {
        symbol: "slean_const_test_c",
        slot: &(),
        global: Some(&GLOBAL_C),
        keep: &[],
    }
);

static READER_C: lean_obj::ffi::Global<lean_obj::Obj> = lean_obj::ffi::Global::new(|| {
    // SAFETY: the address of the test's own pointer-sized global ('static).
    unsafe { &*core::ptr::addr_of!(CONST_C) }
});

/// spec 016 FR22: a Rust reader that comes before the constant's module initializer forces it
/// through its registration (no start-up registration of forcers).
#[test]
fn a_reader_before_the_initializer_forces_the_constant() {
    let v = lean_obj::ffi::as_raw(READER_C.get()) as usize;
    assert_eq!(v, (5usize << 1) | 1);
}
