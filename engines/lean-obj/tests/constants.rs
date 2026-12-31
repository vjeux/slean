//! spec 002 FR5: a constant's C global, defined next to its `#[lean_export]` function and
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
    }
);
lean_obj::lean_export_entry!(
    ENTRY_B = ExportEntry {
        symbol: "slean_const_test_b",
        slot: &(),
        global: Some(&GLOBAL_B),
    }
);

/// spec 002 FR5: the module's initializer stores its constants, but the scheduled ones, which
/// its schedule stores at their place (a step calling the forcer); another module's are left
/// alone.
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
    (GLOBAL_B.force)();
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
    }
);

static READER_C: lean_obj::ffi::Global<lean_obj::Obj> = lean_obj::ffi::Global::new(|| {
    // SAFETY: the address of the test's own pointer-sized global ('static).
    unsafe { &*core::ptr::addr_of!(CONST_C) }
});

/// spec 002 FR5: a Rust reader that comes before the constant's module initializer forces it
/// through its registration (no start-up registration of forcers).
#[test]
fn a_reader_before_the_initializer_forces_the_constant() {
    let v = lean_obj::ffi::as_raw(READER_C.get()) as usize;
    assert_eq!(v, (5usize << 1) | 1);
}

/// spec 002 FR5: whoever finds a constant's value in its variable finds what that leads to as well, also while another thread sets it at that moment. (Nothing but the variable tells the one thread of the
/// other's value here.)
#[test]
fn who_finds_a_value_finds_what_it_leads_to() {
    use std::sync::Barrier;
    use std::sync::atomic::AtomicPtr;
    for n in 0..200usize {
        let variable: &AtomicPtr<lean_obj::ffi::lean_object> =
            Box::leak(Box::new(AtomicPtr::new(std::ptr::null_mut())));
        let begins = Barrier::new(2);
        std::thread::scope(|s| {
            s.spawn(|| {
                begins.wait();
                let value = Box::into_raw(Box::new([n, n + 1]));
                // SAFETY: a variable of an object's address, which only this writes.
                unsafe { lean_obj::ffi::sets(variable.as_ptr(), value.cast()) };
            });
            begins.wait();
            let value = loop {
                let value = variable.load(Ordering::Acquire);
                if !value.is_null() {
                    break value.cast::<[usize; 2]>();
                }
                std::hint::spin_loop();
            };
            // SAFETY: what the other thread has made, which stays.
            assert_eq!(unsafe { *value }, [n, n + 1]);
        });
    }
}

/// spec 002 FR5: a variable has the value that it was given, of each type that a constant has in C, and nothing beside it changes.
#[test]
fn a_variable_has_what_was_set() {
    fn of<T: lean_obj::ffi::InAVariable + PartialEq + std::fmt::Debug>(value: T, other: T) {
        let mut its = [other; 3];
        // SAFETY: the middle one of the three, which nobody else has.
        unsafe { lean_obj::ffi::sets(&raw mut its[1], value) };
        assert_eq!(its, [other, value, other]);
    }
    of(0xabu8, 0xff);
    of(0xabcdu16, 0xffff);
    of(0xdead_beefu32, 7);
    of(u64::MAX - 1, 7);
    of(usize::MAX - 1, 7);
    of(-0.5f32, 1.5);
    of(-0.25f64, 1.5);
    of(
        std::ptr::without_provenance_mut::<lean_obj::ffi::lean_object>(16),
        std::ptr::null_mut(),
    );
}
