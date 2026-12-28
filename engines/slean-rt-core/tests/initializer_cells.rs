//! spec 015 FR101: whose reference cells an initializer writes into, as an import asks before it runs the initializers of a
//! module that was built again.
//! (Not with `memcheck`, which holds freed blocks back.)
#![cfg(all(feature = "abi", not(feature = "memcheck")))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s), and slean-rt-std's C entries those call
use slean_init as _;
use slean_rt as _;

use slean_rt_core::init_watch::{
    Did, at_each_import, did, exempt, one_initializer, unwatched, watching_writes,
    written_by_others,
};
use slean_rt_core::lean::*;
use slean_rt_core::mutex::{lean_io_basemutex_lock, lean_io_basemutex_new};
use slean_rt_core::session::{Session, freeze, run_pristine_tracking};
use slean_rt_core::task::{
    lean_init_task_manager_using, lean_io_promise_new, lean_io_promise_resolve,
};

/// A new cell, by its address.
fn cell() -> usize {
    // SAFETY: a scalar in a fresh cell.
    (unsafe { lean_st_mk_ref(lean_box(0)) }) as usize
}

fn write(cell: usize) {
    // SAFETY: a live cell, which has a scalar.
    unsafe { lean_st_ref_put(cell as *mut lean_object, lean_box(1)) };
}

/// Runs `f` as an initializer of a module: what it gives, and what it did.
fn initializer<R>(f: impl FnOnce() -> R) -> (R, Did) {
    watching_writes(|| one_initializer(|| (f(), did())))
}

#[test]
fn an_initializer_is_told_of_who_wrote_into_its_cells() {
    // A cell that the first one makes for a moment, and the second one's at the same address: writes into that are writes
    // into the second one's.
    let (moment, first) = initializer(|| {
        let r = cell();
        write(r);
        r
    });
    // SAFETY: its last reference.
    unsafe { lean_dec(moment as *mut lean_object) };
    let (kept, second) = initializer(cell);
    assert_eq!(kept, moment, "the allocator gives the block just freed");
    let (_, third) = initializer(|| write(kept));
    assert_eq!(
        [first, second, third].map(|d| d.wrote),
        [false, false, true]
    );
    let told =
        |of: &[Did]| -> Vec<bool> { of.iter().map(|d| written_by_others(d.number)).collect() };
    assert_eq!(told(&[first, second, third]), [false, true, false]);

    // What slean puts there itself is nobody's write; and what runs at each import, as an extension's function, is no initializer: it's told that it wrote, and
    // the cell's isn't.
    let (_, its) = initializer(|| unwatched(|| write(kept)));
    assert!(!its.wrote);
    let (own, fourth) = initializer(cell);
    let (made, its) = at_each_import(|| {
        write(own);
        cell()
    });
    assert!(its.wrote);
    assert_eq!(told(&[fourth]), [false]);
    let (_, its) = at_each_import(|| write(cell()));
    assert!(!its.wrote);
    let _ = made;

    // A promise and a lock, as others change them.
    // SAFETY: called once; and a fresh promise and lock, kept for the process's life.
    let [promised, lock] = unsafe {
        lean_init_task_manager_using(2);
        let (promise, promised) = initializer(|| lean_io_promise_new());
        let (mutex, lock) = initializer(|| lean_io_basemutex_new());
        assert_eq!(told(&[promised, lock]), [false, false]);
        let (_, resolves) = initializer(|| lean_io_promise_resolve(lean_box(0), promise));
        let (_, takes) = initializer(|| lean_io_basemutex_lock(mutex));
        assert!(resolves.wrote && takes.wrote);
        [promised, lock]
    };
    assert_eq!(told(&[promised, lock]), [true, true]);

    // What a session's initializers write is the session's, into a cell that was there before it, too.
    let (outside, before) = initializer(cell);
    let one = Session::new();
    let made_there = one.run(|| {
        let (own, made) = initializer(cell);
        assert_eq!(told(&[second, before, made]), [true, false, false]);
        let (_, wrote) = initializer(|| [outside, own].map(write));
        assert!(wrote.wrote);
        assert_eq!(told(&[second, before, made]), [true, true, true]);
        made
    });
    let made_there = made_there.unwrap();
    assert_eq!(told(&[before, made_there]), [false, false]);
    Session::new()
        .run(|| assert_eq!(told(&[before, made_there]), [false, false]))
        .unwrap();

    // A registry, which a session has a cell of its own for: whoever writes into it registers something.
    let registry = run_pristine_tracking(|| {
        let registry = cell();
        assert_eq!(freeze(), 1);
        registry
    });
    exempt(registry);
    let registers = || {
        let (_, did) = initializer(|| write(registry));
        assert!(did.registered && !did.wrote);
    };
    registers();
    Session::new().run(registers).unwrap();
}
