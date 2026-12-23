//! Tests of `slean_rt::containers::regions`: what caches keep is forgotten, never released, once
//! a region was freed since it was kept (spec 003 FR17).

use lean_obj::{LString, Obj, Value};
use slean_rt::containers::id_memo::{IdMemo, id_memoized};
use slean_rt::containers::regions::{Kept, note_freed};
use std::cell::RefCell;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt_core::lean::lean_object,
) -> *mut slean_rt_core::lean::lean_object {
    slean_rt_core::lean::lean_box(0)
}

static FINALIZED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// A value counting its drops (its external object's finalizations).
struct Counted;

impl lean_obj::external::ExternalValue for Counted {}

impl Drop for Counted {
    fn drop(&mut self) {
        FINALIZED.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    }
}

thread_local! {
    static MEMO: RefCell<IdMemo<Obj>> = const { RefCell::new(IdMemo::new()) };
    static SLOT: RefCell<Kept<Obj>> = const { RefCell::new(Kept::empty()) };
}

/// spec 003 FR17: a `Kept` value and an identity memo's way are released as usual while no region
/// was freed, and forgotten (their objects' counts left untouched) once one was since they were
/// kept: when dropped, replaced, taken, or at their thread's exit. The thread that frees a region
/// releases its memos first. One test, as the count of regions freed is the whole process's.
#[test]
fn kept_objects_are_forgotten_once_regions_are_freed() {
    let obj = LString::new("kept").into_obj();
    let base = obj.rc();

    // released while no region was freed
    drop(Kept::new(obj.clone()));
    assert_eq!(obj.rc(), base);
    let mut k = Kept::new(obj.clone());
    drop(k.replace(obj.clone()));
    assert_eq!(obj.rc(), base + 1);
    drop(k.take());
    assert_eq!(obj.rc(), base);

    // forgotten once a region was freed since
    let k = Kept::new(obj.clone());
    note_freed();
    drop(k);
    assert_eq!(obj.rc(), base + 1, "dropped after a free: forgotten");
    let mut k = Kept::new(obj.clone());
    note_freed();
    assert!(k.get().is_none(), "a stale value reads as nothing");
    assert_eq!(obj.rc(), base + 2);
    drop(k.replace(obj.clone()));
    drop(k);
    assert_eq!(obj.rc(), base + 2, "kept after the free: released");

    // at a thread's exit: an external object whose finalizer counts its releases
    let finalized = || FINALIZED.load(std::sync::atomic::Ordering::SeqCst);
    std::thread::spawn(|| {
        let o = lean_obj::external::ExternalClass::<Counted>::of().wrap(Counted);
        SLOT.with(|s| drop(s.borrow_mut().replace(o)));
    })
    .join()
    .unwrap();
    assert_eq!(finalized(), 1, "released at the thread's exit");
    std::thread::spawn(|| {
        let o = lean_obj::external::ExternalClass::<Counted>::of().wrap(Counted);
        SLOT.with(|s| drop(s.borrow_mut().replace(o)));
        note_freed();
    })
    .join()
    .unwrap();
    assert_eq!(finalized(), 1, "forgotten at the thread's exit");

    // an identity memo's way filled before another thread's free is forgotten when the memo moves
    // on; the thread's own free releases it
    let (map1, map2, map3, key) = (
        LString::new("map1").into_obj(),
        LString::new("map2").into_obj(),
        LString::new("map3").into_obj(),
        LString::new("key").into_obj(),
    );
    let _ = id_memoized(&MEMO, &map1, &key, || obj.clone());
    assert_eq!((obj.rc(), map1.rc()), (base + 3, 2));
    note_freed();
    assert_eq!((obj.rc(), map1.rc()), (base + 2, 1), "released");
    let _ = id_memoized(&MEMO, &map1, &key, || obj.clone());
    let _ = id_memoized(&MEMO, &map2, &key, || obj.clone());
    assert_eq!(obj.rc(), base + 4);
    let (rc1, rc_key) = (map1.rc(), key.rc());
    std::thread::spawn(note_freed).join().unwrap();
    // map3 takes the way of map1 (used least recently), filled before the free
    let _ = id_memoized(&MEMO, &map3, &key, || Obj::boxed(0));
    assert_eq!(map1.rc(), rc1, "the stale way's map is forgotten");
    assert_eq!(obj.rc(), base + 4, "the stale way's values are forgotten");
    assert_eq!(key.rc(), rc_key + 1, "the new entry holds the key");
}
