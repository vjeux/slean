//! Tests of the identity memo (`lean_containers::id_memo`) on slean-rt alone.

use lean_containers::id_memo::{IdMemo, id_memoized, id_memoized_read};
use lean_obj::Obj;
use std::cell::RefCell;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

thread_local! {
    static MEMO: RefCell<IdMemo<Obj>> = const { RefCell::new(IdMemo::new()) };
}

/// A memoized read: the lookup runs on a miss only, the read sees the held value, and a read
/// that looks up through the same memo bypasses it instead of failing on its borrow.
#[test]
fn memoized_reads_hit_and_reentrant_reads_bypass_the_memo() {
    let (map, key) = (Obj::boxed(1), Obj::boxed(2));
    let unbox = |v: &Obj| v.unbox();
    assert_eq!(
        id_memoized_read(&MEMO, &map, &key, || Obj::boxed(7), unbox),
        Some(7)
    );
    let hit = id_memoized_read(&MEMO, &map, &key, || panic!("a hit runs no lookup"), unbox);
    assert_eq!(hit, Some(7));
    let nested = id_memoized_read(
        &MEMO,
        &map,
        &key,
        || panic!("a hit"),
        |_| id_memoized_read(&MEMO, &map, &Obj::boxed(40), || Obj::boxed(9), unbox),
    );
    assert_eq!(nested, Some(9));
    // The bypassed lookup was not memoized: it runs again. (Keys 2 and 40 use different slots:
    // a slot holds one key.)
    let again = id_memoized_read(&MEMO, &map, &Obj::boxed(40), || Obj::boxed(11), unbox);
    assert_eq!(again, Some(11));
    assert_eq!(
        id_memoized(&MEMO, &map, &key, || panic!("a hit")).unbox(),
        Some(7)
    );
    // Another map version answers for itself.
    let other = id_memoized(&MEMO, &Obj::boxed(5), &key, || Obj::boxed(13));
    assert_eq!(other.unbox(), Some(13));
}
