//! spec 003 FR17: what a memo lets go of while another thread frees regions all the time, and what a cache of the process has once one was freed. A
//! binary of its own: how many were freed is the process's.

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::Name;
use slean_base::regions::{count_freed, is_read, reading};
use slean_rt::containers::const_trie::LookupCache;
use slean_rt::containers::id_memo::{IdMemo, id_memoized};
use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt_core::lean::lean_object,
) -> *mut slean_rt_core::lean::lean_object {
    slean_rt_core::lean::lean_box(0)
}

thread_local! {
    static MEMO: RefCell<IdMemo<Obj>> = const { RefCell::new(IdMemo::new()) };
}

/// How many of [`Lies`] died where no free would have waited for that.
static UNHELD: AtomicUsize = AtomicUsize::new(0);

/// An object that lies in a region, say: whoever lets go of the last reference to it reads its count there.
struct Lies;

impl lean_obj::external::ExternalValue for Lies {}

impl Drop for Lies {
    fn drop(&mut self) {
        if !is_read() {
            UNHELD.fetch_add(1, SeqCst);
        }
    }
}

/// spec 003 FR17: what a memo puts out for something else goes while a free would wait for that, at whatever moment of the lookup another thread
/// frees a region. (Red first: where the way was gone by then, the map that had been put out of it was dropped as any value.)
#[test]
fn a_memo_lets_go_of_what_it_puts_out_while_a_free_waits() {
    let class = lean_obj::external::ExternalClass::<Lies>::of();
    let over = AtomicBool::new(false);
    slean_base::sync::scope(|s| {
        s.spawn(|| {
            while !over.load(SeqCst) {
                count_freed();
            }
        });
        let key = LString::new("key").into_obj();
        for _ in 0..1_000_000 {
            let (map, v) = (class.wrap(Lies), class.wrap(Lies));
            id_memoized(&MEMO, &map, &key, || v.clone());
            // (these are this test's)
            reading(|| drop((map, v)));
        }
        over.store(true, SeqCst);
    });
    assert_eq!(UNHELD.load(SeqCst), 0, "dropped as any value");
}

/// spec 003 FR17: Lean 4.37's cache of lookups in the imports, one of an import's own and the process's: once a region was freed it answers with nothing that it
/// was told before, and lets go of the names it had without a look at them, for they may lie there. (Red first, both.)
#[test]
fn a_cache_of_lookups_forgets_what_it_had_once_a_region_was_freed() {
    // `ImportedConsts` over the tree of one module, at place 3, that has one constant, `n`
    let name = |s: &str, hash| {
        let of = Obj::new_ctor(1, [Obj::boxed(0), LString::new(s).into_obj()], 8);
        of.u64(0, hash).finish()
    };
    let leaf = Obj::new_ctor(0, [name("n", 7), Obj::boxed(5)], 0).finish();
    let children = LArray::from_vec(vec![leaf]).into_obj();
    let root = Obj::new_ctor(1, [Obj::boxed(0), children], 0).finish();
    let module = Obj::new_ctor(0, [Obj::boxed(3), root], 0).finish();
    let consts = Obj::new_ctor(0, [Obj::boxed(0), module], 0).finish();
    let asks = |cache: &LookupCache, asked: &Obj| {
        let found = cache.find_entry(&consts, Name::cast_ref(asked));
        assert_eq!(cache.find_mod_idx(&consts, Name::cast_ref(asked)), 4);
        found
    };
    let owned = Obj::new_ctor(1, [LookupCache::new_object()], 0).finish();
    for cache in [LookupCache::of_option(&owned), LookupCache::global()] {
        let asked = name("n", 7);
        let first = asks(cache, &asked);
        let held = asked.rc();
        count_freed();
        let second = asks(cache, &name("n", 7));
        assert!(!first.ptr_eq(&second), "an answer from before the free");
        assert_eq!(
            asked.rc(),
            held,
            "a name from before the free was let go of"
        );
    }
    let asked = name("n", 7);
    asks(LookupCache::of_option(&owned), &asked);
    let held = asked.rc();
    count_freed();
    drop(owned);
    assert_eq!(
        asked.rc(),
        held,
        "a name from before the free was let go of"
    );
}
