//! spec 003 FR17: what a memo lets go of while another thread frees regions all the time. A binary of its own: how many were freed is the
//! process's.

use lean_obj::{LString, Obj, Value};
use slean_base::regions::{count_freed, is_read, reading};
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
