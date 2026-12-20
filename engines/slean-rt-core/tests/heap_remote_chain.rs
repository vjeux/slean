//! spec 010 FR56: blocks a thread frees into another thread's page wait in the freeing thread's
//! chain until it holds 64, a block of another page comes, or the thread collects, goes idle or
//! exits; the page is freed only once they are back.

use slean_rt_core::alloc::{
    HeapUse, RustAlloc, alloc_small, collect, flush_remote_frees, free_small, heap_stats,
};
use std::sync::mpsc::channel;

#[global_allocator]
static GLOBAL: RustAlloc = RustAlloc;

/// The calling thread's heap's census.
fn mine() -> HeapUse {
    heap_stats()
        .heaps
        .iter()
        .find(|h| h.mine)
        .map(|h| h.usage)
        .unwrap_or_default()
}

/// spec 010 FR56: a thread allocates 40 objects of 512 bytes (one page) and hands them to another,
/// which frees them all: they wait in its chain, so the owner's collection still counts them live;
/// once the freeing thread flushes its chain, the owner's collection frees them (and their page).
/// The same through the freeing thread's exit.
#[test]
fn remote_frees_wait_in_the_freeing_threads_chain_until_it_flushes() {
    for flush_by_exit in [false, true] {
        let (to_freer, freer_rx) = channel::<Vec<usize>>();
        let (to_owner, owner_rx) = channel::<()>();
        let (flush_tx, flush_rx) = channel::<()>();
        let (flushed_tx, flushed_rx) = channel::<()>();
        let (exit_tx, exit_rx) = channel::<()>();
        let mut freer = Some(std::thread::spawn(move || {
            // a heap of its own: its remote frees wait in a chain
            // SAFETY: a fresh object, freed once below.
            let own = unsafe { alloc_small(64) };
            let blocks = freer_rx.recv().unwrap();
            for p in &blocks {
                // SAFETY: the other thread's objects, each freed once.
                unsafe { free_small(*p as *mut _) };
            }
            to_owner.send(()).unwrap();
            flush_rx.recv().unwrap();
            if !flush_by_exit {
                flush_remote_frees();
                flushed_tx.send(()).unwrap();
                // alive (its chain empty) until the owner checked
                let _ = exit_rx.recv();
            }
            // SAFETY: as above.
            unsafe { free_small(own) };
        }));
        // SAFETY: fresh objects, handed to the other thread, which frees each once.
        let blocks: Vec<usize> = (0..40)
            .map(|_| unsafe { alloc_small(512) } as usize)
            .collect();
        collect();
        let before = mine().live;
        to_freer.send(blocks).unwrap();
        owner_rx.recv().unwrap();
        collect();
        let waiting = mine().live;
        assert!(
            waiting + 4096 >= before,
            "the freed objects wait in the other thread's chain: live {waiting} against {before}"
        );
        flush_tx.send(()).unwrap();
        if flush_by_exit {
            freer.take().unwrap().join().unwrap();
        } else {
            flushed_rx.recv().unwrap();
        }
        collect();
        let after = mine().live;
        assert!(
            after + 40 * 512 <= before + 4096,
            "once the chain is pushed, the owner's collection frees the objects: live {after} against {before}"
        );
        drop(exit_tx);
        if let Some(f) = freer {
            f.join().unwrap();
        }
    }
}
