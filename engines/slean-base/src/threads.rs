//! spec 044 FR28: work spread over threads (an import's `finalizeImport` maps, a pack's section
//! hashes, its `.ilean` section), on threads kept for the rest of the process once it keeps them
//! ([`keep`]: a process running sessions, a lake worker, lake building modules in-process or the
//! session server, which import and write packs many times). Otherwise each call starts and ends
//! threads of its own, each paying a fresh allocator heap and its sweep, and a stack whose
//! unmapping interrupts every core the process runs on: right for a `lean` that imports once.

use std::sync::OnceLock;

/// The threads kept for the rest of the process ([`keep`]).
static KEPT: OnceLock<rayon::ThreadPool> = OnceLock::new();

/// Keeps threads for the work this process spreads ([`on_threads`]) for the rest of its life: one
/// per processor, up to 16 (more, idle between the short bursts of work they get, spin looking for
/// it: 192 of them cost a cold in-process build of Lean's library 5% more instructions than 16).
pub fn keep() {
    KEPT.get_or_init(|| {
        rayon::ThreadPoolBuilder::new()
            .num_threads(std::thread::available_parallelism().map_or(1, |n| n.get().min(16)))
            .thread_name(|i| format!("slean-kept-{i}"))
            .build()
            .expect("the kept threads")
    });
}

/// Whether this process keeps threads ([`keep`]).
pub fn kept() -> bool {
    KEPT.get().is_some()
}

/// `f(i)` for each `i` below `n`, each on a thread of its own: the kept ones ([`keep`]), else
/// threads started for this call; the results in order.
pub fn on_threads<R: Send>(n: usize, f: impl Fn(usize) -> R + Sync) -> Vec<R> {
    if let Some(pool) = KEPT.get() {
        let mut out: Vec<Option<R>> = (0..n).map(|_| None).collect();
        pool.scope(|s| {
            for (i, o) in out.iter_mut().enumerate() {
                let f = &f;
                s.spawn(move |_| *o = Some(f(i)));
            }
        });
        return out
            .into_iter()
            .map(|o| o.expect("a kept thread's part"))
            .collect();
    }
    std::thread::scope(|s| {
        let hs: Vec<_> = (0..n)
            .map(|i| {
                let f = &f;
                s.spawn(move || f(i))
            })
            .collect();
        hs.into_iter()
            .map(|h| h.join().expect("a thread's part"))
            .collect()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 044 FR28: the work spread over threads gives its results in order, on threads of its
    /// own, then, once the process keeps threads, on the kept ones (named `slean-kept-`), and no
    /// thread more.
    #[test]
    fn spread_work_runs_on_the_kept_threads() {
        let names = |n: usize| {
            on_threads(n, |i| {
                (
                    i * i,
                    std::thread::current().name().unwrap_or("").to_string(),
                )
            })
        };
        let before = names(8);
        assert_eq!(
            before.iter().map(|(v, _)| *v).collect::<Vec<_>>(),
            (0..8).map(|i| i * i).collect::<Vec<_>>()
        );
        assert!(before.iter().all(|(_, n)| !n.starts_with("slean-kept-")));
        keep();
        assert!(kept());
        let after = names(64);
        assert_eq!(
            after.iter().map(|(v, _)| *v).collect::<Vec<_>>(),
            (0..64).map(|i| i * i).collect::<Vec<_>>()
        );
        assert!(
            after.iter().all(|(_, n)| n.starts_with("slean-kept-")),
            "{after:?}"
        );
    }
}
