//! One elaboration session per thread (spec 006 FR13, DEC-9): the state a file's elaboration keeps
//! on its thread between calls, in one struct behind one thread-local. [`ElabSession::run`] runs
//! its closure as a session and resets that state when the closure returns or unwinds, so a
//! process that elaborates many files on one thread (verify-batch's workers, a persistent worker
//! serving files one after another) starts each file clean, and gives back the memory the last
//! file's memos held.
//!
//! The session holds what is keyed by one file's terms, contexts or commands: the `whnf`/`isDefEq`
//! replay memos and their cost table, the `dite` and `evalNat` memos, auxiliary-definition answers,
//! the delaborator's memo, the linters' info-tree summary, the parser's last file map, the batch
//! info-tree elision flag, and the proof-term cache's per-thread counters. Its reset also releases
//! the thread's [`lean_containers::id_memo`] memos (derived contexts, environment lookups and the
//! other identity memos), as a task manager worker going idle does (spec 010 FR24).
//!
//! Not in the session, and not reset: state scoped to a call in progress (the scoped closures'
//! slots and thread tag, the profile and `run_m` action stacks, nesting depths), which is empty or
//! back to its start between files and whose generations must keep counting; and process-wide
//! registries and stores (the frozen imports, the initializers' registrations), which outlive
//! every file by design.

use std::cell::RefCell;

/// The per-file state of one thread's elaboration (see the module documentation): each part is
/// the state of the module that owns it, which reads and writes it through a [`Field`].
#[derive(Default)]
pub struct ElabSession {
    pub(crate) whnf_memo: crate::meta::whnf_memo::Session,
    pub(crate) whnf: crate::meta::whnf::Session,
    pub(crate) offset: crate::meta::offset::Session,
    pub(crate) proof_cache: crate::elab::proof_cache::Session,
    pub(crate) info_tree_batch: crate::elab::info_tree::batch::Session,
    pub(crate) info_summary: crate::elab::linter::info_summary::Session,
    pub(crate) delab_memo: crate::pp::delab_memo::Session,
    pub(crate) parser_extension: crate::parser::safe::extension::Session,
}

thread_local! {
    static SESSION: ElabSession = ElabSession::default();
    /// How many [`ElabSession::run`] calls are running on this thread: only the outermost resets.
    static DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// One part of this thread's session, read like the thread-local it replaces
/// (`FIELD.with(|x| …)`): a constant that names where the part lies in the session.
pub(crate) struct Field<T: 'static>(pub(crate) fn(&ElabSession) -> &T);

impl<T: 'static> Field<T> {
    /// `f` on this thread's part.
    #[inline]
    pub(crate) fn with<R>(&self, f: impl FnOnce(&T) -> R) -> R {
        SESSION.with(|s| f((self.0)(s)))
    }
}

impl ElabSession {
    /// Runs `f` as this thread's session: the session's state is reset before `f` runs and after it
    /// returns or unwinds. A nested call runs `f` in the enclosing session.
    pub fn run<R>(f: impl FnOnce() -> R) -> R {
        struct End;
        impl Drop for End {
            fn drop(&mut self) {
                if DEPTH.with(|d| {
                    d.set(d.get() - 1);
                    d.get() == 0
                }) {
                    reset();
                }
            }
        }
        if DEPTH.with(|d| {
            d.set(d.get() + 1);
            d.get() == 1
        }) {
            reset();
        }
        let _end = End;
        f()
    }

    fn reset(&self) {
        self.whnf_memo.reset();
        self.whnf.reset();
        self.offset.reset();
        self.proof_cache.reset();
        self.info_tree_batch.reset();
        self.info_summary.reset();
        self.delab_memo.reset();
        self.parser_extension.reset();
    }
}

/// Resets this thread's session and releases its identity memos.
fn reset() {
    SESSION.with(ElabSession::reset);
    lean_containers::id_memo::release_thread_memos();
}

/// Replaces a cell's value with its default (the part's reset).
pub(crate) fn clear<T: Default>(c: &RefCell<T>) {
    drop(c.replace(T::default()));
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 006 FR13: a session's state is reset when the outermost `run` begins and ends, and a
    /// nested `run` keeps the enclosing session's.
    #[test]
    fn sessions_start_and_end_clean() {
        const HITS: Field<std::cell::Cell<u64>> = Field(|s| &s.proof_cache.hits);
        HITS.with(|h| h.set(5));
        ElabSession::run(|| {
            assert_eq!(HITS.with(|h| h.get()), 0, "a session starts clean");
            HITS.with(|h| h.set(7));
            ElabSession::run(|| assert_eq!(HITS.with(|h| h.get()), 7, "nested: the same session"));
            assert_eq!(HITS.with(|h| h.get()), 7);
        });
        assert_eq!(HITS.with(|h| h.get()), 0, "and ends clean");
        let r = std::panic::catch_unwind(|| {
            ElabSession::run(|| {
                HITS.with(|h| h.set(9));
                panic!("unwinding");
            })
        });
        assert!(r.is_err());
        assert_eq!(
            HITS.with(|h| h.get()),
            0,
            "an unwinding session ends clean too"
        );
        assert_eq!(DEPTH.with(|d| d.get()), 0);
    }
}
