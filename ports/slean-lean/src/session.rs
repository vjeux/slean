//! One elaboration session per thread (spec 006 FR13, DEC-9): the state a file's elaboration keeps
//! on its thread between calls, in one struct behind one thread-local. [`ElabSession::run`] runs
//! its closure as a session and resets that state when the closure returns or unwinds, so a
//! process that elaborates many files on one thread (`slean check`'s workers, a persistent worker
//! serving files one after another) starts each file clean, and gives back the memory the last
//! file's memos held.
//!
//! The session holds what is keyed by one file's terms, contexts or commands: the `whnf`/`isDefEq`
//! replay memos and their cost table, the `dite` and `evalNat` memos, auxiliary-definition answers,
//! the delaborator's memo, the linters' info-tree summary, the parser's last file map, the batch
//! info-tree elision flag, and the proof-term cache's per-thread counters. Its reset also releases
//! the thread's [`slean_rt::containers::id_memo`] memos (derived contexts, environment lookups and the
//! other identity memos), as a task manager worker going idle does (spec 010 FR24).
//!
//! Not in the session, and not reset: state scoped to a call in progress (the scoped closures'
//! slots and thread tag, the profile and `run_m` action stacks, nesting depths), which is empty or
//! back to its start between files and whose generations must keep counting; and process-wide
//! registries and stores (the frozen imports, the initializers' registrations), which outlive
//! every file by design. (The session starts over in the middle of a file, too, where a program frees a region: spec 003 FR17. So a count
//! that a call compares at its end isn't in it either.)

use slean_base::session_cache::Fresh as _;
use std::cell::RefCell;

/// The per-file state of one thread's elaboration (see the module documentation): each part is
/// the state of the module that owns it, which reads and writes it through a [`Field`].
#[derive(Default)]
pub struct ElabSession {
    pub(crate) whnf: crate::meta::whnf::Session,
    pub proof_cache: crate::elab::proof_cache::Session,
    pub(crate) info_summary: crate::elab::linter::info_summary::Session,
    pub(crate) delab_memo: crate::pp::delab_memo::Session,
    pub(crate) parser_extension: crate::parser::safe::extension::Session,
}

slean_base::session_cache! {
    /// A session cache as a whole: a free of a region starts all parts over, whoever adds one (spec 003 FR17).
    static SESSION: RefCell<ElabSession> = RefCell::default();
}

thread_local! {
    /// How many [`ElabSession::run`] calls are running on this thread: only the outermost resets.
    pub static DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// One part of this thread's session, read like the thread-local it replaces
/// (`FIELD.with(|x| …)`): a constant that names where the part lies in the session.
pub struct Field<T: 'static>(pub fn(&ElabSession) -> &T);

impl<T: 'static> Field<T> {
    /// `f` on this thread's part.
    #[inline]
    pub fn with<R>(&self, f: impl FnOnce(&T) -> R) -> R {
        SESSION.with_fresh(|s| f((self.0)(&s.borrow())))
    }
}

/// What the elaborator, the kernel's checks and the recordings keep of this thread for the extent of
/// calls, noted before an evaluation
/// (`slean_base::scoped`).
pub fn note() -> slean_base::scoped::PutBack {
    let depth = DEPTH.get();
    let all = [
        crate::compiler::lcnf::arena::note(),
        crate::compiler::lcnf::arena::steps::note(),
        crate::compiler::lcnf::casts::note(),
        crate::compiler::lcnf::copies::note(),
        crate::compiler::lcnf::lctx_store::note(),
        crate::compiler::lcnf::main_decls::note(),
        crate::elab::import::note(),
        crate::elab::proof_cache::note(),
        crate::elab::scoped::note(),
        crate::elab::term::term_elab_m::note(),
        crate::env::environment::note(),
        crate::env::fs_view::note(),
        crate::env::made_of::note(),
        crate::env::pack_read::note(),
        crate::grind::ematch_round::note(),
        crate::grind::handles::note(),
        crate::meta::arena::note(),
        crate::meta::arena::meta_tiers::note(),
        crate::meta::arena::simp_native::foreign::note(),
        crate::meta::imports::note(),
        crate::meta::realize::note(),
        crate::parser::safe::extension::note(),
        crate::parser::safe::lams::note(),
        crate::pp::delab_memo::note(),
        crate::server::server::completion::completion_collectors::note(),
        crate::simp::types::note(),
        crate::tactic::elab::tactic::simp::note(),
        slean_kernel_lean::ahead::note(),
        slean_kernel_lean::interrupt::note(),
        slean_kernel_lean::nbe_bridge::note(),
        slean_kernel_lean::stack::note(),
        slean_base::step::note(),
        slean_record::note(),
        slean_rt::containers::walked::note(),
        crate::grind::kept_start::note(),
        slean_rt::containers::asked::note(),
    ];
    slean_base::scoped::PutBack::all(all).then(move || {
        if DEPTH.replace(depth) != 0 && depth == 0 {
            reset();
        }
    })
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
}

/// spec 044 FR3: resets this thread's session and releases its identity memos, on a thread that
/// starts running another session's work (a task manager's worker).
pub fn reset_thread() {
    reset();
}

/// The kernel's: what its checks keep on this thread for the next one (spec 044 FR58), and an import that many files begin with (spec 014 FR118).
pub use slean_kernel_lean::nbe_bridge::{reads_once_for_all, release_thread_tables};

/// spec 044 FR47: what the kernel knows of the environments of sessions that have ended, once nobody else has these any more; and then their maps that nobody has read, or that are made by now.
pub fn let_go_of_the_ended() {
    slean_kernel_lean::nbe_bridge::let_go_of_the_ended();
    lean_obj::later::let_go();
}

/// Resets this thread's session and releases its identity memos.
fn reset() {
    SESSION.with(slean_base::session_cache::SessionCache::clear);
    slean_rt::containers::id_memo::release_thread_memos();
    crate::env::pack_read::release_open();
}
