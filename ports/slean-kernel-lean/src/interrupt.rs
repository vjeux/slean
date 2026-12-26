//! Resource checks of the C++ kernel (`runtime/interrupt.cpp`, `runtime/stackinfo.cpp` of Lean
//! v4.36.0): the kernel's deterministic heartbeat counter (one tick per `check_system` call
//! that checks interruption), the recursion-depth limit, cancellation, and stack space.
//!
//! The C++ counters are thread-locals of Lean's runtime; the kernel is their only user, so
//! this port keeps its own. Lean's task manager resets the heartbeat counter whenever a task
//! starts running on a thread (`run_task`, inline `(sync := true)` tasks included) and when a
//! worker finishes one. With lean-patches/0060, the runtime's `reset_heartbeat` calls
//! [`reset_heartbeat`] (registered with `slean_rt::init::set_kernel_reset_hook` at start-up), so
//! this counter is reset at exactly the same points.
//! Without it (a stock Lean build), the counter is reset instead when a checking entry point's
//! cancellation token differs from the previous one on the same thread: `addDecl` gives each
//! asynchronous check (its own task) a fresh token, so the counts match there, but not after
//! a synchronous task ran between two checks that share a token.

use lean_obj::Obj;
use slean_base::sync::OnceLock;
use slean_kernel::Limit;
use slean_kernel::nbe::SUCCESSOR_STACK;
use std::cell::{Cell, RefCell};

thread_local! {
    static HEARTBEAT: Cell<usize> = const { Cell::new(0) };
    static MAX_HEARTBEAT: Cell<usize> = const { Cell::new(0) };
    static REC_DEPTH: Cell<usize> = const { Cell::new(0) };
    static MAX_REC_DEPTH: Cell<usize> = const { Cell::new(0) };
    static CANCEL_TK: RefCell<Option<Obj>> = const { RefCell::new(None) };
    /// [`give_up`]
    static GIVES_UP: Cell<bool> = const { Cell::new(false) };
    /// The cancellation token of the last checking entry on this thread (one reference held),
    /// without lean-patches/0060.
    static LAST_TK: RefCell<Option<Obj>> = const { RefCell::new(None) };
}

/// `g_kernel_rec_depth_factor`.
const KERNEL_REC_DEPTH_FACTOR: usize = 16;

/// Whether the runtime resets the counter with its own ([`reset_heartbeat`], registered with
/// `slean_rt::init::set_kernel_reset_hook` at start-up: lean-patches/0060's contract, whose
/// marker is `slean_kernel_reset_heartbeat_hook`).
fn runtime_resets() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| lean_obj::dynsym::dlsym_addr(c"slean_kernel_reset_heartbeat_hook") != 0)
}

/// `reset_heartbeat`.
pub(crate) fn reset_heartbeat() {
    HEARTBEAT.with(|h| h.set(0));
}

/// A token's identity: its address (0 for none).
fn token_addr(tk: Option<&Obj>) -> usize {
    tk.map_or(0, Obj::addr)
}

/// The ticks counted on this thread since the last reset.
pub(crate) fn ticks() -> usize {
    HEARTBEAT.with(|h| h.get())
}

/// Sets this thread's tick count: to where the scope of a check made on another thread stands
/// ([`Scope::enter`]), or back to where it was before a check that is to count nothing.
pub(crate) fn set_ticks(n: usize) {
    HEARTBEAT.with(|h| h.set(n));
}

/// The recursion depth past which the current scope's checks raise `deepRecursion`
/// (`maxRecDepth` times the kernel's factor), if the scope bounds it.
pub(crate) fn rec_depth_budget() -> Option<usize> {
    rec_depth_limit(MAX_REC_DEPTH.with(|m| m.get()))
}

/// The recursion depth past which `maxRecDepth` = `max` raises `deepRecursion`, `max` times the
/// kernel's factor, and none for 0 (wrapping on overflow, as Lean v4.36.0's does).
fn rec_depth_limit(max: usize) -> Option<usize> {
    (max > 0).then(|| max.wrapping_mul(KERNEL_REC_DEPTH_FACTOR))
}

/// The current scope's heartbeat limit (`maxHeartbeats` as the kernel gets it), if it sets one.
pub(crate) fn heartbeat_budget() -> Option<usize> {
    let max = MAX_HEARTBEAT.with(|m| m.get());
    (max > 0).then_some(max)
}

/// The counted steps between two polls of a check in a process with a memory limit: Lean asks for the
/// memory at one call of `check_system` in 200 (`check_memory`).
const MEMORY_EVERY: u32 = 200;

/// What a small declaration makes of those calls, about: its check never polls.
const SMALL: u32 = 16;

/// Whether this thread's check gives up from now on: it's made ahead of its turn, and can't be made yet ([`crate::ahead`]).
pub(crate) fn give_up(is_so: bool) {
    GIVES_UP.with(|g| g.set(is_so));
}

/// The limits that the current scope was given: heartbeats, and the recursion depth.
pub(crate) fn given() -> [usize; 2] {
    [&MAX_HEARTBEAT, &MAX_REC_DEPTH].map(|m| m.with(|m| m.get()))
}

/// Why the check running now stops, if it does (`check_system`), after `calls` more of Lean's calls.
fn stop_after(calls: u32) -> Option<Limit> {
    use slean_rt::wanted::{Stop, should_stop};
    if GIVES_UP.with(|g| g.get()) || crate::ahead::is_left() {
        return Some(Limit::Cancelled);
    }
    crate::ahead::goes_on();
    let stop = CANCEL_TK.with(|token| should_stop(token.borrow().as_ref(), calls))?;
    Some(match stop {
        Stop::OutOfMemory => Limit::Memory,
        Stop::Cancelled => Limit::Cancelled,
    })
}

/// [`stop_after`] as a check starts.
pub(crate) fn stop_at_start() -> Option<Limit> {
    stop_after(SMALL)
}

/// What bounds the check about to start: the scope's heartbeats, counted in slean-kernel's steps, and
/// what `check_system` asks.
pub(crate) fn limits() -> slean_kernel::nbe::Limits<'static> {
    let unlimited = slean_kernel::nbe::Limits::default();
    slean_kernel::nbe::Limits {
        steps: heartbeat_budget().map(|h| h as u64),
        stop: Some(&|| stop_after(MEMORY_EVERY)),
        poll_every: match slean_rt::init::memory_limit() {
            Some(_) => MEMORY_EVERY,
            None => unlimited.poll_every,
        },
        rec_depth: rec_depth_budget(),
        // (By the stack that Lean's threads are given, which says how far Lean's kernel gets, and not by what this one has
        // left: the same whichever thread the check is made on, spec 014 FR94.)
        successors: (slean_rt::init::thread_stack_size() / SUCCESSOR_STACK)
            .max(unlimited.successors),
    }
}

/// `scope_max_heartbeat`, `scope_max_rec_depth` and `scope_cancel_tk` together, as the
/// kernel entry points set them up.
pub(crate) struct Scopes {
    max_heartbeat: usize,
    max_rec_depth: usize,
    rec_depth: usize,
    cancel_tk: Option<Obj>,
}

impl Scopes {
    /// Sets the limits and the cancellation token for the scope's duration.
    pub(crate) fn new(
        max_heartbeat: usize,
        max_rec_depth: usize,
        cancel_tk: Option<&Obj>,
    ) -> Scopes {
        if !runtime_resets() {
            LAST_TK.with(|last| {
                if token_addr(last.borrow().as_ref()) != token_addr(cancel_tk) {
                    reset_heartbeat();
                    // Keep the token alive so that its address is not reused by a new one.
                    last.replace(cancel_tk.cloned());
                }
            });
        }
        Scopes {
            max_heartbeat: MAX_HEARTBEAT.with(|m| m.replace(max_heartbeat)),
            max_rec_depth: MAX_REC_DEPTH.with(|m| m.replace(max_rec_depth)),
            rec_depth: REC_DEPTH.with(|d| d.replace(0)),
            cancel_tk: CANCEL_TK.with(|c| c.replace(cancel_tk.cloned())),
        }
    }
}

/// This thread's kernel scope: its limits, cancellation token and tick count, for a check that
/// runs on another thread in its place ([`Scope::enter`]).
pub(crate) struct Scope {
    max_heartbeat: usize,
    max_rec_depth: usize,
    cancel_tk: Option<lean_obj::Shared<Obj>>,
    ticks: usize,
}

impl Scope {
    /// The scope of this thread's current check.
    pub(crate) fn current() -> Scope {
        Scope {
            max_heartbeat: MAX_HEARTBEAT.with(|m| m.get()),
            max_rec_depth: MAX_REC_DEPTH.with(|m| m.get()),
            cancel_tk: CANCEL_TK.with(|c| {
                c.borrow()
                    .as_ref()
                    .map(|t| lean_obj::Shared::new(t.clone()))
            }),
            ticks: ticks(),
        }
    }

    /// Enters the scope on this thread, its tick count included, for the life of the [`Scopes`].
    pub(crate) fn enter(&self) -> Scopes {
        let s = Scopes::new(
            self.max_heartbeat,
            self.max_rec_depth,
            self.cancel_tk.as_ref().map(|t| t.get()),
        );
        set_ticks(self.ticks);
        s
    }
}

slean_base::noted! {
    /// The limits of the kernel's check on this thread, noted before an evaluation (`slean_base::scoped`).
    pub fn note {
        cancel: copied(CANCEL_TK),
        depth: cell(REC_DEPTH),
        gives_up: cell(GIVES_UP),
        max_depth: cell(MAX_REC_DEPTH),
        max_heartbeat: cell(MAX_HEARTBEAT),
    }
}

impl Drop for Scopes {
    fn drop(&mut self) {
        let tk = self.cancel_tk.take();
        CANCEL_TK.with(|c| c.replace(tk));
        REC_DEPTH.with(|d| d.set(self.rec_depth));
        MAX_REC_DEPTH.with(|m| m.set(self.max_rec_depth));
        MAX_HEARTBEAT.with(|m| m.set(self.max_heartbeat));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 044 FR9: the kernel stops for a session whose client is gone, as it does for a token.
    #[test]
    fn a_check_stops_with_its_session() {
        let (gone, stays) = (
            slean_rt::session::Session::new(),
            slean_rt::session::Session::new(),
        );
        gone.interrupt();
        assert_eq!(gone.run(stop_at_start).ok(), Some(Some(Limit::Cancelled)));
        assert_eq!(stays.run(stop_at_start).ok(), Some(None));
    }

    /// spec 014 FR40: the tick counter restarts at zero whenever Lean's runtime resets its own
    /// (the lean-patches/0060 hook, called where the task manager starts a task), so a check that
    /// follows a synchronous task counts from zero, as the C++ kernel does.
    #[test]
    fn runtime_reset_restarts_the_tick_count() {
        set_ticks(5);
        assert_eq!(ticks(), 5);
        slean_rt::init::set_kernel_reset_hook(reset_heartbeat);
        slean_rt::init::reset_heartbeat();
        assert_eq!(ticks(), 0);
    }
}

#[cfg(test)]
mod rec_depth_tests {
    /// spec 036 FR2: the kernel's recursion limit is `maxRecDepth × 16`. From v4.37 a
    /// `maxRecDepth` whose scaled limit overflows is no limit (lean4#15973), where v4.36's product
    /// wraps around (Lean's tests/elab/kernelMaxRecDepth.lean).
    #[test]
    fn rec_depth_limit_follows_the_version() {
        assert_eq!(super::rec_depth_limit(0), None);
        assert_eq!(super::rec_depth_limit(256), Some(16 * 256));
        // The smallest `maxRecDepth` whose scaled limit overflows: v4.36's product wraps to 0.
        let huge = usize::MAX / 16 + 1;
        assert_eq!(super::rec_depth_limit(huge), Some(0));
    }
}
