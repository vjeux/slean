//! Resource checks of the C++ kernel (`runtime/interrupt.cpp`, `runtime/stackinfo.cpp` of Lean
//! v4.36.0): the kernel's deterministic heartbeat counter (one tick per `check_system` call
//! that checks interruption), the recursion-depth limit, cancellation, and stack space.
//!
//! The C++ counters are thread-locals of Lean's runtime; the kernel is their only user, so
//! this port keeps its own. Lean's task manager resets the heartbeat counter whenever a task
//! starts running on a thread (`run_task`, inline `(sync := true)` tasks included) and when a
//! worker finishes one. With lean-patches/0060, the runtime's `reset_heartbeat` calls
//! [`slean_kernel_reset_heartbeat`], so this counter is reset at exactly the same points.
//! Without it (a stock Lean build), the counter is reset instead when a checking entry point's
//! cancellation token differs from the previous one on the same thread: `addDecl` gives each
//! asynchronous check (its own task) a fresh token, so the counts match there, but not after
//! a synchronous task ran between two checks that share a token.

use crate::exception::{KernelError, R};
use crate::obj::{Obj, ObjExt as _};
use std::cell::{Cell, RefCell};
use std::sync::OnceLock;

thread_local! {
    static HEARTBEAT: Cell<usize> = const { Cell::new(0) };
    static MAX_HEARTBEAT: Cell<usize> = const { Cell::new(0) };
    static REC_DEPTH: Cell<usize> = const { Cell::new(0) };
    static MAX_REC_DEPTH: Cell<usize> = const { Cell::new(0) };
    static CANCEL_TK: RefCell<Option<Obj>> = const { RefCell::new(None) };
    /// The cancellation token of the last checking entry on this thread (one reference held),
    /// without lean-patches/0060.
    static LAST_TK: RefCell<Option<Obj>> = const { RefCell::new(None) };
    static STACK_THRESHOLD: Cell<usize> = const { Cell::new(0) };
}

/// `g_kernel_rec_depth_factor`.
const KERNEL_REC_DEPTH_FACTOR: usize = 16;
/// Stack kept free below the stack-space check (C++ `LEAN_STACK_BUFFER_SPACE`).
const STACK_BUFFER_SPACE: usize = 128 * 1024;

/// Called by Lean's runtime each time it resets its own kernel heartbeat counter on this
/// thread (lean-patches/0060).
#[unsafe(no_mangle)]
pub extern "C" fn slean_kernel_reset_heartbeat() {
    reset_heartbeat();
}

/// Whether the runtime calls [`slean_kernel_reset_heartbeat`] (lean-patches/0060 exports the
/// marker `slean_kernel_reset_heartbeat_hook`).
fn runtime_resets() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| lean_obj::dynsym::dlsym_addr(c"slean_kernel_reset_heartbeat_hook") != 0)
}

/// `reset_heartbeat`.
pub fn reset_heartbeat() {
    HEARTBEAT.with(|h| h.set(0));
}

/// A token's identity: its address (0 for none).
fn token_addr(tk: Option<&Obj>) -> usize {
    tk.map_or(0, Obj::addr)
}

/// The heartbeat count a checking entry point with `cancel_tk` starts from (see the module
/// documentation), without entering it.
pub fn entry_heartbeat(cancel_tk: Option<&Obj>) -> usize {
    if runtime_resets()
        || LAST_TK.with(|l| token_addr(l.borrow().as_ref())) == token_addr(cancel_tk)
    {
        HEARTBEAT.with(|h| h.get())
    } else {
        0
    }
}

/// `check_heartbeat`.
fn check_heartbeat() -> R<()> {
    let hb = HEARTBEAT.with(|h| {
        let v = h.get() + 1;
        h.set(v);
        v
    });
    let max = MAX_HEARTBEAT.with(|m| m.get());
    if max > 0 && hb > max {
        return Err(Box::new(KernelError::DeterministicTimeout));
    }
    let handoff = HANDOFF_AT.with(|h| h.get());
    if handoff > 0 && hb > handoff {
        return Err(Box::new(KernelError::Handoff));
    }
    Ok(())
}

thread_local! {
    /// spec 014 FR15: the tick past which the reference kernel hands its check off
    /// ([`with_handoff`]); 0: never.
    static HANDOFF_AT: Cell<usize> = const { Cell::new(0) };
}

/// Restores the handoff tick a [`with_handoff`] replaced, panics included.
struct HandoffScope(usize);

impl Drop for HandoffScope {
    fn drop(&mut self) {
        HANDOFF_AT.with(|h| h.set(self.0));
    }
}

/// spec 014 FR15: runs `f`, a reference kernel check on this thread, stopping it with
/// [`KernelError::Handoff`] once it has ticked `budget` more times (one tick per `check_system`
/// call that checks interruption, the deterministic heartbeat count): the caller then hands the
/// check to the fast kernel. Within the budget, `f` runs as it would without one.
pub fn with_handoff<T>(budget: usize, f: impl FnOnce() -> R<T>) -> R<T> {
    let at = ticks().saturating_add(budget).max(1);
    let _scope = HandoffScope(HANDOFF_AT.with(|h| h.replace(at)));
    f()
}

fn cancel_tk_is_set(tk: &Obj) -> bool {
    // `IO.CancelToken` is `{ promise, setRef : IO.Ref Bool }`: the flag read through the borrowed
    // reference (no reference count taken on the token's shared ref).
    lean_st_ref_get(tk.field(1)).unbox() != Some(0)
}

lean_obj::import! {
    fn lean_st_ref_get(r: &Obj) -> Obj = "lean_st_ref_get";
}

/// Whether the cancellation token `tk` (an `IO.CancelToken` object, or none) is set.
pub fn token_is_set(tk: Option<&Obj>) -> bool {
    tk.is_some_and(cancel_tk_is_set)
}

/// `check_interrupted`.
fn check_interrupted() -> R<()> {
    if cancel_requested() {
        return Err(Box::new(KernelError::Interrupted));
    }
    Ok(())
}

fn stack_pointer() -> usize {
    let marker = 0u8;
    std::hint::black_box(&marker) as *const u8 as usize
}

fn stack_threshold() -> usize {
    STACK_THRESHOLD.with(|t| {
        if t.get() == 0 {
            // `save_stack_info`: the thread's stack bounds.
            #[cfg_attr(target_vendor = "apple", allow(unused_assignments))]
            let mut low = 0usize;
            // SAFETY: queries of the calling thread's own attributes, into locals.
            unsafe {
                #[cfg(not(target_vendor = "apple"))]
                {
                    let mut attr: libc::pthread_attr_t = std::mem::zeroed();
                    if libc::pthread_getattr_np(libc::pthread_self(), &mut attr) == 0 {
                        let mut addr: *mut libc::c_void = std::ptr::null_mut();
                        let mut size: libc::size_t = 0;
                        if libc::pthread_attr_getstack(&attr, &mut addr, &mut size) == 0 {
                            low = addr as usize + STACK_BUFFER_SPACE;
                        }
                        libc::pthread_attr_destroy(&mut attr);
                    }
                }
                // Darwin (spec 035 FR7), as Lean's stackinfo.cpp: the stack's top and size.
                #[cfg(target_vendor = "apple")]
                {
                    let top = libc::pthread_get_stackaddr_np(libc::pthread_self()) as usize;
                    let size = libc::pthread_get_stacksize_np(libc::pthread_self());
                    low = top.saturating_sub(size) + STACK_BUFFER_SPACE;
                }
            }
            t.set(low.max(1));
        }
        t.get()
    })
}

/// `check_stack`.
fn check_stack() -> R<()> {
    if stack_pointer() < stack_threshold() {
        return Err(Box::new(KernelError::DeepRecursion));
    }
    Ok(())
}

/// The stack left above this thread's stack-check threshold: how deep a check starting here may
/// go before `check_stack` raises `deepRecursion`.
pub fn stack_available() -> usize {
    stack_pointer().saturating_sub(stack_threshold())
}

/// Raises this thread's stack-check threshold by `bytes`, so its checks raise `deepRecursion`
/// that much earlier (spec 013 FR9: a speculation worker, whose accepted checks must also fit
/// in the stack of the thread that uses them).
pub fn set_stack_handicap(bytes: usize) {
    let t = stack_threshold();
    STACK_THRESHOLD.with(|s| s.set(t.saturating_add(bytes)));
}

/// The ticks counted on this thread since the last reset.
pub fn ticks() -> usize {
    HEARTBEAT.with(|h| h.get())
}

/// Sets this thread's tick count, to where a check that a speculation stands in for would have
/// left it (spec 013 FR9).
pub fn set_ticks(n: usize) {
    HEARTBEAT.with(|h| h.set(n));
}

/// The recursion depth past which the current scope's checks raise `deepRecursion`
/// (`maxRecDepth` times the kernel's factor), if the scope bounds it.
pub fn rec_depth_budget() -> Option<usize> {
    let max = MAX_REC_DEPTH.with(|m| m.get());
    (max > 0).then(|| max.saturating_mul(KERNEL_REC_DEPTH_FACTOR))
}

/// The current scope's heartbeat limit (`maxHeartbeats` as the kernel gets it), if it sets one.
pub fn heartbeat_budget() -> Option<usize> {
    let max = MAX_HEARTBEAT.with(|m| m.get());
    (max > 0).then_some(max)
}

/// Whether the cancellation token of the current entry point's scope is set.
pub fn cancel_requested() -> bool {
    CANCEL_TK.with(|c| c.borrow().as_ref().is_some_and(cancel_tk_is_set))
}

/// `check_system(component, do_check_interrupted)`. The memory limit (`-M`) is not
/// checked: it is unset by default.
pub fn check_system(_component: &str, do_check_interrupted: bool) -> R<()> {
    check_stack()?;
    if do_check_interrupted {
        check_interrupted()?;
        check_heartbeat()?;
    }
    Ok(())
}

/// `check_system("level constraints")` in `is_equivalent`: stack only. A stack overflow there
/// is reported by the next checked call.
pub fn check_system_level() {}

/// `scope_rec_depth`.
pub struct RecDepthGuard(());

impl RecDepthGuard {
    pub fn new() -> R<RecDepthGuard> {
        let d = REC_DEPTH.with(|d| {
            let v = d.get() + 1;
            d.set(v);
            v
        });
        let max = MAX_REC_DEPTH.with(|m| m.get());
        if max > 0 && d > max * KERNEL_REC_DEPTH_FACTOR {
            REC_DEPTH.with(|d| d.set(d.get() - 1));
            return Err(Box::new(KernelError::DeepRecursion));
        }
        Ok(RecDepthGuard(()))
    }
}

impl Drop for RecDepthGuard {
    fn drop(&mut self) {
        REC_DEPTH.with(|d| d.set(d.get() - 1));
    }
}

/// `scope_max_heartbeat`, `scope_max_rec_depth` and `scope_cancel_tk` together, as the
/// kernel entry points set them up.
pub struct Scopes {
    max_heartbeat: usize,
    max_rec_depth: usize,
    rec_depth: usize,
    cancel_tk: Option<Obj>,
}

impl Scopes {
    /// Sets the limits and the cancellation token for the scope's duration.
    pub fn new(max_heartbeat: usize, max_rec_depth: usize, cancel_tk: Option<&Obj>) -> Scopes {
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
    use slean_rt::lean::lean_object;

    /// Defined by Lean's `Init`, which unit tests do not link; slean-rt's references to it are
    /// never reached here.
    #[unsafe(no_mangle)]
    extern "C-unwind" fn lean_io_eprintln(_: *mut lean_object) -> *mut lean_object {
        panic!("lean_io_eprintln is defined by Lean's Init, not linked into unit tests")
    }

    fn ticks() -> usize {
        HEARTBEAT.with(|h| h.get())
    }

    /// spec 013 FR5: the tick counter restarts at zero whenever Lean's runtime resets its own
    /// (the lean-patches/0060 hook, called where the task manager starts a task), so a check that
    /// follows a synchronous task counts from zero, as the C++ kernel does.
    #[test]
    fn runtime_reset_restarts_the_tick_count() {
        MAX_HEARTBEAT.with(|m| m.set(0));
        reset_heartbeat();
        for _ in 0..5 {
            assert!(check_heartbeat().is_ok());
        }
        assert_eq!(ticks(), 5);
        slean_kernel_reset_heartbeat();
        assert_eq!(ticks(), 0);
    }

    /// spec 013 FR2: the deterministic timeout fires on the first tick past the limit, counted
    /// from the last reset, and never without a limit.
    #[test]
    fn timeout_fires_on_the_first_tick_past_the_limit() {
        reset_heartbeat();
        MAX_HEARTBEAT.with(|m| m.set(3));
        for _ in 0..3 {
            assert!(check_heartbeat().is_ok());
        }
        let timed_out = match check_heartbeat() {
            Err(e) => matches!(*e, KernelError::DeterministicTimeout),
            Ok(()) => false,
        };
        assert!(timed_out);
        MAX_HEARTBEAT.with(|m| m.set(0));
        reset_heartbeat();
        for _ in 0..10 {
            assert!(check_heartbeat().is_ok());
        }
        reset_heartbeat();
    }

    /// spec 014 FR15: a check run with a handoff budget stops on the first tick past it, counted
    /// from where it starts, with [`KernelError::Handoff`]; within it, and after it returns, the
    /// ticks run as without one.
    #[test]
    fn a_handoff_stops_a_check_past_its_budget() {
        MAX_HEARTBEAT.with(|m| m.set(0));
        reset_heartbeat();
        assert!(check_heartbeat().is_ok());
        let r = with_handoff(4, || {
            for _ in 0..4 {
                check_heartbeat()?;
            }
            Ok(ticks())
        });
        assert_eq!(r.ok(), Some(5));
        let r = with_handoff(4, || {
            for _ in 0..100 {
                check_heartbeat()?;
            }
            Ok(())
        });
        assert!(matches!(r, Err(e) if matches!(*e, KernelError::Handoff)));
        assert_eq!(ticks(), 10);
        for _ in 0..100 {
            assert!(check_heartbeat().is_ok());
        }
        reset_heartbeat();
    }
}
