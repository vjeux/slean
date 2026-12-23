//! spec 044 FR9: whether what the calling thread works on is to stop now. Everything that goes on for long asks
//! [`should_stop`]: Lean's `Core.checkSystem`, `Meta`'s engine at its steps, the kernel, a search for a proof. There
//! were four such questions, each with reasons of its own: the kernel went on for a session whose client was gone, and
//! so did what asks through `Core.checkSystem`.

use lean_obj::Obj;
use std::cell::Cell;

lean_obj::import! {
    fn lean_st_ref_get(r: &Obj) -> Obj = "lean_st_ref_get";
}

/// Why it stops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    /// Nobody waits for it any more: its cancellation token was set, or its session's client is gone.
    Cancelled,
    /// The process holds as much memory as `lean -M` lets it.
    OutOfMemory,
}

/// Whether the thread's work is to stop now, and why. `token`: the `IO.CancelToken` it was given, if any.
/// `calls`: for how many of Lean's calls of `check_memory` this one stands ([`slean_rt_core::init::check_memory`]), 0
/// where Lean doesn't look at the memory.
pub fn should_stop(token: Option<&Obj>, calls: u32) -> Option<Stop> {
    if slean_rt_core::init::check_memory(calls) {
        return Some(Stop::OutOfMemory);
    }
    let cancelled = slean_rt_core::session::interrupted() || token.is_some_and(is_set);
    cancelled.then_some(Stop::Cancelled)
}

/// `IO.CancelToken.isSet`: the flag of the token, which is `{ promise, setRef : IO.Ref Bool }`. Whether its work is still
/// wanted is no state of a file's, which a command that asks would depend on (spec 043 FR19).
pub fn is_set(token: &Obj) -> bool {
    let flag = token.ctor().expect("a cancellation token").field(1);
    slean_rt_core::task_reads::by_ports(|| lean_st_ref_get(flag)).unbox() == Some(1)
}

/// The steps of something that asks at its first one and then once in a while: reading a token reads a cell that all
/// threads of a file share, which costs more than such a step. (Lean's own `whnf` and `isDefEq` ask at each of theirs.)
pub struct Steps(Cell<u32>);

/// How many steps pass between two questions.
const STEPS: u32 = 4096;

impl Steps {
    pub const fn new() -> Steps {
        Steps(Cell::new(0))
    }

    /// [`should_stop`] at this step, if it is one that asks.
    #[inline]
    pub fn should_stop(&self, token: Option<&Obj>) -> Option<Stop> {
        let n = self.0.get();
        self.0.set((n + 1) % STEPS);
        match n {
            0 => should_stop(token, 0),
            _ => None,
        }
    }
}

impl Default for Steps {
    fn default() -> Steps {
        Steps::new()
    }
}
