//! Heartbeats (ELABORATOR.md §2, §3.3): Lean v4.36.0 counts one heartbeat per small-object
//! allocation, and `Lean.Meta` runs under heartbeat budgets, so a port's count must be Lean's.
//! A port that elides an allocation Lean's code makes (an `EStateM` result it keeps in a Rust
//! value, say) charges its heartbeat here; one that allocates where Lean reuses a cell refunds
//! it.

use slean_leanobj::abi::{heartbeats, set_heartbeats};

/// Adds `n` heartbeats to the current thread's counter.
#[inline]
pub fn charge(n: u64) {
    if n > 0 {
        slean_leanobj::abi::add_heartbeats(n);
    }
}

/// Removes `n` heartbeats from the current thread's counter.
#[inline]
pub fn refund(n: u64) {
    if n > 0 {
        set_heartbeats(heartbeats() - n);
    }
}
