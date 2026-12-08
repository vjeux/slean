//! Heartbeats (ELABORATOR.md §2, §3.3): Lean v4.36.0 counts one heartbeat per small-object
//! allocation. A replacement that elides an allocation Lean's code makes charges its heartbeat
//! here, so that counts at observation points (`checkSystem`, type class resolution's budget,
//! `IO.getNumHeartbeats`) stay Lean's.

/// Adds `n` heartbeats to the current thread's counter.
#[inline]
pub fn charge(n: u64) {
    if n > 0 {
        slean_leanobj::abi::add_heartbeats(n);
    }
}
