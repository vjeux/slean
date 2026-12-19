//! Unit tests for flat-arena `EGraphPool` / `Sym` pool safety across `on_session_switch` idle
//! releases and cross-thread token drops (`spec 027 FR26`, `spec 044 FR3`, `spec 010 FR24`).

/// spec 027 FR26, spec 044 FR3, spec 010 FR24: `egraph_store::release()` and `sym_store::release()`
/// must never drop pools holding live tokens during session switches / worker idle hooks, and
/// tokens dropped on another OS thread must reclaim their slots cleanly on the owning thread.
#[test]
fn egraph_and_sym_pools_survive_session_switch_idle_release() {
    slean_lean::grind::egraph_store::assert_pool_survives_idle_and_cross_thread_drop();
    slean_lean::sym::sym_store::assert_pools_survive_idle_and_cross_thread_drop();
}
