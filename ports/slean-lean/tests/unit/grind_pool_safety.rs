//! Managed external store cross-thread and session-switch safety tests
//! (`spec 003 FR22`, `spec 027 FR26`, `spec 044 FR3`, `spec 010 FR24`).

/// spec 027 FR26, spec 044 FR3, spec 010 FR24: `EGraphSlot`, `AlphaShareSlot`, and `SymCacheSlot`
/// live directly inside `ManagedClass` externals (zero TLS pools), survive `run_idle_hooks`, and
/// drop cleanly across threads.
#[test]
fn egraph_and_sym_pools_survive_session_switch_idle_release() {
    slean_lean::grind::egraph_store::assert_managed_egraph_marks_mt_and_cows_across_threads();
    slean_lean::sym::sym_store::assert_managed_sym_stores_mark_mt_and_cow_across_threads();
}

/// spec 003 FR22: `EGraphSlot`, `AlphaShareSlot`, and `SymCacheSlot` expose every owned Lean `Obj`
/// through `ManagedValue::visit_objs` so `lean_mark_mt` marks the entire reachable graph before
/// crossing threads and `make_mut` COW-clones MT externals into fresh ST externals.
#[test]
fn egraph_and_sym_managed_externals_mark_mt_and_cow_across_threads() {
    slean_lean::grind::egraph_store::assert_managed_egraph_marks_mt_and_cows_across_threads();
    slean_lean::sym::sym_store::assert_managed_sym_stores_mark_mt_and_cow_across_threads();
}
