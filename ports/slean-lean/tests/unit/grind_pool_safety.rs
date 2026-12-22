//! `grind`'s store of a goal across threads and between sessions (spec 003 FR22, FR27, spec 044 FR3,
//! spec 010 FR24).

/// spec 003 FR22, spec 027 FR26, spec 044 FR3, spec 010 FR24: the store lives in its goal and in no pool
/// of the thread's; it shows every object it holds (`ManagedValue::visit_objs`), so that a goal given to
/// another thread is marked whole and copied on its first change there, and an idle worker's hooks leave
/// it alone.
#[test]
fn a_goals_store_crosses_threads_and_survives_an_idle_worker() {
    slean_lean::grind::egraph_store::assert_managed_egraph_marks_mt_and_cows_across_threads();
}

/// spec 003 FR27: the goal's fields are where the store fills them.
#[test]
fn a_goals_fields_are_at_the_indices_the_store_uses() {
    slean_lean::grind::goal_types::assert_field_indices();
}
