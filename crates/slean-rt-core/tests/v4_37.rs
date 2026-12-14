//! v4.37's runtime behavior that tests can check from outside (spec 036 FR3).

use slean_rt_core::lean::{
    LEAN_MAX_SMALL_NAT, LEAN_VERSION_MINOR, lean_box, lean_is_exclusive_obj,
};

/// spec 036 FR3: from v4.37 a scalar is exclusive (`isExclusiveUnsafe` on a small `Nat`, a
/// constructor without fields or `()`, #15677); before, Lean read the reference count of what is no
/// object, so nothing is asked of a scalar there.
#[test]
fn scalars_are_exclusive_from_v4_37() {
    if LEAN_VERSION_MINOR >= 37 {
        for n in [0, 1, 42, LEAN_MAX_SMALL_NAT] {
            // SAFETY: a boxed scalar, which the v4.37 check never dereferences.
            assert_eq!(unsafe { lean_is_exclusive_obj(lean_box(n)) }, 1);
        }
    }
}
