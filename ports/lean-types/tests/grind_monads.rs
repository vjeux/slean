//! grind's monad handles (spec 023 FR58): the trailing arguments a compiled `SymM`, `GrindM` or
//! `GoalM` function takes, in Lean's unfolding order.

use lean_obj::monad::MonadHandle;
use lean_types::monad::{GoalM, GrindM, MetaM, SymM};
// The runtime's big-number C entries, which lean-obj's `Nat` calls, linked into the test binary.
use slean_rt_full as _;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

/// spec 023 FR58: `SymM` adds the sym context and state cell to `MetaM`'s four; `GrindM` the
/// methods, the grind context and state cell; `GoalM` the goal cell.
#[test]
fn grind_monads_take_the_compiled_arguments() {
    assert_eq!(<MetaM<'static> as MonadHandle>::ARGS, 4);
    assert_eq!(<SymM<'static> as MonadHandle>::ARGS, 6);
    assert_eq!(<GrindM<'static> as MonadHandle>::ARGS, 9);
    assert_eq!(<GoalM<'static> as MonadHandle>::ARGS, 10);
}
