//! Tests of the Lean objects slean-lake builds by hand: they read back through lean-types'
//! shape-checked views.

use lean_obj::{Obj, Value};
use lean_types::lean::util::trace::{TraceState, TraceStateApi as _};

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt_core::lean::lean_object,
) -> *mut slean_rt_core::lean::lean_object {
    slean_rt_core::lean::lean_box(0)
}

/// spec 026 FR3: the `TraceState` of the TOML loader's `Core.State` has Lean's layout (the
/// `traces` object, then the `tid` scalar), so its shape-checked view reads `tid` back as 0
/// (a hand-built two-object state read `tid` as 1).
#[test]
fn toml_core_state_trace_state_has_leans_layout() {
    let ts = TraceState::from_obj(slean_lake::toml::load::empty_trace_state(Obj::boxed(0)));
    assert_eq!(ts.tid(), 0);
}
