//! Tests of the Lean objects slean-lake builds by hand: they read back through lean-types'
//! shape-checked views.

use lean_obj::Obj;
use lean_types::lean::util::trace::{TraceState, TraceStateApi as _};

// The C entries slean-lake's ports reach, defined by the crates the `slean` binary links
// (slean-init's `lean_io_eprintln` among them; see the dev-dependencies).
use slean_cadical as _;
use slean_image as _;
use slean_init as _;
use slean_ir_capi as _;

/// spec 016 FR2: the `TraceState` of the TOML loader's `Core.State` has Lean's layout (the
/// `traces` object, then the `tid` scalar), so its shape-checked view reads `tid` back as 0
/// (a hand-built two-object state read `tid` as 1).
#[test]
fn toml_core_state_trace_state_has_leans_layout() {
    let ts = TraceState::from_obj(slean_lake::toml::load::empty_trace_state(Obj::boxed(0)));
    assert_eq!(ts.tid(), 0);
}
