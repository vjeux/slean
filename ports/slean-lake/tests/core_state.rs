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

/// spec 016 FR2: the `Core.Context` the TOML loader runs under takes the structure's own defaults
/// (Lean/CoreM.lean), as stock's `{fileName, fileMap}` does: `maxRecDepth` 1000, not the
/// `maxRecDepth` option's default, and no inherited trace options, not the classes registered at
/// startup.
#[test]
fn toml_core_context_takes_the_structures_defaults() {
    use lean_obj::{LString, Value as _};
    use lean_types::lean::core_m::{ColdApi as _, Context, ContextApi as _};
    use slean_rt::containers::hash_set::HashSetExt as _;
    let ctx = Context::from_obj(slean_lake::toml::load::core_context(
        LString::new("lakefile.toml").into_obj(),
        LString::new("").into_obj(),
    ));
    assert_eq!(ctx.to_cold().max_rec_depth().to_u64(), Some(1000));
    assert_eq!(ctx.to_cold().inherited_trace_options().size(), 0);
    assert_eq!(ctx.curr_rec_depth().to_u64(), Some(0));
}

/// spec 031 FR25: the `Core.Context` of Lake's TOML loader, builtin lint and translation
/// (`{fileName, fileMap}`) has `Core.Context.Cold`'s field defaults: `maxRecDepth` 1000 (slean
/// had the `maxRecDepth` option's 512) and no inherited trace options (slean had the classes
/// registered as inherited at startup; perf-corpus-lake, Dec 18).
#[test]
fn toml_core_context_has_core_contexts_field_defaults() {
    use lean_obj::Value as _;
    use lean_types::lean::core_m::{Cold, ColdApi as _, Context, ContextApi as _};
    use slean_rt::containers::hash_set::HashSetExt as _;
    let ctx = Context::from_obj(slean_lake::toml::load::core_context(
        lean_obj::LString::new("lakefile.toml").into_obj(),
        slean_lean::lean_globals::lean::data::position::INST_INHABITED_FILE_MAP_DEFAULT
            .get()
            .clone()
            .into_obj(),
    ));
    let cold: &Cold = ctx.to_cold();
    assert_eq!(cold.max_rec_depth().to_small(), Some(1000));
    assert_eq!(cold.inherited_trace_options().size(), 0);
    assert_eq!(cold.file_name().as_str(), "lakefile.toml");
}
