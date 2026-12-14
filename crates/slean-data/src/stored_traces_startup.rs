//! Startup code of `Lean.PostprocessTraces.StoredTraces`
//! (src/Lean/PostprocessTraces/StoredTraces.lean, olean/db's): `storedTracesExt`'s `initFn` and its
//! `mkInitial` lambda, each its own exported entry (spec 002 FR26).

// spec 036 FR4: `Lean.PostprocessTraces.StoredTraces` was added in v4.34.
slean_version::if_ge_4_34! {
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Shared, Value as _};
use lean_types::OptionApi as _;
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};

lean_obj::import! {
    /// `pure {}`, `storedTracesExt`'s initial state (`initFn._lam_0`, given `{}`).
    pap fn stored_traces_ext_mk_initial_pap(empty: Obj) -> Closure = "l___private_Lean_PostprocessTraces_StoredTraces_0__Lean_PostprocessTraces_initFn___lam__0_00___x40_Lean_PostprocessTraces_StoredTraces_3838848863____hygCtx___hyg_2____boxed" / 2;
}

/// `private meta initialize storedTracesExt : EnvExtension (NameMap StoredTrace) ←
/// registerEnvExtension (pure {})`: its `initFn`, the defaults spelled out (no `replay?`,
/// `asyncMode := .mainOnly`, `name := decl_name%`, `trackGen := false`, `logWrites := false`).
pub fn init_fn_stored_traces_ext() -> Result<Obj, IoError> {
    let n = ["_private", "Lean", "PostprocessTraces", "StoredTraces"]
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)));
    let n = Name::num(n, Nat::from_u64(0));
    let n = ["Lean", "PostprocessTraces", "storedTracesExt"]
        .iter()
        .fold(n, |n, s| Name::str(n, LString::new(s)));
    let mk_initial = Shared::new(
        stored_traces_ext_mk_initial_pap(lean_containers::tree_map::raw::empty()).into_obj(),
    )
    .into_inner();
    let _ = &n;
    slean_version::if_else_ge_4_36!({
        lean_calls::lean::environment::register_env_extension::<Obj>(
            mk_initial,
            lean_types::Option::none(),
            AsyncMode::main_only(),
            Shared::new(n).into_inner(),
            false,
            false,
        )
    } else {
        lean_calls::lean::environment::register_env_extension::<Obj>( // lean-calls: spec 036 FR4 (v4.35 3-arg arity)
            mk_initial,
            lean_types::Option::none(),
            AsyncMode::main_only(),
        )
    })
    .map(lean_obj::Value::into_obj)
}

/// `pure {}`: an `IO` action returning its `EST.Out` cell.
pub fn stored_traces_ext_mk_initial(empty: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(empty))
}
}
