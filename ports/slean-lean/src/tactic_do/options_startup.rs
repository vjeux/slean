//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

/// `register_builtin_option mvcgen.warning : Bool` (src/Lean/Elab/Tactic/Do/VCGen/Basic.lean; deprecated
/// since 2026-09-23): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.VCGen.Basic.0.Lean.Elab.Tactic.Do.initFn._@.Lean.Elab.Tactic.Do.VCGen.Basic.1636623291._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_mvcgen_warning() -> Result<
    lean_types::lean::data::options::Option<lean_obj::Obj>,
    lean_types::init::system::io_error::Error,
> {
    crate::data::data::options::register_builtin_bool_option_deprecated(
        crate::data::data::options::name("mvcgen.warning"),
        true,
        "this option has no effect; `mvcgen` reports a deprecation warning controlled by `linter.deprecated.syntax`",
        crate::data::data::options::name("Lean.Elab.Tactic.Do.mvcgen.warning"),
        "2026-09-23",
        Some("this option has no effect"),
    )
}

// src/Lean/Elab/Tactic/VCGen/Frontend.lean
crate::builtin_options! {
    namespace "";
    private "Lean.Elab.Tactic.VCGen.Frontend";
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.VCGen.Frontend.0.initFn._@.Lean.Elab.Tactic.VCGen.Frontend.2212016760._hygCtx._hyg.4", io, boxed)] init_fn_experimental_vcgen = "experimental.vcgen": Bool = false,
        "acknowledge that the `vcgen` tactic is experimental and subject to change; `true` silences the warning that each `vcgen` call reports";
}
