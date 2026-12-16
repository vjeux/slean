//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Elab/Tactic/Do/VCGen/Basic.lean
/// `register_builtin_option mvcgen.warning : Bool := { defValue := true, descr := …, deprecation? :=
/// some { since := "2026-09-23", text? := some "this option has no effect" } }` (v4.36; v4.35's
/// has no deprecation, spec 036 FR4): its `initFn`.
pub fn init_fn_mvcgen_warning() -> Result<
    lean_types::lean::data::options::Option<lean_obj::Obj>,
    lean_types::init::system::io_error::Error,
> {
    use slean_data::data::options as o;
    let n = o::name("mvcgen.warning");
    let r = o::name("Lean.Elab.Tactic.Do.mvcgen.warning");
    let descr = "this option has no effect; `mvcgen` reports a deprecation warning controlled by `linter.deprecated.syntax`";
    slean_version::if_else_ge_4_36!({
        o::register_builtin_bool_option_deprecated(
            n,
            true,
            descr,
            r,
            "2026-09-23",
            Some("this option has no effect"),
        )
    } else {
        o::register_builtin_bool_option(n, true, descr, r)
    })
}

// src/Lean/Elab/Tactic/VCGen/Frontend.lean
slean_data::builtin_options! {
    namespace "";
    private "Lean.Elab.Tactic.VCGen.Frontend";
    init_fn_experimental_vcgen = "experimental.vcgen": Bool = false,
        "acknowledge that the `vcgen` tactic is experimental and subject to change; `true` silences the warning that each `vcgen` call reports";
}
