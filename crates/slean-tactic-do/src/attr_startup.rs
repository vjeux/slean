//! `Lean.Elab.Tactic.Do.Attr`'s startup code (`Lean/Elab/Tactic/Do/Attr.lean`): its six
//! `builtin_initialize` blocks' `initFn`s, ported from the source by compiler-ir's recipe (the
//! Space note slean/startup-code-recipe.md). What they store in global tables goes through
//! `Shared` (the originals register persistent closed terms).

use lean_obj::{LString, Obj, Shared, Value as _};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::init::system::io_error::Error as IoError;

const MODULE: &[&str] = &["Lean", "Elab", "Tactic", "Do", "Attr"];

fn name_of(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
}

fn shared_name(parts: &[&str]) -> Name {
    Shared::new(name_of(parts)).into_inner()
}

fn shared_string(s: &str) -> LString {
    Shared::new(LString::new(s)).into_inner()
}

/// `builtin_initialize registerTraceClass `Elab.Tactic.Do.specAttr` (Attr.lean:25), `ref :=
/// decl_name%` (the `initFn`'s own name).
pub fn init_fn_trace_spec_attr() -> Result<Obj, IoError> {
    let r = slean_core::rt::names::hygienic_private_name(
        MODULE,
        &["Lean", "Elab", "Tactic", "Do", "SpecAttr", "initFn"],
        1315642830,
        2,
    );
    lean_calls::lean::util::trace::register_trace_class(
        shared_name(&["Elab", "Tactic", "Do", "specAttr"]),
        false,
        Shared::new(r).into_inner(),
    )
}

/// `builtin_initialize mvcgenSimpExt : Meta.SimpExtension ← Meta.registerSimpAttr `mvcgen_simp
/// "simp theorems internally used by `mvcgen`"` (Attr.lean:31), `ref := decl_name%` (the
/// extension's constant).
pub fn init_fn_mvcgen_simp_ext() -> Result<Obj, IoError> {
    lean_calls::lean::meta::tactic::simp::attr::register_simp_attr(
        shared_name(&["mvcgen_simp"]),
        shared_string("simp theorems internally used by `mvcgen`"),
        shared_name(&["Lean", "Elab", "Tactic", "Do", "SpecAttr", "mvcgenSimpExt"]),
    )
}

/// `builtin_initialize specAttr : SpecExtension ← registerSimpleScopedEnvExtension mkSpecExt`
/// of `Lean.Elab.Tactic.Do.SpecAttr` (Attr.lean:231; `mkSpecExt` is the `specMap` descriptor).
pub fn init_fn_do_spec_ext() -> Result<Obj, IoError> {
    lean_calls::lean::scoped_env_extension::register_simple_scoped_env_extension(
        lean_calls::lean::elab::tactic::r#do::attr::SPEC_ATTR_MK_SPEC_EXT_
            .get()
            .clone(),
    )
    .map(|e| e.into_obj())
}

/// `builtin_initialize specAttr : SpecExtension ← registerSimpleScopedEnvExtension mkSpecExt`
/// of `Lean.Elab.Tactic.VCGen.SpecAttr` (Attr.lean:675; the `internalSpecMap` descriptor).
pub fn init_fn_vcgen_spec_ext() -> Result<Obj, IoError> {
    lean_calls::lean::scoped_env_extension::register_simple_scoped_env_extension(
        lean_calls::lean::elab::tactic::r#do::attr::SPEC_ATTR_MK_SPEC_EXT
            .get()
            .clone(),
    )
    .map(|e| e.into_obj())
}

/// `builtin_initialize registerBuiltinAttribute mkSpecAttr` (Attr.lean:720): the `spec`
/// attribute.
pub fn init_fn_spec_attr() -> Result<Obj, IoError> {
    lean_calls::lean::attributes::register_builtin_attribute(
        lean_calls::lean::elab::tactic::r#do::attr::MK_SPEC_ATTR
            .get()
            .clone(),
    )
}

/// `builtin_initialize specInvariantAttr : TagAttribute ← registerTagAttribute
/// `spec_invariant_type "marks a type as an invariant type for the `mvcgen` tactic"`
/// (Attr.lean:727), the defaults spelled out: `validate := fun _ => pure ()` (its `_lam_0`),
/// `ref := decl_name%`, `applicationTime := .afterTypeChecking`, `asyncMode := .mainOnly`,
/// `logWrites := false`.
pub fn init_fn_spec_invariant_attr() -> Result<Obj, IoError> {
    use lean_types::lean::environment::AsyncModeApi as _;
    lean_calls::lean::attributes::register_tag_attribute(
        shared_name(&["spec_invariant_type"]),
        shared_string("marks a type as an invariant type for the `mvcgen` tactic"),
        Shared::new(imports::spec_invariant_validate().into_obj()).into_inner(),
        shared_name(&[
            "Lean",
            "Elab",
            "Tactic",
            "Do",
            "SpecAttr",
            "specInvariantAttr",
        ]),
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking as u8,
        lean_types::lean::environment::AsyncMode::main_only(),
        false,
    )
    .map(|a| a.into_obj())
}

/// `specInvariantAttr`'s `validate` (`fun _ => pure ()`, its `initFn._lam_0`, at `AttrM`).
pub fn init_fn_spec_invariant_validate(
    _m: &mut lean_types::monad::CoreM<'_>,
    _decl_name: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    Ok(Obj::boxed(0))
}

mod imports {
    lean_obj::import! {
        /// `specInvariantAttr`'s `validate`: a pap of its `_lam_0`, which ports.txt provides.
        pub pap fn spec_invariant_validate() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Do_Attr_0__Lean_Elab_Tactic_Do_SpecAttr_initFn___lam__0_00___x40_Lean_Elab_Tactic_Do_Attr_545748732____hygCtx___hyg_2____boxed" / 4;
    }
}
