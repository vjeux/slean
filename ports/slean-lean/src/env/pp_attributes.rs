//! Lean.PrettyPrinter.Delaborator.Attributes (src/Lean/PrettyPrinter/Delaborator/Attributes.lean;
//! runtime's): the lookups of the pretty printer's tag attributes. Their registrations (the
//! module's `builtin_initialize`s) stay compiled.

#![forbid(unsafe_code)]

use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;

/// `hasPPUsingAnonymousConstructorAttribute env declName`: the
/// `@[pp_using_anonymous_constructor]` tag.
#[lean_obj::lean_export("Lean.hasPPUsingAnonymousConstructorAttribute", boxed)]
pub fn has_pp_using_anonymous_constructor_attribute(env: LeanEnvironment, decl: Name) -> bool {
    let attr = crate::lean_globals::lean::pretty_printer::delaborator::attributes::PP_USING_ANONYMOUS_CONSTRUCTOR_ATTR.get();
    crate::env::attributes::has_tag(attr, env, decl)
}

/// `hasPPNoDotAttribute env declName`: the `@[pp_nodot]` tag.
#[lean_obj::lean_export("Lean.hasPPNoDotAttribute", boxed)]
pub fn has_pp_no_dot_attribute(env: LeanEnvironment, decl: Name) -> bool {
    let attr =
        crate::lean_globals::lean::pretty_printer::delaborator::attributes::PP_NO_DOT_ATTR.get();
    crate::env::attributes::has_tag(attr, env, decl)
}

// `@[builtin_doc] builtin_initialize ppUsingAnonymousConstructorAttr : TagAttribute ←
// registerTagAttribute `pp_using_anonymous_constructor "…"` and `ppNoDotAttr`
// (src/Lean/PrettyPrinter/Delaborator/Attributes.lean:23, 28): their `initFn`s, the defaults spelled
// out (`validate := fun _ => pure ()`, the first `initFn`'s `_lam_0`, shared; `ref` the attribute's declaration;
// `applicationTime := .afterTypeChecking`, `asyncMode := .mainOnly`, `logWrites := false`).

lean_obj::import! {
    pap fn pp_using_anonymous_constructor_validate() -> lean_obj::closure::Closure =
        "l___private_Lean_PrettyPrinter_Delaborator_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_PrettyPrinter_Delaborator_Attributes_4229509627____hygCtx___hyg_2____boxed" / 4;
}

/// `registerTagAttribute name descr validate ref` with the other defaults.
fn register_pp_tag_attribute(
    attr: &[&str],
    descr: &str,
    validate: lean_obj::closure::Closure,
    decl: &[&str],
) -> Result<lean_types::lean::attributes::TagAttribute, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    crate::env::attributes::register_tag_attribute(
        crate::core::rt::names::name(attr),
        lean_obj::LString::new(descr),
        validate.into_obj(),
        crate::core::rt::names::name(decl),
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        AsyncMode::main_only(),
    )
}

/// Marks a structure to be pretty printed using the anonymous constructor notation (`⟨a, b, c⟩`).
#[lean_obj::builtin_doc(
    decl = "Lean.ppUsingAnonymousConstructorAttr",
    lean_src = "Lean/PrettyPrinter/Delaborator/Attributes.lean:21",
    doc,
    doc_end = " ",
    range = "21:0-24:117",
    selection = "23:19-23:50"
)]
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Delaborator.Attributes.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Attributes.4229509627._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_pp_using_anonymous_constructor_attr()
-> Result<lean_types::lean::attributes::TagAttribute, lean_types::init::system::io_error::Error> {
    register_pp_tag_attribute(
        &["pp_using_anonymous_constructor"],
        "mark structure to be pretty printed using `⟨a,b,c⟩` notation",
        pp_using_anonymous_constructor_validate(),
        &["Lean", "ppUsingAnonymousConstructorAttr"],
    )
}

/// Marks a declaration to never be pretty printed using field notation.
#[lean_obj::builtin_doc(
    decl = "Lean.ppNoDotAttr",
    lean_src = "Lean/PrettyPrinter/Delaborator/Attributes.lean:26",
    doc,
    doc_end = " ",
    range = "26:0-29:99",
    selection = "28:19-28:30"
)]
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Delaborator.Attributes.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Attributes.2550701167._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_pp_no_dot_attr()
-> Result<lean_types::lean::attributes::TagAttribute, lean_types::init::system::io_error::Error> {
    register_pp_tag_attribute(
        &["pp_nodot"],
        "mark declaration to never be pretty printed using field notation",
        // the compiler shares the first `initFn`'s `_lam_0` (the same `fun _ => pure ()`)
        pp_using_anonymous_constructor_validate(),
        &["Lean", "ppNoDotAttr"],
    )
}

/// The attributes' `validate := fun _ => pure ()` (the first `initFn`'s `_lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Delaborator.Attributes.0.Lean.initFn._lam_0._@.Lean.PrettyPrinter.Delaborator.Attributes.4229509627._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_validate_lam_0(
    _decl: &lean_obj::Obj,
    _ctx: &lean_obj::Obj,
    _s: &lean_obj::Obj,
) -> lean_obj::Obj {
    lean_obj::closure::est_out(Ok(lean_obj::Obj::boxed(0)))
}
