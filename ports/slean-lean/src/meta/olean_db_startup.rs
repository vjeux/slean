//! Startup code of `Lean.DefEqAttrib` (src/Lean/DefEqAttrib.lean) and `Lean.ReservedNameAction`
//! (src/Lean/ReservedNameAction.lean), olean/db's modules in this crate (spec 002 FR26): the
//! `backward.defeqAttrib.useBackward` option, the `@[backward_defeq]` and `@[defeq]` attributes
//! with their `@[builtin_doc]` doc strings and ranges, and `ReservedNameAction`'s actions table
//! and trace class, as their `initFn`s.

use crate::core::rt::core_m::CoreOps as _;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Shared, Value as _};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::{AttributeApplicationTime, TagAttribute};
use lean_types::lean::environment::{AsyncBranch, AsyncMode, AsyncModeApi as _};
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;

crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.DefEqAttrib.0.Lean.initFn._@.Lean.DefEqAttrib.4069019935._hygCtx._hyg.4", io, boxed)] init_fn_use_backward = "backward.defeqAttrib.useBackward": Bool = false,
        "When true, `dsimp` also uses theorems tagged `@[backward_defeq]`, i.e. theorems inferred to be rfl only at default (not instance) transparency. Set this locally (e.g. `set_option backward.defeqAttrib.useBackward true in ...`) to restore the pre-stricter-inference behavior for a specific proof.";
}

crate::static_name! {
    BACKWARD_DEFEQ = "backward_defeq";
    DEFEQ = "defeq";
    LEAN_BACKWARD_DEFEQ_ATTR = "Lean.backwardDefeqAttr";
    LEAN_DEFEQ_ATTR = "Lean.defeqAttr";
}

lean_obj::import! {
    /// `validateDefEqAttr`, `@[backward_defeq]`'s `validate`.
    pap fn validate_def_eq_attr_pap() -> Closure = "l_Lean_validateDefEqAttr___boxed" / 4;
    /// `@[defeq]`'s `validate` (`initFn._lam_0`).
    pap fn defeq_validate_pap() -> Closure = "l___private_Lean_DefEqAttrib_0__Lean_initFn___lam__0_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2____boxed" / 4;
}

/// `registerTagAttribute name descr validate ref .afterTypeChecking (.async .mainEnv)`, what both
/// attributes register, everything stored shared.
fn register(name: Obj, descr: &str, validate: Closure, r: Obj) -> Result<TagAttribute, IoError> {
    crate::env::attributes::register_tag_attribute(
        lean_types::init::prelude::Name::from_obj(name),
        Shared::new(LString::new(descr)).into_inner(),
        Shared::new(validate.into_obj()).into_inner(),
        lean_types::init::prelude::Name::from_obj(r),
        AttributeApplicationTime::AfterTypeChecking,
        Shared::new(AsyncMode::r#async(AsyncBranch::MainEnv)).into_inner(),
    )
}

/// Marks a theorem as a definitional equality under the permissive transparency rules that
/// predated the stricter `@[defeq]` inference (i.e. an equality that holds at `.default` or
/// `.all` transparency, but possibly not at `.instances` transparency as required by `dsimp`).
///
/// Such theorems are inferred automatically by `inferDefEqAttr`: any theorem that the old
/// `:= rfl` inference would have accepted is tagged `@[backward_defeq]`, and additionally
/// tagged `@[defeq]` when it also passes the stricter check at instance transparency.
///
/// `dsimp` ignores `@[backward_defeq]` theorems by default. Setting
/// `set_option backward.defeqAttrib.useBackward true` (typically scoped to a single proof
/// with `set_option ... in`) makes `dsimp` treat them like `@[defeq]` theorems, which
/// provides a local backwards-compatibility escape hatch for proofs broken by the stricter
/// inference.
#[lean_obj::builtin_doc(
    decl = "Lean.backwardDefeqAttr",
    lean_src = "Lean/DefEqAttrib.lean:86",
    doc,
    doc_end = "\n",
    range = "70:0-91:34",
    selection = "86:19-86:36"
)]
#[lean_obj::lean_export(
    "_private.Lean.DefEqAttrib.0.Lean.initFn._@.Lean.DefEqAttrib.1921203779._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_backward_defeq_attr() -> Result<TagAttribute, IoError> {
    register(
        BACKWARD_DEFEQ.get().clone().into_obj(),
        "mark theorem as a definitional equality under the permissive pre-stricter-inference rules, used by `dsimp` when `set_option backward.defeqAttrib.useBackward true`",
        validate_def_eq_attr_pap(),
        LEAN_BACKWARD_DEFEQ_ATTR.get().clone().into_obj(),
    )
}

/// Marks the theorem as a definitional equality that can be used by `dsimp`.
///
/// The theorem must be an equality that holds at `.implicit` transparency. A theorem
/// with a definition that is (syntactically) `:= rfl` is implicitly marked `@[defeq]`
/// (and also `@[backward_defeq]`, since the latter is a superset); write `:= (rfl)`
/// instead to suppress this.
///
/// The attribute should be given before a `@[simp]` attribute to have effect.
///
/// When using the module system, an exported theorem can only be `@[defeq]` if all
/// definitions that need to be unfolded to prove the theorem are exported and exposed.
///
/// Tagging a theorem with `@[defeq]` automatically also tags it with `@[backward_defeq]`,
/// maintaining the invariant that `@[defeq]` theorems form a subset of `@[backward_defeq]`
/// theorems.
#[lean_obj::builtin_doc(
    decl = "Lean.defeqAttr",
    lean_src = "Lean/DefEqAttrib.lean:111",
    doc,
    doc_end = "\n",
    range = "93:0-119:34",
    selection = "111:19-111:28"
)]
#[lean_obj::lean_export(
    "_private.Lean.DefEqAttrib.0.Lean.initFn._@.Lean.DefEqAttrib.585514292._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_defeq_attr() -> Result<TagAttribute, IoError> {
    register(
        DEFEQ.get().clone().into_obj(),
        "mark theorem as a definitional equality, to be used by `dsimp`",
        defeq_validate_pap(),
        LEAN_DEFEQ_ATTR.get().clone().into_obj(),
    )
}

/// `@[defeq]`'s `validate`: `validateDefEqAttr declName; backwardDefeqAttr.setTag declName`.
#[lean_obj::lean_export(
    "_private.Lean.DefEqAttrib.0.Lean.initFn._lam_0._@.Lean.DefEqAttrib.585514292._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn defeq_validate(m: &mut CoreM<'_>, decl: lean_obj::Obj) -> Result<Obj, Exception> {
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    crate::meta::def_eq_attrib::validate_def_eq_attr(m, decl.clone())?;
    let attr = crate::lean_globals::lean::def_eq_attrib::BACKWARD_DEFEQ_ATTR
        .get()
        .clone();
    crate::env::attributes::tag_attribute_set_tag_check(m, &attr, &decl)?;
    m.modify_env(|env| crate::env::attributes::tag_attribute_set_tag_entry(&attr, env, &decl));
    Ok(Obj::boxed(0))
}

/// `private builtin_initialize reservedNameActionsRef : IO.Ref (Array ReservedNameAction) ←
/// IO.mkRef #[]`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.ReservedNameAction.0.Lean.initFn._@.Lean.ReservedNameAction.2721971034._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_reserved_name_actions_ref() -> Result<Obj, IoError> {
    Ok(
        lean_obj::monad::LeanRef::<Obj>::alloc(LArray::<Obj>::new().into_obj())
            .as_obj()
            .clone(),
    )
}

crate::builtin_trace_classes! {
    module ["Lean", "ReservedNameAction"];
    namespace ["Lean"];
    #[lean_obj::lean_export("_private.Lean.ReservedNameAction.0.Lean.initFn._@.Lean.ReservedNameAction.3863082579._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_trace_reserved_name_action = 3863082579: "ReservedNameAction", false;
}
