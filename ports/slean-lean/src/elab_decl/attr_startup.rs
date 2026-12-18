//! `src/Lean/Elab/MutualInductive.lean`'s attribute `initFn` (spec 002 FR24), ported by IR (the
//! coordinator's all-Rust assignment of Dec 12): `inductiveElabAttr`, a `KeyedDeclsAttribute.init`
//! whose `Def`'s `evalKey` and `onAdded` are the `Def` defaults (the module's exported `_lam_0` and
//! `_lam_1`), as `precheckAttribute`'s port in slean-elab does.

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;

lean_obj::import! {
    pap fn inductive_elab_eval_key() -> lean_obj::closure::Closure = "l___private_Lean_Elab_MutualInductive_0__Lean_Elab_Command_initFn___lam__0_00___x40_Lean_Elab_MutualInductive_3413988523____hygCtx___hyg_2____boxed" / 5;
    pap fn inductive_elab_on_added() -> lean_obj::closure::Closure = "l___private_Lean_Elab_MutualInductive_0__Lean_Elab_Command_initFn___lam__1_00___x40_Lean_Elab_MutualInductive_3413988523____hygCtx___hyg_2____boxed" / 6;
}

/// Registers an inductive type elaborator for the given syntax node kind.
///
/// Commands registered using this attribute are allowed to be used together in mutual blocks with
/// other inductive type commands. This attribute is mostly used internally for `inductive` and
/// `structure`.
///
/// An inductive type elaborator should have type `Lean.Elab.Command.InductiveElabDescr`.
#[lean_obj::builtin_doc(
    decl = "Lean.Elab.Command.inductiveElabAttr",
    lean_src = "Lean/Elab/MutualInductive.lean:183",
    doc,
    doc_end = "\n",
    range = "183:0-199:3",
    selection = "193:19-193:36"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.initFn._@.Lean.Elab.MutualInductive.3413988523._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_inductive_elab_attr() -> Result<Obj, IoError> {
    use lean_types::lean::keyed_decls_attribute::{Def, DefApi as _};
    let s = |p: &[&str]| lean_obj::Shared::new(crate::core::rt::names::name(p)).into_inner();
    let def = Def::<Obj>::mk(
        s(&["builtin_inductive_elab"]),
        s(&["inductive_elab"]),
        lean_obj::Shared::new(lean_obj::LString::new(
            "Register an elaborator for inductive types",
        ))
        .into_inner(),
        s(&["Lean", "Elab", "Command", "InductiveElabDescr"]),
        lean_obj::Value::into_obj(inductive_elab_eval_key()),
        lean_obj::Value::into_obj(inductive_elab_on_added()),
    );
    crate::env::keyed_decls_attribute::init(
        lean_obj::Shared::new(def).into_inner(),
        s(&["Lean", "Elab", "Command", "inductiveElabAttr"]),
    )
    .map(lean_obj::Value::into_obj)
}

/// `inductiveElabAttr`'s `evalKey`, the `Def` default (`initFn._lam_0`): `evalIdentKey stx`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.initFn._lam_0._@.Lean.Elab.MutualInductive.3413988523._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn inductive_elab_attr_eval_key(
    m: &mut lean_types::monad::CoreM<'_>,
    _builtin: u8,
    stx: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::env::keyed_decls_attribute::eval_ident_key(
        m,
        lean_types::init::prelude::Syntax::from_obj(stx),
    )
    .map(lean_obj::Value::into_obj)
}

/// `inductiveElabAttr`'s `onAdded`, the `Def` default (`initFn._lam_1`): `pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.initFn._lam_1._@.Lean.Elab.MutualInductive.3413988523._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn inductive_elab_attr_on_added(
    _m: &mut lean_types::monad::CoreM<'_>,
    _builtin: u8,
    _decl: &Obj,
    _key: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    Ok(Obj::boxed(0))
}
