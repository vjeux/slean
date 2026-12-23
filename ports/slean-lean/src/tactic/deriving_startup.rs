//! Startup code of the `Lean.Elab.Deriving.*` modules (spec 002 FR24): each module's
//! `builtin_initialize` block registers its deriving handlers (`registerDerivingHandler`, the
//! handler the closure of its compiled boxed entry, as the originals' closed terms build it) and
//! then its trace classes (`ref := decl_name%`, the initFn's own name). Ported by compiler-ir (the
//! coordinator's startup assignment of Dec 11).

use crate::core::rt::names::{hygienic_private_name, name};
use crate::core::rt::trace::register_trace_classes;
use lean_obj::Obj;
use lean_obj::closure::Closure;
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use slean_base::names::NameLit;

/// `registerDerivingHandler cls handler` for each `(cls, handler)` in order, then
/// `registerTraceClass` for each class. Everything stored is multi-threaded (spec 002 FR25).
fn register(
    handlers: &[(&[&str], Closure)],
    classes: &[(NameLit, bool)],
    r: impl FnOnce() -> Name,
) -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    for (cls, handler) in handlers {
        crate::tactic::elab::deriving::basic::register_deriving_handler(
            lean_obj::Shared::new(name(cls)).into_inner(),
            lean_obj::Shared::new(handler.clone().into_obj()).into_inner(),
        )?;
    }
    if classes.is_empty() {
        return Ok(Obj::boxed(0));
    }
    register_trace_classes(classes, r())
}

/// `src/Lean/Elab/Deriving/BEq.lean`'s `builtin_initialize`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.initFn._@.Lean.Elab.Deriving.BEq.993467269._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_deriving_beq() -> Result<Obj, IoError> {
    register(
        &[(&["BEq"], beq())],
        &[(name!("Elab.Deriving.beq"), false)],
        || {
            hygienic_private_name(
                &["Lean", "Elab", "Deriving", "BEq"],
                &["Lean", "Elab", "Deriving", "BEq", "initFn"],
                993467269,
                2,
            )
        },
    )
}

/// `src/Lean/Elab/Deriving/DecEq.lean`'s `builtin_initialize`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Deriving.DecEq.0.Lean.Elab.Deriving.DecEq.initFn._@.Lean.Elab.Deriving.DecEq.2689463041._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_deriving_dec_eq() -> Result<Obj, IoError> {
    register(
        &[(&["DecidableEq"], dec_eq())],
        &[(name!("Elab.Deriving.decEq"), false)],
        || {
            hygienic_private_name(
                &["Lean", "Elab", "Deriving", "DecEq"],
                &["Lean", "Elab", "Deriving", "DecEq", "initFn"],
                2689463041,
                2,
            )
        },
    )
}

/// `src/Lean/Elab/Deriving/FromToJson.lean`'s `builtin_initialize`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Deriving.FromToJson.0.Lean.Elab.Deriving.FromToJson.initFn._@.Lean.Elab.Deriving.FromToJson.2304768170._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_deriving_from_to_json() -> Result<Obj, IoError> {
    register(
        &[
            (&["Lean", "ToJson"], to_json()),
            (&["Lean", "FromJson"], from_json()),
        ],
        &[
            (name!("Elab.Deriving.toJson"), false),
            (name!("Elab.Deriving.fromJson"), false),
        ],
        || {
            hygienic_private_name(
                &["Lean", "Elab", "Deriving", "FromToJson"],
                &["Lean", "Elab", "Deriving", "FromToJson", "initFn"],
                2304768170,
                2,
            )
        },
    )
}

/// `src/Lean/Elab/Deriving/Hashable.lean`'s `builtin_initialize`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Deriving.Hashable.0.Lean.Elab.Deriving.Hashable.initFn._@.Lean.Elab.Deriving.Hashable.4079464183._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_deriving_hashable() -> Result<Obj, IoError> {
    register(
        &[(&["Hashable"], hashable())],
        &[(name!("Elab.Deriving.hashable"), false)],
        || {
            hygienic_private_name(
                &["Lean", "Elab", "Deriving", "Hashable"],
                &["Lean", "Elab", "Deriving", "Hashable", "initFn"],
                4079464183,
                2,
            )
        },
    )
}

/// `src/Lean/Elab/Deriving/Inhabited.lean`'s `builtin_initialize`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Deriving.Inhabited.0.Lean.Elab.Deriving.initFn._@.Lean.Elab.Deriving.Inhabited.1810264634._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_deriving_inhabited() -> Result<Obj, IoError> {
    register(
        &[(&["Inhabited"], inhabited())],
        &[(name!("Elab.Deriving.inhabited"), false)],
        || {
            hygienic_private_name(
                &["Lean", "Elab", "Deriving", "Inhabited"],
                &["Lean", "Elab", "Deriving", "initFn"],
                1810264634,
                2,
            )
        },
    )
}

/// `src/Lean/Elab/Deriving/LawfulBEq.lean`'s `builtin_initialize`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Deriving.LawfulBEq.0.Lean.Elab.Deriving.LawfulBEq.initFn._@.Lean.Elab.Deriving.LawfulBEq.3244286355._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_deriving_lawful_beq() -> Result<Obj, IoError> {
    register(
        &[(&["LawfulBEq"], lawful_beq())],
        &[(name!("Elab.Deriving.lawfulBEq"), false)],
        || {
            hygienic_private_name(
                &["Lean", "Elab", "Deriving", "LawfulBEq"],
                &["Lean", "Elab", "Deriving", "LawfulBEq", "initFn"],
                3244286355,
                2,
            )
        },
    )
}

/// `src/Lean/Elab/Deriving/Nonempty.lean`'s `builtin_initialize`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Deriving.Nonempty.0.Lean.Elab.Deriving.initFn._@.Lean.Elab.Deriving.Nonempty.1889502729._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_deriving_nonempty() -> Result<Obj, IoError> {
    register(&[(&["Nonempty"], nonempty())], &[], || unreachable!())
}

/// `src/Lean/Elab/Deriving/Ord.lean`'s `builtin_initialize`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Deriving.Ord.0.Lean.Elab.Deriving.Ord.initFn._@.Lean.Elab.Deriving.Ord.1187715530._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_deriving_ord() -> Result<Obj, IoError> {
    register(
        &[(&["Ord"], ord())],
        &[(name!("Elab.Deriving.ord"), false)],
        || {
            hygienic_private_name(
                &["Lean", "Elab", "Deriving", "Ord"],
                &["Lean", "Elab", "Deriving", "Ord", "initFn"],
                1187715530,
                2,
            )
        },
    )
}

/// `src/Lean/Elab/Deriving/ReflBEq.lean`'s `builtin_initialize`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Deriving.ReflBEq.0.Lean.Elab.Deriving.ReflBEq.initFn._@.Lean.Elab.Deriving.ReflBEq.333339820._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_deriving_refl_beq() -> Result<Obj, IoError> {
    register(
        &[(&["ReflBEq"], refl_beq())],
        &[(name!("Elab.Deriving.reflBEq"), false)],
        || {
            hygienic_private_name(
                &["Lean", "Elab", "Deriving", "ReflBEq"],
                &["Lean", "Elab", "Deriving", "ReflBEq", "initFn"],
                333339820,
                2,
            )
        },
    )
}

/// `src/Lean/Elab/Deriving/Repr.lean`'s `builtin_initialize`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Deriving.Repr.0.Lean.Elab.Deriving.Repr.initFn._@.Lean.Elab.Deriving.Repr.1829928117._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_deriving_repr() -> Result<Obj, IoError> {
    register(
        &[(&["Repr"], repr())],
        &[(name!("Elab.Deriving.repr"), false)],
        || {
            hygienic_private_name(
                &["Lean", "Elab", "Deriving", "Repr"],
                &["Lean", "Elab", "Deriving", "Repr", "initFn"],
                1829928117,
                2,
            )
        },
    )
}

/// `src/Lean/Elab/Deriving/SizeOf.lean`'s `builtin_initialize`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Deriving.SizeOf.0.Lean.Elab.Deriving.SizeOf.initFn._@.Lean.Elab.Deriving.SizeOf.388027031._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_deriving_size_of() -> Result<Obj, IoError> {
    register(&[(&["SizeOf"], size_of())], &[], || unreachable!())
}

/// `src/Lean/Elab/Deriving/ToExpr.lean`'s `builtin_initialize`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Deriving.ToExpr.0.Lean.Elab.Deriving.ToExpr.initFn._@.Lean.Elab.Deriving.ToExpr.1932707508._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_deriving_to_expr() -> Result<Obj, IoError> {
    register(
        &[(&["Lean", "ToExpr"], to_expr())],
        &[(name!("Elab.Deriving.toExpr"), false)],
        || {
            hygienic_private_name(
                &["Lean", "Elab", "Deriving", "ToExpr"],
                &["Lean", "Elab", "Deriving", "ToExpr", "initFn"],
                1932707508,
                2,
            )
        },
    )
}

lean_obj::import! {
    pap fn beq() -> Closure = "l___private_Lean_Elab_Deriving_BEq_0__Lean_Elab_Deriving_BEq_mkBEqInstanceHandler___boxed" / 4;
    pap fn dec_eq() -> Closure = "l___private_Lean_Elab_Deriving_DecEq_0__Lean_Elab_Deriving_DecEq_mkDecEqInstanceHandler___boxed" / 4;
    pap fn to_json() -> Closure = "l_Lean_Elab_Deriving_FromToJson_mkToJsonInstanceHandler___boxed" / 4;
    pap fn from_json() -> Closure = "l_Lean_Elab_Deriving_FromToJson_mkFromJsonInstanceHandler___boxed" / 4;
    pap fn hashable() -> Closure = "l_Lean_Elab_Deriving_Hashable_mkHashableHandler___boxed" / 4;
    pap fn inhabited() -> Closure = "l_Lean_Elab_Deriving_mkInhabitedInstanceHandler___boxed" / 4;
    pap fn lawful_beq() -> Closure = "l___private_Lean_Elab_Deriving_LawfulBEq_0__Lean_Elab_Deriving_LawfulBEq_mkLawfulBEqInstanceHandler___boxed" / 4;
    pap fn nonempty() -> Closure = "l_Lean_Elab_Deriving_mkNonemptyInstanceHandler___boxed" / 4;
    pap fn ord() -> Closure = "l___private_Lean_Elab_Deriving_Ord_0__Lean_Elab_Deriving_Ord_mkOrdInstanceHandler___boxed" / 4;
    pap fn refl_beq() -> Closure = "l___private_Lean_Elab_Deriving_ReflBEq_0__Lean_Elab_Deriving_ReflBEq_mkReflBEqInstanceHandler___boxed" / 4;
    pap fn repr() -> Closure = "l_Lean_Elab_Deriving_Repr_mkReprInstanceHandler___boxed" / 4;
    pap fn size_of() -> Closure = "l_Lean_Elab_Deriving_SizeOf_mkSizeOfHandler___boxed" / 4;
    pap fn to_expr() -> Closure = "l___private_Lean_Elab_Deriving_ToExpr_0__Lean_Elab_Deriving_ToExpr_mkToExprInstanceHandler___boxed" / 4;
}
