//! Lean module `Lean.Elab.Deriving.Meta.Util`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Meta.Deriving.CanonicalInstanceFailure")]
#[derive(LeanInhabited)]
#[lean(default =<CanonicalInstanceFailure as CanonicalInstanceFailureApi>:: non_unique (< lean_obj::LArray<crate::lean::meta::instances::InstanceEntry>>:: new () ,<lean_obj::LArray<crate::lean::meta::instances::InstanceEntry>>:: new ()))]
pub enum CanonicalInstanceFailure {
    NonUnique {
        matching: lean_obj::LArray<crate::lean::meta::instances::InstanceEntry>,
        filtered: lean_obj::LArray<crate::lean::meta::instances::InstanceEntry>,
    },
    UnifyFailed {
        inst_entry: crate::lean::meta::instances::InstanceEntry,
    },
    HasMVars {
        mctx: crate::lean::metavar_context::MetavarContext,
        inst_entry: crate::lean::meta::instances::InstanceEntry,
        e: crate::lean::expr::Expr,
        is_arg: bool,
    },
    Multi {
        xs: lean_obj::LArray<CanonicalInstanceFailure>,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Deriving.HelperInfo")]
pub struct HelperInfo<T0> {
    suffix: crate::init::prelude::Name,
    r#type: crate::lean::expr::Expr,
    mk_value: lean_obj::Obj,
    postprocess: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Deriving.InstanceInfo")]
pub struct InstanceInfo<T0> {
    induct: crate::init::prelude::Name,
    r#type: crate::lean::expr::Expr,
    helpers: lean_obj::LArray<HelperInfo<T0>>,
    mk_value: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Deriving.InstanceProjEquation")]
pub struct InstanceProjEquation {
    proj_name: crate::init::prelude::Name,
    proj_info: crate::lean::proj_fns::ProjectionFunctionInfo,
    inst: crate::lean::expr::Expr,
    lhs: crate::lean::expr::Expr,
    unfolded: crate::lean::expr::Expr,
    proof: crate::lean::expr::Expr,
    #[lean("helperName?")]
    helper_name_q: crate::Option<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.Meta.Deriving.LawDerivingContext", trivial)]
#[derive(LeanInhabited)]
#[lean(default =<LawDerivingContext as LawDerivingContextApi>:: mk (lean_obj::Value::into_obj (< crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>:: leaf ())))]
pub struct LawDerivingContext {
    equations: lean_obj::Obj,
}

#[lean_obj::lean_struct(
    "_private.Lean.Elab.Deriving.Meta.Util.0.Lean.Meta.Deriving.ExtendedHelperInfo"
)]
pub struct ExtendedHelperInfo<T0> {
    to_helper_info: HelperInfo<T0>,
    mvar: crate::lean::expr::Expr,
    value: crate::Option<crate::lean::expr::Expr>,
    decl_name: crate::Option<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct(
    "_private.Lean.Elab.Deriving.Meta.Util.0.Lean.Meta.Deriving.ExtendedInstanceInfo"
)]
pub struct ExtendedInstanceInfo<T0> {
    to_instance_info: InstanceInfo<T0>,
    extended_helpers: lean_obj::LArray<ExtendedHelperInfo<T0>>,
    value: crate::lean::expr::Expr,
    full_type: crate::Option<crate::lean::expr::Expr>,
    decl_name: crate::Option<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct(
    "_private.Lean.Elab.Deriving.Meta.Util.0.Lean.Meta.Deriving.LawDerivingEntry"
)]
#[derive(LeanInhabited)]
#[lean(default =<LawDerivingEntry as LawDerivingEntryApi>:: mk (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous () ,<crate::lean::local_context::LocalContext as crate::derive::Inhabited>:: default_value () ,<lean_obj::LArray<crate::lean::metavar_context::LocalInstance>>:: new () ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<lean_obj::LArray<crate::lean::expr::Expr>>:: new () ,<lean_obj::LArray<InstanceProjEquation>>:: new () ,<LawDerivingContext as LawDerivingContextApi>:: mk (lean_obj::Value::into_obj (< crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>:: leaf ()))))]
pub struct LawDerivingEntry {
    induct: crate::init::prelude::Name,
    lctx: crate::lean::local_context::LocalContext,
    local_insts: lean_obj::LArray<crate::lean::metavar_context::LocalInstance>,
    type_app: crate::lean::expr::Expr,
    class_app: crate::lean::expr::Expr,
    indices: lean_obj::LArray<crate::lean::expr::Expr>,
    equations: lean_obj::LArray<InstanceProjEquation>,
    law_context: LawDerivingContext,
}

#[lean_obj::lean_enum("_private.Lean.Elab.Deriving.Meta.Util.0.Lean.Meta.Deriving.LevelConstraint")]
#[derive(LeanRepr, LeanOrd)]
pub enum LevelConstraint {
    Zero,
    One,
    Succ,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CanonicalInstanceFailure;
    pub struct HelperInfo<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct InstanceInfo<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct InstanceProjEquation;
    pub struct LawDerivingContext;
    pub struct ExtendedHelperInfo<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ExtendedInstanceInfo<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct LawDerivingEntry;
}
