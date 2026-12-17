//! Lean module `Lean.LocalContext`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.LocalContext")]
#[derive(LeanInhabited)]
#[lean(default = <LocalContext as LocalContextApi>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::FVarId, LocalDecl> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::FVarId, LocalDecl>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::FVarId, LocalDecl> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::FVarId, LocalDecl>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::FVarId, LocalDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::FVarId, LocalDecl>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::FVarId, LocalDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::FVarId, LocalDecl>>>::null(); 32]))), <crate::lean::data::persistent_array::PersistentArray<crate::Option<LocalDecl>> as crate::lean::data::persistent_array::PersistentArrayApi<crate::Option<LocalDecl>>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<crate::Option<LocalDecl>> as crate::lean::data::persistent_array::PersistentArrayNodeApi<crate::Option<LocalDecl>>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<crate::Option<LocalDecl>>>>::new()), <lean_obj::LArray<crate::Option<LocalDecl>>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0)), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf())))]
pub struct LocalContext {
    fvar_id_to_decl: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::lean::expr::FVarId,
        LocalDecl,
    >,
    decls: crate::lean::data::persistent_array::PersistentArray<crate::Option<LocalDecl>>,
    aux_decl_to_full_name: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.LocalDecl")]
#[derive(LeanInhabited)]
#[lean(default = <LocalDecl as LocalDeclApi>::cdecl(lean_obj::Nat::from_u64(0), <crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::BinderInfo as crate::derive::Inhabited>::default_value(), <LocalDeclKind as crate::derive::Inhabited>::default_value()))]
pub enum LocalDecl {
    Cdecl {
        index: lean_obj::Nat,
        fvar_id: crate::lean::expr::FVarId,
        user_name: crate::init::prelude::Name,
        r#type: crate::lean::expr::Expr,
        #[lean(scalar = u8)]
        bi: crate::lean::expr::BinderInfo,
        #[lean(scalar = u8)]
        kind: LocalDeclKind,
    },
    Ldecl {
        index: lean_obj::Nat,
        fvar_id: crate::lean::expr::FVarId,
        user_name: crate::init::prelude::Name,
        r#type: crate::lean::expr::Expr,
        value: crate::lean::expr::Expr,
        nondep: bool,
        #[lean(scalar = u8)]
        kind: LocalDeclKind,
    },
}

#[lean_obj::lean_enum("Lean.LocalDeclKind")]
#[derive(LeanHashable, LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::local_context::LocalDeclKind::Default)]
pub enum LocalDeclKind {
    Default,
    ImplDetail,
    AuxDecl,
}

#[lean_obj::lean_struct("Lean.MonadLCtx", trivial)]
pub struct MonadLCtx<T0> {
    get_l_ctx: T0,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LocalContext;
    pub struct LocalDecl;
    pub struct MonadLCtx<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
