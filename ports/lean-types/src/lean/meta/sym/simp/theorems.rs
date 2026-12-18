//! Lean module `Lean.Meta.Sym.Simp.Theorems`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Sym.Simp.DeclTheoremNames")]
pub struct DeclTheoremNames {
    thms: lean_obj::LArray<crate::init::prelude::Name>,
    #[lean("unfold?")]
    unfold_q: crate::Option<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Simp.Theorem")]
#[derive(LeanInhabited)]
#[lean(default = <crate::lean::meta::sym::simp::theorems::Theorem as crate::lean::meta::sym::simp::theorems::TheoremApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::meta::sym::pattern::Pattern as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), false, lean_obj::Nat::from_u64(0)))]
pub struct Theorem {
    expr: crate::lean::expr::Expr,
    pattern: crate::lean::meta::sym::pattern::Pattern,
    rhs: crate::lean::expr::Expr,
    perm: bool,
    rhs_var_mask: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Simp.Theorems", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <crate::lean::meta::sym::simp::theorems::Theorems as crate::lean::meta::sym::simp::theorems::TheoremsApi>::mk(<crate::lean::meta::discr_tree::types::DiscrTree<crate::lean::meta::sym::simp::theorems::Theorem> as crate::lean::meta::discr_tree::types::DiscrTreeApi<crate::lean::meta::sym::simp::theorems::Theorem>>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::lean::meta::sym::simp::theorems::Theorem>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::lean::meta::sym::simp::theorems::Theorem>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::lean::meta::sym::simp::theorems::Theorem>> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::lean::meta::sym::simp::theorems::Theorem>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::lean::meta::sym::simp::theorems::Theorem>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::lean::meta::sym::simp::theorems::Theorem>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::lean::meta::sym::simp::theorems::Theorem>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<crate::lean::meta::sym::simp::theorems::Theorem>>>>::null(); 32]))))))]
pub struct Theorems {
    thms: crate::lean::meta::discr_tree::types::DiscrTree<Theorem>,
}

#[lean_obj::lean_enum("_private.Lean.Meta.Sym.Simp.Theorems.0.Lean.Meta.Sym.Simp.EqAdaptation")]
pub enum EqAdaptation {
    Eq,
    EqFalse,
    Iff,
    EqTrue,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DeclTheoremNames;
    pub struct Theorem;
    pub struct Theorems;
}
