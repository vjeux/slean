//! Lean module `Lean.Elab.Tactic.Do.Attr`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Elab.Tactic.Do.SpecAttr.SpecProof")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <DoSpecAttrSpecProof as DoSpecAttrSpecProofApi>::global(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub enum DoSpecAttrSpecProof {
    Global {
        decl_name: crate::init::prelude::Name,
    },
    Local {
        fvar_id: crate::lean::expr::FVarId,
    },
    Stx {
        id: crate::init::prelude::Name,
        r#ref: crate::init::prelude::Syntax,
        proof: crate::lean::expr::Expr,
    },
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.SpecAttr.SpecTheorem")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <DoSpecAttrSpecTheorem as DoSpecAttrSpecTheoremApi>::mk(<lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>>::new(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <DoSpecAttrSpecProof as crate::derive::Inhabited>::default_value(), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(1000)))]
pub struct DoSpecAttrSpecTheorem {
    keys: lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>,
    prog: crate::lean::expr::Expr,
    proof: DoSpecAttrSpecProof,
    eta_potential: lean_obj::Nat,
    priority: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.SpecAttr.SpecTheorems")]
#[derive(LeanInhabited)]
#[lean(default = <DoSpecAttrSpecTheorems as DoSpecAttrSpecTheoremsApi>::mk(<crate::lean::meta::discr_tree::types::DiscrTree<DoSpecAttrSpecTheorem> as crate::lean::meta::discr_tree::types::DiscrTreeApi<DoSpecAttrSpecTheorem>>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<DoSpecAttrSpecTheorem>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<DoSpecAttrSpecTheorem>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<DoSpecAttrSpecTheorem>> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<DoSpecAttrSpecTheorem>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<DoSpecAttrSpecTheorem>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<DoSpecAttrSpecTheorem>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<DoSpecAttrSpecTheorem>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<DoSpecAttrSpecTheorem>>>>::null(); 32])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct DoSpecAttrSpecTheorems {
    specs: crate::lean::meta::discr_tree::types::DiscrTree<DoSpecAttrSpecTheorem>,
    erased: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.Do.Internal.SpecAttr.SpecProof")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <InternalSpecAttrSpecProof as InternalSpecAttrSpecProofApi>::global(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub enum InternalSpecAttrSpecProof {
    Global {
        decl_name: crate::init::prelude::Name,
    },
    Local {
        fvar_id: crate::lean::expr::FVarId,
    },
    Stx {
        id: crate::init::prelude::Name,
        r#ref: crate::init::prelude::Syntax,
        proof: crate::lean::expr::Expr,
    },
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.SpecAttr.SpecTheorem")]
#[derive(LeanInhabited)]
#[lean(default = <InternalSpecAttrSpecTheorem as InternalSpecAttrSpecTheoremApi>::mk(<crate::lean::meta::sym::pattern::Pattern as crate::derive::Inhabited>::default_value(), <InternalSpecAttrSpecProof as crate::derive::Inhabited>::default_value(), <SpecTheoremKind as crate::derive::Inhabited>::default_value(), false, lean_obj::Nat::from_u64(1000)))]
pub struct InternalSpecAttrSpecTheorem {
    pattern: crate::lean::meta::sym::pattern::Pattern,
    proof: InternalSpecAttrSpecProof,
    kind: SpecTheoremKind,
    conjunctive_pre: bool,
    priority: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.Do.Internal.SpecAttr.SpecTheoremKind")]
#[derive(LeanInhabited)]
#[lean(default = <SpecTheoremKind as SpecTheoremKindApi>::triple())]
pub enum SpecTheoremKind {
    Triple,
    Simp { eta_args: lean_obj::Nat },
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.SpecAttr.SpecTheorems")]
#[derive(LeanInhabited)]
#[lean(default = <InternalSpecAttrSpecTheorems as InternalSpecAttrSpecTheoremsApi>::mk(<crate::lean::meta::discr_tree::types::DiscrTree<InternalSpecAttrSpecTheorem> as crate::lean::meta::discr_tree::types::DiscrTreeApi<InternalSpecAttrSpecTheorem>>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InternalSpecAttrSpecTheorem>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InternalSpecAttrSpecTheorem>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InternalSpecAttrSpecTheorem>> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InternalSpecAttrSpecTheorem>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InternalSpecAttrSpecTheorem>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InternalSpecAttrSpecTheorem>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InternalSpecAttrSpecTheorem>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InternalSpecAttrSpecTheorem>>>>::null(); 32])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct InternalSpecAttrSpecTheorems {
    specs: crate::lean::meta::discr_tree::types::DiscrTree<InternalSpecAttrSpecTheorem>,
    erased: lean_obj::Obj,
}

/// `Hash`/`Eq` of [`DoSpecAttrSpecProof`] from Lean's instances (spec 016).
impl lean_obj::HashEq for kinds::DoSpecAttrSpecProof {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Elab_Tactic_Do_SpecAttr_instHashableSpecProof___lam__0(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_Elab_Tactic_Do_SpecAttr_instBEqSpecProof_beq(a, b)
    }
}

/// `Hash`/`Eq` of [`InternalSpecAttrSpecProof`] from Lean's instances (spec 016).
impl lean_obj::HashEq for kinds::InternalSpecAttrSpecProof {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Elab_Tactic_Do_Internal_SpecAttr_instHashableSpecProof___lam__0(
            o,
        )
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_Elab_Tactic_Do_Internal_SpecAttr_instBEqSpecProof_beq(a, b)
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DoSpecAttrSpecProof;
    pub struct DoSpecAttrSpecTheorem;
    pub struct DoSpecAttrSpecTheorems;
    pub struct InternalSpecAttrSpecProof;
    pub struct InternalSpecAttrSpecTheorem;
    pub struct SpecTheoremKind;
    pub struct InternalSpecAttrSpecTheorems;
}
