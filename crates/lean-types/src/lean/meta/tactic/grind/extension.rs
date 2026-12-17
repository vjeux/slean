//! Lean module `Lean.Meta.Tactic.Grind.Extension`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.CasesTypes", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <CasesTypes as CasesTypesApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct CasesTypes {
    cases_map: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.CnstrRHS")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <CnstrRHS as CnstrRHSApi>::mk(<lean_obj::LArray<crate::init::prelude::Name>>::new(), lean_obj::Nat::from_u64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub struct CnstrRHS {
    level_names: lean_obj::LArray<crate::init::prelude::Name>,
    num_m_vars: lean_obj::Nat,
    expr: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.EMatchTheorem")]
#[derive(LeanInhabited)]
#[lean(default = <EMatchTheorem as EMatchTheoremApi>::mk(<lean_obj::LArray<crate::init::prelude::Name>>::new(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), lean_obj::Nat::from_u64(0), <crate::List<crate::lean::expr::Expr> as crate::ListApi<_>>::nil(), <crate::List<crate::lean::head_index::HeadIndex> as crate::ListApi<_>>::nil(), <crate::lean::meta::tactic::grind::theorems::Origin as crate::derive::Inhabited>::default_value(), <EMatchTheoremKind as crate::derive::Inhabited>::default_value(), false, <crate::List<EMatchTheoremConstraint> as crate::ListApi<_>>::nil()))]
pub struct EMatchTheorem {
    level_params: lean_obj::LArray<crate::init::prelude::Name>,
    proof: crate::lean::expr::Expr,
    num_params: lean_obj::Nat,
    patterns: crate::List<crate::lean::expr::Expr>,
    symbols: crate::List<crate::lean::head_index::HeadIndex>,
    origin: crate::lean::meta::tactic::grind::theorems::Origin,
    kind: EMatchTheoremKind,
    min_indexable: bool,
    cnstrs: crate::List<EMatchTheoremConstraint>,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.EMatchTheoremConstraint")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <EMatchTheoremConstraint as EMatchTheoremConstraintApi>::not_def_eq(lean_obj::Nat::from_u64(0), <CnstrRHS as crate::derive::Inhabited>::default_value()))]
pub enum EMatchTheoremConstraint {
    NotDefEq {
        lhs: lean_obj::Nat,
        rhs: CnstrRHS,
    },
    DefEq {
        lhs: lean_obj::Nat,
        rhs: CnstrRHS,
    },
    SizeLt {
        lhs: lean_obj::Nat,
        n: lean_obj::Nat,
    },
    DepthLt {
        lhs: lean_obj::Nat,
        n: lean_obj::Nat,
    },
    GenLt {
        n: lean_obj::Nat,
    },
    IsGround {
        bvar_idx: lean_obj::Nat,
    },
    IsValue {
        bvar_idx: lean_obj::Nat,
        strict: bool,
    },
    MaxInsts {
        n: lean_obj::Nat,
    },
    Guard {
        e: crate::lean::expr::Expr,
    },
    Check {
        e: crate::lean::expr::Expr,
    },
    NotValue {
        bvar_idx: lean_obj::Nat,
        strict: bool,
    },
}

#[lean_obj::lean_enum("Lean.Meta.Grind.EMatchTheoremKind")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(borrowed(Repr), borrowed(Elim))]
#[lean(default = <EMatchTheoremKind as EMatchTheoremKindApi>::eq_lhs(false))]
pub enum EMatchTheoremKind {
    EqLhs { r#gen: bool },
    EqRhs { r#gen: bool },
    EqBoth { r#gen: bool },
    EqBwd,
    Fwd,
    Bwd { r#gen: bool },
    LeftRight,
    RightLeft,
    Default { r#gen: bool },
    User,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Entry")]
#[derive(LeanInhabited)]
#[lean(default = <Entry as EntryApi>::ext(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub enum Entry {
    Ext {
        decl_name: crate::init::prelude::Name,
    },
    #[lean(fn = fun_cc)]
    FunCC {
        decl_name: crate::init::prelude::Name,
    },
    Cases {
        decl_name: crate::init::prelude::Name,
        eager: bool,
    },
    Ematch {
        thm: EMatchTheorem,
    },
    Inj {
        thm: InjectiveTheorem,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.ExtensionState")]
#[derive(LeanInhabited)]
#[lean(default = <ExtensionState as ExtensionStateApi>::mk(<CasesTypes as CasesTypesApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), <crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name> as crate::lean_std::data::tree_set::basic::TreeSetApi<crate::init::prelude::Name>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::init::prelude::Name, lean_obj::Obj>>::leaf()))), <crate::lean::meta::tactic::grind::theorems::Theorems<EMatchTheorem> as crate::lean::meta::tactic::grind::theorems::TheoremsApi<EMatchTheorem>>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))), <crate::lean::meta::tactic::grind::theorems::Theorems<InjectiveTheorem> as crate::lean::meta::tactic::grind::theorems::TheoremsApi<InjectiveTheorem>>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))))))]
pub struct ExtensionState {
    cases_types: CasesTypes,
    ext_thms: lean_obj::Obj,
    #[lean("funCC")]
    fun_cc: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
    ematch: crate::lean::meta::tactic::grind::theorems::Theorems<EMatchTheorem>,
    inj: crate::lean::meta::tactic::grind::theorems::Theorems<InjectiveTheorem>,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.InjectiveTheorem")]
#[derive(LeanInhabited)]
#[lean(default = <InjectiveTheorem as InjectiveTheoremApi>::mk(<lean_obj::LArray<crate::init::prelude::Name>>::new(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::List<crate::lean::head_index::HeadIndex> as crate::ListApi<_>>::nil(), <crate::lean::meta::tactic::grind::theorems::Origin as crate::derive::Inhabited>::default_value()))]
pub struct InjectiveTheorem {
    level_params: lean_obj::LArray<crate::init::prelude::Name>,
    proof: crate::lean::expr::Expr,
    symbols: crate::List<crate::lean::head_index::HeadIndex>,
    origin: crate::lean::meta::tactic::grind::theorems::Origin,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.SymbolPriorities", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <SymbolPriorities as SymbolPrioritiesApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct SymbolPriorities {
    map: lean_obj::Obj,
}

/// `Hash`/`Eq` of [`EMatchTheoremKind`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::EMatchTheoremKind {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<EMatchTheoremKind as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <EMatchTheoremKind as lean_obj::Value>::cast_ref(a),
            <EMatchTheoremKind as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CasesTypes;
    pub struct CnstrRHS;
    pub struct EMatchTheorem;
    pub struct EMatchTheoremConstraint;
    pub struct EMatchTheoremKind;
    pub struct Entry;
    pub struct ExtensionState;
    pub struct InjectiveTheorem;
    pub struct SymbolPriorities;
}
