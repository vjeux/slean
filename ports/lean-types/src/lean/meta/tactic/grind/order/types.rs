//! Lean module `Lean.Meta.Tactic.Grind.Order.Types`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Grind.Order.Cnstr")]
pub struct Cnstr<T0> {
    #[lean(scalar = u8)]
    kind: CnstrKind,
    u: T0,
    v: T0,
    k: lean_obj::Int,
    e: crate::lean::expr::Expr,
    #[lean("h?")]
    h_q: crate::Option<crate::lean::expr::Expr>,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Order.CnstrKind")]
#[derive(LeanInhabited)]
#[lean(default = crate::lean::meta::tactic::grind::order::types::CnstrKind::Le)]
pub enum CnstrKind {
    Le,
    Lt,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Order.ProofInfo")]
#[derive(LeanInhabited)]
#[lean(default = <ProofInfo as ProofInfoApi>::mk(lean_obj::Nat::from_u64(0), <Weight as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub struct ProofInfo {
    w: lean_obj::Nat,
    k: Weight,
    proof: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Order.State")]
#[derive(LeanInhabited)]
#[lean(default = <State as StateApi>::mk(<lean_obj::LArray<Struct>>::new(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct State {
    structs: lean_obj::LArray<Struct>,
    type_id_of: lean_obj::Obj,
    expr_to_struct_id: lean_obj::Obj,
    term_map: lean_obj::Obj,
    term_map_inv: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Order.Struct")]
#[derive(LeanInhabited)]
#[lean(default = <crate::lean::meta::tactic::grind::order::types::Struct as crate::lean::meta::tactic::grind::order::types::StructApi>::mk(lean_obj::Nat::from_u64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::level::Level as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::Nat> as crate::OptionApi<_>>::none(), false, <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), <crate::List<crate::lean::meta::tactic::grind::order::types::ToPropagate> as crate::ListApi<_>>::nil()))]
pub struct Struct {
    id: lean_obj::Nat,
    r#type: crate::lean::expr::Expr,
    u: crate::lean::level::Level,
    is_preorder_inst: crate::lean::expr::Expr,
    le_inst: crate::lean::expr::Expr,
    #[lean("ltInst?")]
    lt_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("isPartialInst?")]
    is_partial_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("isLinearPreInst?")]
    is_linear_pre_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("lawfulOrderLTInst?")]
    lawful_order_lt_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("ringId?")]
    ring_id_q: crate::Option<lean_obj::Nat>,
    is_comm_ring: bool,
    #[lean("ringInst?")]
    ring_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("orderedRingInst?")]
    ordered_ring_inst_q: crate::Option<crate::lean::expr::Expr>,
    le_fn: crate::lean::expr::Expr,
    #[lean("ltFn?")]
    lt_fn_q: crate::Option<crate::lean::expr::Expr>,
    nodes: lean_obj::Obj,
    node_map: lean_obj::Obj,
    cnstrs: lean_obj::Obj,
    cnstrs_of: lean_obj::Obj,
    sources: lean_obj::Obj,
    targets: lean_obj::Obj,
    proofs: lean_obj::Obj,
    propagate: crate::List<ToPropagate>,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Order.TermMapEntry")]
#[derive(LeanInhabited)]
#[lean(default = <TermMapEntry as TermMapEntryApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub struct TermMapEntry {
    e: crate::lean::expr::Expr,
    h: crate::lean::expr::Expr,
    #[lean("α")]
    u3b1: crate::lean::expr::Expr,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Order.ToPropagate")]
#[derive(LeanInhabited)]
#[lean(default = <ToPropagate as ToPropagateApi>::eq_true(<Cnstr<lean_obj::Nat> as CnstrApi<lean_obj::Nat>>::mk(<CnstrKind as crate::derive::Inhabited>::default_value(), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Int::from_i64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), <Weight as crate::derive::Inhabited>::default_value(), <Weight as crate::derive::Inhabited>::default_value()))]
pub enum ToPropagate {
    EqTrue {
        c: Cnstr<lean_obj::Nat>,
        e: crate::lean::expr::Expr,
        u: lean_obj::Nat,
        v: lean_obj::Nat,
        k: Weight,
        #[lean("k'")]
        k_prime: Weight,
    },
    EqFalse {
        c: Cnstr<lean_obj::Nat>,
        e: crate::lean::expr::Expr,
        u: lean_obj::Nat,
        v: lean_obj::Nat,
        k: Weight,
        #[lean("k'")]
        k_prime: Weight,
    },
    Eq {
        u: lean_obj::Nat,
        v: lean_obj::Nat,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Order.Weight")]
#[derive(LeanInhabited)]
#[lean(default = <Weight as WeightApi>::mk(lean_obj::Int::from_i64(0), false))]
pub struct Weight {
    k: lean_obj::Int,
    strict: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Cnstr<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ProofInfo;
    pub struct State;
    pub struct Struct;
    pub struct TermMapEntry;
    pub struct ToPropagate;
    pub struct Weight;
}
