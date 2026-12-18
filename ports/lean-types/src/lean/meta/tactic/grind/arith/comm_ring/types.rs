//! Lean module `Lean.Meta.Tactic.Grind.Arith.CommRing.Types`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.CommRing.CommRingState")]
#[derive(LeanInhabited)]
#[lean(default = <CommRingState as CommRingStateApi>::mk(<RingState as crate::derive::Inhabited>::default_value(), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), <crate::lean_std::data::tree_set::basic::TreeSet<EqCnstr> as crate::lean_std::data::tree_set::basic::TreeSetApi<EqCnstr>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<EqCnstr, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<EqCnstr, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<EqCnstr, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<EqCnstr, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<EqCnstr, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<EqCnstr, lean_obj::Obj>>::leaf()))), <crate::List<EqCnstr> as crate::ListApi<_>>::nil(), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), false, lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Nat::from_u64(0), <crate::Option<EqCnstr> as crate::OptionApi<_>>::none(), false))]
pub struct CommRingState {
    to_ring_state: RingState,
    denote_entries: lean_obj::Obj,
    next_id: lean_obj::Nat,
    steps: lean_obj::Nat,
    queue: crate::lean_std::data::tree_set::basic::TreeSet<EqCnstr>,
    basis: crate::List<EqCnstr>,
    diseqs: lean_obj::Obj,
    recheck: bool,
    inv_set: lean_obj::Obj,
    pow_identity_var_count: lean_obj::Nat,
    #[lean("numEq0?")]
    num_eq0_q: crate::Option<EqCnstr>,
    num_eq0_updated: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.CommRing.DiseqCnstr")]
pub struct DiseqCnstr {
    lhs: crate::lean::expr::Expr,
    rhs: crate::lean::expr::Expr,
    rlhs: crate::init::grind::ring::comm_solver::Expr,
    rrhs: crate::init::grind::ring::comm_solver::Expr,
    d: PolyDerivation,
    #[lean("ofSemiring?")]
    of_semiring_q: crate::Option<
        crate::Prod<
            crate::init::grind::ring::comm_solver::Expr,
            crate::init::grind::ring::comm_solver::Expr,
        >,
    >,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.CommRing.EqCnstr")]
pub struct EqCnstr {
    p: crate::init::grind::ring::comm_solver::Poly,
    h: EqCnstrProof,
    sugar: lean_obj::Nat,
    id: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.CommRing.EqCnstrProof")]
pub enum EqCnstrProof {
    Core {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        ra: crate::init::grind::ring::comm_solver::Expr,
        rb: crate::init::grind::ring::comm_solver::Expr,
    },
    CoreS {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        sa: crate::init::grind::ring::comm_solver::Expr,
        sb: crate::init::grind::ring::comm_solver::Expr,
        ra: crate::init::grind::ring::comm_solver::Expr,
        rb: crate::init::grind::ring::comm_solver::Expr,
    },
    Superpose {
        #[lean("k₁")]
        k1: lean_obj::Int,
        #[lean("m₁")]
        m1: crate::init::grind::ring::comm_solver::Mon,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("k₂")]
        k2: lean_obj::Int,
        #[lean("m₂")]
        m2: crate::init::grind::ring::comm_solver::Mon,
        #[lean("c₂")]
        c2: EqCnstr,
    },
    Simp {
        #[lean("k₁")]
        k1: lean_obj::Int,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("k₂")]
        k2: lean_obj::Int,
        #[lean("m₂")]
        m2: crate::init::grind::ring::comm_solver::Mon,
        #[lean("c₂")]
        c2: EqCnstr,
    },
    Mul {
        k: lean_obj::Int,
        e: EqCnstr,
    },
    Div {
        k: lean_obj::Int,
        e: EqCnstr,
    },
    Gcd {
        a: lean_obj::Int,
        b: lean_obj::Int,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: EqCnstr,
    },
    NumEq0 {
        k: lean_obj::Nat,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: EqCnstr,
    },
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.CommRing.PolyDerivation")]
pub enum PolyDerivation {
    Input {
        p: crate::init::grind::ring::comm_solver::Poly,
    },
    Step {
        p: crate::init::grind::ring::comm_solver::Poly,
        #[lean("k₁")]
        k1: lean_obj::Int,
        d: PolyDerivation,
        #[lean("k₂")]
        k2: lean_obj::Int,
        #[lean("m₂")]
        m2: crate::init::grind::ring::comm_solver::Mon,
        c: EqCnstr,
    },
    NormEq0 {
        p: crate::init::grind::ring::comm_solver::Poly,
        d: PolyDerivation,
        c: EqCnstr,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.CommRing.RingState")]
#[derive(LeanInhabited)]
#[lean(default = <RingState as RingStateApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), false))]
pub struct RingState {
    vars: lean_obj::Obj,
    var_map: lean_obj::Obj,
    denote: lean_obj::Obj,
    nat_cast_set: lean_obj::Obj,
    nat_casts: lean_obj::Obj,
    has_int_cast: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.CommRing.SemiringState")]
#[derive(LeanInhabited)]
#[lean(default = <SemiringState as SemiringStateApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct SemiringState {
    denote: lean_obj::Obj,
    vars: lean_obj::Obj,
    var_map: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.CommRing.State")]
#[derive(LeanInhabited)]
#[lean(default = <State as StateApi>::mk(<lean_obj::LArray<CommRingState>>::new(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), <lean_obj::LArray<SemiringState>>::new(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), <lean_obj::LArray<RingState>>::new(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), <lean_obj::LArray<SemiringState>>::new(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Nat::from_u64(0), false))]
pub struct State {
    rings: lean_obj::LArray<CommRingState>,
    expr_to_ring_id: lean_obj::Obj,
    semirings: lean_obj::LArray<SemiringState>,
    expr_to_semiring_id: lean_obj::Obj,
    nc_rings: lean_obj::LArray<RingState>,
    #[lean("exprToNCRingId")]
    expr_to_nc_ring_id: lean_obj::Obj,
    nc_semirings: lean_obj::LArray<SemiringState>,
    #[lean("exprToNCSemiringId")]
    expr_to_nc_semiring_id: lean_obj::Obj,
    steps: lean_obj::Nat,
    reported_max_degree_issue: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CommRingState;
    pub struct DiseqCnstr;
    pub struct EqCnstr;
    pub struct EqCnstrProof;
    pub struct PolyDerivation;
    pub struct RingState;
    pub struct SemiringState;
    pub struct State;
}
