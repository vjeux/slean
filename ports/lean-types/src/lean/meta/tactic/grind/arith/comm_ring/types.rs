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
#[lean(default = <RingState as RingStateApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct RingState {
    vars: lean_obj::Obj,
    var_map: lean_obj::Obj,
    denote: lean_obj::Obj,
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
#[lean(default = <crate::lean::meta::tactic::grind::arith::comm_ring::types::State as crate::lean::meta::tactic::grind::arith::comm_ring::types::StateApi>::mk(<lean_obj::LArray<crate::lean::meta::tactic::grind::arith::comm_ring::types::CommRing>>::new(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), <lean_obj::LArray<crate::lean::meta::tactic::grind::arith::comm_ring::types::CommSemiring>>::new(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), <lean_obj::LArray<crate::lean::meta::tactic::grind::arith::comm_ring::types::Ring>>::new(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), <lean_obj::LArray<crate::lean::meta::tactic::grind::arith::comm_ring::types::Semiring>>::new(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Nat::from_u64(0), false))]
pub struct State {
    rings: lean_obj::LArray<CommRing>,
    type_id_of: lean_obj::Obj,
    expr_to_ring_id: lean_obj::Obj,
    semirings: lean_obj::LArray<CommSemiring>,
    stype_id_of: lean_obj::Obj,
    expr_to_semiring_id: lean_obj::Obj,
    nc_rings: lean_obj::LArray<Ring>,
    #[lean("exprToNCRingId")]
    expr_to_nc_ring_id: lean_obj::Obj,
    nctype_id_of: lean_obj::Obj,
    nc_semirings: lean_obj::LArray<Semiring>,
    #[lean("exprToNCSemiringId")]
    expr_to_nc_semiring_id: lean_obj::Obj,
    ncstype_id_of: lean_obj::Obj,
    steps: lean_obj::Nat,
    reported_max_degree_issue: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.CommRing.Ring")]
#[derive(LeanInhabited)]
#[lean(default = <crate::lean::meta::tactic::grind::arith::comm_ring::types::Ring as crate::lean::meta::tactic::grind::arith::comm_ring::types::RingApi>::mk(lean_obj::Nat::from_u64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::level::Level as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct Ring {
    id: lean_obj::Nat,
    r#type: crate::lean::expr::Expr,
    u: crate::lean::level::Level,
    ring_inst: crate::lean::expr::Expr,
    semiring_inst: crate::lean::expr::Expr,
    #[lean("charInst?")]
    char_inst_q: crate::Option<crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>>,
    #[lean("addFn?")]
    add_fn_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("mulFn?")]
    mul_fn_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("subFn?")]
    sub_fn_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("negFn?")]
    neg_fn_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("powFn?")]
    pow_fn_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("intCastFn?")]
    int_cast_fn_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("natCastFn?")]
    nat_cast_fn_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("one?")]
    one_q: crate::Option<crate::lean::expr::Expr>,
    vars: lean_obj::Obj,
    var_map: lean_obj::Obj,
    denote: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.CommRing.Semiring")]
#[derive(LeanInhabited)]
#[lean(default = <crate::lean::meta::tactic::grind::arith::comm_ring::types::Semiring as crate::lean::meta::tactic::grind::arith::comm_ring::types::SemiringApi>::mk(lean_obj::Nat::from_u64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::level::Level as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct Semiring {
    id: lean_obj::Nat,
    r#type: crate::lean::expr::Expr,
    u: crate::lean::level::Level,
    semiring_inst: crate::lean::expr::Expr,
    #[lean("addFn?")]
    add_fn_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("mulFn?")]
    mul_fn_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("powFn?")]
    pow_fn_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("natCastFn?")]
    nat_cast_fn_q: crate::Option<crate::lean::expr::Expr>,
    denote: lean_obj::Obj,
    vars: lean_obj::Obj,
    var_map: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.CommRing.CommRing")]
#[derive(LeanInhabited)]
#[lean(default = <crate::lean::meta::tactic::grind::arith::comm_ring::types::CommRing as crate::lean::meta::tactic::grind::arith::comm_ring::types::CommRingApi>::mk(<crate::lean::meta::tactic::grind::arith::comm_ring::types::Ring as crate::derive::Inhabited>::default_value(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::Nat> as crate::OptionApi<_>>::none(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::Prod<crate::lean::expr::Expr, crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>>> as crate::OptionApi<_>>::none(), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), <crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr> as crate::lean_std::data::tree_set::basic::TreeSetApi<crate::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr, lean_obj::Obj>>::leaf()))), <crate::List<crate::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr> as crate::ListApi<_>>::nil(), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), false, lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Nat::from_u64(0), <crate::Option<crate::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr> as crate::OptionApi<_>>::none(), false))]
pub struct CommRing {
    to_ring: crate::lean::meta::tactic::grind::arith::comm_ring::types::Ring,
    #[lean("invFn?")]
    inv_fn_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("semiringId?")]
    semiring_id_q: crate::Option<lean_obj::Nat>,
    comm_semiring_inst: crate::lean::expr::Expr,
    comm_ring_inst: crate::lean::expr::Expr,
    #[lean("noZeroDivInst?")]
    no_zero_div_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("fieldInst?")]
    field_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("powIdentityInst?")]
    pow_identity_inst_q: crate::Option<
        crate::Prod<crate::lean::expr::Expr, crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>>,
    >,
    denote_entries: lean_obj::Obj,
    next_id: lean_obj::Nat,
    steps: lean_obj::Nat,
    queue: crate::lean_std::data::tree_set::basic::TreeSet<
        crate::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr,
    >,
    basis: crate::List<crate::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr>,
    diseqs: lean_obj::Obj,
    recheck: bool,
    inv_set: lean_obj::Obj,
    pow_identity_var_count: lean_obj::Nat,
    #[lean("numEq0?")]
    num_eq0_q: crate::Option<crate::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr>,
    num_eq0_updated: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.CommRing.CommSemiring")]
#[derive(LeanInhabited)]
#[lean(default = <crate::lean::meta::tactic::grind::arith::comm_ring::types::CommSemiring as crate::lean::meta::tactic::grind::arith::comm_ring::types::CommSemiringApi>::mk(<crate::lean::meta::tactic::grind::arith::comm_ring::types::Semiring as crate::derive::Inhabited>::default_value(), lean_obj::Nat::from_u64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::Option<crate::lean::expr::Expr>> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none()))]
pub struct CommSemiring {
    to_semiring: crate::lean::meta::tactic::grind::arith::comm_ring::types::Semiring,
    ring_id: lean_obj::Nat,
    comm_semiring_inst: crate::lean::expr::Expr,
    #[lean("addRightCancelInst?")]
    add_right_cancel_inst_q: crate::Option<crate::Option<crate::lean::expr::Expr>>,
    #[lean("toQFn?")]
    to_q_fn_q: crate::Option<crate::lean::expr::Expr>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CommSemiring;
    pub struct CommRing;
    pub struct Semiring;
    pub struct Ring;
    pub struct CommRingState;
    pub struct DiseqCnstr;
    pub struct EqCnstr;
    pub struct EqCnstrProof;
    pub struct PolyDerivation;
    pub struct RingState;
    pub struct SemiringState;
    pub struct State;
}
