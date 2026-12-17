//! Lean module `Lean.Meta.Tactic.Grind.Arith.Linear.Types`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Linear.DiseqCnstr")]
pub struct DiseqCnstr {
    p: crate::init::grind::ordered::linarith::Poly,
    h: DiseqCnstrProof,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Linear.DiseqCnstrProof")]
pub enum DiseqCnstrProof {
    Core {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        lhs: crate::init::grind::ordered::linarith::Expr,
        rhs: crate::init::grind::ordered::linarith::Expr,
    },
    Ring {
        c: RingDiseqCnstr,
        lhs: crate::init::grind::ordered::linarith::Expr,
    },
    CoreOfNat {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        nat_struct_id: lean_obj::Nat,
        lhs: crate::init::grind::ordered::linarith::Expr,
        rhs: crate::init::grind::ordered::linarith::Expr,
    },
    Neg {
        c: DiseqCnstr,
    },
    Subst {
        #[lean("k₁")]
        k1: lean_obj::Int,
        #[lean("k₂")]
        k2: lean_obj::Int,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: DiseqCnstr,
    },
    Subst1 {
        k: lean_obj::Int,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: DiseqCnstr,
    },
    OneNeZero,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Linear.EqCnstr")]
pub struct EqCnstr {
    p: crate::init::grind::ordered::linarith::Poly,
    h: EqCnstrProof,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Linear.EqCnstrProof")]
pub enum EqCnstrProof {
    Core {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        lhs: crate::init::grind::ordered::linarith::Expr,
        rhs: crate::init::grind::ordered::linarith::Expr,
    },
    CoreCommRing {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        ra: crate::init::grind::ring::comm_solver::Expr,
        rb: crate::init::grind::ring::comm_solver::Expr,
        p: crate::init::grind::ring::comm_solver::Poly,
        #[lean("lhs'")]
        lhs_prime: crate::init::grind::ordered::linarith::Expr,
    },
    CoreOfNat {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        nat_struct_id: lean_obj::Nat,
        lhs: crate::init::grind::ordered::linarith::Expr,
        rhs: crate::init::grind::ordered::linarith::Expr,
    },
    Neg {
        c: EqCnstr,
    },
    Coeff {
        k: lean_obj::Nat,
        c: EqCnstr,
    },
    Subst {
        x: lean_obj::Nat,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: EqCnstr,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Linear.IneqCnstr")]
pub struct IneqCnstr {
    p: crate::init::grind::ordered::linarith::Poly,
    strict: bool,
    h: IneqCnstrProof,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Linear.IneqCnstrProof")]
pub enum IneqCnstrProof {
    Core {
        e: crate::lean::expr::Expr,
        lhs: crate::init::grind::ordered::linarith::Expr,
        rhs: crate::init::grind::ordered::linarith::Expr,
    },
    NotCore {
        e: crate::lean::expr::Expr,
        lhs: crate::init::grind::ordered::linarith::Expr,
        rhs: crate::init::grind::ordered::linarith::Expr,
    },
    Ring {
        c: RingIneqCnstr,
        lhs: crate::init::grind::ordered::linarith::Expr,
    },
    CoreOfNat {
        e: crate::lean::expr::Expr,
        nat_struct_id: lean_obj::Nat,
        lhs: crate::init::grind::ordered::linarith::Expr,
        rhs: crate::init::grind::ordered::linarith::Expr,
    },
    NotCoreOfNat {
        e: crate::lean::expr::Expr,
        nat_struct_id: lean_obj::Nat,
        lhs: crate::init::grind::ordered::linarith::Expr,
        rhs: crate::init::grind::ordered::linarith::Expr,
    },
    Combine {
        #[lean("c₁")]
        c1: IneqCnstr,
        #[lean("c₂")]
        c2: IneqCnstr,
    },
    Norm {
        #[lean("c₁")]
        c1: IneqCnstr,
        k: lean_obj::Nat,
    },
    Dec {
        h: crate::lean::expr::FVarId,
    },
    OfDiseqSplit {
        #[lean("c₁")]
        c1: DiseqCnstr,
        dec_var: crate::lean::expr::FVarId,
        h: UnsatProof,
        dec_vars: lean_obj::LArray<crate::lean::expr::FVarId>,
    },
    OneGtZero,
    OfEq {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        la: crate::init::grind::ordered::linarith::Expr,
        lb: crate::init::grind::ordered::linarith::Expr,
    },
    OfEqOfNat {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        nat_struct_id: lean_obj::Nat,
        la: crate::init::grind::ordered::linarith::Expr,
        lb: crate::init::grind::ordered::linarith::Expr,
    },
    RingEq {
        c: RingEqCnstr,
        lhs: crate::init::grind::ordered::linarith::Expr,
    },
    Subst {
        x: lean_obj::Nat,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: IneqCnstr,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Linear.NatStruct")]
pub struct NatStruct {
    id: lean_obj::Nat,
    struct_id: lean_obj::Nat,
    r#type: crate::lean::expr::Expr,
    u: crate::lean::level::Level,
    nat_module_inst: crate::lean::expr::Expr,
    #[lean("leInst?")]
    le_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("ltInst?")]
    lt_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("lawfulOrderLTInst?")]
    lawful_order_lt_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("isPreorderInst?")]
    is_preorder_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("orderedAddInst?")]
    ordered_add_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("isLinearInst?")]
    is_linear_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("addRightCancelInst?")]
    add_right_cancel_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("rfl_q")]
    rfl_q: crate::lean::expr::Expr,
    zero: crate::lean::expr::Expr,
    to_q_fn: crate::lean::expr::Expr,
    add_fn: crate::lean::expr::Expr,
    smul_fn: crate::lean::expr::Expr,
    term_map: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Linear.RingDiseqCnstr")]
pub struct RingDiseqCnstr {
    p: crate::init::grind::ring::comm_solver::Poly,
    h: RingDiseqCnstrProof,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Linear.RingDiseqCnstrProof")]
pub enum RingDiseqCnstrProof {
    Core {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        ra: crate::init::grind::ring::comm_solver::Expr,
        rb: crate::init::grind::ring::comm_solver::Expr,
    },
    CancelDen {
        c: RingDiseqCnstr,
        val: lean_obj::Int,
        x: lean_obj::Nat,
        n: lean_obj::Nat,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Linear.RingEqCnstr")]
pub struct RingEqCnstr {
    p: crate::init::grind::ring::comm_solver::Poly,
    h: RingEqCnstrProof,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Linear.RingEqCnstrProof")]
pub enum RingEqCnstrProof {
    Core {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        ra: crate::init::grind::ring::comm_solver::Expr,
        rb: crate::init::grind::ring::comm_solver::Expr,
    },
    Symm {
        c: RingEqCnstr,
    },
    CancelDen {
        c: RingEqCnstr,
        val: lean_obj::Int,
        x: lean_obj::Nat,
        n: lean_obj::Nat,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Linear.RingIneqCnstr")]
pub struct RingIneqCnstr {
    p: crate::init::grind::ring::comm_solver::Poly,
    strict: bool,
    h: RingIneqCnstrProof,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Linear.RingIneqCnstrProof")]
pub enum RingIneqCnstrProof {
    Core {
        e: crate::lean::expr::Expr,
        lhs: crate::init::grind::ring::comm_solver::Expr,
        rhs: crate::init::grind::ring::comm_solver::Expr,
    },
    NotCore {
        e: crate::lean::expr::Expr,
        lhs: crate::init::grind::ring::comm_solver::Expr,
        rhs: crate::init::grind::ring::comm_solver::Expr,
    },
    CancelDen {
        c: RingIneqCnstr,
        val: lean_obj::Int,
        x: lean_obj::Nat,
        n: lean_obj::Nat,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Linear.State")]
#[derive(LeanInhabited)]
#[lean(default = <State as StateApi>::mk(<lean_obj::LArray<Struct>>::new(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), <lean_obj::LArray<NatStruct>>::new(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct State {
    structs: lean_obj::LArray<Struct>,
    type_id_of: lean_obj::Obj,
    expr_to_struct_id: lean_obj::Obj,
    expr_to_struct_id_entries: lean_obj::Obj,
    forbidden_nat_modules: lean_obj::Obj,
    nat_structs: lean_obj::LArray<NatStruct>,
    nat_type_id_of: lean_obj::Obj,
    expr_to_nat_struct_id: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Linear.Struct")]
#[derive(LeanInhabited)]
#[lean(default = <Struct as StructApi>::mk(lean_obj::Nat::from_u64(0), <crate::Option<lean_obj::Nat> as crate::OptionApi<_>>::none(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::level::Level as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>> as crate::OptionApi<_>>::none(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), false, <crate::Option<UnsatProof> as crate::OptionApi<_>>::none(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), <crate::List<lean_obj::Nat> as crate::ListApi<_>>::nil(), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0)))))]
pub struct Struct {
    id: lean_obj::Nat,
    #[lean("ringId?")]
    ring_id_q: crate::Option<lean_obj::Nat>,
    r#type: crate::lean::expr::Expr,
    u: crate::lean::level::Level,
    int_module_inst: crate::lean::expr::Expr,
    #[lean("leInst?")]
    le_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("ltInst?")]
    lt_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("lawfulOrderLTInst?")]
    lawful_order_lt_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("isPreorderInst?")]
    is_preorder_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("orderedAddInst?")]
    ordered_add_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("isLinearInst?")]
    is_linear_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("noNatDivInst?")]
    no_nat_div_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("ringInst?")]
    ring_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("commRingInst?")]
    comm_ring_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("orderedRingInst?")]
    ordered_ring_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("fieldInst?")]
    field_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("charInst?")]
    char_inst_q: crate::Option<crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>>,
    zero: crate::lean::expr::Expr,
    of_nat_zero: crate::lean::expr::Expr,
    #[lean("one?")]
    one_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("leFn?")]
    le_fn_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("ltFn?")]
    lt_fn_q: crate::Option<crate::lean::expr::Expr>,
    add_fn: crate::lean::expr::Expr,
    zsmul_fn: crate::lean::expr::Expr,
    nsmul_fn: crate::lean::expr::Expr,
    #[lean("zsmulFn?")]
    zsmul_fn_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("nsmulFn?")]
    nsmul_fn_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("homomulFn?")]
    homomul_fn_q: crate::Option<crate::lean::expr::Expr>,
    sub_fn: crate::lean::expr::Expr,
    neg_fn: crate::lean::expr::Expr,
    vars: lean_obj::Obj,
    var_map: lean_obj::Obj,
    lowers: lean_obj::Obj,
    uppers: lean_obj::Obj,
    diseqs: lean_obj::Obj,
    assignment: lean_obj::Obj,
    case_splits: bool,
    #[lean("conflict?")]
    conflict_q: crate::Option<UnsatProof>,
    diseq_splits: lean_obj::Obj,
    elim_eqs: lean_obj::Obj,
    elim_stack: crate::List<lean_obj::Nat>,
    occurs: lean_obj::Obj,
    ignored: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Linear.UnsatProof")]
pub enum UnsatProof {
    Diseq { c: DiseqCnstr },
    Lt { c: IneqCnstr },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DiseqCnstr;
    pub struct DiseqCnstrProof;
    pub struct EqCnstr;
    pub struct EqCnstrProof;
    pub struct IneqCnstr;
    pub struct IneqCnstrProof;
    pub struct NatStruct;
    pub struct RingDiseqCnstr;
    pub struct RingDiseqCnstrProof;
    pub struct RingEqCnstr;
    pub struct RingEqCnstrProof;
    pub struct RingIneqCnstr;
    pub struct RingIneqCnstrProof;
    pub struct State;
    pub struct Struct;
    pub struct UnsatProof;
}
