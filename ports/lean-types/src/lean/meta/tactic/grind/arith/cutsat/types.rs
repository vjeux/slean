//! Lean module `Lean.Meta.Tactic.Grind.Arith.Cutsat.Types`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.CooperSplit")]
pub struct CooperSplit {
    pred: CooperSplitPred,
    k: lean_obj::Nat,
    h: CooperSplitProof,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred")]
pub struct CooperSplitPred {
    left: bool,
    #[lean("c₁")]
    c1: LeCnstr,
    #[lean("c₂")]
    c2: LeCnstr,
    #[lean("c₃?")]
    c3_q: crate::Option<DvdCnstr>,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Cutsat.CooperSplitProof")]
pub enum CooperSplitProof {
    Dec {
        h: crate::lean::expr::FVarId,
    },
    Last {
        hs: lean_obj::LArray<crate::Prod<crate::lean::expr::FVarId, UnsatProof>>,
        dec_vars: lean_obj::LArray<crate::lean::expr::FVarId>,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr")]
pub struct DiseqCnstr {
    p: crate::init::data::int::linear::Poly,
    h: DiseqCnstrProof,
    #[lean("depth?")]
    depth_q: crate::Option<lean_obj::Nat>,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Cutsat.DiseqCnstrProof")]
pub enum DiseqCnstrProof {
    Core0 {
        a: crate::lean::expr::Expr,
        zero: crate::lean::expr::Expr,
    },
    Core {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        #[lean("p₁")]
        p1: crate::init::data::int::linear::Poly,
        #[lean("p₂")]
        p2: crate::init::data::int::linear::Poly,
    },
    CoreToInt {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        to_int_thm: crate::lean::expr::Expr,
        lhs: crate::init::data::int::linear::Expr,
        rhs: crate::init::data::int::linear::Expr,
    },
    Norm {
        c: DiseqCnstr,
    },
    DivCoeffs {
        c: DiseqCnstr,
    },
    Neg {
        c: DiseqCnstr,
    },
    Subst {
        x: lean_obj::Nat,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: DiseqCnstr,
    },
    Reorder {
        c: DiseqCnstr,
    },
    CommRingNorm {
        c: DiseqCnstr,
        e: crate::init::grind::ring::comm_solver::Expr,
        p: crate::init::grind::ring::comm_solver::Poly,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.DvdCnstr")]
pub struct DvdCnstr {
    d: lean_obj::Int,
    p: crate::init::data::int::linear::Poly,
    h: DvdCnstrProof,
    #[lean("depth?")]
    depth_q: crate::Option<lean_obj::Nat>,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Cutsat.DvdCnstrProof")]
#[lean(skip(Elim))]
pub enum DvdCnstrProof {
    Core {
        e: crate::lean::expr::Expr,
    },
    CoreOfNat {
        e: crate::lean::expr::Expr,
        thm: crate::lean::expr::Expr,
        d: lean_obj::Nat,
        a: crate::init::data::int::linear::Expr,
    },
    Norm {
        c: DvdCnstr,
    },
    DivCoeffs {
        c: DvdCnstr,
    },
    BmodCoeffs {
        c: DvdCnstr,
        a: lean_obj::Int,
    },
    SolveCombine {
        #[lean("c₁")]
        c1: DvdCnstr,
        #[lean("c₂")]
        c2: DvdCnstr,
    },
    SolveElim {
        #[lean("c₁")]
        c1: DvdCnstr,
        #[lean("c₂")]
        c2: DvdCnstr,
    },
    Elim {
        c: DvdCnstr,
    },
    OfEqZero {
        c: EqCnstr,
    },
    Subst {
        x: lean_obj::Nat,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: DvdCnstr,
    },
    #[lean("cooper₁", fn = cooper1)]
    Cooper1 {
        c: CooperSplit,
    },
    #[lean("cooper₂", fn = cooper2)]
    Cooper2 {
        c: CooperSplit,
    },
    Reorder {
        c: DvdCnstr,
    },
    CommRingNorm {
        c: DvdCnstr,
        e: crate::init::grind::ring::comm_solver::Expr,
        p: crate::init::grind::ring::comm_solver::Poly,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.EqCnstr")]
pub struct EqCnstr {
    p: crate::init::data::int::linear::Poly,
    h: EqCnstrProof,
    #[lean("depth?")]
    depth_q: crate::Option<lean_obj::Nat>,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Cutsat.EqCnstrProof")]
#[lean(skip(Elim))]
pub enum EqCnstrProof {
    Core0 {
        a: crate::lean::expr::Expr,
        zero: crate::lean::expr::Expr,
    },
    Core {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        #[lean("p₁")]
        p1: crate::init::data::int::linear::Poly,
        #[lean("p₂")]
        p2: crate::init::data::int::linear::Poly,
    },
    CoreToInt {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        to_int_thm: crate::lean::expr::Expr,
        lhs: crate::init::data::int::linear::Expr,
        rhs: crate::init::data::int::linear::Expr,
    },
    Hyp {
        h: crate::lean::expr::Expr,
        lhs: crate::init::data::int::linear::Expr,
        rhs: crate::init::data::int::linear::Expr,
    },
    Defn {
        e: crate::lean::expr::Expr,
        p: crate::init::data::int::linear::Poly,
    },
    DefnExpr {
        h: crate::lean::expr::Expr,
        x: lean_obj::Nat,
        #[lean("e'")]
        e_prime: crate::init::data::int::linear::Expr,
    },
    Norm {
        c: EqCnstr,
    },
    DivCoeffs {
        c: EqCnstr,
    },
    Subst {
        x: lean_obj::Nat,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: EqCnstr,
    },
    OfLeGe {
        #[lean("c₁")]
        c1: LeCnstr,
        #[lean("c₂")]
        c2: LeCnstr,
    },
    OfZeroDvd {
        c: DvdCnstr,
    },
    OfDvdDiv {
        c: DvdCnstr,
        e: crate::init::data::int::linear::Expr,
        x: lean_obj::Nat,
        t: crate::lean::expr::Expr,
    },
    Reorder {
        c: EqCnstr,
    },
    CommRingNorm {
        c: EqCnstr,
        e: crate::init::grind::ring::comm_solver::Expr,
        p: crate::init::grind::ring::comm_solver::Poly,
    },
    DefnCommRing {
        e: crate::lean::expr::Expr,
        p: crate::init::data::int::linear::Poly,
        re: crate::init::grind::ring::comm_solver::Expr,
        rp: crate::init::grind::ring::comm_solver::Poly,
        #[lean("p'")]
        p_prime: crate::init::data::int::linear::Poly,
    },
    DefnExprCommRing {
        h: crate::lean::expr::Expr,
        x: lean_obj::Nat,
        #[lean("e'")]
        e_prime: crate::init::data::int::linear::Expr,
        p: crate::init::data::int::linear::Poly,
        re: crate::init::grind::ring::comm_solver::Expr,
        rp: crate::init::grind::ring::comm_solver::Poly,
        #[lean("p'")]
        p_prime: crate::init::data::int::linear::Poly,
    },
    Mul {
        #[lean("a?")]
        a_q: crate::Option<crate::lean::expr::Expr>,
        cs: lean_obj::LArray<
            crate::Prod<crate::lean::expr::Expr, crate::Prod<lean_obj::Int, EqCnstr>>,
        >,
    },
    Div {
        k: lean_obj::Int,
        #[lean("y?")]
        y_q: crate::Option<lean_obj::Nat>,
        c: EqCnstr,
    },
    Mod {
        k: lean_obj::Int,
        #[lean("y?")]
        y_q: crate::Option<lean_obj::Nat>,
        c: EqCnstr,
    },
    Pow {
        ka: lean_obj::Int,
        #[lean("ca?")]
        ca_q: crate::Option<EqCnstr>,
        kb: lean_obj::Nat,
        #[lean("cb?")]
        cb_q: crate::Option<EqCnstr>,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.LeCnstr")]
pub struct LeCnstr {
    p: crate::init::data::int::linear::Poly,
    h: LeCnstrProof,
    #[lean("depth?")]
    depth_q: crate::Option<lean_obj::Nat>,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Cutsat.LeCnstrProof")]
#[lean(skip(Elim))]
pub enum LeCnstrProof {
    Core {
        e: crate::lean::expr::Expr,
    },
    CoreNeg {
        e: crate::lean::expr::Expr,
        p: crate::init::data::int::linear::Poly,
    },
    CoreToInt {
        e: crate::lean::expr::Expr,
        pos: bool,
        to_int_thm: crate::lean::expr::Expr,
        lhs: crate::init::data::int::linear::Expr,
        rhs: crate::init::data::int::linear::Expr,
    },
    CoreExpr {
        e: crate::lean::expr::Expr,
        pos: bool,
        lhs: crate::init::data::int::linear::Expr,
        rhs: crate::init::data::int::linear::Expr,
    },
    OfNatNonneg {
        a: crate::lean::expr::Expr,
    },
    Hyp {
        h: crate::lean::expr::Expr,
        lhs: crate::init::data::int::linear::Expr,
        rhs: crate::init::data::int::linear::Expr,
    },
    Bound {
        h: crate::lean::expr::Expr,
    },
    Dec {
        h: crate::lean::expr::FVarId,
    },
    Norm {
        c: LeCnstr,
    },
    DivCoeffs {
        c: LeCnstr,
    },
    Combine {
        #[lean("c₁")]
        c1: LeCnstr,
        #[lean("c₂")]
        c2: LeCnstr,
    },
    CombineDivCoeffs {
        #[lean("c₁")]
        c1: LeCnstr,
        #[lean("c₂")]
        c2: LeCnstr,
        k: lean_obj::Int,
    },
    Subst {
        x: lean_obj::Nat,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: LeCnstr,
    },
    OfLeDiseq {
        #[lean("c₁")]
        c1: LeCnstr,
        #[lean("c₂")]
        c2: DiseqCnstr,
    },
    OfDiseqSplit {
        #[lean("c₁")]
        c1: DiseqCnstr,
        dec_var: crate::lean::expr::FVarId,
        h: UnsatProof,
        dec_vars: lean_obj::LArray<crate::lean::expr::FVarId>,
    },
    Cooper {
        c: CooperSplit,
    },
    DvdTightMod {
        #[lean("c₁")]
        c1: DvdCnstr,
        #[lean("c₂")]
        c2: LeCnstr,
        t: lean_obj::Int,
        g: lean_obj::Int,
    },
    OrHull {
        e: crate::lean::expr::Expr,
        alts: lean_obj::LArray<OrHullAlt>,
    },
    Reorder {
        c: LeCnstr,
    },
    CommRingNorm {
        c: LeCnstr,
        e: crate::init::grind::ring::comm_solver::Expr,
        p: crate::init::grind::ring::comm_solver::Poly,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.OrHullAlt")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <OrHullAlt as OrHullAltApi>::mk(<crate::List<crate::Boxed<bool>> as crate::ListApi<_>>::nil(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::init::data::int::linear::Expr as crate::derive::Inhabited>::default_value(), <crate::init::data::int::linear::Expr as crate::derive::Inhabited>::default_value(), <OrHullKind as crate::derive::Inhabited>::default_value(), lean_obj::Int::from_i64(0)))]
pub struct OrHullAlt {
    path: crate::List<crate::Boxed<bool>>,
    #[lean("toIntThm?")]
    to_int_thm_q: crate::Option<crate::lean::expr::Expr>,
    lhs: crate::init::data::int::linear::Expr,
    rhs: crate::init::data::int::linear::Expr,
    #[lean(scalar = u8)]
    kind: OrHullKind,
    k: lean_obj::Int,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Cutsat.OrHullKind")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), skip(Elim))]
#[lean(default = crate::lean::meta::tactic::grind::arith::cutsat::types::OrHullKind::Le)]
pub enum OrHullKind {
    Le,
    Eq,
    EqNeg,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.State")]
#[derive(LeanInhabited)]
#[lean(default = <State as StateApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), <crate::List<lean_obj::Nat> as crate::ListApi<_>>::nil(), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Nat::from_u64(0), false, lean_obj::Nat::from_u64(0), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Nat::from_u64(0), <crate::Option<UnsatProof> as crate::OptionApi<_>>::none(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), false, lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct State {
    vars: lean_obj::Obj,
    var_map: lean_obj::Obj,
    vars_history: lean_obj::Obj,
    nat_to_int_map: lean_obj::Obj,
    nat_def: lean_obj::Obj,
    dvds: lean_obj::Obj,
    lowers: lean_obj::Obj,
    uppers: lean_obj::Obj,
    diseqs: lean_obj::Obj,
    elim_eqs: lean_obj::Obj,
    active: lean_obj::Obj,
    elim_stack: crate::List<lean_obj::Nat>,
    occurs: lean_obj::Obj,
    assignment: lean_obj::Obj,
    next_cnstr_id: lean_obj::Nat,
    case_splits: bool,
    steps: lean_obj::Nat,
    penalties: lean_obj::Obj,
    num_reorder_requests: lean_obj::Nat,
    #[lean("conflict?")]
    conflict_q: crate::Option<UnsatProof>,
    diseq_splits: lean_obj::Obj,
    div_mod: lean_obj::Obj,
    used_comm_ring: bool,
    nonlinear_occs: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Cutsat.UnsatProof")]
pub enum UnsatProof {
    Dvd {
        c: DvdCnstr,
    },
    Le {
        c: LeCnstr,
    },
    Eq {
        c: EqCnstr,
    },
    Diseq {
        c: DiseqCnstr,
    },
    Cooper {
        #[lean("c₁")]
        c1: LeCnstr,
        #[lean("c₂")]
        c2: LeCnstr,
        #[lean("c₃")]
        c3: DvdCnstr,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CooperSplit;
    pub struct CooperSplitPred;
    pub struct CooperSplitProof;
    pub struct DiseqCnstr;
    pub struct DiseqCnstrProof;
    pub struct DvdCnstr;
    pub struct DvdCnstrProof;
    pub struct EqCnstr;
    pub struct EqCnstrProof;
    pub struct LeCnstr;
    pub struct LeCnstrProof;
    pub struct OrHullAlt;
    pub struct State;
    pub struct UnsatProof;
}
