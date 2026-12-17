//! Lean module `Lean.Meta.Tactic.Grind.AC.Types`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.AC.DiseqCnstr")]
pub struct DiseqCnstr {
    lhs: crate::init::grind::ac::Seq,
    rhs: crate::init::grind::ac::Seq,
    h: DiseqCnstrProof,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.AC.DiseqCnstrProof")]
pub enum DiseqCnstrProof {
    Core {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        ea: crate::init::grind::ac::Expr,
        eb: crate::init::grind::ac::Expr,
    },
    #[lean("erase_dup")]
    EraseDup {
        c: DiseqCnstr,
    },
    Erase0 {
        c: DiseqCnstr,
    },
    #[lean("simp_exact")]
    SimpExact {
        lhs: bool,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: DiseqCnstr,
    },
    #[lean("simp_ac")]
    SimpAc {
        lhs: bool,
        s: crate::init::grind::ac::Seq,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: DiseqCnstr,
    },
    #[lean("simp_suffix")]
    SimpSuffix {
        lhs: bool,
        s: crate::init::grind::ac::Seq,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: DiseqCnstr,
    },
    #[lean("simp_prefix")]
    SimpPrefix {
        lhs: bool,
        s: crate::init::grind::ac::Seq,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: DiseqCnstr,
    },
    #[lean("simp_middle")]
    SimpMiddle {
        lhs: bool,
        #[lean("s₁")]
        s1: crate::init::grind::ac::Seq,
        #[lean("s₂")]
        s2: crate::init::grind::ac::Seq,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: DiseqCnstr,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.AC.EqCnstr")]
pub struct EqCnstr {
    lhs: crate::init::grind::ac::Seq,
    rhs: crate::init::grind::ac::Seq,
    h: EqCnstrProof,
    id: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.AC.EqCnstrProof")]
pub enum EqCnstrProof {
    Core {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        ea: crate::init::grind::ac::Expr,
        eb: crate::init::grind::ac::Expr,
    },
    #[lean("erase_dup")]
    EraseDup {
        c: EqCnstr,
    },
    Erase0 {
        c: EqCnstr,
    },
    Swap {
        c: EqCnstr,
    },
    #[lean("simp_exact")]
    SimpExact {
        lhs: bool,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: EqCnstr,
    },
    #[lean("simp_ac")]
    SimpAc {
        lhs: bool,
        s: crate::init::grind::ac::Seq,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: EqCnstr,
    },
    #[lean("simp_suffix")]
    SimpSuffix {
        lhs: bool,
        s: crate::init::grind::ac::Seq,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: EqCnstr,
    },
    #[lean("simp_prefix")]
    SimpPrefix {
        lhs: bool,
        s: crate::init::grind::ac::Seq,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: EqCnstr,
    },
    #[lean("simp_middle")]
    SimpMiddle {
        lhs: bool,
        #[lean("s₁")]
        s1: crate::init::grind::ac::Seq,
        #[lean("s₂")]
        s2: crate::init::grind::ac::Seq,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: EqCnstr,
    },
    #[lean("superpose_ac")]
    SuperposeAc {
        #[lean("r₁")]
        r1: crate::init::grind::ac::Seq,
        c: crate::init::grind::ac::Seq,
        #[lean("r₂")]
        r2: crate::init::grind::ac::Seq,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: EqCnstr,
    },
    Superpose {
        p: crate::init::grind::ac::Seq,
        s: crate::init::grind::ac::Seq,
        c: crate::init::grind::ac::Seq,
        #[lean("c₁")]
        c1: EqCnstr,
        #[lean("c₂")]
        c2: EqCnstr,
    },
    #[lean("superpose_ac_idempotent")]
    SuperposeAcIdempotent {
        x: lean_obj::Nat,
        #[lean("c₁")]
        c1: EqCnstr,
    },
    #[lean("superpose_head_idempotent")]
    SuperposeHeadIdempotent {
        x: lean_obj::Nat,
        #[lean("c₁")]
        c1: EqCnstr,
    },
    #[lean("superpose_tail_idempotent")]
    SuperposeTailIdempotent {
        x: lean_obj::Nat,
        #[lean("c₁")]
        c1: EqCnstr,
    },
    Refl {
        s: crate::init::grind::ac::Seq,
    },
    #[lean("erase_dup_rhs")]
    EraseDupRhs {
        c: EqCnstr,
    },
    #[lean("erase0_rhs")]
    Erase0Rhs {
        c: EqCnstr,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.AC.State")]
#[derive(LeanInhabited)]
#[lean(default = <State as StateApi>::mk(<lean_obj::LArray<Struct>>::new(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Nat::from_u64(0)))]
pub struct State {
    structs: lean_obj::LArray<Struct>,
    op_id_of: lean_obj::Obj,
    expr_to_op_ids: lean_obj::Obj,
    steps: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.AC.Struct")]
#[derive(LeanInhabited)]
#[lean(default = <Struct as StructApi>::mk(lean_obj::Nat::from_u64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::level::Level as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), lean_obj::Nat::from_u64(0), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), <crate::lean_std::data::tree_set::basic::TreeSet<EqCnstr> as crate::lean_std::data::tree_set::basic::TreeSetApi<EqCnstr>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<EqCnstr, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<EqCnstr, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<EqCnstr, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<EqCnstr, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<EqCnstr, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<EqCnstr, lean_obj::Obj>>::leaf()))), <crate::List<EqCnstr> as crate::ListApi<_>>::nil(), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), false))]
pub struct Struct {
    id: lean_obj::Nat,
    r#type: crate::lean::expr::Expr,
    u: crate::lean::level::Level,
    op: crate::lean::expr::Expr,
    #[lean("neutral?")]
    neutral_q: crate::Option<crate::lean::expr::Expr>,
    assoc_inst: crate::lean::expr::Expr,
    #[lean("idempotentInst?")]
    idempotent_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("commInst?")]
    comm_inst_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("neutralInst?")]
    neutral_inst_q: crate::Option<crate::lean::expr::Expr>,
    next_id: lean_obj::Nat,
    vars: lean_obj::Obj,
    var_map: lean_obj::Obj,
    denote: lean_obj::Obj,
    denote_entries: lean_obj::Obj,
    queue: crate::lean_std::data::tree_set::basic::TreeSet<EqCnstr>,
    basis: crate::List<EqCnstr>,
    diseqs: lean_obj::Obj,
    recheck: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DiseqCnstr;
    pub struct DiseqCnstrProof;
    pub struct EqCnstr;
    pub struct EqCnstrProof;
    pub struct State;
    pub struct Struct;
}
