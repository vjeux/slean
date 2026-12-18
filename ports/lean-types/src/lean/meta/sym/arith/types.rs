//! Lean module `Lean.Meta.Sym.Arith.Types`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Meta.Sym.Arith.ClassifyResult")]
#[derive(LeanInhabited)]
#[lean(default = <ClassifyResult as ClassifyResultApi>::comm_ring(lean_obj::Nat::from_u64(0)))]
pub enum ClassifyResult {
    CommRing { id: lean_obj::Nat },
    NonCommRing { id: lean_obj::Nat },
    CommSemiring { id: lean_obj::Nat },
    NonCommSemiring { id: lean_obj::Nat },
    None,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Arith.CommRing")]
#[derive(LeanInhabited)]
#[lean(default = <crate::lean::meta::sym::arith::types::CommRing as crate::lean::meta::sym::arith::types::CommRingApi>::mk(<crate::lean::meta::sym::arith::types::Ring as crate::derive::Inhabited>::default_value(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::Nat> as crate::OptionApi<_>>::none(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none()))]
pub struct CommRing {
    to_ring: Ring,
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
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Arith.CommSemiring")]
#[derive(LeanInhabited)]
#[lean(default = <CommSemiring as CommSemiringApi>::mk(<Semiring as crate::derive::Inhabited>::default_value(), lean_obj::Nat::from_u64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::Option<crate::lean::expr::Expr>> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none()))]
pub struct CommSemiring {
    to_semiring: Semiring,
    ring_id: lean_obj::Nat,
    comm_semiring_inst: crate::lean::expr::Expr,
    #[lean("addRightCancelInst?")]
    add_right_cancel_inst_q: crate::Option<crate::Option<crate::lean::expr::Expr>>,
    #[lean("toQFn?")]
    to_q_fn_q: crate::Option<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Arith.Ring")]
#[derive(LeanInhabited)]
#[lean(default = <crate::lean::meta::sym::arith::types::Ring as crate::lean::meta::sym::arith::types::RingApi>::mk(lean_obj::Nat::from_u64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::level::Level as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::Prod<crate::lean::expr::Expr, lean_obj::Nat>> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none()))]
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
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Arith.Semiring")]
#[derive(LeanInhabited)]
#[lean(default = <crate::lean::meta::sym::arith::types::Semiring as crate::lean::meta::sym::arith::types::SemiringApi>::mk(lean_obj::Nat::from_u64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::level::Level as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none()))]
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
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Arith.State")]
#[derive(LeanInhabited)]
#[lean(default = <crate::lean::meta::sym::arith::types::State as crate::lean::meta::sym::arith::types::StateApi>::mk(lean_obj::Nat::from_u64(8), <lean_obj::LArray<crate::lean::meta::sym::arith::types::CommRing>>::new(), <lean_obj::LArray<crate::lean::meta::sym::arith::types::CommSemiring>>::new(), <lean_obj::LArray<crate::lean::meta::sym::arith::types::Ring>>::new(), <lean_obj::LArray<crate::lean::meta::sym::arith::types::Semiring>>::new(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct State {
    exp: lean_obj::Nat,
    rings: lean_obj::LArray<CommRing>,
    semirings: lean_obj::LArray<CommSemiring>,
    nc_rings: lean_obj::LArray<Ring>,
    nc_semirings: lean_obj::LArray<Semiring>,
    type_classify: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ClassifyResult;
    pub struct CommRing;
    pub struct CommSemiring;
    pub struct Ring;
    pub struct Semiring;
    pub struct State;
}
