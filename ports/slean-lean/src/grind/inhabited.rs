//! Grind's hand-written `Inhabited` instances, built once (spec 002 FR16) and exported as their
//! modules' globals. Derived ones (`deriving Inhabited`) come from lean-derive (spec 002 FR17).

use lean_obj::{LeanLazy, Nat, Obj};
use lean_types::init::prelude::InhabitedApi;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::ac::types as act;

fn expr_default() -> Expr {
    crate::lean_globals::lean::expr::INST_INHABITED_EXPR
        .get()
        .default()
        .clone()
}

/// `instInhabitedENodeMap`: `private (id {})`, an empty `PHashMap ExprPtr ENode` (`Types.lean`).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instInhabitedENodeMap._private_1",
    module = "Lean.Meta.Tactic.Grind.Types"
)]
#[lean_obj::lean_export(
    "Lean.Meta.Grind.instInhabitedENodeMap",
    module = "Lean.Meta.Tactic.Grind.Types"
)]
pub fn enode_map() -> Obj {
    static V: LeanLazy<Obj> = LeanLazy::new(|| {
        use slean_rt::containers::PersistentHashMapExt;
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            lean_types::lean::meta::sym::expr_ptr::ExprPtr,
            Nat,
        >::empty()
        .into_obj()
    });
    V.get().clone()
}

/// `AC.instInhabitedEqCnstrProof` (`AC/Types.lean`): `.core default default default default`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.AC.instInhabitedEqCnstrProof",
    module = "Lean.Meta.Tactic.Grind.AC.Types"
)]
pub fn ac_eq_cnstr_proof() -> act::EqCnstrProof {
    static V: LeanLazy<act::EqCnstrProof> = LeanLazy::new(|| {
        use act::EqCnstrProofApi;
        let ac_expr = || {
            slean_init::lean_globals::init::grind::ac::INST_INHABITED_EXPR
                .get()
                .default()
                .clone()
        };
        act::EqCnstrProof::core(expr_default(), expr_default(), ac_expr(), ac_expr())
    });
    V.get().clone()
}

/// `AC.instInhabitedEqCnstr` (`AC/Types.lean`): `{ lhs := default, rhs := default, h := default,
/// id := 0 }`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.AC.instInhabitedEqCnstr",
    module = "Lean.Meta.Tactic.Grind.AC.Types"
)]
pub fn ac_eq_cnstr() -> act::EqCnstr {
    static V: LeanLazy<act::EqCnstr> = LeanLazy::new(|| {
        use act::EqCnstrApi;
        let seq = || {
            slean_init::lean_globals::init::grind::ac::INST_INHABITED_SEQ
                .get()
                .default()
                .clone()
        };
        act::EqCnstr::mk(seq(), seq(), ac_eq_cnstr_proof(), Nat::small(0))
    });
    V.get().clone()
}
