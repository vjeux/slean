//! Port of Lean v4.37.0's `Lean.Meta.Tactic.Grind.Arith.Cutsat.Types`
//! (Lean/Meta/Tactic/Grind/Arith/Cutsat/Types.lean): its hand-written `Inhabited` instances (the
//! rest of the module is types and derived instances), and the structure instances `{ p, h }` of
//! its constraints, whose `depth?` defaults to `none`.
//!
//! The defaults share their parts as compiled Lean's closed terms do: `Poly.num 0`, the default
//! expression and `LeCnstr`'s default (twice in `CooperSplitPred`'s).

use lean_obj::{Int, LeanLazy, Nat};
use lean_types::init::data::int::linear::{Poly, PolyApi};
use lean_types::init::prelude::Inhabited;
use lean_types::lean::expr::{Expr, ExprApi, FVarId};
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    CooperSplit, CooperSplitApi, CooperSplitPred, CooperSplitPredApi, CooperSplitProof,
    CooperSplitProofApi, DiseqCnstr, DiseqCnstrApi, DiseqCnstrProof, DvdCnstr, DvdCnstrApi,
    DvdCnstrProof, DvdCnstrProofApi, EqCnstr, EqCnstrApi, EqCnstrProof, LeCnstr, LeCnstrApi,
    LeCnstrProof, LeCnstrProofApi,
};
use lean_types::prelude::*;

/// `{ p, h : EqCnstr }`: `depth? := none`.
pub fn eq_cnstr(p: Poly, h: EqCnstrProof) -> EqCnstr {
    EqCnstr::mk(p, h, lean_types::Option::none())
}

/// `{ d, p, h : DvdCnstr }`: `depth? := none`.
pub fn dvd_cnstr(d: Int, p: Poly, h: DvdCnstrProof) -> DvdCnstr {
    DvdCnstr::mk(d, p, h, lean_types::Option::none())
}

/// `{ p, h : LeCnstr }`: `depth? := none`.
pub fn le_cnstr(p: Poly, h: LeCnstrProof) -> LeCnstr {
    LeCnstr::mk(p, h, lean_types::Option::none())
}

/// `{ p, h : DiseqCnstr }`: `depth? := none`.
pub fn diseq_cnstr(p: Poly, h: DiseqCnstrProof) -> DiseqCnstr {
    DiseqCnstr::mk(p, h, lean_types::Option::none())
}

/// `(0 : Int)`.
static INT_ZERO: LeanLazy<Int> = LeanLazy::new(|| Int::from_i64(0));
/// `Poly.num 0`.
static POLY_ZERO: LeanLazy<Poly> = LeanLazy::new(|| Poly::num(INT_ZERO.get().clone()));
/// `(default : Expr)`: `.const `_inhabitedExprDummy []`.
static DEFAULT_EXPR: LeanLazy<Expr> = LeanLazy::new(|| {
    Expr::r#const(
        crate::sym::names::make("_inhabitedExprDummy"),
        lean_types::List::nil(),
    )
});
static LE_CNSTR_DEFAULT: LeanLazy<LeCnstr> = LeanLazy::new(|| {
    le_cnstr(
        POLY_ZERO.get().clone(),
        LeCnstrProof::core(DEFAULT_EXPR.get().clone()),
    )
});
static COOPER_SPLIT_PRED_DEFAULT: LeanLazy<CooperSplitPred> = LeanLazy::new(|| {
    let c = LE_CNSTR_DEFAULT.get().clone();
    CooperSplitPred::mk(false, c.clone(), c, lean_types::Option::none())
});

fn inhabited<T: lean_obj::Value>(v: T) -> Inhabited<T> {
    Inhabited::from_obj(v.into_obj())
}

/// `instance : Inhabited LeCnstr := ⟨{ p := .num 0, h := .core default }⟩`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Cutsat.instInhabitedLeCnstr",
    module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Types"
)]
pub fn inst_inhabited_le_cnstr() -> Inhabited<LeCnstr> {
    inhabited(LE_CNSTR_DEFAULT.get().clone())
}

/// `instance : Inhabited DvdCnstr := ⟨{ d := 0, p := .num 0, h := .core default }⟩`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Cutsat.instInhabitedDvdCnstr",
    module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Types"
)]
pub fn inst_inhabited_dvd_cnstr() -> Inhabited<DvdCnstr> {
    inhabited(dvd_cnstr(
        INT_ZERO.get().clone(),
        POLY_ZERO.get().clone(),
        DvdCnstrProof::core(DEFAULT_EXPR.get().clone()),
    ))
}

/// `instance : Inhabited CooperSplitPred := ⟨{ left := false, c₁ := default, c₂ := default,
/// c₃? := none }⟩`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Cutsat.instInhabitedCooperSplitPred",
    module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Types"
)]
pub fn inst_inhabited_cooper_split_pred() -> Inhabited<CooperSplitPred> {
    inhabited(COOPER_SPLIT_PRED_DEFAULT.get().clone())
}

/// `instance : Inhabited CooperSplit := ⟨{ pred := default, k := 0, h := .dec default }⟩`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Cutsat.instInhabitedCooperSplit",
    module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Types"
)]
pub fn inst_inhabited_cooper_split() -> Inhabited<CooperSplit> {
    inhabited(CooperSplit::mk(
        COOPER_SPLIT_PRED_DEFAULT.get().clone(),
        Nat::small(0),
        CooperSplitProof::dec(FVarId::from_obj(lean_obj::Obj::boxed(0))),
    ))
}

/// `instInhabitedOrHullKind.default`: `.le`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Cutsat.instInhabitedOrHullKind.default",
    module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Types"
)]
pub fn inst_inhabited_or_hull_kind_default() -> u8 {
    0u8
}

/// `instInhabitedOrHullKind`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Cutsat.instInhabitedOrHullKind",
    module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Types"
)]
pub fn inst_inhabited_or_hull_kind() -> u8 {
    inst_inhabited_or_hull_kind_default()
}

/// `instInhabitedOrHullAtom.default`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Cutsat.instInhabitedOrHullAtom.default",
    module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Types"
)]
pub fn inst_inhabited_or_hull_atom_default()
-> lean_types::lean::meta::tactic::grind::arith::cutsat::types::OrHullAtom {
    <lean_types::lean::meta::tactic::grind::arith::cutsat::types::OrHullAtom as lean_types::derive::Inhabited>::default_value()
}

/// `instInhabitedOrHullAtom`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Cutsat.instInhabitedOrHullAtom",
    module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Types"
)]
pub fn inst_inhabited_or_hull_atom()
-> lean_types::lean::meta::tactic::grind::arith::cutsat::types::OrHullAtom {
    inst_inhabited_or_hull_atom_default()
}
