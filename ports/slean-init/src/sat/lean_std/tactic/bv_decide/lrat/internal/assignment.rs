//! Std/Tactic/BVDecide/LRAT/Internal/Assignment.lean (v4.34.1; Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0; spec 002 FR29): the LRAT checker's per-atom assignment, the lattice
//! `pos`, `neg`, `both` (top, both polarities) and `unassigned` (bottom), compiled as a byte.

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::lean_std::tactic::bv_decide::lrat::internal::assignment::Assignment;

/// `Assignment.hasPosAssignment`: `pos` and `both` hold the positive literal.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.hasPosAssignment",
    boxed,
    repr(x0 = u8)
)]
pub fn has_pos_assignment(a: Assignment) -> bool {
    matches!(a, Assignment::Pos | Assignment::Both)
}

/// `Assignment.hasNegAssignment`: `neg` and `both` hold the negative literal.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.hasNegAssignment",
    boxed,
    repr(x0 = u8)
)]
pub fn has_neg_assignment(a: Assignment) -> bool {
    matches!(a, Assignment::Neg | Assignment::Both)
}

/// `Assignment.addPosAssignment`: the positive literal joins the formula.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.addPosAssignment",
    boxed,
    repr(x0 = u8),
    ret_repr = u8
)]
pub fn add_pos_assignment(a: Assignment) -> Assignment {
    match a {
        Assignment::Neg | Assignment::Both => Assignment::Both,
        Assignment::Pos | Assignment::Unassigned => Assignment::Pos,
    }
}

/// `Assignment.removePosAssignment`: the positive literal leaves the formula (`neg` and
/// `unassigned`, which Lean notes should not occur, are unchanged).
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.removePosAssignment",
    boxed,
    repr(x0 = u8),
    ret_repr = u8
)]
pub fn remove_pos_assignment(a: Assignment) -> Assignment {
    match a {
        Assignment::Pos => Assignment::Unassigned,
        Assignment::Both => Assignment::Neg,
        other => other,
    }
}

/// `Assignment.addNegAssignment`: the negative literal joins the formula.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.addNegAssignment",
    boxed,
    repr(x0 = u8),
    ret_repr = u8
)]
pub fn add_neg_assignment(a: Assignment) -> Assignment {
    match a {
        Assignment::Pos | Assignment::Both => Assignment::Both,
        Assignment::Neg | Assignment::Unassigned => Assignment::Neg,
    }
}

/// `Assignment.removeNegAssignment`: the negative literal leaves the formula (`pos` and
/// `unassigned`, which Lean notes should not occur, are unchanged).
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.removeNegAssignment",
    boxed,
    repr(x0 = u8),
    ret_repr = u8
)]
pub fn remove_neg_assignment(a: Assignment) -> Assignment {
    match a {
        Assignment::Neg => Assignment::Unassigned,
        Assignment::Both => Assignment::Pos,
        other => other,
    }
}

/// `Assignment.addAssignment b a`: `addPosAssignment a` when `b`, else `addNegAssignment a`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.addAssignment",
    boxed,
    repr(x1 = u8),
    ret_repr = u8
)]
pub fn add_assignment(b: bool, a: Assignment) -> Assignment {
    if b {
        add_pos_assignment(a)
    } else {
        add_neg_assignment(a)
    }
}

/// `Assignment.removeAssignment b a`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.removeAssignment",
    boxed,
    repr(x1 = u8),
    ret_repr = u8
)]
pub fn remove_assignment(b: bool, a: Assignment) -> Assignment {
    if b {
        remove_pos_assignment(a)
    } else {
        remove_neg_assignment(a)
    }
}

/// `Assignment.hasAssignment b a`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.hasAssignment",
    boxed,
    repr(x1 = u8)
)]
pub fn has_assignment(b: bool, a: Assignment) -> bool {
    if b {
        has_pos_assignment(a)
    } else {
        has_neg_assignment(a)
    }
}

/// The constructor's index, in declaration order.
fn index(a: Assignment) -> u64 {
    match a {
        Assignment::Pos => 0,
        Assignment::Neg => 1,
        Assignment::Both => 2,
        Assignment::Unassigned => 3,
    }
}

/// `instDecidableEqAssignment`: `Nat.decEq a.ctorIdx b.ctorIdx`, the enumeration's derived
/// `DecidableEq` (v4.34.1 compiles it through `ctorIdx`).
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.instDecidableEqAssignment",
    boxed,
    repr(x0 = u8, x1 = u8)
)]
pub fn inst_decidable_eq_assignment(a: Assignment, b: Assignment) -> bool {
    a == b
}

/// `Assignment.ctorIdx`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.ctorIdx",
    boxed,
    repr(x0 = u8)
)]
pub fn ctor_idx(a: Assignment) -> Nat {
    Nat::from_u64(index(a))
}

/// `Assignment.ofNat n`: the constructor of index `n`, the last one past the end.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.ofNat",
    boxed,
    ret_repr = u8
)]
pub fn of_nat(n: &Nat) -> Assignment {
    match n.to_u64() {
        Some(0) => Assignment::Pos,
        Some(1) => Assignment::Neg,
        Some(2) => Assignment::Both,
        _ => Assignment::Unassigned,
    }
}

/// `Assignment.ctorElim`: compiled code's case on a known constructor, its minor premise.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.ctorElim",
    erased = [0, 3],
    boxed,
    repr(x2 = u8)
)]
pub fn ctor_elim(_ctor_idx: &Nat, _t: Assignment, k: &Obj) -> Obj {
    k.clone()
}

/// `Assignment.ctorElim._redArg`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.Assignment.ctorElim._redArg", boxed)]
pub fn ctor_elim_red_arg(k: &Obj) -> Obj {
    k.clone()
}

/// `Assignment.pos.elim`: its minor premise.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.pos.elim",
    erased = [0, 2],
    boxed,
    repr(x1 = u8)
)]
pub fn pos_elim(_t: Assignment, k: &Obj) -> Obj {
    k.clone()
}

/// `Assignment.neg.elim`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.neg.elim",
    erased = [0, 2],
    boxed,
    repr(x1 = u8)
)]
pub fn neg_elim(_t: Assignment, k: &Obj) -> Obj {
    k.clone()
}

/// `Assignment.both.elim`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.both.elim",
    erased = [0, 2],
    boxed,
    repr(x1 = u8)
)]
pub fn both_elim(_t: Assignment, k: &Obj) -> Obj {
    k.clone()
}

/// `Assignment.unassigned.elim`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.unassigned.elim",
    erased = [0, 2],
    boxed,
    repr(x1 = u8)
)]
pub fn unassigned_elim(_t: Assignment, k: &Obj) -> Obj {
    k.clone()
}

/// `Assignment.pos.elim._redArg`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.Assignment.pos.elim._redArg", boxed)]
pub fn pos_elim_red_arg(k: &Obj) -> Obj {
    k.clone()
}

/// `Assignment.neg.elim._redArg`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.Assignment.neg.elim._redArg", boxed)]
pub fn neg_elim_red_arg(k: &Obj) -> Obj {
    k.clone()
}

/// `Assignment.both.elim._redArg`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.both.elim._redArg",
    boxed
)]
pub fn both_elim_red_arg(k: &Obj) -> Obj {
    k.clone()
}

/// `Assignment.unassigned.elim._redArg`.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.unassigned.elim._redArg",
    boxed
)]
pub fn unassigned_elim_red_arg(k: &Obj) -> Obj {
    k.clone()
}

/// `instance : ToString Assignment`'s `toString` (`_lam_0`): the name of the constructor whose
/// index the byte is (the lambda's argument is not typed as the enumeration in the IR).
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.instToString._lam_0",
    boxed
)]
pub fn inst_to_string_lam_0(a: u8) -> lean_obj::LString {
    lean_obj::LString::new(match a {
        0 => "pos",
        1 => "neg",
        2 => "both",
        _ => "unassigned",
    })
}

/// `instToString`'s match splitter: the alternative of the assignment's constructor, applied to
/// the unit.
#[lean_obj::lean_export(
    "_private.Std.Tactic.BVDecide.LRAT.Internal.Assignment.0.Std.Tactic.BVDecide.LRAT.Internal.Assignment.instToString.match_1.splitter",
    erased = [0],
    boxed,
    repr(x1 = u8),
    red_arg(x1, x2, x3, x4, x5),
    red_arg_boxed
)]
pub fn inst_to_string_match_1_splitter(
    a: Assignment,
    on_pos: Obj,
    on_neg: Obj,
    on_both: Obj,
    on_unassigned: Obj,
) -> Obj {
    let k = match a {
        Assignment::Pos => on_pos,
        Assignment::Neg => on_neg,
        Assignment::Both => on_both,
        Assignment::Unassigned => on_unassigned,
    };
    Closure::cast_ref(&k).apply1(Obj::boxed(0))
}

/// `instance : Entails (PosFin n) (Array Assignment)`: a proposition-valued `eval`, erased.
#[lean_obj::lean_export(
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment.instEntailsPosFinArray",
    boxed
)]
pub fn inst_entails_pos_fin_array(_n: &Nat) -> Obj {
    Obj::boxed(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    const ALL: [Assignment; 4] = [
        Assignment::Pos,
        Assignment::Neg,
        Assignment::Both,
        Assignment::Unassigned,
    ];

    /// spec 002 FR29: Assignment.lean's lattice at v4.34.1: adding a literal then removing it
    /// gives the assignment back, `both` holds both polarities, `ofNat` inverts `ctorIdx`,
    /// `DecidableEq` compares constructor indices, and `toString` names the constructor.
    #[test]
    fn assignments_move_through_lean_s_lattice() {
        for a in ALL {
            for b in [true, false] {
                let added = add_assignment(b, a);
                assert!(has_assignment(b, added));
                if !has_assignment(b, a) {
                    assert_eq!(remove_assignment(b, added), a);
                }
                assert!(!has_assignment(b, remove_assignment(b, a)));
            }
            assert_eq!(of_nat(&ctor_idx(a)), a);
            for b in ALL {
                assert_eq!(
                    inst_decidable_eq_assignment(a, b),
                    ctor_idx(a) == ctor_idx(b)
                );
            }
        }
        assert_eq!(add_pos_assignment(Assignment::Neg), Assignment::Both);
        assert_eq!(add_neg_assignment(Assignment::Pos), Assignment::Both);
        assert!(has_pos_assignment(Assignment::Both) && has_neg_assignment(Assignment::Both));
        assert_eq!(of_nat(&Nat::from_u64(9)), Assignment::Unassigned);
        assert_eq!(inst_to_string_lam_0(3).as_str(), "unassigned");
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_assignment_insttostring_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_Tactic_BVDecide_LRAT_Internal_Assignment_instToString___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.Internal.Assignment.instToString", module = "Std.Tactic.BVDecide.LRAT.Internal.Assignment")] pub c_l_std_tactic_bvdecide_lrat_internal_assignment_insttostring "Std.Tactic.BVDecide.LRAT.Internal.Assignment.instToString" = { obj(p_l_assignment_insttostring_lam_0_boxed_0()) } }
}
