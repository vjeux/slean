//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/AC/Inv.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): the AC procedure's invariant checks run under `grind.debug`.
//!
//! A failed `assert!` (or `unreachable!`) prints Lean's panic message and goes on, as the
//! compiled code does.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::ac::seq::{compare, contains, is_sorted, no_adjacent_duplicates};
use crate::grind::ac::util::{get_prime, get_struct, has_neutral, is_commutative, is_idempotent};
use crate::grind::handles::Res;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::grind::ac::{Seq, SeqView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::ac::types::{
    DiseqCnstr, DiseqCnstrApi, EqCnstr, EqCnstrApi, StateApi, StructApi,
};
use lean_types::monad::{ACM, GoalM};
use lean_types::prelude::*;
use slean_rt::containers::PersistentArrayExt;
use std::cmp::Ordering;

fn check(cond: bool, decl: &str, line: u32, col: u32, text: &str) {
    if cond {
        return;
    }
    let unit = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
    let msg = format!(
        "PANIC at {decl} Lean.Meta.Tactic.Grind.AC.Inv:{line}:{col}: assertion violation: {text}"
    );
    let _ = slean_init::core_data::init::prelude::panic(&unit, lean_obj::LString::new(&msg));
}

/// `checkVars`: the variable map and the variable array agree.
pub fn check_vars(m: &mut ACM<'_>) -> Res<()> {
    const D: &str = "Lean.Meta.Grind.AC.checkVars";
    let s = get_struct(m)?;
    let vars = PersistentArray::<Expr>::cast_ref(s.vars()).clone();
    let size = PersistentArrayExt::size(&vars);
    let mut num: usize = 0;
    let entries: Vec<(Expr, Nat)> =
        slean_rt::containers::phash_map::raw::foldl(s.var_map(), Vec::new(), |mut v, k, x| {
            v.push((
                ExprPtr::cast_ref(k).expr().clone(),
                Nat::cast_ref(x).clone(),
            ));
            v
        });
    for (expr, var) in entries {
        match var
            .to_small()
            .filter(|i| *i < size)
            .and_then(|i| vars.get(i))
        {
            Some(e2) => check(expr.ptr_eq(e2), D, 19, 6, "isSameExpr expr expr'\n    "),
            None => {
                let unit = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
                let _ = slean_init::core_data::init::prelude::panic(
                    &unit,
                    lean_obj::LString::new(
                        "PANIC at Lean.Meta.Grind.AC.checkVars Lean.Meta.Tactic.Grind.AC.Inv:21:6: unreachable code has been reached",
                    ),
                );
            }
        }
        num += 1;
    }
    check(size == num, D, 23, 2, "s.vars.size == num\n\n");
    Ok(())
}

/// `checkSeq s simplified`: sorted when commutative; when simplified, no neutral element unless
/// alone and no adjacent duplicates when idempotent.
pub fn check_seq(m: &mut ACM<'_>, s: &Seq, simplified: bool) -> Res<()> {
    const D: &str = "Lean.Meta.Grind.AC.checkSeq";
    if is_commutative(m)? {
        check(is_sorted(s), D, 31, 4, "s.isSorted\n  ");
    }
    if simplified {
        if has_neutral(m)? {
            let zero = Nat::small(0);
            let only_zero = matches!(s.view(), SeqView::Var { x } if *x == zero);
            check(
                !contains(s, &zero) || only_zero,
                D,
                34,
                6,
                "!s.contains 0 || s == .var 0\n    ",
            );
        }
        if is_idempotent(m)? {
            check(
                no_adjacent_duplicates(s),
                D,
                36,
                6,
                "s.noAdjacentDuplicates\n\n",
            );
        }
    }
    Ok(())
}

/// `checkLhsRhs lhs rhs simplified`.
pub fn check_lhs_rhs(m: &mut ACM<'_>, lhs: &Seq, rhs: &Seq, simplified: bool) -> Res<()> {
    check_seq(m, lhs, simplified)?;
    check_seq(m, rhs, simplified)
}

/// `checkBasis`: each basis equation is oriented (`lhs > rhs`) and simplified.
pub fn check_basis(m: &mut ACM<'_>) -> Res<()> {
    let basis: Vec<EqCnstr> = get_struct(m)?.basis().iter().cloned().collect();
    for c in basis {
        check(
            compare(c.lhs(), c.rhs()) == Ordering::Greater,
            "Lean.Meta.Grind.AC.checkBasis",
            43,
            4,
            "compare c.lhs c.rhs == .gt\n    ",
        );
        check_lhs_rhs(m, c.lhs(), c.rhs(), true)?;
    }
    Ok(())
}

/// `checkQueue`: the queued equations (in the queue's order) are well formed.
pub fn check_queue(m: &mut ACM<'_>) -> Res<()> {
    let s = get_struct(m)?;
    let q: Vec<EqCnstr> =
        slean_rt::containers::tree_map::raw::foldl(s.queue().obj(), Vec::new(), |mut v, k, _| {
            v.push(EqCnstr::cast_ref(k).clone());
            v
        });
    for c in q {
        check_lhs_rhs(m, c.lhs(), c.rhs(), false)?;
    }
    Ok(())
}

/// `checkDiseqs`: the disequalities are simplified.
pub fn check_diseqs(m: &mut ACM<'_>) -> Res<()> {
    let s = get_struct(m)?;
    let ds: Vec<DiseqCnstr> =
        PersistentArray::<DiseqCnstr>::cast_ref(s.diseqs()).foldl(Vec::new(), |mut v, c| {
            v.push(c.clone());
            v
        });
    for c in ds {
        check_lhs_rhs(m, c.lhs(), c.rhs(), true)?;
    }
    Ok(())
}

/// `checkStructInvs`.
pub fn check_struct_invs(m: &mut ACM<'_>) -> Res<()> {
    check_vars(m)?;
    check_basis(m)?;
    check_queue(m)?;
    check_diseqs(m)
}

/// `checkInvariants`: with `grind.debug`, every AC structure's invariants.
pub fn check_invariants(g: &mut GoalM<'_>) -> Res<()> {
    if !crate::grind::types_misc::is_debug_enabled(g.inner_mut())? {
        return Ok(());
    }
    let n = get_prime(g)?.structs().len();
    for op_id in 0..n {
        crate::grind::ac::util::run(g, Nat::small(op_id), check_struct_invs)?;
    }
    Ok(())
}

/// `checkVars`' C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Inv.0.Lean.Meta.Grind.AC.checkVars",
    boxed
)]
pub fn entry_check_vars(m: &mut ACM<'_>) -> Res<()> {
    check_vars(m)
}

/// `checkSeq`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Inv.0.Lean.Meta.Grind.AC.checkSeq",
    boxed
)]
pub fn entry_check_seq(m: &mut ACM<'_>, s: &Seq, simplified: bool) -> Res<()> {
    check_seq(m, s, simplified)
}

/// `checkLhsRhs`' C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Inv.0.Lean.Meta.Grind.AC.checkLhsRhs",
    boxed
)]
pub fn entry_check_lhs_rhs(m: &mut ACM<'_>, lhs: &Seq, rhs: &Seq, simplified: bool) -> Res<()> {
    check_lhs_rhs(m, lhs, rhs, simplified)
}

/// `checkBasis`' C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Inv.0.Lean.Meta.Grind.AC.checkBasis",
    boxed
)]
pub fn entry_check_basis(m: &mut ACM<'_>) -> Res<()> {
    check_basis(m)
}

/// `checkQueue`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Inv.0.Lean.Meta.Grind.AC.checkQueue",
    boxed
)]
pub fn entry_check_queue(m: &mut ACM<'_>) -> Res<()> {
    check_queue(m)
}

/// `checkDiseqs`' C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Inv.0.Lean.Meta.Grind.AC.checkDiseqs",
    boxed
)]
pub fn entry_check_diseqs(m: &mut ACM<'_>) -> Res<()> {
    check_diseqs(m)
}

/// `checkStructInvs`' C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Inv.0.Lean.Meta.Grind.AC.checkStructInvs",
    boxed
)]
pub fn entry_check_struct_invs(m: &mut ACM<'_>) -> Res<()> {
    check_struct_invs(m)
}

/// `checkInvariants`' C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.checkInvariants", boxed)]
pub fn entry_check_invariants(g: &mut GoalM<'_>) -> Res<()> {
    check_invariants(g)
}
