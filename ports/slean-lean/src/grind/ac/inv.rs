//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/AC/Inv.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): the AC procedure's invariant checks run under `grind.debug`.
//!
//! A failed `assert!` (or `unreachable!`) prints Lean's panic message and gives `GoalM`'s default, an error.
//!
//! Safe code over lean-types handles; entries from export!.

use super::util::{get_prime, get_struct, has_neutral, is_commutative, is_idempotent, read};
use crate::grind::handles::{Res, panic_goal};
use lean_obj::{Nat, Value};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::ac::types::{StateApi, StructApi};
use lean_types::monad::{ACM, GoalM};
use slean_base::ac::Seq;
use slean_base::sync::Arc;
use slean_rt::containers::PersistentArrayExt;
use std::cmp::Ordering;

fn check(m: &mut ACM<'_>, cond: bool, decl: &str, line: u32, col: u32, text: &str) -> Res<()> {
    if cond {
        return Ok(());
    }
    let report = format!(
        "PANIC at {decl} Lean.Meta.Tactic.Grind.AC.Inv:{line}:{col}: assertion violation: {text}"
    );
    panic_goal(m.inner_mut(), &report)
}

/// `checkVars`: the variable map and the variable array agree.
fn check_vars(m: &mut ACM<'_>) -> Res<()> {
    const D: &str = "_private.Lean.Meta.Tactic.Grind.AC.Inv.0.Lean.Meta.Grind.AC.checkVars";
    let s = get_struct(m)?;
    let vars = PersistentArray::<Expr>::cast_ref(s.vars()).clone();
    let size = PersistentArrayExt::size(&vars).clone();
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
        let default = crate::data::vocab::expr_consts::inst_inhabited_expr;
        match crate::data::data::persistent_array::get_elem_q(&vars, &var, default) {
            Some(e2) => {
                let same = expr.ptr_eq(&e2);
                check(m, same, D, 19, 6, "isSameExpr expr expr'\n    ")?;
            }
            None => {
                return panic_goal(
                    m.inner_mut(),
                    "PANIC at _private.Lean.Meta.Tactic.Grind.AC.Inv.0.Lean.Meta.Grind.AC.checkVars Lean.Meta.Tactic.Grind.AC.Inv:21:6: unreachable code has been reached",
                );
            }
        }
        num += 1;
    }
    check(
        m,
        size == Nat::small(num),
        D,
        23,
        2,
        "s.vars.size == num\n\n/-\n**Note**: Elements in the todo queue are not fully simplified.\nRecall that we only (fully) simplify them when adding them to the basis.\n-/\n",
    )
}

/// `checkSeq s simplified`: sorted when commutative; when simplified, no neutral element unless
/// alone and no adjacent duplicates when idempotent.
fn check_seq(m: &mut ACM<'_>, s: &Seq, simplified: bool) -> Res<()> {
    const D: &str = "_private.Lean.Meta.Tactic.Grind.AC.Inv.0.Lean.Meta.Grind.AC.checkSeq";
    if is_commutative(m)? {
        check(m, s.is_sorted(), D, 31, 4, "s.isSorted\n  ")?;
    }
    if simplified {
        if has_neutral(m)? {
            let ok = !s.has_neutral() || s.is_var();
            check(m, ok, D, 34, 6, "!s.contains 0 || s == .var 0\n    ")?;
        }
        if is_idempotent(m)? {
            let ok = s.no_adjacent_duplicates();
            check(m, ok, D, 36, 6, "s.noAdjacentDuplicates\n\n")?;
        }
    }
    Ok(())
}

/// `checkLhsRhs lhs rhs simplified`.
fn check_lhs_rhs(m: &mut ACM<'_>, lhs: &Seq, rhs: &Seq, simplified: bool) -> Res<()> {
    check_seq(m, lhs, simplified)?;
    check_seq(m, rhs, simplified)
}

/// `checkBasis`: each basis equation is oriented (`lhs > rhs`) and simplified.
fn check_basis(m: &mut ACM<'_>) -> Res<()> {
    const D: &str = "_private.Lean.Meta.Tactic.Grind.AC.Inv.0.Lean.Meta.Grind.AC.checkBasis";
    for c in read(m, |s| Arc::clone(s.basis()))?.iter() {
        let ok = c.lhs.compare(&c.rhs) == Ordering::Greater;
        check(m, ok, D, 43, 4, "compare c.lhs c.rhs == .gt\n    ")?;
        check_lhs_rhs(m, &c.lhs, &c.rhs, true)?;
    }
    Ok(())
}

/// `checkQueue`: the queued equations (in the queue's order) are well formed.
fn check_queue(m: &mut ACM<'_>) -> Res<()> {
    let queue: Vec<_> = read(m, |s| s.queue().cloned().collect())?;
    let mut queue = queue.iter();
    queue.try_for_each(|c| check_lhs_rhs(m, &c.lhs, &c.rhs, false))
}

/// `checkDiseqs`: the disequalities are simplified.
fn check_diseqs(m: &mut ACM<'_>) -> Res<()> {
    let diseqs = read(m, |s| s.diseqs().clone())?;
    let mut diseqs = diseqs.iter();
    diseqs.try_for_each(|c| check_lhs_rhs(m, &c.lhs, &c.rhs, true))
}

/// `checkStructInvs`.
fn check_struct_invs(m: &mut ACM<'_>) -> Res<()> {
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
        super::util::run(g, Nat::small(op_id), check_struct_invs)?;
    }
    Ok(())
}

/// `checkInvariants`' C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.checkInvariants", boxed)]
pub fn entry_check_invariants(g: &mut GoalM<'_>) -> Res<()> {
    check_invariants(g)
}
