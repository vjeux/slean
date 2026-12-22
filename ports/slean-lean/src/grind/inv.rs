//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Inv.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): the E-graph's invariant checks run under `grind.debug`
//! (`checkEqc`, `checkParents`, `checkPtrEqImpliesStructEq`, `checkProofs`,
//! `checkCongrTable`, `checkInvariants`).
//!
//! A failed `assert!` prints Lean's panic message and goes on, as the compiled code does.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::core::rt::message::indent_expr;
use crate::grind::goal_types::{
    get_congr_root, get_next, get_parents, get_root, get_root_q, has_same_type, is_congr_root,
    is_root, use_fun_cc,
};
use crate::grind::handles::{Res, meta, throw_error, trace_goal};
use crate::m;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Nat, Obj};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::types::{ENode, ENodeApi};
use lean_types::monad::GoalM;
use lean_types::prelude::*;

name! {
    MATCH_COND = "Lean.Grind.MatchCond",
    EQ = "Eq",
    HEQ = "HEq",
    CLS_DEBUG_PROOFS = "grind.debug.proofs",
    OPT_DEBUG_PROOFS = "grind.debug.proofs",
}

/// `assert! cond` in `decl` at `line:col` of `Inv.lean`: Lean's panic message when it fails.
fn check(cond: bool, decl: &str, line: u32, col: u32, text: &str) {
    if cond {
        return;
    }
    let unit = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
    let msg = format!(
        "PANIC at {decl} Lean.Meta.Tactic.Grind.Inv:{line}:{col}: assertion violation: {text}"
    );
    let _ = slean_init::core_data::init::prelude::panic(&unit, lean_obj::LString::new(&msg));
}

fn is_app(e: &Expr) -> bool {
    matches!(e.view(), ExprView::App { .. })
}

fn app_fn(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

fn app_args(e: &Expr) -> Vec<Expr> {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    args
}

/// `checkEqc root`: every member of `root`'s class has it as root, is its congruence root (or
/// the congruence table's entry for it when the functions agree), has its type unless the class
/// has heterogeneous proofs, reaches it through the proof forest, and the class has `root.size`
/// members.
pub fn check_eqc(g: &mut GoalM<'_>, root: &ENode) -> Res<()> {
    const D: &str = "Lean.Meta.Grind.checkEqc";
    let mut size: u64 = 0;
    let mut curr = root.self_().clone();
    loop {
        size += 1;
        let r = get_root(g, &curr)?;
        check(
            r.ptr_eq(root.self_()),
            D,
            23,
            4,
            "isSameExpr (← getRoot curr) root.self\n    ",
        );
        // From v4.37 literals are not in the congruence table: given `x = 1`, `-1` is congruent to
        // `-x`, but the satellite solvers are responsible for `-x = -1`.
        let congr_checked = is_app(&curr)
            && matches!(
                crate::grind::types_misc::get_lit_kind(meta(g), &curr)?,
                crate::grind::types_misc::LitKind::NotLit
            );
        if congr_checked {
            if let Some(e) = crate::grind::core::congr_table_find(g, &curr) {
                let same = has_same_type(meta(g), app_fn(&e).clone(), app_fn(&curr).clone())?;
                if same {
                    let cr = get_congr_root(g, &curr)?;
                    check(
                        e.ptr_eq(&cr),
                        D,
                        29,
                        10,
                        "isSameExpr e (← getCongrRoot curr)\n      ",
                    );
                }
            } else {
                let c = is_congr_root(g, &curr)?;
                check(c, D, 31, 8, "(← isCongrRoot curr)\n    ");
            }
        }
        if !root.heq_proofs() {
            let same = has_same_type(meta(g), curr.clone(), root.self_().clone())?;
            check(same, D, 34, 6, "(← hasSameType curr root.self)\n    ");
        }
        let mut n = curr.clone();
        while let Some(t) = crate::grind::types_misc::get_target_q(g, &n)?
            .get()
            .cloned()
        {
            n = t;
        }
        check(
            n.ptr_eq(root.self_()),
            D,
            42,
            4,
            "isSameExpr n root.self\n    ",
        );
        curr = get_next(g, &curr)?;
        if root.self_().ptr_eq(&curr) {
            break;
        }
    }
    check(
        *root.size() == Nat::from_u64(size),
        D,
        48,
        2,
        "root.size == size\n\n",
    );
    Ok(())
}

/// `checkChild e child`: `child` is internalized with root `e`.
pub fn check_child(g: &mut GoalM<'_>, e: &Expr, child: &Expr) -> Res<bool> {
    match get_root_q(g, child)?.get() {
        Some(r) => Ok(r.ptr_eq(e)),
        None => Ok(false),
    }
}

/// `checkMatchCondNestedChild e lhs pat`: `e` is the root of a field of a constructor application
/// in `lhs`'s class that the pattern `pat` constrains, or recursively of such a field (the parents
/// `isMatchCondFalseHyp` registers). Every constructor application of the class is considered.
pub fn check_match_cond_nested_child(
    g: &mut GoalM<'_>,
    e: &Expr,
    lhs: &Expr,
    pat: &Expr,
) -> Res<bool> {
    let Some((pat_name, _, _)) = crate::grind::match_cond::ctor_info(g, pat)? else {
        return Ok(false);
    };
    let pat_args: Vec<Expr> = crate::data::vocab::expr::get_app_args(pat.clone())
        .iter()
        .cloned()
        .collect();
    let eqc: Vec<Expr> = crate::grind::split_info::get_eqc(g, lhs, false)?
        .iter()
        .cloned()
        .collect();
    for c in eqc {
        let Some((name, num_params, num_fields)) = crate::grind::match_cond::ctor_info(g, &c)?
        else {
            continue;
        };
        let num_args = num_params + num_fields;
        if name != pat_name || pat_args.len() != num_args {
            continue;
        }
        let args: Vec<Expr> = crate::data::vocab::expr::get_app_args(c.clone())
            .iter()
            .cloned()
            .collect();
        for i in num_params..num_args {
            let pat_arg = &pat_args[i];
            if matches!(
                crate::data::vocab::expr::get_app_fn(pat_arg).view(),
                ExprView::Bvar { .. }
            ) {
                continue;
            }
            // `isConstructorApp?` only matches full applications: `args` has `numArgs` elements.
            let arg = args[i].clone();
            if check_child(g, e, &arg)? || check_match_cond_nested_child(g, e, &arg, pat_arg)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// `checkMatchCondParent e parent`: `e` is the root of a left-hand side (or, for `HEq`, of its
/// type) of an equation of the match condition `parent`.
pub fn check_match_cond_parent(g: &mut GoalM<'_>, e: &Expr, parent: &Expr) -> Res<bool> {
    // `let_expr Grind.MatchCond parent ← parent`: the metavariable-instantiating `let_expr`.
    let p = crate::meta::offset::instantiate_mvars_if_mvar_app(meta(g), parent);
    let Some(a) = crate::meta::expr_match::safe::app_args(&p, MATCH_COND.get(), 1) else {
        return Ok(false);
    };
    let mut curr = a[0].clone();
    loop {
        let ExprView::ForallE {
            binder_type: d,
            body: b,
            ..
        } = curr.view()
        else {
            return Ok(false);
        };
        let (d, b) = (d.clone(), b.clone());
        let (h, args) = spine(&d);
        if let Some([_, lhs, rhs]) = app_of(&h, &args, EQ.get(), 3) {
            let (lhs, rhs) = (lhs.clone(), rhs.clone());
            if check_child(g, e, &lhs)? {
                return Ok(true);
            }

            if !crate::grind::match_cond::has_loose_bvars(&lhs)
                && check_match_cond_nested_child(g, e, &lhs, &rhs)?
            {
                return Ok(true);
            }

            let _ = rhs;
        } else if let Some([alpha, lhs, _, rhs]) = app_of(&h, &args, HEQ.get(), 4) {
            let (alpha, lhs, rhs) = (alpha.clone(), lhs.clone(), rhs.clone());
            if check_child(g, e, &alpha)? || check_child(g, e, &lhs)? {
                return Ok(true);
            }

            if !crate::grind::match_cond::has_loose_bvars(&lhs)
                && check_match_cond_nested_child(g, e, &lhs, &rhs)?
            {
                return Ok(true);
            }

            let _ = rhs;
        }
        curr = b;
    }
}

/// `checkParents e`: every parent of the root `e` has a child (argument, `∀` domain or
/// non-dependent body, match-condition equation, or function) in `e`'s class; a non-root has no
/// parents.
pub fn check_parents(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    const D: &str = "Lean.Meta.Grind.checkParents";
    if is_root(g, e)? {
        let parents: Vec<Expr> = get_parents(g, e)?.parents().iter().cloned().collect();
        for parent in parents {
            if is_app(&parent) && use_fun_cc(g, &parent)? {
                continue;
            } else if crate::grind::util::is_match_cond(&parent) {
                if !check_match_cond_parent(g, e, &parent)? {
                    let (e2, p2) = (e.clone(), parent.clone());
                    return throw_error(g, m!("e: ", e2, ", parent: ", p2));
                }
                let ok = check_match_cond_parent(g, e, &parent)?;
                check(ok, D, 101, 8, "(← checkMatchCondParent e parent)\n      ");
            } else {
                let mut found = false;
                for arg in app_args(&parent) {
                    if check_child(g, e, &arg)? {
                        found = true;
                        break;
                    }
                }
                if let ExprView::ForallE {
                    binder_type: d,
                    body: b,
                    ..
                } = parent.view()
                {
                    let (d, b) = (d.clone(), b.clone());
                    if check_child(g, e, &d)? {
                        found = true;
                    }
                    if b.loose_bvar_range() == 0 && check_child(g, e, &b)? {
                        found = true;
                    }
                }
                if !found {
                    let f = app_fn(&parent).clone();
                    if !check_child(g, e, &f)? {
                        let (e2, p2) = (e.clone(), parent.clone());
                        return throw_error(g, m!("e: ", e2, ", parent: ", p2));
                    }
                    let ok = check_child(g, e, &f)?;
                    check(ok, D, 119, 10, "(← checkChild e parent.getAppFn)\n    ");
                }
            }
        }
    } else {
        let empty = get_parents(g, e)?.parents().is_nil();
        check(empty, D, 122, 6, "(← getParents e).isEmpty\n\n");
    }
    Ok(())
}

/// `checkPtrEqImpliesStructEq`: the internalized terms are pairwise distinct, by pointer and
/// structurally.
pub fn check_ptr_eq_implies_struct_eq(g: &mut GoalM<'_>) -> Res<()> {
    const D: &str = "Lean.Meta.Grind.checkPtrEqImpliesStructEq";
    use slean_rt::containers::PersistentArrayExt;
    let exprs: Vec<Expr> = crate::grind::goal_types::get_exprs(g)?.foldl(Vec::new(), |mut v, e| {
        v.push(e.clone());
        v
    });
    for i in 0..exprs.len() {
        for j in (i + 1)..exprs.len() {
            let (e1, e2) = (&exprs[i], &exprs[j]);
            check(!e1.ptr_eq(e2), D, 131, 6, "!isSameExpr e₁ e₂\n      ");
            check(
                !slean_leanobj::expr_eq::expr_equal(e1, e2),
                D,
                133,
                6,
                "!Expr.equal e₁ e₂\n\n",
            );
        }
    }
    Ok(())
}

/// `checkProofs`: the proof of every equality between members of a class type-checks.
pub fn check_proofs(g: &mut GoalM<'_>) -> Res<()> {
    let eqcs = crate::grind::split_info::get_eqcs(g)?;
    for eqc in eqcs.iter() {
        let eqc: Vec<Expr> = eqc.iter().cloned().collect();
        for a in eqc.iter() {
            for b in eqc.iter() {
                if a.ptr_eq(b) {
                    continue;
                }
                let p = crate::grind::goal_types::mk_eq_heq_proof(g, a.clone(), b.clone())?;
                {
                    let (a2, b2) = (a.clone(), b.clone());
                    trace_goal(g, CLS_DEBUG_PROOFS.get(), |_| Ok(m!(a2, " = ", b2)))?;
                }
                crate::meta::check::exports::check(
                    meta(g),
                    p.clone(),
                    lean_types::init::meta_types::TransparencyMode::from_repr(0),
                )?;
                if crate::grind::handles::is_tracing_enabled(g, CLS_DEBUG_PROOFS.get()) {
                    let t = crate::grind::meta_calls::infer_type(meta(g), p.clone())?;
                    trace_goal(g, CLS_DEBUG_PROOFS.get(), |_| Ok(m!("checked: ", t)))?;
                }
            }
        }
    }
    Ok(())
}

/// `checkCongrTable`: every entry of the congruence table is a congruence root found by a
/// lookup with its own key.
pub fn check_congr_table(g: &mut GoalM<'_>) -> Res<()> {
    const D: &str = "Lean.Meta.Grind.checkCongrTable";
    let keys = crate::grind::egraph_store::goal_congr_table_exprs(g);
    for e in keys {
        let c = is_congr_root(g, &e)?;
        check(c, D, 156, 4, "(← isCongrRoot e)\n    ");
        let Some(e2) = crate::grind::core::congr_table_find(g, &e) else {
            return throw_error(
                g,
                m!(
                    "`grind` internal error, stale congruence table entry",
                    indent_expr(&e)
                ),
            );
        };
        check(e.ptr_eq(&e2), D, 159, 4, "isSameExpr e e'\n\n");
    }
    Ok(())
}

/// `checkInvariants expensive`: with `grind.debug`, the congruence table, every term's parents,
/// interpreted terms' numerals and every class (all pairs of terms distinct and the solvers'
/// invariants when `expensive`); with `grind.debug.proofs` too, the class proofs.
pub fn check_invariants(g: &mut GoalM<'_>, expensive: bool) -> Res<()> {
    const D: &str = "Lean.Meta.Grind.checkInvariants";
    use slean_rt::containers::PersistentArrayExt;
    if crate::grind::types_misc::is_debug_enabled(g.inner_mut())? {
        check_congr_table(g)?;
        let exprs: Vec<Expr> =
            crate::grind::goal_types::get_exprs(g)?.foldl(Vec::new(), |mut v, e| {
                v.push(e.clone());
                v
            });
        for e in exprs {
            let node = crate::grind::goal_types::get_enode(g, &e)?;
            check_parents(g, node.self_())?;
            if node.interpreted() {
                let lit = crate::sym::canon::norm_num_lit_q(meta(g), node.self_())?;
                check(
                    lit.is_none(),
                    D,
                    171,
                    8,
                    "(← Sym.Canon.normNumLit? node.self).isNone\n      ",
                );
            }
            if node.self_().ptr_eq(node.root()) {
                check_eqc(g, &node)?;
            }
        }
        if expensive {
            check_ptr_eq_implies_struct_eq(g)?;
        }
        crate::grind::types_solvers::solvers_check_invariants(g)?;
    }
    if expensive {
        let opts = crate::core::rt::core_m::CoreOps::options(crate::grind::handles::core(g));
        if crate::core::rt::options::get_bool(&opts, OPT_DEBUG_PROOFS.get(), false) {
            check_proofs(g)?;
        }
    }
    Ok(())
}

/// `checkInvariants`' C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.checkInvariants", boxed)]
pub fn entry_check_invariants(g: &mut GoalM<'_>, expensive: bool) -> Res<()> {
    check_invariants(g, expensive)
}
<<<<<<< branch

/// `Goal.checkInvariants goal expensive`: `checkInvariants` on `goal` (its updated state
/// discarded).
pub fn goal_check_invariants(
    m: &mut lean_types::monad::GrindM<'_>,
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
    expensive: bool,
) -> Res<()> {
    crate::grind::action::goal_m_run(m, goal, |g| check_invariants(g, expensive)).map(|_| ())
}

/// `checkEqc`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkEqc",
    boxed
)]
pub fn entry_check_eqc(g: &mut GoalM<'_>, root: ENode) -> Res<()> {
    let root = &root;
    check_eqc(g, root)
}

/// `checkChild`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkChild", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_check_child(g: &mut GoalM<'_>, e: &Expr, child: &Expr) -> Res<bool> {
    check_child(g, e, child)
}

/// `checkMatchCondParent`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkMatchCondParent",
    boxed
)]
pub fn entry_check_match_cond_parent(g: &mut GoalM<'_>, e: &Expr, parent: Expr) -> Res<bool> {
    let parent = &parent;
    check_match_cond_parent(g, e, parent)
}

/// `checkParents`' C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkParents",
    boxed
)]
pub fn entry_check_parents(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let e = &e;
    check_parents(g, e)
}

/// `checkPtrEqImpliesStructEq`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkPtrEqImpliesStructEq",
    boxed
)]
pub fn entry_check_ptr_eq_implies_struct_eq(g: &mut GoalM<'_>) -> Res<()> {
    check_ptr_eq_implies_struct_eq(g)
}

/// `checkProofs`' C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkProofs",
    boxed
)]
pub fn entry_check_proofs(g: &mut GoalM<'_>) -> Res<()> {
    check_proofs(g)
}

/// `checkCongrTable`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkCongrTable",
    boxed
)]
pub fn entry_check_congr_table(g: &mut GoalM<'_>) -> Res<()> {
    check_congr_table(g)
}

/// `Goal.checkInvariants`' C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.checkInvariants", boxed)]
pub fn entry_goal_check_invariants(
    m: &mut lean_types::monad::GrindM<'_>,
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
    expensive: bool,
) -> Res<()> {
    goal_check_invariants(m, goal, expensive)
}
||||||| base

/// `Goal.checkInvariants goal expensive`: `checkInvariants` on `goal` (its updated state
/// discarded).
pub fn goal_check_invariants(
    m: &mut lean_types::monad::GrindM<'_>,
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
    expensive: bool,
) -> Res<()> {
    crate::grind::action::goal_m_run(m, goal, |g| check_invariants(g, expensive)).map(|_| ())
}

/// `checkEqc`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkEqc",
    boxed
)]
pub fn entry_check_eqc(g: &mut GoalM<'_>, root: ENode) -> Res<()> {
    // v4.37's change is gated in `check_eqc` (`if_else_ge_4_37!`).
    let root = &root;
    check_eqc(g, root)
}

/// `checkChild`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkChild", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_check_child(g: &mut GoalM<'_>, e: &Expr, child: &Expr) -> Res<bool> {
    check_child(g, e, child)
}

/// `checkMatchCondParent`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkMatchCondParent",
    boxed
)]
pub fn entry_check_match_cond_parent(g: &mut GoalM<'_>, e: &Expr, parent: Expr) -> Res<bool> {
    // v4.37's change is gated in `check_match_cond_parent` (`if_ge_4_37!`).
    let parent = &parent;
    check_match_cond_parent(g, e, parent)
}

/// `checkParents`' C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkParents",
    boxed
)]
pub fn entry_check_parents(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let e = &e;
    check_parents(g, e)
}

/// `checkPtrEqImpliesStructEq`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkPtrEqImpliesStructEq",
    boxed
)]
pub fn entry_check_ptr_eq_implies_struct_eq(g: &mut GoalM<'_>) -> Res<()> {
    check_ptr_eq_implies_struct_eq(g)
}

/// `checkProofs`' C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkProofs",
    boxed
)]
pub fn entry_check_proofs(g: &mut GoalM<'_>) -> Res<()> {
    check_proofs(g)
}

/// `checkCongrTable`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkCongrTable",
    boxed
)]
pub fn entry_check_congr_table(g: &mut GoalM<'_>) -> Res<()> {
    check_congr_table(g)
}

/// `Goal.checkInvariants`' C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.checkInvariants", boxed)]
pub fn entry_goal_check_invariants(
    m: &mut lean_types::monad::GrindM<'_>,
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
    expensive: bool,
) -> Res<()> {
    goal_check_invariants(m, goal, expensive)
}
=======
>>>>>>> main
