//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Inv.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): the E-graph's invariant checks run under `grind.debug`
//! (`checkEqc`, `checkParents`, `checkPtrEqImpliesStructEq`, `checkProofs`,
//! `checkCongrTable`, `checkInvariants`).
//!
//! A failed `assert!` prints Lean's panic message and gives `GoalM`'s default, an error.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::core::rt::message::indent_expr;
use crate::grind::goal_types::{
    get_congr_root, get_next, get_parents, get_root, get_root_q, has_same_type, is_congr_root,
    is_root, use_fun_cc,
};
use crate::grind::handles::{Res, meta, panic_goal, throw_error, trace_goal};
use crate::m;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::Nat;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::types::{ENode, ENodeApi};
use lean_types::monad::GoalM;
use lean_types::prelude::*;

names! {
    MATCH_COND = "Lean.Grind.MatchCond";
    EQ = "Eq";
    HEQ = "HEq";
    CLS_DEBUG_PROOFS = "grind.debug.proofs";
}

/// `assert! cond` in the private `decl` at `line:col` of `Inv.lean`, `text` as Lean's compiler has it.
fn check(g: &mut GoalM<'_>, cond: bool, decl: &str, line: u32, col: u32, text: &str) -> Res<()> {
    if cond {
        return Ok(());
    }
    let module = "Lean.Meta.Tactic.Grind.Inv";
    let report = format!(
        "PANIC at _private.{module}.0.Lean.Meta.Grind.{decl} {module}:{line}:{col}: assertion violation: {text}"
    );
    panic_goal(g, &report)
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
    const D: &str = "checkEqc";
    let mut size: u64 = 0;
    let mut curr = root.self_().clone();
    loop {
        size += 1;
        let r = get_root(g, &curr)?;
        check(
            g,
            r.ptr_eq(root.self_()),
            D,
            23,
            4,
            "isSameExpr ( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.684779629._hygCtx._hyg.53.0 ) root.self\n    -- Check congruence root. Literals are not in the congruence table: given `x = 1`, the term `-1`\n    -- is congruent to `-x`, but the satellite solvers are responsible for `-x = -1`.\n    ",
        )?;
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
                        g,
                        e.ptr_eq(&cr),
                        D,
                        29,
                        10,
                        "isSameExpr e ( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.684779629._hygCtx._hyg.211.0 )\n      ",
                    )?;
                }
            } else {
                let c = is_congr_root(g, &curr)?;
                check(
                    g,
                    c,
                    D,
                    31,
                    8,
                    "( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.684779629._hygCtx._hyg.258.0 )\n    -- If the equivalence class does not have HEq proofs, then the types must be definitionally equal.\n    ",
                )?;
            }
        }
        if !root.heq_proofs() {
            let same = has_same_type(meta(g), curr.clone(), root.self_().clone())?;
            check(
                g,
                same,
                D,
                34,
                6,
                "( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.684779629._hygCtx._hyg.319.0 )\n    -- Starting at `curr`, following the `target?` field leads to `root`.\n    ",
            )?;
        }
        let mut n = curr.clone();
        while let Some(t) = crate::grind::types_misc::get_target_q(g, &n)?
            .get()
            .cloned()
        {
            n = t;
        }
        check(
            g,
            n.ptr_eq(root.self_()),
            D,
            42,
            4,
            "isSameExpr n root.self\n    -- Go to next element\n    ",
        )?;
        curr = get_next(g, &curr)?;
        if root.self_().ptr_eq(&curr) {
            break;
        }
    }
    check(
        g,
        *root.size() == Nat::from_u64(size),
        D,
        48,
        2,
        "root.size == size\n\n",
    )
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
    const D: &str = "checkParents";
    if is_root(g, e)? {
        let parents: Vec<Expr> = get_parents(g, e)?.parents().iter().cloned().collect();
        for parent in parents {
            // (Lean asks whatever the parent is)
            if use_fun_cc(g, &parent)? && is_app(&parent) {
                continue;
            } else if crate::grind::util::is_match_cond(&parent) {
                if !check_match_cond_parent(g, e, &parent)? {
                    let (e2, p2) = (e.clone(), parent.clone());
                    return throw_error(g, m!("e: ", e2, ", parent: ", p2));
                }
                let ok = check_match_cond_parent(g, e, &parent)?;
                check(
                    g,
                    ok,
                    D,
                    101,
                    8,
                    "( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.3145645808._hygCtx._hyg.193.0 )\n      ",
                )?;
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
                    check(
                        g,
                        ok,
                        D,
                        119,
                        10,
                        "( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.3145645808._hygCtx._hyg.486.0 )\n    ",
                    )?;
                }
            }
        }
    } else {
        let empty = get_parents(g, e)?.parents().is_nil();
        check(
            g,
            empty,
            D,
            122,
            6,
            "( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.3145645808._hygCtx._hyg.530.0 ).isEmpty\n\n",
        )?;
    }
    Ok(())
}

/// `checkPtrEqImpliesStructEq`: the internalized terms are pairwise distinct, by pointer and
/// structurally.
pub fn check_ptr_eq_implies_struct_eq(g: &mut GoalM<'_>) -> Res<()> {
    const D: &str = "checkPtrEqImpliesStructEq";
    let exprs = g.with_state(crate::grind::egraph_store::goal_exprs_array);
    // `exprs[i]` for each `i` below `exprs.size`: a term of the array, or a report and the default where it says more than it has
    // (one object, as Lean's default is: two of them are the same term)
    let default = crate::data::vocab::expr_consts::inst_inhabited_expr();
    let at =
        |i: usize| crate::data::panic::persistent_elem(&exprs, &Nat::small(i), || default.clone());
    let size = slean_rt::containers::PersistentArrayExt::size(&exprs).cut();
    for (i, ()) in size.times().enumerate() {
        let e1 = &at(i);
        for j in (i + 1..).take_while(|&j| size > j) {
            let e2 = &at(j);
            let same = e1.ptr_eq(e2);
            check(
                g,
                !same,
                D,
                131,
                6,
                "!isSameExpr e₁ e₂\n      -- and the two expressions must not be structurally equal\n      ",
            )?;
            let equal = slean_leanobj::expr_eq::expr_equal(e1, e2);
            check(g, !equal, D, 133, 6, "!Expr.equal e₁ e₂\n\n")?;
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
    const D: &str = "checkCongrTable";
    let keys = crate::grind::egraph_store::goal_congr_table_exprs(g);
    for e in keys {
        let c = is_congr_root(g, &e)?;
        check(
            g,
            c,
            D,
            156,
            4,
            "( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.3283713146._hygCtx._hyg.56.0 )\n    ",
        )?;
        let Some(e2) = crate::grind::core::congr_table_find(g, &e) else {
            return throw_error(
                g,
                m!(
                    "`grind` internal error, stale congruence table entry",
                    indent_expr(&e)
                ),
            );
        };
        check(g, e.ptr_eq(&e2), D, 159, 4, "isSameExpr e e'\n\n")?;
    }
    Ok(())
}

/// `checkInvariants expensive`: with `grind.debug`, the congruence table, every term's parents,
/// interpreted terms' numerals and every class (all pairs of terms distinct and the solvers'
/// invariants when `expensive`); with `grind.debug.proofs` too, the class proofs.
pub fn check_invariants(g: &mut GoalM<'_>, expensive: bool) -> Res<()> {
    if crate::grind::types_misc::is_debug_enabled(g.inner_mut())? {
        check_congr_table(g)?;
        for e in crate::grind::goal_types::get_exprs(g) {
            let node = crate::grind::goal_types::get_enode(g, &e)?;
            check_parents(g, node.self_())?;
            if node.interpreted() {
                let lit = crate::sym::canon::norm_num_lit_q(meta(g), node.self_())?;
                if !lit.is_none() {
                    return panic_goal(
                        g,
                        "PANIC at Lean.Meta.Grind.checkInvariants Lean.Meta.Tactic.Grind.Inv:171:8: assertion violation: ( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.3119225764._hygCtx._hyg.90.0 ).isNone\n      ",
                    );
                }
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
        if crate::data::data::options::get(
            &opts,
            crate::lean_globals::lean::meta::tactic::grind::types::PROOFS.get(),
        ) {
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
