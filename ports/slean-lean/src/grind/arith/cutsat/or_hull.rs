//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/OrHull.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): hulls of disjunctions. Given a disjunction
//! `d₁ ∨ … ∨ dₙ` that is `True`, where each `dᵢ` is a conjunction containing linear constraints,
//! the constraints `lin + k ≤ 0` are asserted such that every `dᵢ` contains a conjunct implying
//! `lin + kᵢ ≤ 0` with `k ≤ kᵢ`: e.g., `(b = true ∧ y = x + 1) ∨ (b = false ∧ y = x + 2)` implies
//! `x + 1 ≤ y` and `y ≤ x + 2`. The hull avoids case splits that only matter for these bounds.
//!
//! Safe code over lean-types handles; entries from export!.

use super::le_cnstr;
use super::nat::nat_to_int;
use super::norm::to_linear_expr;
use super::types::le_cnstr as mk_le_cnstr;
use super::util::inconsistent;
use crate::grind::handles::{Res, config, meta};
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Int, LArray, Nat};
use lean_types::init::data::int::linear::{Expr as LinExpr, Poly, PolyView};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    LeCnstrProof, OrHullAtom, OrHullKind,
};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption};
use slean_init::arith::init::data::int::linear as poly_ops;

name! {
    OR = "Or",
    AND = "And",
    EQ = "Eq",
    LE = "LE.le",
    NAT = "Nat",
    INT = "Int",
    OF_EQ = "Nat.ToInt.of_eq",
    OF_LE = "Nat.ToInt.of_le",
}

/// `HullEntry` (private): a constraint `lin + k ≤ 0` implied by a disjunct. `alt.k` is set when the
/// hull is known.
#[derive(Clone)]
struct HullEntry {
    lin: Poly,
    k: Int,
    expr: Expr,
    atom: OrHullAtom,
}

fn is_const_of(e: &Expr, n: &lean_types::init::prelude::Name) -> bool {
    crate::sym::expr_match::safe::is_const_of(e, n)
}

/// `getDisjuncts e acc` (private): the disjuncts of the right-nested disjunction `e`.
fn get_disjuncts(e: &Expr) -> Vec<Expr> {
    let mut acc = Vec::new();
    let mut e = e.clone();
    loop {
        let (head, args) = spine(&e);
        let Some([a, b]) = app_of(&head, &args, OR.get(), 2) else {
            acc.push(e);
            return acc;
        };
        acc.push(a.clone());
        let b = b.clone();
        e = b;
    }
}

/// `isNatOrInt α` (private).
fn is_nat_or_int(alpha: &Expr) -> bool {
    is_const_of(alpha, NAT.get()) || is_const_of(alpha, INT.get())
}

/// `isArithAtom e` (private): an equality or inequality over `Nat` or `Int`.
fn is_arith_atom(e: &Expr) -> bool {
    let (head, args) = spine(e);
    if let Some([alpha, _, _]) = app_of(&head, &args, EQ.get(), 3) {
        return is_nat_or_int(alpha);
    }
    if let Some([alpha, _, _, _]) = app_of(&head, &args, LE.get(), 4) {
        return is_nat_or_int(alpha);
    }
    false
}

/// `getArithConjuncts d revPath acc` (private): the conjuncts of `d` that are linear constraints,
/// with their paths (`true`: the right conjunct).
fn get_arith_conjuncts(d: &Expr, rev_path: &mut Vec<bool>, acc: &mut Vec<(Vec<bool>, Expr)>) {
    let (head, args) = spine(d);
    if let Some([a, b]) = app_of(&head, &args, AND.get(), 2) {
        let (a, b) = (a.clone(), b.clone());
        rev_path.push(false);
        get_arith_conjuncts(&a, rev_path, acc);
        rev_path.pop();
        rev_path.push(true);
        get_arith_conjuncts(&b, rev_path, acc);
        rev_path.pop();
    } else if is_arith_atom(d) {
        acc.push((rev_path.clone(), d.clone()));
    }
}

/// `mkEntry p expr atom entries` (private): `p` as `lin + k`, an entry unless `lin` is a constant.
fn mk_entry(p: Poly, expr: Expr, atom: OrHullAtom, entries: &mut Vec<HullEntry>) {
    let k = poly_ops::get_const(&p);
    let lin = poly_ops::add_const(p, &k.neg());
    if matches!(lin.view(), PolyView::Num { .. }) {
        return;
    }
    entries.push(HullEntry { lin, k, expr, atom });
}

/// `pushEntries gen path c entries` (private): the hull entries of the conjunct `c` at `path`.
fn push_entries(
    g: &mut GoalM<'_>,
    generation: &Nat,
    path: &[bool],
    c: &Expr,
    entries: &mut Vec<HullEntry>,
) -> Res<()> {
    let ci = crate::meta::offset::instantiate_mvars_if_mvar_app(meta(g), c);
    let (head, args) = spine(&ci);
    let (a, b, is_eq, is_nat) = if let Some([alpha, a, b]) = app_of(&head, &args, EQ.get(), 3) {
        (a.clone(), b.clone(), true, is_const_of(alpha, NAT.get()))
    } else if let Some([alpha, inst, a, b]) = app_of(&head, &args, LE.get(), 4) {
        let (alpha, inst, a, b) = (alpha.clone(), inst.clone(), a.clone(), b.clone());
        let is_nat = is_const_of(&alpha, NAT.get());
        let ok = if is_nat {
            crate::meta::inst_testers::exports::nat_s_is_inst_l_e_nat(meta(g), inst)?
        } else {
            crate::meta::inst_testers::exports::int_s_is_inst_l_e_int(meta(g), inst)?
        };
        if !ok {
            return Ok(());
        }
        (a, b, false, is_nat)
    } else {
        return Ok(());
    };
    let (a2, b2, to_int_thm) = if is_nat {
        let ra = nat_to_int(g, a.clone())?;
        let rb = nat_to_int(g, b.clone())?;
        let (a2, h1) = (ra.fst().clone(), ra.snd().clone());
        let (b2, h2) = (rb.fst().clone(), rb.snd().clone());
        let thm = if is_eq { OF_EQ.get() } else { OF_LE.get() };
        let h = [a, b, a2.clone(), b2.clone(), h1, h2]
            .into_iter()
            .fold(Expr::r#const(thm.clone(), List::nil()), Expr::app);
        (a2, b2, LOption::some(h))
    } else {
        (a, b, LOption::none())
    };
    let lhs = to_linear_expr(g, a2, generation.clone())?;
    let rhs = to_linear_expr(g, b2, generation.clone())?;
    let p = poly_ops::expr_norm(&LinExpr::sub(lhs.clone(), rhs.clone()));
    let _ = path;
    let mk_atom =
        |kind: OrHullKind| OrHullAtom::mk(to_int_thm.clone(), lhs.clone(), rhs.clone(), kind);
    if is_eq {
        mk_entry(p.clone(), c.clone(), mk_atom(OrHullKind::Eq), entries);
        mk_entry(
            poly_ops::mul(p, &Int::from_i64(-1)),
            c.clone(),
            mk_atom(OrHullKind::EqNeg),
            entries,
        );
    } else {
        mk_entry(p, c.clone(), mk_atom(OrHullKind::Le), entries);
    }
    Ok(())
}

/// `findStrongest? entries lin` (private): the entry for `lin` with the largest constant, i.e., the
/// strongest one (the first of them).
fn find_strongest(entries: &[HullEntry], lin: &Poly) -> Option<HullEntry> {
    entries.iter().fold(None, |r: Option<HullEntry>, entry| {
        if !lean_types::derive::beq(&entry.lin, lin) {
            return r;
        }
        match r {
            Some(best) => {
                if best.k < entry.k {
                    Some(entry.clone())
                } else {
                    Some(best)
                }
            }
            None => Some(entry.clone()),
        }
    })
}

/// `assertOrHull e`: the hull constraints of the disjunction `e`, which is `True`, asserted.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.assertOrHull", boxed)]
pub fn assert_or_hull(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if !config(g).lia() {
        return Ok(());
    }
    if inconsistent(g)? {
        return Ok(());
    }
    let ds = get_disjuncts(&e);
    let conjss: Vec<Vec<(Vec<bool>, Expr)>> = ds
        .iter()
        .map(|d| {
            let mut acc = Vec::new();
            get_arith_conjuncts(d, &mut Vec::new(), &mut acc);
            acc
        })
        .collect();
    if conjss.iter().any(|c| c.is_empty()) {
        return Ok(());
    }
    let generation = crate::grind::goal_types::get_generation(g, &e)?;
    let mut entriess: Vec<Vec<HullEntry>> = Vec::new();
    for conjs in &conjss {
        let mut entries = Vec::new();
        for (path, c) in conjs {
            push_entries(g, &generation, path, c, &mut entries)?;
        }
        if entries.is_empty() {
            return Ok(());
        }
        entriess.push(entries);
    }
    let Some(entries0) = entriess.first().cloned() else {
        return Ok(());
    };
    let mut done: Vec<Poly> = Vec::new();
    for entry in &entries0 {
        if done.iter().any(|p| lean_types::derive::beq(p, &entry.lin)) {
            continue;
        }
        done.push(entry.lin.clone());
        let Some(bests) = entriess
            .iter()
            .map(|es| find_strongest(es, &entry.lin))
            .collect::<Option<Vec<HullEntry>>>()
        else {
            continue;
        };
        let init = bests
            .first()
            .map(|b| b.k.clone())
            .unwrap_or_else(|| entry.k.clone());
        let k = bests
            .iter()
            .fold(init, |k, best| if best.k < k { best.k.clone() } else { k });
        let support_entries: Vec<(Expr, OrHullAtom)> = bests
            .iter()
            .map(|best| (best.expr.clone(), best.atom.clone()))
            .collect();
        let support = lean_obj::closure::Closure::from_fn_local(1, move |mut args| {
            let sub = Expr::from_obj(args.pop().expect("one argument"));
            for (expr, atom) in &support_entries {
                if lean_glue::instances::lean_expr_eqv(expr.obj(), sub.obj()) {
                    return LOption::some(atom.clone()).into_obj();
                }
            }
            LOption::<OrHullAtom>::none().into_obj()
        });
        let c = mk_le_cnstr(
            poly_ops::add_const(entry.lin.clone(), &k),
            LeCnstrProof::or_hull(e.clone(), lean_obj::Value::into_obj(support)),
        );
        le_cnstr::assert(g, c)?;
        if inconsistent(g)? {
            return Ok(());
        }
    }
    Ok(())
}

pub mod or_hull_consts {
    use lean_obj::Value as _;
    use lean_types::derive::Inhabited as _;
    lean_obj::lean_const! {
        #[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.instInhabitedBounds.default", module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.OrHull")]
        pub c_inst_inhabited_bounds_default "Lean.Meta.Grind.Arith.Cutsat.instInhabitedBounds.default" = {
            lean_types::lean::meta::tactic::grind::arith::cutsat::or_hull::Bounds::default_value().into_obj()
        }
    }
    lean_obj::lean_const! {
        #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.OrHull.0.Lean.Meta.Grind.Arith.Cutsat.instInhabitedBounds", module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.OrHull")]
        pub c_inst_inhabited_bounds "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.OrHull.0.Lean.Meta.Grind.Arith.Cutsat.instInhabitedBounds" = {
            c_inst_inhabited_bounds_default()
        }
    }
}
