//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/OrHull.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): hulls of disjunctions. For each direction
//! `lin`, a formula can imply a bound `lin + k ≤ 0`. Conjunction retains the strongest bound in
//! that direction; disjunction takes the weakest bound supported by both sides. For example,
//! `(b = true ∧ y = x + 1) ∨ (b = false ∧ y = x + 2)` implies `x + 1 ≤ y` and `y ≤ x + 2`. These
//! bounds compose across successive disjunctions without case splitting (the folds are
//! `crate::grind::formula`'s).
//!
//! Safe code over lean-types handles; entries from export!.

use super::le_cnstr;
use super::nat::{nat_to_int, nat_to_int_expr};
use super::norm::{LinearExprCtx, to_linear_expr, to_linear_expr_with};
use super::types::le_cnstr as mk_le_cnstr;
use super::util::inconsistent;
use crate::grind::formula::{self, ExprStructMap, Rules};
use crate::grind::handles::{Res, config, meta, sym};
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Int, LArray, Nat};
use lean_types::init::data::int::linear::{Expr as LinExpr, Poly, PolyView};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    LeCnstrProof, OrHullAtom, OrHullKind,
};
use lean_types::monad::{GoalM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_init::arith::init::data::int::linear as poly_ops;
use std::collections::{BTreeMap, BTreeSet, HashMap};

name! {
    EQ = "Eq",
    LE = "LE.le",
    NAT = "Nat",
    INT = "Int",
    OF_EQ = "Nat.ToInt.of_eq",
    OF_LE = "Nat.ToInt.of_le",
}

/// `HullEntry` (private): the bound `lin + k ≤ 0` and the atom implying it.
#[derive(Clone)]
struct HullEntry {
    lin: Poly,
    k: Int,
    atom: OrHullAtom,
}

/// `Poly`'s structural equality as a hash key (`PHashMap Poly`, `Std.HashMap Poly`).
fn poly_key(p: &Poly) -> String {
    let mut key = String::new();
    let mut p = p.clone();
    loop {
        match p.view() {
            PolyView::Num { k } => {
                key.push_str(&k.to_string());
                return key;
            }
            PolyView::Add { k, v, p: rest } => {
                key.push_str(&format!("{k}*{v}+"));
                let rest = rest.clone();
                p = rest;
            }
        }
    }
}

/// `Bounds` (private): positions preserve source order when a conjunction extends either child's
/// table.
#[derive(Clone, Default)]
struct Bounds {
    ordered: BTreeMap<Int, HullEntry>,
    index: HashMap<String, Int>,
}

impl Bounds {
    /// `Bounds.insertAt s i b`.
    fn insert_at(mut self, i: Int, b: HullEntry) -> Bounds {
        self.index.insert(poly_key(&b.lin), i.clone());
        self.ordered.insert(i, b);
        self
    }

    /// `Bounds.find? s lin`.
    fn find(&self, lin: &Poly) -> Option<(Int, &HullEntry)> {
        let i = self.index.get(&poly_key(lin))?;
        Some((i.clone(), self.ordered.get(i)?))
    }
}

/// `isNatOrInt α` (private).
fn is_nat_or_int(alpha: &Expr) -> bool {
    crate::sym::expr_match::safe::is_const_of(alpha, NAT.get())
        || crate::sym::expr_match::safe::is_const_of(alpha, INT.get())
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

/// `Atom` (private).
struct Atom {
    a: Expr,
    b: Expr,
    is_eq: bool,
    is_nat: bool,
}

/// `getAtom? e` (private).
fn get_atom(m: &mut MetaM<'_>, e: &Expr) -> Res<Option<Atom>> {
    let ei = crate::meta::offset::instantiate_mvars_if_mvar_app(m, e);
    let (head, args) = spine(&ei);
    if let Some([alpha, a, b]) = app_of(&head, &args, EQ.get(), 3) {
        if !is_nat_or_int(alpha) {
            return Ok(None);
        }
        let is_nat = crate::sym::expr_match::safe::is_const_of(alpha, NAT.get());
        return Ok(Some(Atom {
            a: a.clone(),
            b: b.clone(),
            is_eq: true,
            is_nat,
        }));
    }
    if let Some([alpha, inst, a, b]) = app_of(&head, &args, LE.get(), 4) {
        if !is_nat_or_int(alpha) {
            return Ok(None);
        }
        let is_nat = crate::sym::expr_match::safe::is_const_of(alpha, NAT.get());
        let ok = if is_nat {
            crate::meta::inst_testers::exports::nat_s_is_inst_l_e_nat(m, inst.clone())?
        } else {
            crate::meta::inst_testers::exports::int_s_is_inst_l_e_int(m, inst.clone())?
        };
        if !ok {
            return Ok(None);
        }
        return Ok(Some(Atom {
            a: a.clone(),
            b: b.clone(),
            is_eq: false,
            is_nat,
        }));
    }
    Ok(None)
}

/// `mkEntry p atom entries` (private): `p` as `lin + k`, an entry unless `lin` is a constant.
fn mk_entry(p: Poly, atom: OrHullAtom, entries: Bounds) -> Bounds {
    let k = poly_ops::get_const(&p);
    let lin = poly_ops::add_const(p, &k.neg());
    if matches!(lin.view(), PolyView::Num { .. }) {
        return entries;
    }
    let i = Int::from_i64(entries.ordered.len() as i64);
    entries.insert_at(i, HullEntry { lin, k, atom })
}

/// `atomEntries gen c` (private): the bounds of the atom `c`.
fn atom_entries(g: &mut GoalM<'_>, generation: &Nat, c: &Expr) -> Res<Bounds> {
    let Some(Atom {
        a,
        b,
        is_eq,
        is_nat,
    }) = get_atom(meta(g), c)?
    else {
        return Ok(Bounds::default());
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
    let atom =
        |kind: OrHullKind| OrHullAtom::mk(to_int_thm.clone(), lhs.clone(), rhs.clone(), kind);
    Ok(if is_eq {
        let entries = mk_entry(p.clone(), atom(OrHullKind::Eq), Bounds::default());
        mk_entry(
            poly_ops::mul(p, &Int::from_i64(-1)),
            atom(OrHullKind::EqNeg),
            entries,
        )
    } else {
        mk_entry(p, atom(OrHullKind::Le), Bounds::default())
    })
}

/// `andBounds as bs` (private): the strongest bound in each direction.
fn and_bounds(r#as: &Bounds, bs: &Bounds) -> Bounds {
    if r#as.ordered.is_empty() {
        return bs.clone();
    }
    if bs.ordered.is_empty() {
        return r#as.clone();
    }
    if bs.ordered.len() <= r#as.ordered.len() {
        return bs.ordered.values().fold(r#as.clone(), |mut s, b| {
            if let Some(i) = s.index.get(&poly_key(&b.lin)).cloned() {
                if let Some(a) = s.ordered.get_mut(&i)
                    && a.k < b.k
                {
                    *a = b.clone();
                }
                s
            } else {
                let i = s
                    .ordered
                    .keys()
                    .next_back()
                    .cloned()
                    .unwrap_or_else(|| Int::from_i64(0))
                    .add(&Int::from_i64(1));
                s.insert_at(i, b.clone())
            }
        });
    }
    // Prepend the left directions in reverse order, retaining their positions on ties.
    r#as.ordered.values().rev().fold(bs.clone(), |s, a| {
        let i = s
            .ordered
            .keys()
            .next()
            .cloned()
            .unwrap_or_else(|| Int::from_i64(0))
            .sub(&Int::from_i64(1));
        let Some((j, b)) = s.find(&a.lin).map(|(j, b)| (j, b.clone())) else {
            return s.insert_at(i, a.clone());
        };
        let mut s = s;
        s.ordered.remove(&j);
        s.insert_at(i, if a.k < b.k { b } else { a.clone() })
    })
}

/// `orBounds as bs` (private): the weakest bound supported by both sides.
fn or_bounds(r#as: &Bounds, bs: &Bounds) -> Bounds {
    let left_smaller = r#as.ordered.len() <= bs.ordered.len();
    let (xs, ys) = if left_smaller { (r#as, bs) } else { (bs, r#as) };
    let mut result = Bounds::default();
    for (i, x) in &xs.ordered {
        let Some((j, y)) = ys.find(&x.lin) else {
            continue;
        };
        let pos = if left_smaller { i.clone() } else { j };
        let entry = if x.k <= y.k { x.clone() } else { y.clone() };
        result = result.insert_at(pos, entry);
    }
    result
}

/// `PreviewState` (private): the variables and directions of the preview, numbered in order of
/// appearance.
#[derive(Default)]
struct PreviewState {
    /// `ExprPtr ↦ Var`: keyed by address, the expression kept alive.
    vars: HashMap<usize, (Expr, u64)>,
    directions: HashMap<String, u64>,
}

/// `Directions` (private): `Std.TreeSet Nat`.
type Directions = BTreeSet<u64>;

/// The fold's context: `MonadCacheT ExprStructEq Directions PreviewM` over the goal.
struct HullCx<'g, 'a> {
    g: &'g mut GoalM<'a>,
    preview: PreviewState,
    directions: ExprStructMap<Directions>,
}

/// `previewVar e` (private).
fn preview_var(g: &mut GoalM<'_>, preview: &mut PreviewState, e: &Expr) -> Res<u64> {
    let e = crate::sym::sym_m::share_common(sym(g), e.clone())?;
    let next = preview.vars.len() as u64;
    let addr = lean_obj::Value::as_obj(&e).addr();
    Ok(preview.vars.entry(addr).or_insert((e, next)).1)
}

/// `previewDirection lin` (private).
fn preview_direction(preview: &mut PreviewState, lin: &Poly) -> u64 {
    let next = preview.directions.len() as u64;
    *preview.directions.entry(poly_key(lin)).or_insert(next)
}

/// `toLinearExprWith previewVar`'s callbacks.
struct PreviewVars<'c, 'g, 'a> {
    g: &'c mut GoalM<'a>,
    preview: &'c mut PreviewState,
    _g: std::marker::PhantomData<&'g ()>,
}

impl<'c, 'g, 'a> LinearExprCtx<'a> for PreviewVars<'c, 'g, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        meta(self.g)
    }
    fn to_var(&mut self, e: &Expr, _generation: &Nat) -> Res<LinExpr> {
        Ok(LinExpr::var(Nat::from_u64(preview_var(
            self.g,
            self.preview,
            e,
        )?)))
    }
}

/// `previewAtom e` (private): the directions of the atom `e`, computed without registering solver
/// terms.
fn preview_atom(cx: &mut HullCx<'_, '_>, e: &Expr) -> Res<Directions> {
    let Some(Atom {
        a,
        b,
        is_eq,
        is_nat,
    }) = get_atom(meta(cx.g), e)?
    else {
        return Ok(Directions::new());
    };
    let (a, b) = if is_nat {
        let a = nat_to_int_expr(meta(cx.g), &a)?;
        let a = crate::sym::sym_m::share_common(sym(cx.g), a)?;
        let b = nat_to_int_expr(meta(cx.g), &b)?;
        let b = crate::sym::sym_m::share_common(sym(cx.g), b)?;
        (a, b)
    } else {
        (a, b)
    };
    let mut vars = PreviewVars {
        g: &mut *cx.g,
        preview: &mut cx.preview,
        _g: std::marker::PhantomData,
    };
    let lhs = to_linear_expr_with(&mut vars, &a)?;
    let rhs = to_linear_expr_with(&mut vars, &b)?;
    let p = poly_ops::expr_norm(&LinExpr::sub(lhs, rhs));
    let lin = poly_ops::add_const(p.clone(), &poly_ops::get_const(&p).neg());
    if matches!(lin.view(), PolyView::Num { .. }) {
        return Ok(Directions::new());
    }
    let mut dirs = Directions::new();
    dirs.insert(preview_direction(&mut cx.preview, &lin));
    if is_eq {
        dirs.insert(preview_direction(
            &mut cx.preview,
            &poly_ops::mul(lin, &Int::from_i64(-1)),
        ));
    }
    Ok(dirs)
}

/// `admitConjunct e supported` (private): a disjunction inside a conjunction contributes only if
/// its alternatives share a direction, inspected before any solver term is registered. All such
/// queries share one direction cache.
fn admit_conjunct(
    cx: &mut HullCx<'_, '_>,
    e: &Expr,
    supported: &dyn Fn(&Expr) -> bool,
) -> Res<bool> {
    if formula::or_args(e).is_none() {
        return Ok(true);
    }
    let mut cache = std::mem::take(&mut cx.directions);
    let dirs = formula::fold_cached(
        cx,
        &mut cache,
        &mut Rules {
            atom: &mut preview_atom,
            and: &|a: &Directions, b: &Directions| a.union(b).copied().collect(),
            or: &|a: &Directions, b: &Directions| a.intersection(b).copied().collect(),
        },
        e,
        &|sub| {
            if supported(sub) {
                None
            } else {
                Some(Directions::new())
            }
        },
    );
    cx.directions = cache;
    Ok(!dirs?.is_empty())
}

/// The proof's `support` for the bound `b`: the atom of each subformula whose summary implies `b`
/// (`fun sub => do let (_, a) ← (← summary.find? sub).find? b.lin; guard (b.k ≤ a.k); return
/// a.atom`), as a Lean closure over the computed entries.
fn support_closure(
    summary: &formula::Summary<Bounds>,
    b: &HullEntry,
) -> lean_obj::closure::Closure {
    let entries: Vec<Prod<Expr, OrHullAtom>> = summary
        .entries()
        .filter_map(|(sub, bounds)| {
            let (_, a) = bounds.find(&b.lin)?;
            (b.k <= a.k).then(|| Prod::new(sub.clone(), a.atom.clone()))
        })
        .collect();
    let entries = LArray::from_vec(entries);
    lean_obj::closure::Closure::from_fn_with(
        [lean_obj::Value::into_obj(entries)],
        1,
        |caps, mut args| {
            use lean_obj::Value as _;
            let sub = Expr::from_obj(args.pop().expect("one argument"));
            let entries = LArray::<Prod<Expr, OrHullAtom>>::cast_ref(&caps[0]);
            match entries.iter().find(|p| formula::struct_eq(p.fst(), &sub)) {
                Some(p) => LOption::some(p.snd().clone()).into_obj(),
                None => LOption::<OrHullAtom>::none().into_obj(),
            }
        },
    )
}

/// `assertOrHull e`: the common linear bounds of the disjunction `e`, known to be true, asserted.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.assertOrHull", boxed)]
pub fn assert_or_hull(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if !config(g).lia() {
        return Ok(());
    }
    if inconsistent(g)? {
        return Ok(());
    }
    let generation = crate::grind::goal_types::get_generation(g, &e)?;
    let mut cx = HullCx {
        g,
        preview: PreviewState::default(),
        directions: ExprStructMap::default(),
    };
    let summary = formula::fold_relevant(
        &mut cx,
        &is_arith_atom,
        Bounds::default(),
        &|b: &Bounds| b.ordered.is_empty(),
        &mut Rules {
            atom: &mut |cx: &mut HullCx<'_, '_>, c: &Expr| atom_entries(cx.g, &generation, c),
            and: &and_bounds,
            or: &or_bounds,
        },
        &e,
        &mut admit_conjunct,
    )?;
    let g = cx.g;
    if inconsistent(g)? {
        return Ok(());
    }
    for b in summary.root.ordered.values() {
        let support = support_closure(&summary, b);
        let c = mk_le_cnstr(
            poly_ops::add_const(b.lin.clone(), &b.k),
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
