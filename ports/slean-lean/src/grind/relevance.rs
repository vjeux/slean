//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/Relevance.lean`
//! (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): relevance filter for `grind`
//! facts (`Grind.Config.filterFacts`).

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::grind::handles::{Res, config, grind_ctx, meta};
use crate::grind::types_solvers::solvers_is_relevant_atom;
use lean_obj::{LArray, Nat, Obj};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::meta::tactic::grind::types::{
    EMatchDiagSource, SkippedFact, SkippedFactApi as _, SplitSource,
};
use lean_types::monad::GoalM;
use lean_types::{List, Option as LOption, Prod};
use slean_rt::containers::TreeSetExt as _;
use slean_rt::containers::phash_map::PersistentHashMapExt as _;

crate::static_name! {
    N_EQ = "Eq";
    N_NE = "Ne";
    N_LE = "LE.le";
    N_LT = "LT.lt";
    N_GE = "GE.ge";
    N_GT = "GT.gt";
    N_DVD = "Dvd.dvd";
    N_NAT_LE = "Nat.le";
    N_NAT_LT = "Nat.lt";
    N_NAT = "Nat";
    N_TRUE = "True";
    N_FALSE = "False";
    N_BOOL = "Bool";
    N_NOT = "Not";
    N_AND = "And";
    N_OR = "Or";
    N_IFF = "Iff";
    N_EXISTS = "Exists";
    N_ITE = "ite";
    N_ALREADY_NORM = "Lean.Grind.alreadyNorm";
    N_MATCH_COND = "Lean.Grind.MatchCond";
    GRIND_RELEVANCE = "grind.relevance";
}

fn app_args(e: &Expr, c: &Name, n: usize) -> Option<Vec<Expr>> {
    crate::meta::expr_match::safe::app_args(e, c, n)
}

fn has_loose_bvars(e: &Expr) -> bool {
    crate::data::vocab::expr::has_loose_bvars(e)
}

fn is_prop_expr(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Sort { u } if matches!(u.view(), LevelView::Zero))
}

/// `getRelationType? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.getRelationType?", boxed)]
pub fn get_relation_type_q(e: &Expr) -> LOption<Expr> {
    let alpha = if let Some(a) = app_args(e, N_EQ.get(), 3) {
        Some(a[0].clone())
    } else if let Some(a) = app_args(e, N_NE.get(), 3) {
        Some(a[0].clone())
    } else if let Some(a) = app_args(e, N_LE.get(), 4) {
        Some(a[0].clone())
    } else if let Some(a) = app_args(e, N_LT.get(), 4) {
        Some(a[0].clone())
    } else if let Some(a) = app_args(e, N_GE.get(), 4) {
        Some(a[0].clone())
    } else if let Some(a) = app_args(e, N_GT.get(), 4) {
        Some(a[0].clone())
    } else if let Some(a) = app_args(e, N_DVD.get(), 4) {
        Some(a[0].clone())
    } else if app_args(e, N_NAT_LE.get(), 2).is_some() || app_args(e, N_NAT_LT.get(), 2).is_some() {
        Some(Expr::r#const(N_NAT.get().clone(), List::nil()))
    } else {
        None
    };
    LOption::from_option(alpha.filter(|a| !has_loose_bvars(a)))
}

/// `isRelationOver e p` for a Rust `p`.
pub fn is_relation_over_with(
    g: &mut GoalM<'_>,
    e: &Expr,
    p: impl FnOnce(&mut GoalM<'_>, Expr) -> Res<bool>,
) -> Res<bool> {
    let Some(alpha) = get_relation_type_q(e).get().cloned() else {
        return Ok(false);
    };
    p(g, alpha)
}

/// `isRelationOver e p`.
#[lean_obj::lean_export("Lean.Meta.Grind.isRelationOver", boxed)]
pub fn is_relation_over(g: &mut GoalM<'_>, e: &Expr, p: Obj) -> Res<bool> {
    let Some(alpha) = get_relation_type_q(e).get().cloned() else {
        return Ok(false);
    };
    let r = crate::grind::types_solvers::call(g, &p, vec![alpha.into_obj()])?;
    Ok(r.unbox() == Some(1))
}

fn collect_atoms_into(e: &Expr, quant: bool, out: &mut Vec<Expr>) {
    match e.view() {
        ExprView::Mdata { expr, .. } => collect_atoms_into(expr, quant, out),
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            if !has_loose_bvars(body) {
                collect_atoms_into(binder_type, quant, out);
                collect_atoms_into(body, quant, out);
            } else if quant {
                collect_atoms_into(body, quant, out);
            } else {
                out.push(e.clone());
            }
        }
        ExprView::LetE { value, body, .. } => {
            collect_atoms_into(value, quant, out);
            collect_atoms_into(body, quant, out);
        }
        ExprView::Const { decl_name, .. }
            if *decl_name == *N_TRUE.get() || *decl_name == *N_FALSE.get() => {}
        _ => {
            if let Some(a) = app_args(e, N_ALREADY_NORM.get(), 1) {
                collect_atoms_into(&a[0], quant, out);
            } else if let Some(a) = app_args(e, N_MATCH_COND.get(), 1) {
                collect_atoms_into(&a[0], quant, out);
            } else if let Some(a) = app_args(e, N_NOT.get(), 1) {
                collect_atoms_into(&a[0], quant, out);
            } else if let Some(a) = app_args(e, N_AND.get(), 2) {
                collect_atoms_into(&a[0], quant, out);
                collect_atoms_into(&a[1], quant, out);
            } else if let Some(a) = app_args(e, N_OR.get(), 2) {
                collect_atoms_into(&a[0], quant, out);
                collect_atoms_into(&a[1], quant, out);
            } else if let Some(a) = app_args(e, N_IFF.get(), 2) {
                collect_atoms_into(&a[0], quant, out);
                collect_atoms_into(&a[1], quant, out);
            } else if let Some(a) = app_args(e, N_EXISTS.get(), 2) {
                if let ExprView::Lam { body, .. } = a[1].view() {
                    collect_atoms_into(body, quant, out);
                } else {
                    out.push(e.clone());
                }
            } else if let Some(a) = app_args(e, N_ITE.get(), 5) {
                if is_prop_expr(&a[0]) {
                    collect_atoms_into(&a[1], quant, out);
                    collect_atoms_into(&a[3], quant, out);
                    collect_atoms_into(&a[4], quant, out);
                } else {
                    out.push(e.clone());
                }
            } else if let Some(a) = app_args(e, N_EQ.get(), 3) {
                if is_prop_expr(&a[0]) {
                    collect_atoms_into(&a[1], quant, out);
                    collect_atoms_into(&a[2], quant, out);
                } else {
                    out.push(e.clone());
                }
            } else {
                out.push(e.clone());
            }
        }
    }
}

/// `Relevance.collectAtoms e quant atoms`.
#[lean_obj::lean_export("Lean.Meta.Grind.Relevance.collectAtoms", boxed)]
pub fn collect_atoms(e: Expr, quant: bool, atoms: LArray<Expr>) -> LArray<Expr> {
    let mut out: Vec<Expr> = atoms.iter().cloned().collect();
    collect_atoms_into(&e, quant, &mut out);
    LArray::from_vec(out)
}

fn is_bool_eq(e: &Expr) -> bool {
    if let Some(a) = app_args(e, N_EQ.get(), 3) {
        crate::data::vocab::expr::is_const_of(&a[0], N_BOOL.get())
    } else {
        false
    }
}

fn name_cmp_ord(a: &Name, b: &Name) -> std::cmp::Ordering {
    slean_leanobj::expr_lt::name_cmp(a.as_obj(), b.as_obj())
}

fn expr_has_const(
    e: &Expr,
    symbols: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
) -> bool {
    match e.view() {
        ExprView::Const { decl_name, .. } => symbols.contains(&name_cmp_ord, decl_name),
        ExprView::App { r#fn, arg } => {
            expr_has_const(r#fn, symbols) || expr_has_const(arg, symbols)
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => expr_has_const(binder_type, symbols) || expr_has_const(body, symbols),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            expr_has_const(r#type, symbols)
                || expr_has_const(value, symbols)
                || expr_has_const(body, symbols)
        }
        ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
            expr_has_const(expr, symbols)
        }
        _ => false,
    }
}

fn contains_relevant_symbol(g: &GoalM<'_>, e: &Expr) -> bool {
    let symbols = grind_ctx(g).relevant_symbols();
    !symbols.is_empty() && expr_has_const(e, symbols)
}

/// `Relevance.isRelevantAtom e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Relevance.isRelevantAtom", boxed)]
pub fn is_relevant_atom(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    if is_bool_eq(&e) {
        return Ok(true);
    }
    if solvers_is_relevant_atom(g, e.clone())? {
        return Ok(true);
    }
    Ok(contains_relevant_symbol(g, &e))
}

fn push_eq_fvar_sides(e: &Expr, out: &mut Vec<Expr>) {
    if let Some(a) = app_args(e, N_EQ.get(), 3) {
        if matches!(a[1].view(), ExprView::Fvar { .. }) {
            out.push(a[1].clone());
        }
        if matches!(a[2].view(), ExprView::Fvar { .. }) {
            out.push(a[2].clone());
        }
    }
}

/// `Relevance.getSkippedKeys atoms`.
#[lean_obj::lean_export("Lean.Meta.Grind.Relevance.getSkippedKeys", boxed)]
pub fn get_skipped_keys(atoms: &LArray<Expr>) -> LArray<Expr> {
    let mut keys = Vec::new();
    for atom in atoms.iter() {
        if !has_loose_bvars(atom) {
            keys.push(atom.clone());
            push_eq_fvar_sides(atom, &mut keys);
        }
    }
    LArray::from_vec(keys)
}

fn collect_fvars_into(e: &Expr, seen: &mut std::collections::HashSet<Name>, out: &mut Vec<FVarId>) {
    match e.view() {
        ExprView::Fvar { fvar_id } => {
            let n = fvar_id.name().clone();
            if seen.insert(n) {
                out.push(fvar_id.clone());
            }
        }
        ExprView::App { r#fn, arg } => {
            collect_fvars_into(r#fn, seen, out);
            collect_fvars_into(arg, seen, out);
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => {
            collect_fvars_into(binder_type, seen, out);
            collect_fvars_into(body, seen, out);
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            collect_fvars_into(r#type, seen, out);
            collect_fvars_into(value, seen, out);
            collect_fvars_into(body, seen, out);
        }
        ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
            collect_fvars_into(expr, seen, out);
        }
        _ => {}
    }
}

/// `Relevance.getRelevantKeys atoms`.
#[lean_obj::lean_export("Lean.Meta.Grind.Relevance.getRelevantKeys", boxed)]
pub fn get_relevant_keys(atoms: &LArray<Expr>) -> LArray<Expr> {
    let mut seen = std::collections::HashSet::new();
    let mut fvars = Vec::new();
    let mut keys = Vec::new();
    for atom in atoms.iter() {
        collect_fvars_into(atom, &mut seen, &mut fvars);
        if !has_loose_bvars(atom) {
            keys.push(atom.clone());
        }
    }
    for id in fvars {
        keys.push(Expr::fvar(id));
    }
    LArray::from_vec(keys)
}

fn phset_of(o: &Obj) -> PersistentHashMap<Expr, Obj> {
    PersistentHashMap::from_obj(o.clone())
}

/// `Relevance.checkFact prop`.
#[lean_obj::lean_export("Lean.Meta.Grind.Relevance.checkFact", boxed)]
pub fn check_fact(
    g: &mut GoalM<'_>,
    prop: Expr,
) -> Res<Prod<lean_types::Boxed<bool>, LArray<Expr>>> {
    let cfg = config(g);
    let quant = !cfg.ematch().is_zero() && !cfg.gen_local().is_zero();
    let atoms = collect_atoms(prop, quant, LArray::new());
    if atoms.is_empty() {
        return Ok(Prod::new(lean_types::Boxed::new(true), atoms));
    }
    let known = phset_of(g.state().to_goal_state().relevance().keys());
    let skipped_keys = get_skipped_keys(&atoms);
    if skipped_keys.iter().any(|k| known.contains(k)) {
        return Ok(Prod::new(lean_types::Boxed::new(true), atoms));
    }
    for atom in atoms.iter() {
        if is_relevant_atom(g, atom.clone())? {
            return Ok(Prod::new(lean_types::Boxed::new(true), atoms.clone()));
        }
    }
    Ok(Prod::new(lean_types::Boxed::new(false), atoms))
}

/// `Relevance.registerKeys keys generation`.
#[lean_obj::lean_export("Lean.Meta.Grind.Relevance.registerKeys", boxed)]
pub fn register_keys(g: &mut GoalM<'_>, keys: &LArray<Expr>, generation: Nat) -> Res<()> {
    let rel = g.state().to_goal_state().relevance().clone();
    let mut known = phset_of(rel.keys());
    let new_keys: Vec<Expr> = keys
        .iter()
        .filter(|k| !known.contains(k))
        .cloned()
        .collect();
    if new_keys.is_empty() {
        return Ok(());
    }
    for k in &new_keys {
        known = known.insert(k.clone(), Obj::boxed(0));
    }
    let known_obj = known.into_obj();
    g.state().update(|goal| {
        let gs = goal.to_goal_state().clone();
        let r = gs.relevance().clone().with_keys(known_obj.clone());
        goal.with_to_goal_state(gs.with_relevance(r))
    });
    let skipped_list: Vec<SkippedFact> = rel.skipped().iter().cloned().collect();
    if skipped_list.is_empty() {
        return Ok(());
    }
    let mut woken = Vec::new();
    let mut remaining = Vec::new();
    for fact in skipped_list {
        if fact
            .keys()
            .iter()
            .any(|k| new_keys.iter().any(|nk| nk == k))
        {
            woken.push(fact);
        } else {
            remaining.push(fact);
        }
    }
    if woken.is_empty() {
        return Ok(());
    }
    let rem_list = List::from_vec(remaining);
    g.state().update(|goal| {
        let gs = goal.to_goal_state().clone();
        let r = gs.relevance().clone().with_skipped(rem_list.clone());
        goal.with_to_goal_state(gs.with_relevance(r))
    });
    for fact in woken.into_iter().rev() {
        let p = fact.prop().clone();
        crate::grind::handles::trace(g, GRIND_RELEVANCE.get(), move |_| {
            Ok(crate::m!(
                "asserting skipped fact",
                crate::core::rt::message::indent_expr(&p)
            ))
        })?;
        let fgen = if generation >= *fact.generation() {
            generation.clone()
        } else {
            fact.generation().clone()
        };
        crate::grind::goal_limits::add_new_raw_fact(
            g,
            fact.proof().clone(),
            fact.prop().clone(),
            fgen,
            SplitSource::input(),
            EMatchDiagSource::other(),
        )?;
        let rkeys = get_relevant_keys(fact.atoms());
        register_keys(g, &rkeys, generation.clone())?;
    }
    Ok(())
}

/// `checkIrrelevant? prop generation`.
#[lean_obj::lean_export("Lean.Meta.Grind.checkIrrelevant?", boxed)]
pub fn check_irrelevant_q(
    g: &mut GoalM<'_>,
    prop: Expr,
    generation: Nat,
) -> Res<LOption<LArray<Expr>>> {
    if !grind_ctx(g).filter_facts() {
        return Ok(LOption::none());
    }
    let prop = crate::grind::handles::instantiate_mvars(meta(g), prop);
    let pair = check_fact(g, prop)?;
    let relevant = pair.fst().get();
    let atoms = pair.snd().clone();
    if relevant {
        let keys = get_relevant_keys(&atoms);
        register_keys(g, &keys, generation)?;
        Ok(LOption::none())
    } else {
        Ok(LOption::some(atoms))
    }
}

/// `skipFact proof prop atoms generation`.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.skipFact",
    boxed,
    red_arg(x0, x1, x2, x3, x4 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void),
    red_arg_boxed
)]
pub fn skip_fact(
    g: &mut GoalM<'_>,
    proof: Expr,
    prop: Expr,
    atoms: LArray<Expr>,
    generation: Nat,
) -> Res<()> {
    let p = prop.clone();
    crate::grind::handles::trace(g, GRIND_RELEVANCE.get(), move |_| {
        Ok(crate::m!(
            "skipping",
            crate::core::rt::message::indent_expr(&p)
        ))
    })?;
    let keys = get_skipped_keys(&atoms);
    let fact = SkippedFact::mk(proof, prop, generation, atoms, keys);
    g.state().update(|goal| {
        let gs = goal.to_goal_state().clone();
        let rel = gs.relevance().clone();
        let skipped = List::cons(fact.clone(), rel.skipped().clone());
        goal.with_to_goal_state(gs.with_relevance(rel.with_skipped(skipped)))
    });
    Ok(())
}

/// `filterFact prop proof generation`.
#[lean_obj::lean_export("Lean.Meta.Grind.filterFact", boxed)]
pub fn filter_fact(g: &mut GoalM<'_>, prop: Expr, proof: Expr, generation: Nat) -> Res<bool> {
    let Some(atoms) = check_irrelevant_q(g, prop.clone(), generation.clone())?
        .get()
        .cloned()
    else {
        return Ok(true);
    };
    skip_fact(g, proof, prop, atoms, generation)?;
    Ok(false)
}

/// `registerRelevantFact prop generation`.
#[lean_obj::lean_export("Lean.Meta.Grind.registerRelevantFact", boxed)]
pub fn register_relevant_fact(g: &mut GoalM<'_>, prop: Expr, generation: Nat) -> Res<()> {
    if !grind_ctx(g).filter_facts() {
        return Ok(());
    }
    let prop = crate::grind::handles::instantiate_mvars(meta(g), prop);
    let cfg = config(g);
    let quant = !cfg.ematch().is_zero() && !cfg.gen_local().is_zero();
    let atoms = collect_atoms(prop, quant, LArray::new());
    let keys = get_relevant_keys(&atoms);
    register_keys(g, &keys, generation)
}
