//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/BVDecide/EPR/Stratification.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0): sort-graph stratification check and Eades-Lin-Smyth
//! cycle-cutting repair for EPR problems.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::MetaM;
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, LString, Nat, Value as _};
use lean_types::Prod;
use lean_types::init::prelude::{Except, ExceptApi as _};
use lean_types::lean::meta::tactic::bv_decide::epr::basic::{
    EprProblem, EprProblemApi as _, FunInfoApi as _, QuantifiedFact, QuantifiedFactApi as _,
    SortId, SortIdApi as _, SortInfoApi as _,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{Hyp, HypApi as _};
use slean_rt::containers::hash_map::HashMapExt as _;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

fn sort_key(s: &SortId) -> u64 {
    s.idx().to_u64().unwrap_or(0)
}

fn problem_facts(problem: &EprProblem) -> Vec<Hyp> {
    let mut facts: Vec<Hyp> = problem.ground_facts().iter().cloned().collect();
    for q in problem.quantified_facts().iter() {
        facts.push(q.hyp().clone());
    }
    facts
}

fn problem_sort_ids(problem: &EprProblem) -> Vec<SortId> {
    let mut ids: Vec<SortId> = problem.sort_info().fold(Vec::new(), |mut v, k, _| {
        v.push(k.clone());
        v
    });
    ids.sort_by_key(sort_key);
    ids
}

fn fun_entries(
    problem: &EprProblem,
) -> Vec<(
    Expr,
    lean_types::lean::meta::tactic::bv_decide::epr::basic::FunInfo,
)> {
    problem.fun_info().fold(Vec::new(), |mut v, f, info| {
        v.push((f.clone(), info.clone()));
        v
    })
}

struct SortGraph {
    edges: BTreeMap<(u64, u64), Vec<Expr>>,
    successors: BTreeMap<u64, Vec<u64>>,
}

impl SortGraph {
    fn of_problem(problem: &EprProblem) -> Self {
        let mut edges: BTreeMap<(u64, u64), Vec<Expr>> = BTreeMap::new();
        let mut successors: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
        for (f, info) in fun_entries(problem) {
            let dst = sort_key(info.result_sort());
            for arg in info.argument_sorts().iter() {
                let src = sort_key(arg);
                let entry = edges.entry((src, dst)).or_default();
                if entry.is_empty() {
                    successors.entry(src).or_default().push(dst);
                }
                if !entry.iter().any(|e| e == &f) {
                    entry.push(f.clone());
                }
            }
        }
        Self { edges, successors }
    }

    fn cyclic_components(&self, sorts: &[SortId]) -> Vec<Vec<u64>> {
        // Tarjan SCC on sort ids
        let mut index = 0usize;
        let mut stack = Vec::new();
        let mut on_stack = HashSet::new();
        let mut indices: HashMap<u64, usize> = HashMap::new();
        let mut lowlink: HashMap<u64, usize> = HashMap::new();
        let mut sccs = Vec::new();

        fn strongconnect(
            v: u64,
            succs: &BTreeMap<u64, Vec<u64>>,
            index: &mut usize,
            stack: &mut Vec<u64>,
            on_stack: &mut HashSet<u64>,
            indices: &mut HashMap<u64, usize>,
            lowlink: &mut HashMap<u64, usize>,
            sccs: &mut Vec<Vec<u64>>,
        ) {
            indices.insert(v, *index);
            lowlink.insert(v, *index);
            *index += 1;
            stack.push(v);
            on_stack.insert(v);
            if let Some(ws) = succs.get(&v) {
                for &w in ws {
                    if !indices.contains_key(&w) {
                        strongconnect(w, succs, index, stack, on_stack, indices, lowlink, sccs);
                        let lw = lowlink[&w];
                        let lv = lowlink.get_mut(&v).unwrap();
                        if lw < *lv {
                            *lv = lw;
                        }
                    } else if on_stack.contains(&w) {
                        let iw = indices[&w];
                        let lv = lowlink.get_mut(&v).unwrap();
                        if iw < *lv {
                            *lv = iw;
                        }
                    }
                }
            }
            if lowlink[&v] == indices[&v] {
                let mut comp = Vec::new();
                while let Some(w) = stack.pop() {
                    on_stack.remove(&w);
                    comp.push(w);
                    if w == v {
                        break;
                    }
                }
                sccs.push(comp);
            }
        }

        for s in sorts {
            let v = sort_key(s);
            if !indices.contains_key(&v) {
                strongconnect(
                    v,
                    &self.successors,
                    &mut index,
                    &mut stack,
                    &mut on_stack,
                    &mut indices,
                    &mut lowlink,
                    &mut sccs,
                );
            }
        }

        let mut out = Vec::new();
        for mut comp in sccs {
            if comp.len() == 1 {
                let s = comp[0];
                if self.edges.contains_key(&(s, s)) {
                    out.push(vec![s]);
                }
            } else {
                comp.sort_unstable();
                out.push(comp);
            }
        }
        out
    }

    fn funs_within(&self, comp: &[u64]) -> Vec<Expr> {
        let set: BTreeSet<u64> = comp.iter().copied().collect();
        let mut funs: Vec<Expr> = Vec::new();
        for (&(src, dst), ef) in &self.edges {
            if set.contains(&src) && set.contains(&dst) {
                for f in ef {
                    if !funs.iter().any(|x| x == f) {
                        funs.push(f.clone());
                    }
                }
            }
        }
        funs.sort_by(|a, b| {
            if slean_leanobj::expr_lt::lt(a, b) {
                std::cmp::Ordering::Less
            } else if slean_leanobj::expr_lt::lt(b, a) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        });
        funs
    }
}

fn expr_contains_any(e: &Expr, fs: &[Expr]) -> bool {
    if fs.iter().any(|f| f == e) {
        return true;
    }
    match e.view() {
        ExprView::App { r#fn, arg } => expr_contains_any(r#fn, fs) || expr_contains_any(arg, fs),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => expr_contains_any(binder_type, fs) || expr_contains_any(body, fs),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            expr_contains_any(r#type, fs)
                || expr_contains_any(value, fs)
                || expr_contains_any(body, fs)
        }
        ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
            expr_contains_any(expr, fs)
        }
        _ => false,
    }
}

fn mentions_any(fact: &Hyp, fs: &[Expr]) -> bool {
    !fs.is_empty() && expr_contains_any(fact.r#type(), fs)
}

fn els_order(sorts: &[u64], weight: impl Fn(u64, u64) -> usize) -> Vec<u64> {
    let mut remaining: Vec<u64> = sorts.to_vec();
    let mut front = Vec::new();
    let mut back = Vec::new();
    while !remaining.is_empty() {
        let out_w = |s: u64| -> usize {
            remaining
                .iter()
                .filter(|&&t| t != s)
                .map(|&t| weight(s, t))
                .sum()
        };
        let in_w = |s: u64| -> usize {
            remaining
                .iter()
                .filter(|&&t| t != s)
                .map(|&t| weight(t, s))
                .sum()
        };
        if let Some(pos) = remaining.iter().position(|&s| out_w(s) == 0) {
            back.push(remaining.remove(pos));
        } else if let Some(pos) = remaining.iter().position(|&s| in_w(s) == 0) {
            front.push(remaining.remove(pos));
        } else {
            let mut best_idx = 0usize;
            let mut best_delta = out_w(remaining[0]) as isize - in_w(remaining[0]) as isize;
            for (i, &s) in remaining.iter().enumerate().skip(1) {
                let d = out_w(s) as isize - in_w(s) as isize;
                if d > best_delta {
                    best_delta = d;
                    best_idx = i;
                }
            }
            front.push(remaining.remove(best_idx));
        }
    }
    back.reverse();
    front.extend(back);
    front
}

/// `EprProblem.checkStratified problem`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.EprProblem.checkStratified", boxed)]
pub fn check_stratified(
    _m: &mut MetaM<'_>,
    problem: EprProblem,
) -> MetaResult<Except<MessageData, lean_obj::Obj>> {
    let problem = &problem;
    let graph = SortGraph::of_problem(problem);
    let sorts = problem_sort_ids(problem);
    let components = graph.cyclic_components(&sorts);
    if components.is_empty() {
        return Ok(Except::ok(lean_obj::Obj::boxed(0)));
    }
    let mut msg = format!("EPR problem is not stratified");
    for comp in &components {
        msg.push_str(&format!("\nfunctions form a cycle between sorts {comp:?}:"));
        for f in graph.funs_within(comp) {
            msg.push_str(&format!("\n  {f:?}"));
        }
    }
    Ok(Except::error(
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(&msg)),
    ))
}

/// `EprProblem.stratify problem`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.EprProblem.stratify", boxed)]
pub fn stratify(
    _m: &mut MetaM<'_>,
    problem: EprProblem,
) -> MetaResult<Prod<EprProblem, LArray<Hyp>>> {
    let sorts = problem_sort_ids(&problem);
    if SortGraph::of_problem(&problem)
        .cyclic_components(&sorts)
        .is_empty()
    {
        return Ok(Prod::new(problem, LArray::new()));
    }
    let all_funs = fun_entries(&problem);
    let mut cuts: Vec<Expr> = Vec::new();
    for (f, info) in &all_funs {
        let res = sort_key(info.result_sort());
        if info.argument_sorts().iter().any(|a| sort_key(a) == res) && !cuts.iter().any(|x| x == f)
        {
            cuts.push(f.clone());
        }
    }
    let mut filtered_funs = lean_types::lean_std::data::hash_map::basic::HashMap::empty();
    for (f, info) in &all_funs {
        if !cuts.iter().any(|x| x == f) {
            filtered_funs = filtered_funs.insert(f.clone(), info.clone());
        }
    }
    let pruned = problem.clone().with_fun_info(filtered_funs);
    let graph = SortGraph::of_problem(&pruned);
    let components = graph.cyclic_components(&sorts);
    let facts: Vec<Hyp> = problem_facts(&problem)
        .into_iter()
        .filter(|fact| !mentions_any(fact, &cuts))
        .collect();
    let mut weights: BTreeMap<(u64, u64), usize> = BTreeMap::new();
    for (&edge, funs) in &graph.edges {
        let w = facts.iter().filter(|fact| mentions_any(fact, funs)).count();
        weights.insert(edge, w);
    }
    for comp in &components {
        let order = els_order(comp, |src, dst| *weights.get(&(src, dst)).unwrap_or(&0));
        let order_map: HashMap<u64, usize> =
            order.iter().enumerate().map(|(i, &s)| (s, i)).collect();
        for (&(src, dst), funs) in &graph.edges {
            if let (Some(&os), Some(&od)) = (order_map.get(&src), order_map.get(&dst)) {
                if os >= od {
                    for f in funs {
                        if !cuts.iter().any(|x| x == f) {
                            cuts.push(f.clone());
                        }
                    }
                }
            }
        }
    }
    let ground_facts: Vec<Hyp> = problem
        .ground_facts()
        .iter()
        .filter(|h| !mentions_any(h, &cuts))
        .cloned()
        .collect();
    let quant_facts: Vec<QuantifiedFact> = problem
        .quantified_facts()
        .iter()
        .filter(|q| !mentions_any(q.hyp(), &cuts))
        .cloned()
        .collect();
    let mut final_funs = lean_types::lean_std::data::hash_map::basic::HashMap::empty();
    for (f, info) in &all_funs {
        let single = [f.clone()];
        if ground_facts.iter().any(|h| mentions_any(h, &single))
            || quant_facts.iter().any(|q| mentions_any(q.hyp(), &single))
        {
            final_funs = final_funs.insert(f.clone(), info.clone());
        }
    }
    let dropped: Vec<Hyp> = problem_facts(&problem)
        .into_iter()
        .filter(|h| mentions_any(h, &cuts))
        .collect();
    let out_problem = problem
        .with_ground_facts(LArray::from_vec(ground_facts))
        .with_quantified_facts(LArray::from_vec(quant_facts))
        .with_fun_info(final_funs);
    Ok(Prod::new(out_problem, LArray::from_vec(dropped)))
}
