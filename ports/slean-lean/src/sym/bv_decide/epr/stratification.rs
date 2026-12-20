//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/BVDecide/EPR/Stratification.lean`
//! (Copyright (c) 2026 Lean FRO, LLC, Apache 2.0): the stratification check of an EPR problem
//! (its functions and constants combine to finitely many ground terms exactly when the sort graph
//! is acyclic) and its repair, which drops the facts that mention the functions cut from the
//! cycles.

use std::collections::HashMap as StdHashMap;

use lean_obj::LArray;
use lean_types::Prod;
use lean_types::init::prelude::{Except, ExceptApi as _};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::bv_decide::epr::basic::{
    EprProblem, EprProblemApi as _, FunInfo, FunInfoApi as _, QuantifiedFactApi as _, SortId,
    SortIdApi as _,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{Hyp, HypApi as _};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

use super::basic::{entries, get_bang, hash_map_filter, msg_list, sort_msg};
use crate::core::rt::message::{MessageData, ToMessageData as _};
use crate::meta::imports::MetaResult;

crate::name! {
    META_TACTIC_BV_EPR = "Meta.Tactic.bv.epr",
}

fn key(s: &SortId) -> u64 {
    s.idx().to_u64().unwrap_or(u64::MAX)
}

/// `EprProblem.facts problem`: the ground facts, then the quantified facts' hypotheses.
fn problem_facts(problem: &EprProblem) -> Vec<Hyp> {
    let mut facts: Vec<Hyp> = problem.ground_facts().iter().cloned().collect();
    facts.extend(problem.quantified_facts().iter().map(|q| q.hyp().clone()));
    facts
}

/// `EprProblem.sortIds problem`: the sorts by index.
fn problem_sort_ids(problem: &EprProblem) -> Vec<SortId> {
    let mut ids: Vec<SortId> = entries(problem.sort_info())
        .into_iter()
        .map(|(s, _)| s)
        .collect();
    crate::sym::bv_decide::normalize::rewrite::qsort(&mut ids, &|a, b| key(a) < key(b));
    ids
}

/// `Expr.lt`'s order on an array (`qsort Expr.lt`).
fn sort_exprs(es: &mut Vec<Expr>) {
    crate::sym::bv_decide::normalize::rewrite::qsort(es, &|a, b| slean_leanobj::expr_lt::lt(a, b));
}

/// `(e.find? p).isSome` with `p` membership in `fs` (`BEq Expr`).
fn mentions_any_expr(e: &Expr, fs: &[Expr]) -> bool {
    if fs.iter().any(|f| f == e) {
        return true;
    }
    match e.view() {
        ExprView::App { r#fn, arg } => mentions_any_expr(r#fn, fs) || mentions_any_expr(arg, fs),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => mentions_any_expr(binder_type, fs) || mentions_any_expr(body, fs),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            mentions_any_expr(r#type, fs)
                || mentions_any_expr(value, fs)
                || mentions_any_expr(body, fs)
        }
        ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
            mentions_any_expr(expr, fs)
        }
        _ => false,
    }
}

/// `stratify.mentionsAny fact fs`.
fn mentions_any(fact: &Hyp, fs: &[Expr]) -> bool {
    !fs.is_empty() && mentions_any_expr(fact.r#type(), fs)
}

/// `Lean.SCC.scc vertices successorsOf` (Lean/Util/SCC.lean) over sorts: Tarjan's components,
/// in the order they are completed, each listed from its root up the stack.
fn scc(vertices: &[SortId], successors_of: &dyn Fn(&SortId) -> Vec<SortId>) -> Vec<Vec<SortId>> {
    #[derive(Clone, Copy, Default)]
    struct Data {
        index: Option<usize>,
        lowlink: Option<usize>,
        on_stack: bool,
    }
    struct St {
        stack: Vec<SortId>,
        next_index: usize,
        data: StdHashMap<u64, Data>,
        sccs: Vec<Vec<SortId>>,
    }
    impl St {
        fn get(&self, a: &SortId) -> Data {
            self.data.get(&key(a)).copied().unwrap_or_default()
        }
        /// `updateLowLinkOf a v`.
        fn update_low_link(&mut self, a: &SortId, v: Option<usize>) {
            if let Some(d) = self.data.get_mut(&key(a)) {
                d.lowlink = match (d.lowlink, v) {
                    (i, None) => i,
                    (None, i) => i,
                    (Some(i), Some(j)) => Some(i.min(j)),
                };
            }
        }
        /// `addSCC a`: the stack popped down to `a`, each popped vertex off the stack.
        fn add_scc(&mut self, a: &SortId) {
            let mut new_scc = Vec::new();
            while let Some(b) = self.stack.pop() {
                if let Some(d) = self.data.get_mut(&key(&b)) {
                    d.on_stack = false;
                }
                let found = key(&b) == key(a);
                new_scc.push(b);
                if found {
                    break;
                }
            }
            new_scc.reverse();
            self.sccs.push(new_scc);
        }
        /// `sccAux successorsOf a`.
        fn aux(&mut self, successors_of: &dyn Fn(&SortId) -> Vec<SortId>, a: &SortId) {
            self.stack.push(a.clone());
            self.data.insert(
                key(a),
                Data {
                    index: Some(self.next_index),
                    lowlink: Some(self.next_index),
                    on_stack: true,
                },
            );
            self.next_index += 1;
            for b in successors_of(a) {
                let bd = self.get(&b);
                if bd.index.is_none() {
                    self.aux(successors_of, &b);
                    let bd = self.get(&b);
                    self.update_low_link(a, bd.lowlink);
                } else if bd.on_stack {
                    self.update_low_link(a, bd.index);
                }
            }
            let ad = self.get(a);
            if ad.lowlink == ad.index {
                self.add_scc(a);
            }
        }
    }
    let mut st = St {
        stack: Vec::new(),
        next_index: 0,
        data: StdHashMap::new(),
        sccs: Vec::new(),
    };
    for a in vertices {
        if st.get(a).index.is_none() {
            st.aux(successors_of, a);
        }
    }
    st.sccs
}

/// `SortGraph`: the sorts as nodes and an edge from each argument sort of a function to its
/// result sort, annotated with the functions responsible for it.
struct SortGraph {
    edges: StdHashMap<(u64, u64), Vec<Expr>>,
    successors: StdHashMap<u64, Vec<SortId>>,
}

impl SortGraph {
    /// `SortGraph.ofProblem problem`.
    fn of_problem(problem: &EprProblem) -> Self {
        let mut graph = SortGraph {
            edges: StdHashMap::new(),
            successors: StdHashMap::new(),
        };
        for (f, info) in entries(problem.fun_info()) {
            for arg in info.argument_sorts().iter() {
                let edge = (key(arg), key(info.result_sort()));
                match graph.edges.get_mut(&edge) {
                    Some(funs) => {
                        if !funs.contains(&f) {
                            funs.push(f.clone());
                        }
                    }
                    None => {
                        graph.edges.insert(edge, vec![f.clone()]);
                        graph
                            .successors
                            .entry(key(arg))
                            .or_default()
                            .push(info.result_sort().clone());
                    }
                }
            }
        }
        graph
    }

    /// `SortGraph.cyclicComponents graph sorts`: the strongly connected components with a cycle
    /// (a single sort only with an edge to itself), each by sort index.
    fn cyclic_components(&self, sorts: &[SortId]) -> Vec<Vec<SortId>> {
        let succ = |s: &SortId| self.successors.get(&key(s)).cloned().unwrap_or_default();
        scc(sorts, &succ)
            .into_iter()
            .filter_map(|mut component| {
                if component.len() == 1 {
                    let s = &component[0];
                    return self
                        .edges
                        .contains_key(&(key(s), key(s)))
                        .then(|| vec![s.clone()]);
                }
                crate::sym::bv_decide::normalize::rewrite::qsort(&mut component, &|a, b| {
                    key(a) < key(b)
                });
                Some(component)
            })
            .collect()
    }

    /// `SortGraph.funsWithin graph component`: the functions of the edges inside the component,
    /// by `Expr.lt`.
    fn funs_within(&self, component: &[SortId]) -> Vec<Expr> {
        let inside = |s: u64| component.iter().any(|c| key(c) == s);
        let mut funs: Vec<Expr> = Vec::new();
        for (&(src, dst), edge_funs) in &self.edges {
            if inside(src) && inside(dst) {
                for f in edge_funs {
                    if !funs.contains(f) {
                        funs.push(f.clone());
                    }
                }
            }
        }
        sort_exprs(&mut funs);
        funs
    }
}

/// `EprProblem.checkStratified problem`: `.ok ()`, or the error describing each cycle between
/// sorts with the functions on it and the facts that use them.
pub fn check_stratified_msg(problem: &EprProblem) -> Option<MessageData> {
    let graph = SortGraph::of_problem(problem);
    let components = graph.cyclic_components(&problem_sort_ids(problem));
    if components.is_empty() {
        return None;
    }
    let sort = |s: &SortId| sort_msg(problem.sort_info(), s);
    let facts = problem_facts(problem);
    let mut msg = crate::core::rt::message::of_str("EPR problem is not stratified");
    for component in &components {
        msg = MessageData::compose(
            msg,
            crate::m!(
                "\nfunctions form a cycle between the sorts ",
                msg_list(component.iter().map(sort).collect()),
                ":"
            ),
        );
        for f in graph.funs_within(component) {
            let info = get_bang(problem.fun_info(), &f, || {
                <FunInfo as lean_types::derive::Inhabited>::default_value()
            });
            let single = [f.clone()];
            let uses: Vec<MessageData> = facts
                .iter()
                .filter(|fact| mentions_any(fact, &single))
                .map(|fact| fact.r#type().to_message_data())
                .collect();
            msg = MessageData::compose(
                msg,
                crate::core::rt::message::indent_d(crate::m!(
                    f.clone(),
                    " over ",
                    msg_list(info.argument_sorts().iter().map(sort).collect()),
                    " to ",
                    sort(info.result_sort()),
                    " in ",
                    msg_list(uses)
                )),
            );
        }
    }
    Some(msg)
}

/// `EprProblem.checkStratified problem`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.EprProblem.checkStratified", boxed)]
pub fn check_stratified(
    _m: &mut MetaM<'_>,
    problem: EprProblem,
) -> MetaResult<Except<MessageData, lean_obj::Obj>> {
    Ok(match check_stratified_msg(&problem) {
        None => Except::ok(lean_obj::Obj::boxed(0)),
        Some(msg) => Except::error(msg),
    })
}

/// `elsOrder sorts weight`: the Eades–Lin–Smyth order of `sorts`, which keeps the total weight
/// of the edges pointing backwards small: sinks to the back, sources to the front, otherwise the
/// sort of the largest out-minus-in weight to the front.
fn els_order(sorts: &[SortId], weight: &dyn Fn(&SortId, &SortId) -> usize) -> Vec<SortId> {
    let mut remaining: Vec<SortId> = sorts.to_vec();
    let mut front = Vec::new();
    let mut back = Vec::new();
    let erase = |remaining: &mut Vec<SortId>, s: &SortId| {
        if let Some(pos) = remaining.iter().position(|t| key(t) == key(s)) {
            remaining.remove(pos);
        }
    };
    while !remaining.is_empty() {
        let out_weight = |s: &SortId| -> usize {
            remaining
                .iter()
                .filter(|t| key(t) != key(s))
                .map(|t| weight(s, t))
                .sum()
        };
        let in_weight = |s: &SortId| -> usize {
            remaining
                .iter()
                .filter(|t| key(t) != key(s))
                .map(|t| weight(t, s))
                .sum()
        };
        if let Some(sink) = remaining.iter().find(|s| out_weight(s) == 0).cloned() {
            erase(&mut remaining, &sink);
            back.push(sink);
        } else if let Some(source) = remaining.iter().find(|s| in_weight(s) == 0).cloned() {
            erase(&mut remaining, &source);
            front.push(source);
        } else {
            let delta = |s: &SortId| out_weight(s) as i128 - in_weight(s) as i128;
            let best = remaining.iter().fold(remaining[0].clone(), |best, s| {
                if delta(s) > delta(&best) {
                    s.clone()
                } else {
                    best
                }
            });
            erase(&mut remaining, &best);
            front.push(best);
        }
    }
    back.reverse();
    front.extend(back);
    front
}

/// `EprProblem.stratify problem`: the problem made stratified by dropping the facts that mention
/// a cut function, and the dropped facts. Self loops are cut eagerly; then each cyclic component
/// gets the Eades–Lin–Smyth order of its sorts (edges weighted by the facts they occur in), and
/// every edge running against it is cut.
pub fn stratify_problem(
    m: &mut MetaM<'_>,
    problem: EprProblem,
) -> MetaResult<(EprProblem, Vec<Hyp>)> {
    let sort_ids = problem_sort_ids(&problem);
    if SortGraph::of_problem(&problem)
        .cyclic_components(&sort_ids)
        .is_empty()
    {
        return Ok((problem, Vec::new()));
    }
    let mut cuts: Vec<Expr> = Vec::new();
    for (f, info) in entries(problem.fun_info()) {
        let res = key(info.result_sort());
        if info.argument_sorts().iter().any(|a| key(a) == res) && !cuts.contains(&f) {
            cuts.push(f);
        }
    }
    let uncut = hash_map_filter(problem.fun_info().clone(), |f, _| !cuts.contains(f));
    let graph = SortGraph::of_problem(&problem.clone().with_fun_info(uncut));
    let components = graph.cyclic_components(&sort_ids);
    let facts: Vec<Hyp> = problem_facts(&problem)
        .into_iter()
        .filter(|fact| !mentions_any(fact, &cuts))
        .collect();
    let mut weights: StdHashMap<(u64, u64), usize> = StdHashMap::new();
    for (&edge, funs) in &graph.edges {
        let w = facts.iter().filter(|fact| mentions_any(fact, funs)).count();
        weights.insert(edge, w);
    }
    for component in &components {
        let order = els_order(component, &|src, dst| {
            weights.get(&(key(src), key(dst))).copied().unwrap_or(0)
        });
        let order_map: StdHashMap<u64, usize> = order
            .iter()
            .enumerate()
            .map(|(idx, s)| (key(s), idx))
            .collect();
        let inside = |s: u64| component.iter().any(|c| key(c) == s);
        for (&(src, dst), funs) in &graph.edges {
            if inside(src) && inside(dst) && order_map[&src] >= order_map[&dst] {
                for f in funs {
                    if !cuts.contains(f) {
                        cuts.push(f.clone());
                    }
                }
            }
        }
    }
    let keep = |fact: &Hyp| !mentions_any(fact, &cuts);
    let ground_facts: Vec<Hyp> = problem
        .ground_facts()
        .iter()
        .filter(|h| keep(h))
        .cloned()
        .collect();
    let quantified_facts: Vec<_> = problem
        .quantified_facts()
        .iter()
        .filter(|q| keep(q.hyp()))
        .cloned()
        .collect();
    let fun_info = hash_map_filter(problem.fun_info().clone(), |f, _| {
        let single = [f.clone()];
        ground_facts.iter().any(|h| mentions_any(h, &single))
            || quantified_facts
                .iter()
                .any(|q| mentions_any(q.hyp(), &single))
    });
    let dropped: Vec<Hyp> = problem_facts(&problem)
        .into_iter()
        .filter(|h| !keep(h))
        .collect();
    let mut cut_list = cuts.clone();
    sort_exprs(&mut cut_list);
    let cut_msg = msg_list(cut_list.iter().map(|f| f.to_message_data()).collect());
    crate::core::rt::trace::trace(m, META_TACTIC_BV_EPR.get(), move || {
        crate::m!("Cutting functions ", cut_msg, " to stratify the problem")
    })?;
    for fact in &dropped {
        let t = fact.r#type().clone();
        crate::core::rt::trace::trace(m, META_TACTIC_BV_EPR.get(), move || {
            crate::m!("Discarding fact to stratify the problem: ", t)
        })?;
    }
    let problem = problem
        .with_ground_facts(LArray::from_vec(ground_facts))
        .with_quantified_facts(LArray::from_vec(quantified_facts))
        .with_fun_info(fun_info);
    if check_stratified_msg(&problem).is_some() {
        crate::sym::sym_m::lean_panic(
            "PANIC at Lean.Meta.Tactic.BVDecide.EPR.EprProblem.stratify Lean.Meta.Tactic.BVDecide.EPR.Stratification:170:2: assertion violation: (← problem.checkStratified).isOk\n  ",
        );
    }
    Ok((problem, dropped))
}

/// `EprProblem.stratify problem`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.EprProblem.stratify", boxed)]
pub fn stratify(
    m: &mut MetaM<'_>,
    problem: EprProblem,
) -> MetaResult<Prod<EprProblem, LArray<Hyp>>> {
    let (problem, dropped) = stratify_problem(m, problem)?;
    Ok(Prod::new(problem, LArray::from_vec(dropped)))
}
