//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/BVDecide/EPR/SortInference.lean` (Copyright (c)
//! 2026 Lean FRO, LLC, Apache 2.0): paradox style sort inference for EPR problems. A union-find
//! over the problem's terms finds the subsorts; a monotonicity analysis (positive equalities on
//! quantified variables) decides which sorts may be split into them.

use lean_obj::{LArray, Nat};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::bv_decide::epr::basic::{
    EprProblem, EprProblemApi, FunInfo, FunInfoApi, PredInfo, PredInfoApi, QuantifiedFact,
    QuantifiedFactApi, SortId, SortIdApi, SortInfo, SortInfoApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::HypApi;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_rt::containers::{HashMapExt, HashSetExt};

use crate::data::data::union_find as uf;

type Res<T> = Result<T, Exception>;

crate::name! {
    EQ = "Eq",
}

/// `InferContext` (the problem is passed alongside).
struct InferContext {
    /// Each sort element's equivalence class.
    elem_map: HashMap<Expr, Nat>,
    /// Each predicate's argument classes.
    pred_map: HashMap<Expr, LArray<Nat>>,
    /// Each function's argument classes and the class of its result.
    fun_map: HashMap<Expr, lean_types::Prod<LArray<Nat>, Nat>>,
}

/// `InferState`.
struct InferState {
    uf: uf::UnionFind,
    /// Each equivalence class's original sort.
    class_sorts: Vec<SortId>,
    /// The original sorts found non-monotone so far.
    non_monotone: HashSet<SortId>,
    /// The quantified variables in scope, by equivalence class.
    quant_map: HashMap<Expr, Nat>,
    /// Each `(quantIdx, quantVarIdx)` pair's equivalence class.
    bound_classes: HashMap<lean_types::Prod<Nat, Nat>, Nat>,
}

impl InferState {
    fn new() -> Self {
        InferState {
            uf: uf::empty_with_capacity(0),
            class_sorts: Vec::new(),
            non_monotone: HashSet::empty(),
            quant_map: HashMap::empty(),
            bound_classes: HashMap::empty(),
        }
    }

    /// `freshClass sort`.
    fn fresh_class(&mut self, sort: &SortId) -> usize {
        let (u, eqc) = uf::push(std::mem::take(&mut self.uf));
        self.uf = u;
        self.class_sorts.push(sort.clone());
        eqc
    }

    /// `getRoot eqc`.
    fn get_root(&mut self, eqc: usize) -> usize {
        let (u, root) = uf::find(std::mem::take(&mut self.uf), eqc);
        self.uf = u;
        root
    }

    /// `unifySortClass lhs rhs`.
    fn unify(&mut self, lhs: usize, rhs: usize) {
        self.uf = uf::union(std::mem::take(&mut self.uf), lhs, rhs);
    }

    /// `markNonMonotone eqc`.
    fn mark_non_monotone(&mut self, eqc: usize) {
        let sort = class_sort(&self.class_sorts, eqc);
        let s = std::mem::replace(&mut self.non_monotone, HashSet::empty());
        self.non_monotone = s.insert(sort);
    }
}

/// `classSorts[eqc]!`.
fn class_sort(class_sorts: &[SortId], eqc: usize) -> SortId {
    match class_sorts.get(eqc) {
        Some(s) => s.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            SortId::mk(Nat::small(0))
        }
    }
}

fn nat(n: usize) -> Nat {
    Nat::from_u64(n as u64)
}

fn idx(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |n| n as usize)
}

/// `m[k]!` on a map that holds `k` (the panic and `default` otherwise).
fn get_bang<K: slean_rt::containers::Key, V: lean_obj::Value + Clone>(
    m: &HashMap<K, V>,
    k: &K,
    default: impl FnOnce() -> V,
) -> V {
    match m.get(k) {
        Some(v) => v.clone(),
        None => {
            crate::sym::sym_m::lean_panic(
                "PANIC at Std.DHashMap.Internal.AssocList.get! Std.Data.DHashMap.Internal.AssocList.Basic:163:11: key is not present in hash table",
            );
            default()
        }
    }
}

/// `analyzeTerm e`: the class of a sort element or of a quantified variable in scope; for an
/// application of a function between sorts, its arguments' classes unified with the function's
/// argument classes, and the class of its result.
fn analyze_term(
    m: &mut MetaM<'_>,
    ctx: &InferContext,
    st: &mut InferState,
    e: &Expr,
) -> Res<usize> {
    if let Some(eqc) = ctx.elem_map.get(e) {
        return Ok(idx(eqc));
    }
    if let Some(eqc) = st.quant_map.get(e) {
        return Ok(idx(eqc));
    }
    let f = crate::data::vocab::expr::get_app_fn(e);
    if let Some(classes) = ctx.fun_map.get(&f).cloned() {
        let (param_eqcs, res_eqc) = (classes.fst(), classes.snd());
        let args = crate::data::vocab::expr::get_app_args(e.clone());
        if args.len() != param_eqcs.len() {
            crate::sym::sym_m::lean_panic(
                "PANIC at _private.Lean.Meta.Tactic.BVDecide.EPR.SortInference.0.Lean.Meta.Tactic.BVDecide.EPR.analyzeTerm Lean.Meta.Tactic.BVDecide.EPR.SortInference:108:4: assertion violation: args.size == paramEqcs.size\n    ",
            );
            return panic_default();
        }
        let mut arg_eqcs = Vec::with_capacity(args.len());
        for arg in args.iter() {
            arg_eqcs.push(analyze_term(m, ctx, st, arg)?);
        }
        for (arg_eqc, param_eqc) in arg_eqcs.into_iter().zip(param_eqcs.iter()) {
            st.unify(arg_eqc, idx(param_eqc));
        }
        return Ok(idx(res_eqc));
    }
    crate::meta::imports::throw_error_meta(
        m,
        crate::m!("Invalid EPR term during sort inference: ", e.clone()),
    )
}

/// The default value a failed `assert!` yields in `InferM`: `MetaM`'s, a throw of `default`.
fn panic_default<T>() -> Res<T> {
    Err(
        crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
            .get()
            .default()
            .clone(),
    )
}

/// `analyzeFact e`: equalities unify their sides' classes (a positive one on a quantified
/// variable makes its sort non-monotone); predicate applications unify each argument with the
/// predicate's argument class.
fn analyze_fact(m: &mut MetaM<'_>, ctx: &InferContext, st: &mut InferState, e: &Expr) -> Res<()> {
    super::polarity_visitor::visit_prop(m, e, |m, e, pol| {
        if let Some(a) = crate::meta::expr_match::safe::app_args_m(m, e, EQ.get(), 3) {
            let (lhs, rhs) = (&a[1], &a[2]);
            let lhs_class = analyze_term(m, ctx, st, lhs)?;
            let rhs_class = analyze_term(m, ctx, st, rhs)?;
            st.unify(lhs_class, rhs_class);
            if pol && (st.quant_map.contains(lhs) || st.quant_map.contains(rhs)) {
                st.mark_non_monotone(lhs_class);
            }
            return Ok(());
        }
        // `e.withApp fun pred args => …`
        let pred = crate::data::vocab::expr::get_app_fn(e);
        let args = crate::data::vocab::expr::get_app_args(e.clone());
        if let Some(pred_arg_classes) = ctx.pred_map.get(&pred).cloned() {
            if args.len() != pred_arg_classes.len() {
                crate::sym::sym_m::lean_panic(
                    "PANIC at _private.Lean.Meta.Tactic.BVDecide.EPR.SortInference.0.Lean.Meta.Tactic.BVDecide.EPR.analyzeFact Lean.Meta.Tactic.BVDecide.EPR.SortInference:127:10: assertion violation: args.size == predArgClasses.size\n          ",
                );
                return panic_default();
            }
            for (arg, arg_class) in args.iter().zip(pred_arg_classes.iter()) {
                let c = analyze_term(m, ctx, st, arg)?;
                st.unify(c, idx(arg_class));
            }
        }
        Ok(())
    })
}

/// `analyzeQuantifiedFact fact quantIdx`: a fresh class for each bound variable (recorded by
/// `(quantIdx, varIdx)`), then the body analyzed with them in scope.
fn analyze_quantified_fact(
    m: &mut MetaM<'_>,
    ctx: &InferContext,
    st: &mut InferState,
    fact: &QuantifiedFact,
    quant_idx: usize,
) -> Res<()> {
    use crate::meta::basic::MetaOps;
    let bound = fact.bound_sorts().clone();
    m.forall_telescope_reducing_aux(
        fact.hyp().r#type().clone(),
        Some(bound.len()),
        false,
        false,
        |m, vars, body| {
            for (var_idx, var) in vars.iter().enumerate() {
                let sort = match bound.get(var_idx) {
                    Some(s) => s.clone(),
                    None => {
                        crate::sym::sym_m::lean_panic("Error: index out of bounds");
                        SortId::mk(Nat::small(0))
                    }
                };
                let eqc = nat(st.fresh_class(&sort));
                let qm = std::mem::replace(&mut st.quant_map, HashMap::empty());
                st.quant_map = qm.insert(var.clone(), eqc.clone());
                let bc = std::mem::replace(&mut st.bound_classes, HashMap::empty());
                st.bound_classes =
                    bc.insert(lean_types::Prod::new(nat(quant_idx), nat(var_idx)), eqc);
            }
            analyze_fact(m, ctx, st, &body)
        },
    )
}

/// `SortPartition`: the new sorts, and each old sort's new sort that holds its default element
/// (`relabelDefault`, kept for every old sort: the new sorts are named by class ids, which old
/// sort ids could collide with).
struct SortPartition {
    sort_info: HashMap<SortId, SortInfo>,
    relabel_default: HashMap<SortId, SortId>,
}

/// `partitionSorts`: each non-monotone sort kept whole (under its default element's root), each
/// monotone one split into its elements' classes.
fn partition_sorts(problem: &EprProblem, ctx: &InferContext, st: &mut InferState) -> SortPartition {
    let mut partition = SortPartition {
        sort_info: HashMap::empty(),
        relabel_default: HashMap::empty(),
    };
    let sorts: Vec<(SortId, SortInfo)> = problem.sort_info().fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    for (sort_id, info) in sorts {
        let default = super::basic::sort_info_default(&info);
        let eqc = get_bang(&ctx.elem_map, &default, || Nat::small(0));
        let fallback = SortId::mk(nat(st.get_root(idx(&eqc))));
        partition.relabel_default = partition
            .relabel_default
            .insert(sort_id.clone(), fallback.clone());
        if st.non_monotone.contains(&sort_id) {
            partition.sort_info = partition.sort_info.insert(fallback, info);
        } else {
            for elem in info.elements().iter() {
                let eqc = get_bang(&ctx.elem_map, elem, || Nat::small(0));
                let new_sort = SortId::mk(nat(st.get_root(idx(&eqc))));
                let new_info = match partition.sort_info.get(&new_sort) {
                    None => info
                        .clone()
                        .with_elements(LArray::from_vec(vec![elem.clone()])),
                    Some(old) => {
                        let elems = old.elements().clone().push(elem.clone());
                        old.clone().with_elements(elems)
                    }
                };
                partition.sort_info = partition.sort_info.insert(new_sort, new_info);
            }
        }
    }
    partition
}

/// `SortPartition.getSort partition eqc`: the class's root when it is a new sort, else the new
/// sort of its original sort's default element (a class of a non-monotone sort, which stays
/// whole, or of an otherwise empty sort).
fn get_sort(partition: &SortPartition, st: &mut InferState, eqc: usize) -> SortId {
    let root = SortId::mk(nat(st.get_root(eqc)));
    if partition.sort_info.contains(&root) {
        return root;
    }
    let orig = class_sort(&st.class_sorts, eqc);
    get_bang(&partition.relabel_default, &orig, || {
        SortId::mk(Nat::small(0))
    })
}

/// `analyzeProblem`: the facts analyzed, the sorts partitioned, and the problem relabeled.
fn analyze_problem(
    m: &mut MetaM<'_>,
    problem: &EprProblem,
    ctx: &InferContext,
    st: &mut InferState,
) -> Res<EprProblem> {
    for fact in problem.ground_facts().iter() {
        analyze_fact(m, ctx, st, fact.r#type())?;
    }
    for (quant_idx, fact) in problem.quantified_facts().iter().enumerate() {
        analyze_quantified_fact(m, ctx, st, fact, quant_idx)?;
    }
    let partition = partition_sorts(problem, ctx, st);
    let elems: Vec<(Expr, Nat)> = ctx.elem_map.fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    let mut sort_map: HashMap<Expr, SortId> = HashMap::empty();
    for (elem, eqc) in elems {
        let s = get_sort(&partition, st, idx(&eqc));
        sort_map = sort_map.insert(elem, s);
    }
    let preds: Vec<(Expr, PredInfo)> = problem.pred_info().fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    let mut pred_info: HashMap<Expr, PredInfo> = HashMap::empty();
    for (pred, info) in preds {
        let classes = get_bang(&ctx.pred_map, &pred, LArray::new);
        let argument_sorts: Vec<SortId> = classes
            .iter()
            .map(|c| get_sort(&partition, st, idx(c)))
            .collect();
        pred_info = pred_info.insert(
            pred,
            info.with_argument_sorts(LArray::from_vec(argument_sorts)),
        );
    }
    let funs: Vec<(Expr, FunInfo)> = problem.fun_info().fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    let mut fun_info: HashMap<Expr, FunInfo> = HashMap::empty();
    for (func, info) in funs {
        let classes = get_bang(&ctx.fun_map, &func, || {
            lean_types::Prod::new(LArray::new(), Nat::small(0))
        });
        let argument_sorts: Vec<SortId> = classes
            .fst()
            .iter()
            .map(|c| get_sort(&partition, st, idx(c)))
            .collect();
        let result_sort = get_sort(&partition, st, idx(classes.snd()));
        fun_info = fun_info.insert(
            func,
            info.with_argument_sorts(LArray::from_vec(argument_sorts))
                .with_result_sort(result_sort),
        );
    }
    let mut facts = Vec::with_capacity(problem.quantified_facts().len());
    for (quant_idx, fact) in problem.quantified_facts().iter().enumerate() {
        let mut bound_sorts = Vec::with_capacity(fact.bound_sorts().len());
        for var_idx in 0..fact.bound_sorts().len() {
            let key = lean_types::Prod::new(nat(quant_idx), nat(var_idx));
            let eqc = get_bang(&st.bound_classes, &key, || Nat::small(0));
            bound_sorts.push(get_sort(&partition, st, idx(&eqc)));
        }
        facts.push(fact.clone().with_bound_sorts(LArray::from_vec(bound_sorts)));
    }
    Ok(problem
        .clone()
        .with_sort_info(partition.sort_info)
        .with_sort_map(sort_map)
        .with_pred_info(pred_info)
        .with_quantified_facts(LArray::from_vec(facts))
        .with_fun_info(fun_info))
}

/// `EprProblem.inferSorts eprProblem`: the problem's sorts refined by sort inference.
pub fn infer_sorts(m: &mut MetaM<'_>, problem: &EprProblem) -> Res<EprProblem> {
    let mut st = InferState::new();
    let sorts: Vec<(SortId, SortInfo)> = problem.sort_info().fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    let mut elem_map: HashMap<Expr, Nat> = HashMap::empty();
    for (sort_id, info) in sorts {
        for element in info.elements().iter() {
            let eqc = nat(st.fresh_class(&sort_id));
            elem_map = elem_map.insert(element.clone(), eqc);
        }
    }
    let preds: Vec<(Expr, PredInfo)> = problem.pred_info().fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    let mut pred_map: HashMap<Expr, LArray<Nat>> = HashMap::empty();
    for (pred, info) in preds {
        let classes: Vec<Nat> = info
            .argument_sorts()
            .iter()
            .map(|s| nat(st.fresh_class(s)))
            .collect();
        pred_map = pred_map.insert(pred, LArray::from_vec(classes));
    }
    let funs: Vec<(Expr, FunInfo)> = problem.fun_info().fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    let mut fun_map: HashMap<Expr, lean_types::Prod<LArray<Nat>, Nat>> = HashMap::empty();
    for (func, info) in funs {
        let classes: Vec<Nat> = info
            .argument_sorts()
            .iter()
            .map(|s| nat(st.fresh_class(s)))
            .collect();
        let result = nat(st.fresh_class(info.result_sort()));
        fun_map = fun_map.insert(
            func,
            lean_types::Prod::new(LArray::from_vec(classes), result),
        );
    }
    let ctx = InferContext {
        elem_map,
        pred_map,
        fun_map,
    };
    analyze_problem(m, problem, &ctx, &mut st)
}

/// `EprProblem.inferSorts eprProblem`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.EprProblem.inferSorts", boxed)]
pub fn entry_infer_sorts(m: &mut MetaM<'_>, problem: EprProblem) -> Res<EprProblem> {
    infer_sorts(m, &problem)
}
