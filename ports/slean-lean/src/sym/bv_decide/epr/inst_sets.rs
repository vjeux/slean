//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/EPR/InstSets.lean` (Copyright (c) 2026
//! Lean FRO, LLC, Apache 2.0): a Z3 style analysis of instantiation sets for MBQI on `BitVec`
//! encoded EPR problems: for each quantified variable the ground terms worth instantiating it with
//! (its class), the terms the projections' else value should avoid (exceptions), and the classes
//! whose else value it should differ from (avoid); kept up to date with the ground terms the CEGAR
//! loop discovers.

use lean_obj::{LArray, Nat};
use lean_types::Prod;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::bv_decide::epr::basic::BvPredInfoApi;
use lean_types::lean::meta::tactic::bv_decide::epr::basic::{
    EprBvProblem, EprBvProblemApi, PredInfoApi, QuantifiedFact, QuantifiedFactApi, SortId,
    SortIdApi,
};
use lean_types::lean::meta::tactic::bv_decide::epr::inst_sets::{
    InstClass, InstClassApi, InstSets, InstSetsApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::HypApi;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_rt::containers::{HashMapExt, HashSetExt};

use crate::core::rt::message::{MessageData, ToMessageData};
use crate::data::data::union_find as uf;

type Res<T> = Result<T, Exception>;

crate::name! {
    TO_BV_AUX = "Std.Tactic.BVDecide.EPR.BitVec.toBvAux",
    BEQ_BEQ = "BEq.beq",
    EQ = "Eq",
    META_TACTIC_BV_EPR_INST_SETS = "Meta.Tactic.bv.epr.instSets",
}

fn nat(n: usize) -> Nat {
    Nat::from_u64(n as u64)
}

fn idx(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |n| n as usize)
}

/// `toBvAuxArg? e`: the `x` of `toBvAux elems h x`.
pub fn to_bv_aux_arg_q(e: &Expr) -> Option<Expr> {
    if crate::data::vocab::expr::is_app_of_arity(e, TO_BV_AUX.get(), Nat::small(5)) {
        let ExprView::App { arg, .. } = e.view() else {
            unreachable!("an application")
        };
        return Some(arg.clone());
    }
    None
}

/// `toBvPredAppArity? e`: the `n` of a full application of `toBvPredₙ` (`4 * n` sort encoding
/// arguments, the predicate, `n` `BitVec` arguments).
pub fn to_bv_pred_app_arity_q(e: &Expr) -> Option<usize> {
    use slean_init::sat::lean_std::tactic::bv_decide::epr::bit_vec as eb;
    let f = crate::data::vocab::expr::get_app_fn(e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return None;
    };
    let arity = match eb::to_bv_pred_prop_arity().get(decl_name) {
        Some(a) => a.clone(),
        None => eb::to_bv_pred_bool_arity().get(decl_name)?.clone(),
    };
    let arity = idx(&arity);
    (crate::data::vocab::expr::get_app_num_args(e) == nat(5 * arity + 1)).then_some(arity)
}

/// `toBvPredApp? e`: the original predicate of a full `toBvPredₙ` application and its `BitVec`
/// arguments.
pub fn to_bv_pred_app_q(e: &Expr) -> Option<(Expr, Vec<Expr>)> {
    let arity = to_bv_pred_app_arity_q(e)?;
    let args = crate::data::vocab::expr::get_app_args(e.clone());
    let pred = args.get(4 * arity).cloned().unwrap_or_else(|| {
        crate::sym::sym_m::lean_panic("Error: index out of bounds");
        super::basic::default_expr()
    });
    Some((pred, args.iter().skip(4 * arity + 1).cloned().collect()))
}

/// `InstClass`'s `{ sort }`.
fn new_inst_class(sort: SortId) -> InstClass {
    InstClass::mk(
        sort,
        false,
        LArray::new(),
        HashSet::empty(),
        HashSet::empty(),
        HashSet::empty(),
    )
}

/// `InstClass.insertTerm cls term`: `term` appended unless already there.
fn insert_term(cls: InstClass, term: &Expr) -> InstClass {
    if cls.term_set().contains(term) {
        return cls;
    }
    let terms = cls.terms().clone().push(term.clone());
    let set = cls.term_set().clone().insert(term.clone());
    cls.with_terms(terms).with_term_set(set)
}

/// `classes.modify root f` (no change when `root` is missing).
fn modify_class(
    classes: HashMap<Nat, InstClass>,
    root: usize,
    f: impl FnOnce(InstClass) -> InstClass,
) -> HashMap<Nat, InstClass> {
    let k = nat(root);
    match classes.get(&k).cloned() {
        Some(c) => classes.insert(k, f(c)),
        None => classes,
    }
}

/// `InstSets.Builder`.
struct Builder {
    uf: uf::UnionFind,
    /// Each class's sort.
    class_sorts: Vec<SortId>,
    /// The instantiation set class `S_x` of each quantified variable.
    var_classes: Vec<Vec<usize>>,
    /// The class `A_p_i` of each predicate argument position.
    pos_classes: HashMap<Prod<Expr, Nat>, Nat>,
    /// Ground terms inserted into `S_x`.
    inserts: Vec<(usize, Expr)>,
    /// The exception sets.
    exceptions: Vec<(usize, Expr)>,
    /// The avoid relationships.
    avoids: Vec<(usize, usize)>,
    /// The classes that stand for their whole sort.
    full: Vec<usize>,
}

impl Builder {
    fn fresh_class(&mut self, sort: &SortId) -> usize {
        let (u, cls) = uf::push(std::mem::take(&mut self.uf));
        self.uf = u;
        self.class_sorts.push(sort.clone());
        cls
    }

    fn union(&mut self, lhs: usize, rhs: usize) {
        self.uf = uf::union(std::mem::take(&mut self.uf), lhs, rhs);
    }

    /// `posClass pred idx sort`.
    fn pos_class(&mut self, pred: &Expr, i: usize, sort: &SortId) -> usize {
        let key = Prod::new(pred.clone(), nat(i));
        if let Some(cls) = self.pos_classes.get(&key) {
            return idx(cls);
        }
        let cls = self.fresh_class(sort);
        let pc = std::mem::replace(&mut self.pos_classes, HashMap::empty());
        self.pos_classes = pc.insert(key, nat(cls));
        cls
    }
}

/// `InstSets.Term`.
enum Term {
    Var(usize),
    Ground(Expr),
    Other,
}

/// `classify problem varMap e`.
fn classify(problem: &EprBvProblem, var_map: &HashMap<Expr, Nat>, e: &Expr) -> Term {
    match to_bv_aux_arg_q(e) {
        Some(x) => {
            if let Some(cls) = var_map.get(&x) {
                Term::Var(idx(cls))
            } else if problem.sort_map().contains(&x) {
                Term::Ground(x)
            } else {
                Term::Other
            }
        }
        None => Term::Other,
    }
}

/// `analyzeAtom problem varMap atom pol`.
fn analyze_atom(
    b: &mut Builder,
    problem: &EprBvProblem,
    var_map: &HashMap<Expr, Nat>,
    atom: &Expr,
    pol: bool,
) {
    if let Some(a) = crate::meta::expr_match::safe::app_args(atom, BEQ_BEQ.get(), 4) {
        match (
            classify(problem, var_map, &a[2]),
            classify(problem, var_map, &a[3]),
        ) {
            (Term::Var(x), Term::Var(y)) => {
                if pol {
                    b.avoids.push((x, y));
                    b.avoids.push((y, x));
                } else {
                    b.union(x, y);
                }
            }
            (Term::Var(x), Term::Ground(t)) | (Term::Ground(t), Term::Var(x)) => {
                if pol {
                    b.exceptions.push((x, t));
                    b.full.push(x);
                } else {
                    b.inserts.push((x, t));
                }
            }
            _ => {}
        }
        return;
    }
    let Some((pred, args)) = to_bv_pred_app_q(atom) else {
        return;
    };
    let Some(info) = problem.pred_info().get(&pred).cloned() else {
        return;
    };
    let sorts = info.to_pred_info().argument_sorts().clone();
    for (i, arg) in args.iter().enumerate() {
        let Term::Var(x) = classify(problem, var_map, arg) else {
            continue;
        };
        let sort = sorts.get(i).cloned().unwrap_or_else(|| {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            SortId::mk(Nat::small(0))
        });
        let cls = b.pos_class(&pred, i, &sort);
        b.union(x, cls);
    }
}

/// `analyzeQuantifiedFact problem fact`: a class per bound variable, then the atoms of the
/// fact's conclusion (`lhs = true`, under the guards) analyzed with their polarity.
fn analyze_quantified_fact(
    m: &mut MetaM<'_>,
    b: &mut Builder,
    problem: &EprBvProblem,
    fact: &QuantifiedFact,
) -> Res<()> {
    use crate::meta::basic::MetaOps;
    let vars: Vec<usize> = fact
        .bound_sorts()
        .iter()
        .map(|s| b.fresh_class(s))
        .collect();
    b.var_classes.push(vars.clone());
    let n = fact.bound_sorts().len();
    m.forall_telescope_reducing_aux(
        fact.hyp().r#type().clone(),
        Some(n),
        false,
        false,
        |m, xs, body| {
            let xs = xs.to_vec();
            m.forall_telescope_reducing_aux(body, Some(n), false, false, |m, _guards, body| {
                let Some(a) = crate::meta::expr_match::safe::app_args_m(m, &body, EQ.get(), 3)
                else {
                    return Ok(());
                };
                let lhs = a[1].clone();
                let mut var_map: HashMap<Expr, Nat> = HashMap::empty();
                for (x, cls) in xs.iter().zip(vars.iter()) {
                    var_map = var_map.insert(x.clone(), nat(*cls));
                }
                super::polarity_visitor::visit_bool(m, &lhs, |_m, atom, pol| {
                    analyze_atom(b, problem, &var_map, atom, pol);
                    Ok(())
                })
            })
        },
    )
}

/// `freeze`: the classes' roots resolved, and the inserts, exceptions, avoids and full marks
/// collected onto them.
fn freeze(b: &Builder) -> InstSets {
    let mut u = b.uf.clone();
    let n = uf::size(&u);
    let mut roots = Vec::with_capacity(n);
    for cls in 0..n {
        let (u2, root) = uf::find(u, cls);
        u = u2;
        roots.push(root);
    }
    let root_of = |cls: usize| -> usize {
        match roots.get(cls) {
            Some(r) => *r,
            None => {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                0
            }
        }
    };
    let mut classes: HashMap<Nat, InstClass> = HashMap::empty();
    for &root in &roots {
        if !classes.contains(&nat(root)) {
            let sort = b.class_sorts.get(root).cloned().unwrap_or_else(|| {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                SortId::mk(Nat::small(0))
            });
            classes = classes.insert(nat(root), new_inst_class(sort));
        }
    }
    for (cls, term) in &b.inserts {
        classes = modify_class(classes, root_of(*cls), |c| insert_term(c, term));
    }
    for (cls, term) in &b.exceptions {
        classes = modify_class(classes, root_of(*cls), |c| {
            let ex = c.exceptions().clone().insert(term.clone());
            c.with_exceptions(ex)
        });
    }
    for (cls, other) in &b.avoids {
        let (root, other_root) = (root_of(*cls), root_of(*other));
        if root == other_root {
            continue;
        }
        classes = modify_class(classes, root, |c| {
            let av = c.avoid().clone().insert(nat(other_root));
            c.with_avoid(av)
        });
    }
    for cls in &b.full {
        classes = modify_class(classes, root_of(*cls), |c| c.with_full(true));
    }
    let var_roots: Vec<LArray<Nat>> = b
        .var_classes
        .iter()
        .map(|vs| LArray::from_vec(vs.iter().map(|c| nat(root_of(*c))).collect()))
        .collect();
    let pos_root = b.pos_classes.fold(
        HashMap::empty(),
        |acc: HashMap<Prod<Expr, Nat>, Nat>, pos, cls| {
            acc.insert(pos.clone(), nat(root_of(idx(cls))))
        },
    );
    InstSets::mk(classes, LArray::from_vec(var_roots), pos_root)
}

/// `InstSets.build problem`: the analysis of the quantified facts (the ground terms are added
/// with `addGround`).
pub fn build(m: &mut MetaM<'_>, problem: &EprBvProblem) -> Res<InstSets> {
    let mut b = Builder {
        uf: uf::empty_with_capacity(0),
        class_sorts: Vec::new(),
        var_classes: Vec::new(),
        pos_classes: HashMap::empty(),
        inserts: Vec::new(),
        exceptions: Vec::new(),
        avoids: Vec::new(),
        full: Vec::new(),
    };
    for fact in problem.quantified_facts().iter() {
        analyze_quantified_fact(m, &mut b, problem, fact.to_quantified_fact())?;
    }
    Ok(freeze(&b))
}

/// `InstSets.addGroundApp sets app`: the elements at the projected positions of a ground
/// predicate application, inserted into their positions' classes.
fn add_ground_app(sets: InstSets, app: &Expr) -> InstSets {
    let Some((pred, args)) = to_bv_pred_app_q(app) else {
        return sets;
    };
    let mut sets = sets;
    for (i, arg) in args.iter().enumerate() {
        let Some(root) = sets
            .pos_root()
            .get(&Prod::new(pred.clone(), nat(i)))
            .cloned()
        else {
            continue;
        };
        let Some(elem) = to_bv_aux_arg_q(arg) else {
            continue;
        };
        let classes = modify_class(sets.classes().clone(), idx(&root), |c| {
            insert_term(c, &elem)
        });
        sets = sets.with_classes(classes);
    }
    sets
}

/// `InstSets.addGround sets e`: the arguments of every ground predicate application in `e`
/// added to the instantiation sets (stopping at `toBvAux`, which skips the sorts' element lists
/// and membership proofs).
pub fn add_ground(sets: InstSets, e: &Expr) -> InstSets {
    let mut sets = sets;
    let stop = |e: &Expr| {
        crate::data::vocab::expr::is_app_of(e, TO_BV_AUX.get())
            || to_bv_pred_app_arity_q(e).is_some()
    };
    let r: Result<(), std::convert::Infallible> =
        crate::data::util::for_each_expr_where::for_each_where(
            e,
            stop,
            |app| {
                sets = add_ground_app(std::mem::replace(&mut sets, empty_inst_sets()), app);
                Ok(())
            },
            true,
        );
    let Ok(()) = r;
    sets
}

/// `{}` of `InstSets`.
pub fn empty_inst_sets() -> InstSets {
    InstSets::mk(HashMap::empty(), LArray::new(), HashMap::empty())
}

/// A message's list `[a, b, …]`.
fn msg_list(items: Vec<MessageData>) -> MessageData {
    crate::core::rt::message::of_list(lean_types::List::from_vec(items))
}

fn nat_msg(n: &Nat) -> MessageData {
    crate::core::rt::message::of_text(&n.to_string())
}

/// `traceClass root cls`.
fn trace_class(m: &mut MetaM<'_>, root: &Nat, cls: &InstClass) -> Res<()> {
    let full = if cls.full() { ", full" } else { "" };
    let mut exceptions: Vec<Expr> = cls.exceptions().fold(Vec::new(), |mut v, e| {
        v.push(e.clone());
        v
    });
    crate::sym::bv_decide::normalize::rewrite::qsort(&mut exceptions, &|a, b| {
        slean_leanobj::expr_lt::lt(a, b)
    });
    let mut avoid: Vec<Nat> = cls.avoid().fold(Vec::new(), |mut v, n| {
        v.push(n.clone());
        v
    });
    crate::sym::bv_decide::normalize::rewrite::qsort(&mut avoid, &|a, b| a < b);
    let terms = msg_list(cls.terms().iter().map(|t| t.to_message_data()).collect());
    let exceptions = msg_list(exceptions.iter().map(|t| t.to_message_data()).collect());
    let avoid = msg_list(avoid.iter().map(nat_msg).collect());
    let root = root.clone();
    crate::core::rt::trace::trace(m, META_TACTIC_BV_EPR_INST_SETS.get(), move || {
        crate::m!(
            "class ",
            nat_msg(&root),
            ": terms ",
            terms,
            ", exceptions ",
            exceptions,
            ", avoid ",
            avoid,
            full
        )
    })
}

/// The classes in the order of their roots.
fn sorted_classes(sets: &InstSets) -> Vec<(Nat, InstClass)> {
    let mut classes: Vec<(Nat, InstClass)> = sets.classes().fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    crate::sym::bv_decide::normalize::rewrite::qsort(&mut classes, &|a, b| a.0 < b.0);
    classes
}

/// `InstSets.traceAnalysis sets`: every variable's class, every projected position's class, and
/// every class.
pub fn trace_analysis(m: &mut MetaM<'_>, sets: &InstSets) -> Res<()> {
    if !crate::core::rt::trace::is_tracing_enabled_for(
        m.inner(),
        META_TACTIC_BV_EPR_INST_SETS.get(),
    ) {
        return Ok(());
    }
    crate::core::rt::trace::with_trace_node(
        m,
        META_TACTIC_BV_EPR_INST_SETS.get(),
        crate::core::rt::trace::default_trace_result,
        |_, _| {
            Ok(crate::core::rt::message::of_str(
                "Instantiation set analysis",
            ))
        },
        |m| {
            for (quant_idx, vars) in sets.var_roots().iter().enumerate() {
                for (var_idx, cls) in vars.iter().enumerate() {
                    let cls = cls.clone();
                    crate::core::rt::trace::trace(
                        m,
                        META_TACTIC_BV_EPR_INST_SETS.get(),
                        move || {
                            crate::m!(
                                "quantifier ",
                                quant_idx,
                                " variable ",
                                var_idx,
                                ": class ",
                                nat_msg(&cls)
                            )
                        },
                    )?;
                }
            }
            let mut positions: Vec<(Prod<Expr, Nat>, Nat)> =
                sets.pos_root().fold(Vec::new(), |mut v, k, x| {
                    v.push((k.clone(), x.clone()));
                    v
                });
            crate::sym::bv_decide::normalize::rewrite::qsort(&mut positions, &|a, b| {
                let (p1, i1) = (a.0.fst(), a.0.snd());
                let (p2, i2) = (b.0.fst(), b.0.snd());
                slean_leanobj::expr_lt::lt(p1, p2)
                    || (slean_leanobj::expr_eq::expr_eqv(p1, p2) && i1 < i2)
            });
            for (pos, root) in positions {
                let (pred, i, root) = (pos.fst().clone(), pos.snd().clone(), root.clone());
                crate::core::rt::trace::trace(m, META_TACTIC_BV_EPR_INST_SETS.get(), move || {
                    crate::m!(
                        "projection ",
                        pred,
                        " ",
                        nat_msg(&i),
                        ": class ",
                        nat_msg(&root)
                    )
                })?;
            }
            for (root, cls) in sorted_classes(sets) {
                trace_class(m, &root, &cls)?;
            }
            Ok(())
        },
        true,
        "",
    )
}

/// `InstSets.traceSets sets`: the instantiation sets of the classes that are not full.
pub fn trace_sets(m: &mut MetaM<'_>, sets: &InstSets) -> Res<()> {
    if !crate::core::rt::trace::is_tracing_enabled_for(
        m.inner(),
        META_TACTIC_BV_EPR_INST_SETS.get(),
    ) {
        return Ok(());
    }
    crate::core::rt::trace::with_trace_node(
        m,
        META_TACTIC_BV_EPR_INST_SETS.get(),
        crate::core::rt::trace::default_trace_result,
        |_, _| Ok(crate::core::rt::message::of_str("Instantiation sets")),
        |m| {
            for (root, cls) in sorted_classes(sets) {
                if cls.full() {
                    continue;
                }
                let terms = msg_list(cls.terms().iter().map(|t| t.to_message_data()).collect());
                crate::core::rt::trace::trace(m, META_TACTIC_BV_EPR_INST_SETS.get(), move || {
                    crate::m!("class ", nat_msg(&root), ": ", terms)
                })?;
            }
            Ok(())
        },
        true,
        "",
    )
}

// ----- C entries

/// `toBvAuxArg? e`.
pub fn entry_to_bv_aux_arg_q(e: &Expr) -> lean_types::Option<Expr> {
    lean_types::Option::from_option(to_bv_aux_arg_q(e))
}

/// `toBvPredAppArity? e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.toBvPredAppArity?", boxed)]
pub fn entry_to_bv_pred_app_arity_q(e: &Expr) -> lean_types::Option<Nat> {
    lean_types::Option::from_option(to_bv_pred_app_arity_q(e).map(nat))
}

/// `toBvPredApp? e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.toBvPredApp?")]
pub fn entry_to_bv_pred_app_q(e: Expr) -> lean_types::Option<Prod<Expr, LArray<Expr>>> {
    lean_types::Option::from_option(
        to_bv_pred_app_q(&e).map(|(p, args)| Prod::new(p, LArray::from_vec(args))),
    )
}

/// `InstSets.build problem introduced`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.InstSets.build", boxed)]
pub fn entry_build(
    m: &mut MetaM<'_>,
    problem: EprBvProblem,
    _introduced: HashMap<
        SortId,
        lean_types::lean::meta::tactic::bv_decide::epr::basic::IntroducedElements,
    >,
) -> Res<InstSets> {
    build(m, &problem)
}

/// `InstSets.addGround sets introduced e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.InstSets.addGround", boxed)]
pub fn entry_add_ground(
    _m: &mut MetaM<'_>,
    sets: InstSets,
    _introduced: &HashMap<
        SortId,
        lean_types::lean::meta::tactic::bv_decide::epr::basic::IntroducedElements,
    >,
    e: Expr,
) -> Res<InstSets> {
    Ok(add_ground(sets, &e))
}

/// `InstSets.traceAnalysis sets`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.InstSets.traceAnalysis", boxed)]
pub fn entry_trace_analysis(
    m: &mut MetaM<'_>,
    sets: &InstSets,
    _sort_map: lean_obj::Obj,
) -> Res<()> {
    trace_analysis(m, sets)
}

/// `InstSets.traceSets sets`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.InstSets.traceSets", boxed)]
pub fn entry_trace_sets(m: &mut MetaM<'_>, sets: InstSets, _sort_map: lean_obj::Obj) -> Res<()> {
    trace_sets(m, &sets)
}
