//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/BVDecide/EPR/InstSets.lean` (Copyright (c) 2026
//! Lean FRO, LLC, Apache 2.0): a Z3 style analysis of instantiation sets for MBQI on `BitVec`
//! encoded EPR problems: for each quantified variable the ground terms worth instantiating it with
//! (its class), the terms the projections' else value should avoid (exceptions), and the classes
//! whose else value it should differ from (avoid); kept up to date with the ground terms the CEGAR
//! loop discovers. Every ground term is the `BitVec` encoding of an introduced element of its
//! sort.

use lean_obj::{LArray, Nat, Value as _};
use lean_types::Prod;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::bv_decide::epr::basic::BvPredInfoApi;
use lean_types::lean::meta::tactic::bv_decide::epr::basic::{
    BvQuantifiedFact, BvQuantifiedFactApi, EprBvProblem, EprBvProblemApi, FunInfoApi,
    IntroducedElements, PredInfoApi, QuantifiedFactApi, SortId, SortIdApi,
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

/// `toBvFunApp? e`: the original function of a full `toBvFunₙ` application (`4 * n` sort
/// encoding arguments, the result sort's three and the function, `n` `BitVec` arguments) and its
/// `BitVec` arguments.
pub fn to_bv_fun_app_q(e: &Expr) -> Option<(Expr, Vec<Expr>)> {
    use slean_init::sat::lean_std::tactic::bv_decide::epr::bit_vec as eb;
    let f = crate::data::vocab::expr::get_app_fn(e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return None;
    };
    let arity = idx(eb::to_bv_fun_arity().get(decl_name)?);
    if crate::data::vocab::expr::get_app_num_args(e) != nat(5 * arity + 4) {
        return None;
    }
    let args = crate::data::vocab::expr::get_app_args(e.clone());
    let func = args.get(4 * arity + 3).cloned().unwrap_or_else(|| {
        crate::sym::sym_m::lean_panic("Error: index out of bounds");
        super::basic::default_expr()
    });
    Some((func, args.iter().skip(4 * arity + 4).cloned().collect()))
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
    /// The class `A_f_i` of each argument position of a predicate or function.
    pos_classes: HashMap<Prod<Expr, Nat>, Nat>,
    /// Pairs `(eqc, t)`: a ground term `t` inserted into the class `eqc`.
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

    /// `posClass f idx sort`.
    fn pos_class(&mut self, f: &Expr, i: usize, sort: &SortId) -> usize {
        let key = Prod::new(f.clone(), nat(i));
        if let Some(cls) = self.pos_classes.get(&key) {
            return idx(cls);
        }
        let cls = self.fresh_class(sort);
        let pc = std::mem::replace(&mut self.pos_classes, HashMap::empty());
        self.pos_classes = pc.insert(key, nat(cls));
        cls
    }
}

/// `BuildCtx`: the problem, and the introduced elements of each sort (a ground term of a sort is
/// the `BitVec` encoding of one of them).
struct BuildCtx<'p> {
    problem: &'p EprBvProblem,
    introduced: &'p HashMap<SortId, IntroducedElements>,
}

/// The default value a failed `assert!` yields in `BuildM`: `MetaM`'s, a throw of `default`.
fn panic_default<T>() -> Res<T> {
    Err(
        crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
            .get()
            .default()
            .clone(),
    )
}

/// `isGround e varMap`: whether `e` mentions none of the quantified variables.
fn is_ground(e: &Expr, var_map: &HashMap<Expr, Nat>) -> bool {
    !crate::data::vocab::expr2::any_fvar(e, &|fvar_id| {
        var_map.contains(&Expr::fvar(fvar_id.clone()))
    })
}

/// `analyzeArg arg argSort posEqc varMap`: a variable at an argument position joins the
/// position's class; a ground term is inserted into it; and the term analyzed further.
fn analyze_arg(
    b: &mut Builder,
    ctx: &BuildCtx<'_>,
    arg: &Expr,
    arg_sort: &SortId,
    pos_eqc: usize,
    var_map: &HashMap<Expr, Nat>,
) -> Res<()> {
    if let Some(x) = var_map.get(arg) {
        b.union(idx(x), pos_eqc);
        return Ok(());
    }
    if is_ground(arg, var_map) {
        if !super::basic::is_introduced(ctx.introduced, arg_sort, arg) {
            crate::sym::sym_m::lean_panic(
                "PANIC at _private.Lean.Meta.Tactic.BVDecide.EPR.InstSets.0.Lean.Meta.Tactic.BVDecide.EPR.InstSets.analyzeArg Lean.Meta.Tactic.BVDecide.EPR.InstSets:213:6: assertion violation: isIntroduced (← read).introduced argSort arg\n      ",
            );
            return panic_default();
        }
        b.inserts.push((pos_eqc, arg.clone()));
    }
    analyze_term(b, ctx, arg, var_map)
}

/// `analyzeTerm term varMap`: the arguments of an encoded application of a function between
/// sorts analyzed against the function's argument positions.
fn analyze_term(
    b: &mut Builder,
    ctx: &BuildCtx<'_>,
    term: &Expr,
    var_map: &HashMap<Expr, Nat>,
) -> Res<()> {
    let Some((func, args)) = to_bv_fun_app_q(term) else {
        return Ok(());
    };
    let Some(info) = ctx.problem.fun_info().get(&func).cloned() else {
        return Ok(());
    };
    for (i, arg) in args.iter().enumerate() {
        let arg_sort = info.argument_sorts().get(i).cloned().unwrap_or_else(|| {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            SortId::mk(Nat::small(0))
        });
        let pos_eqc = b.pos_class(&func, i, &arg_sort);
        analyze_arg(b, ctx, arg, &arg_sort, pos_eqc, var_map)?;
    }
    Ok(())
}

/// `analyzeAtom varMap atom pol`: an equality between two variables makes them avoid each other
/// (positive) or joins their classes (negative); between a variable and a ground term it makes
/// the term an exception of the variable's full class (positive) or inserts it (negative); the
/// arguments of a predicate application are analyzed against its argument positions.
fn analyze_atom(
    b: &mut Builder,
    ctx: &BuildCtx<'_>,
    var_map: &HashMap<Expr, Nat>,
    atom: &Expr,
    pol: bool,
) -> Res<()> {
    if let Some(a) = crate::meta::expr_match::safe::app_args(atom, BEQ_BEQ.get(), 4) {
        let (lhs, rhs) = (&a[2], &a[3]);
        match (var_map.get(lhs), var_map.get(rhs)) {
            (Some(x), Some(y)) => {
                let (x, y) = (idx(x), idx(y));
                if pol {
                    b.avoids.push((x, y));
                    b.avoids.push((y, x));
                } else {
                    b.union(x, y);
                }
            }
            (Some(x), None) | (None, Some(x)) => {
                let x = idx(x);
                let t = if var_map.contains(lhs) { rhs } else { lhs };
                if is_ground(t, var_map) {
                    let sort = b.class_sorts.get(x).cloned().unwrap_or_else(|| {
                        crate::sym::sym_m::lean_panic("Error: index out of bounds");
                        SortId::mk(Nat::small(0))
                    });
                    if !super::basic::is_introduced(ctx.introduced, &sort, t) {
                        crate::sym::sym_m::lean_panic(
                            "PANIC at _private.Lean.Meta.Tactic.BVDecide.EPR.InstSets.0.Lean.Meta.Tactic.BVDecide.EPR.InstSets.analyzeAtom Lean.Meta.Tactic.BVDecide.EPR.InstSets:242:8: assertion violation: isIntroduced (← read).introduced (← get).classSorts[x]! t\n        ",
                        );
                        return panic_default();
                    }
                    if pol {
                        b.exceptions.push((x, t.clone()));
                        b.full.push(x);
                    } else {
                        b.inserts.push((x, t.clone()));
                    }
                }
                analyze_term(b, ctx, t, var_map)?;
            }
            (None, None) => {
                analyze_term(b, ctx, lhs, var_map)?;
                analyze_term(b, ctx, rhs, var_map)?;
            }
        }
        return Ok(());
    }
    let Some((pred, args)) = to_bv_pred_app_q(atom) else {
        return Ok(());
    };
    let Some(info) = ctx.problem.pred_info().get(&pred).cloned() else {
        return Ok(());
    };
    let sorts = info.to_pred_info().argument_sorts().clone();
    for (i, arg) in args.iter().enumerate() {
        let arg_sort = sorts.get(i).cloned().unwrap_or_else(|| {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            SortId::mk(Nat::small(0))
        });
        let pos_eqc = b.pos_class(&pred, i, &arg_sort);
        analyze_arg(b, ctx, arg, &arg_sort, pos_eqc, var_map)?;
    }
    Ok(())
}

/// `analyzeQuantifiedFact fact`: a class per bound variable, then the atoms of the fact's
/// conclusion (`lhs = true`, under the `InImage` guards) analyzed with their polarity.
fn analyze_quantified_fact(
    m: &mut MetaM<'_>,
    b: &mut Builder,
    ctx: &BuildCtx<'_>,
    fact: &BvQuantifiedFact,
) -> Res<()> {
    let fact = fact.to_quantified_fact();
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
            m.forall_telescope_reducing_aux(body, Some(n), false, false, |m, _imgs, body| {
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
                    analyze_atom(b, ctx, &var_map, atom, pol)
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

/// `InstSets.build problem introduced`: the analysis of the quantified facts, a ground term of a
/// sort being the `BitVec` encoding of one of its `introduced` elements.
pub fn build(
    m: &mut MetaM<'_>,
    problem: &EprBvProblem,
    introduced: &HashMap<SortId, IntroducedElements>,
) -> Res<InstSets> {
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
    let ctx = BuildCtx {
        problem,
        introduced,
    };
    for fact in problem.quantified_facts().iter() {
        analyze_quantified_fact(m, &mut b, &ctx, fact)?;
    }
    Ok(freeze(&b))
}

/// `InstSets.addGround sets introduced e`: the arguments of every ground application of a
/// predicate or function in `e` (the `BitVec` encodings of `introduced` elements) added to the
/// instantiation sets of their positions; `toBvAux` applications are not entered (every constant
/// is introduced).
pub fn add_ground(
    sets: InstSets,
    introduced: &HashMap<SortId, IntroducedElements>,
    e: &Expr,
) -> Res<InstSets> {
    struct GroundState {
        visited: HashSet<Expr>,
        sets: InstSets,
    }
    fn add_arg(
        g: &mut GroundState,
        introduced: &HashMap<SortId, IntroducedElements>,
        f: &Expr,
        i: usize,
        arg: &Expr,
    ) -> Res<()> {
        let Some(root) = g
            .sets
            .pos_root()
            .get(&Prod::new(f.clone(), nat(i)))
            .cloned()
        else {
            return Ok(());
        };
        let Some(sort) = g.sets.classes().get(&root).map(|c| c.sort().clone()) else {
            return Ok(());
        };
        if !super::basic::is_introduced(introduced, &sort, arg) {
            crate::sym::sym_m::lean_panic(
                "PANIC at Lean.Meta.Tactic.BVDecide.EPR.InstSets.addGround.addArg Lean.Meta.Tactic.BVDecide.EPR.InstSets:349:4: assertion violation: isIntroduced introduced sort arg\n    ",
            );
            return panic_default();
        }
        let sets = std::mem::replace(&mut g.sets, empty_inst_sets());
        let classes = modify_class(sets.classes().clone(), idx(&root), |c| insert_term(c, arg));
        g.sets = sets.with_classes(classes);
        Ok(())
    }
    fn go(
        g: &mut GroundState,
        introduced: &HashMap<SortId, IntroducedElements>,
        e: &Expr,
    ) -> Res<()> {
        if g.visited.contains(e) {
            return Ok(());
        }
        let visited = std::mem::replace(&mut g.visited, HashSet::empty());
        g.visited = visited.insert(e.clone());
        if let Some((f, args)) = to_bv_pred_app_q(e).or_else(|| to_bv_fun_app_q(e)) {
            for (i, arg) in args.iter().enumerate() {
                add_arg(g, introduced, &f, i, arg)?;
                go(g, introduced, arg)?;
            }
            return Ok(());
        }
        if crate::data::vocab::expr::is_app_of(e, TO_BV_AUX.get()) {
            // Fast path: the subterms of a constant need no visit, all constants are introduced.
            return Ok(());
        }
        match e.view() {
            ExprView::App { .. } => {
                let f = crate::data::vocab::expr::get_app_fn(e);
                go(g, introduced, &f)?;
                for arg in crate::data::vocab::expr::get_app_args(e.clone()).iter() {
                    go(g, introduced, arg)?;
                }
                Ok(())
            }
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                let (d, b) = (binder_type.clone(), body.clone());
                go(g, introduced, &d)?;
                go(g, introduced, &b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let (t, v, b) = (r#type.clone(), value.clone(), body.clone());
                go(g, introduced, &t)?;
                go(g, introduced, &v)?;
                go(g, introduced, &b)
            }
            ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
                let b = expr.clone();
                go(g, introduced, &b)
            }
            _ => Ok(()),
        }
    }
    let mut g = GroundState {
        visited: HashSet::empty(),
        sets,
    };
    go(&mut g, introduced, e)?;
    Ok(g.sets)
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

/// The `display` of the trace functions: the expression to print for the `BitVec` encoding of a
/// ground term of a sort.
pub type Display<'d> = &'d dyn Fn(&SortId, &Expr) -> Expr;

/// `traceClass display root cls`.
fn trace_class(m: &mut MetaM<'_>, display: Display<'_>, root: &Nat, cls: &InstClass) -> Res<()> {
    let full = if cls.full() { ", full" } else { "" };
    let terms: Vec<Expr> = cls.terms().iter().map(|t| display(cls.sort(), t)).collect();
    let mut exceptions: Vec<Expr> = cls.exceptions().fold(Vec::new(), |mut v, e| {
        v.push(display(cls.sort(), e));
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
    let terms = msg_list(terms.iter().map(|t| t.to_message_data()).collect());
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

/// `InstSets.traceAnalysis sets display`: every variable's class, every argument position's
/// class, and every class.
pub fn trace_analysis(m: &mut MetaM<'_>, sets: &InstSets, display: Display<'_>) -> Res<()> {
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
                trace_class(m, display, &root, &cls)?;
            }
            Ok(())
        },
        true,
        "",
    )
}

/// `InstSets.traceSets sets display`: the instantiation sets of the classes that are not full.
pub fn trace_sets(m: &mut MetaM<'_>, sets: &InstSets, display: Display<'_>) -> Res<()> {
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
                let terms = msg_list(
                    cls.terms()
                        .iter()
                        .map(|t| display(cls.sort(), t).to_message_data())
                        .collect(),
                );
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

/// A `display` closure (`SortId → Expr → Expr`) as a Rust function.
fn display_of(display: &lean_obj::Obj) -> impl Fn(&SortId, &Expr) -> Expr + '_ {
    move |sort, e| {
        Expr::from_obj(
            lean_obj::closure::Closure::from_obj(display.clone())
                .apply2(sort.clone().into_obj(), e.clone().into_obj()),
        )
    }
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

/// `toBvFunApp? e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.toBvFunApp?")]
pub fn entry_to_bv_fun_app_q(e: Expr) -> lean_types::Option<Prod<Expr, LArray<Expr>>> {
    lean_types::Option::from_option(
        to_bv_fun_app_q(&e).map(|(f, args)| Prod::new(f, LArray::from_vec(args))),
    )
}

/// `InstSets.build problem introduced`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.InstSets.build", boxed)]
pub fn entry_build(
    m: &mut MetaM<'_>,
    problem: EprBvProblem,
    introduced: HashMap<SortId, IntroducedElements>,
) -> Res<InstSets> {
    build(m, &problem, &introduced)
}

/// `InstSets.addGround sets introduced e`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.InstSets.addGround", boxed)]
pub fn entry_add_ground(
    _m: &mut MetaM<'_>,
    sets: InstSets,
    introduced: &HashMap<SortId, IntroducedElements>,
    e: Expr,
) -> Res<InstSets> {
    add_ground(sets, introduced, &e)
}

/// `InstSets.traceAnalysis sets display`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.InstSets.traceAnalysis", boxed)]
pub fn entry_trace_analysis(m: &mut MetaM<'_>, sets: &InstSets, display: lean_obj::Obj) -> Res<()> {
    trace_analysis(m, sets, &display_of(&display))
}

/// `InstSets.traceSets sets display`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.InstSets.traceSets", boxed)]
pub fn entry_trace_sets(m: &mut MetaM<'_>, sets: InstSets, display: lean_obj::Obj) -> Res<()> {
    trace_sets(m, &sets, &display_of(&display))
}
