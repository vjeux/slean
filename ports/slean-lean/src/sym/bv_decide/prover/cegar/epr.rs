//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Cegar/Epr.lean` (Copyright (c)
//! 2026 Lean FRO, LLC, Apache 2.0): the EPR theory solver of the CEGAR loop, model based
//! quantifier instantiation (MBQI): the quantified facts are preprocessed and reified once (the
//! template), the model is substituted in at the reified level, a subsolver looks for a violating
//! instance of each quantifier (guided by Z3 style instantiation sets and projections), and the
//! instances found are queued as new hypotheses.

use std::collections::HashMap as RHashMap;

use crate::core::rt::trace::MetaStack;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::core::{Sigma, SigmaApi};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::lean::meta::tactic::bv_decide::epr::basic::{
    BvSortInfo, BvSortInfoApi, EprBvProblem, EprBvProblemApi, QuantifiedFact, QuantifiedFactApi,
    SortId, SortInfoApi,
};
use lean_types::lean::meta::tactic::bv_decide::epr::inst_sets::{
    InstClassApi, InstSets, InstSetsApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{Hyp, HypApi, HypSource};
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{
    CegarHyp, CegarHypApi, CounterExample, CounterExampleApi, EntryApi, EprStateApi, EprTemplate,
    EprTemplateApi, FunModel, FunModelApi, FunStateApi, PredAtom, PredAtomApi, Quant, QuantApi,
    TheoryStateApi,
};
use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
    ContextApi as ReifyContextApi, EprStateApi as ReifyEprStateApi, FunAtomApi,
    FunStateApi as ReifyFunStateApi, ReifiedBVExprApi, StateApi as ReifyStateApi,
    TheoryStateApi as ReifyTheoryStateApi,
};
use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContextApi;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVExpr, BVLogicalExpr, Gate, PackedBitVec, PackedBitVecApi,
};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::{CegarM, GrindM, LemmaM, ReifyM};
use lean_types::prelude::*;
use slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::computed as bvc;
use slean_rt::containers::{HashMapExt, HashSetExt};

use super::subsolver::{Subsolver, subsolver_new};
use crate::core::rt::message::{MessageData, ToMessageData};

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
    META_TACTIC_BV_EPR = "Meta.Tactic.bv.epr",
    INST_CONST = "Std.Tactic.BVDecide.EPR.BitVec.instConst",
    EQ = "Eq",
    BOOL = "Bool",
    BOOL_TRUE = "Bool.true",
    BOOL_NOT = "Bool.not",
    TRUE = "True",
    OF_EQ_TRUE = "of_eq_true",
}

fn idx(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |n| n as usize)
}

fn get_panic() {
    crate::sym::sym_m::lean_panic(
        "PANIC at Std.DHashMap.Internal.AssocList.get! Std.Data.DHashMap.Internal.AssocList.Basic:163:11: key is not present in hash table",
    );
}

/// A packed bit vector as a key: its width and value.
fn pbv_key(v: &PackedBitVec) -> String {
    format!("{}:{}", v.w(), v.bv().to_fin().val())
}

fn pbv_eq(a: &PackedBitVec, b: &PackedBitVec) -> bool {
    pbv_key(a) == pbv_key(b)
}

/// The reified atom `⟨w, e⟩` of a sigma.
fn atom_parts(a: &Sigma<Nat, Obj>) -> (Nat, BVExpr) {
    (a.fst().clone(), BVExpr::cast_ref(a.snd()).clone())
}

/// `Projection`: the values of an instantiation set, the others projected to `elseValue`.
#[derive(Clone)]
struct Projection {
    values: Vec<PackedBitVec>,
    else_value: PackedBitVec,
}

/// `mkEqConst atom val`: `atom == val`.
fn mk_eq_const(atom: &Sigma<Nat, Obj>, val: &PackedBitVec) -> BVLogicalExpr {
    let (w, e) = atom_parts(atom);
    if *val.w() != w {
        crate::sym::sym_m::lean_panic(
            "PANIC at _private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr.0.Lean.Meta.Tactic.BVDecide.Cegar.mkEqConst Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr:41:78: unreachable code has been reached",
        );
        return bvc::logical_const_override(false);
    }
    let c = bvc::const_override(w.clone(), val.bv().clone());
    bvc::logical_literal_override(
        slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::bv_pred_mk_eq(
            w, e, c,
        ),
    )
}

fn and(x: BVLogicalExpr, y: BVLogicalExpr) -> BVLogicalExpr {
    bvc::logical_gate_override(Gate::And, x, y)
}

fn or(x: BVLogicalExpr, y: BVLogicalExpr) -> BVLogicalExpr {
    bvc::logical_gate_override(Gate::Or, x, y)
}

fn not(x: BVLogicalExpr) -> BVLogicalExpr {
    bvc::logical_not_override(x)
}

/// `FunModel.completion model pred proj`: the predicate's completion in the model: its recorded
/// inputs, each argument projected onto its instantiation set when `proj` gives a projection, the
/// majority output as the default.
fn fun_model_completion(
    model: &FunModel,
    pred: &PredAtom,
    proj: &dyn Fn(usize) -> Option<Projection>,
) -> BVLogicalExpr {
    let ptr = lean_types::lean::meta::sym::expr_ptr::ExprPtr::mk(pred.pattern().clone());
    let entries: Vec<(LArray<PackedBitVec>, PackedBitVec)> = match model.model().get(&ptr) {
        Some(entry) => slean_rt::containers::hash_map::raw::fold(
            entry.map().as_obj(),
            Vec::new(),
            |mut v, k, x| {
                v.push((
                    LArray::<PackedBitVec>::cast_ref(k).clone(),
                    Prod::<PackedBitVec, Expr>::cast_ref(x).fst().clone(),
                ));
                v
            },
        ),
        None => Vec::new(),
    };
    let (mut zero_count, mut one_count) = (0usize, 0usize);
    for (_, output) in &entries {
        let n = output.bv().to_fin().val();
        if n.is_zero() {
            zero_count += 1;
        } else if *n == Nat::small(1) {
            one_count += 1;
        }
    }
    let args = pred.args();
    let projs: Vec<Option<Projection>> = (0..args.len()).map(proj).collect();
    let guard = |arg_idx: usize, arg: &Sigma<Nat, Obj>, input: &PackedBitVec| -> BVLogicalExpr {
        match projs.get(arg_idx).cloned().flatten() {
            None => mk_eq_const(arg, input),
            Some(p) => {
                if *p.else_value.w() != *input.w() {
                    crate::sym::sym_m::lean_panic(
                        "PANIC at _private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr.0.Lean.Meta.Tactic.BVDecide.Cegar.FunModel.completion Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr:72:10: unreachable code has been reached",
                    );
                    return bvc::logical_const_override(false);
                }
                let mem = not(p
                    .values
                    .iter()
                    .fold(bvc::logical_const_override(true), |acc, v| {
                        and(acc, not(mk_eq_const(arg, v)))
                    }));
                let default_check = mk_eq_const(arg, input);
                let projected = bvc::logical_const_override(pbv_eq(&p.else_value, input));
                bvc::logical_ite_override(mem, default_check, projected)
            }
        }
    };
    let default_value = zero_count <= one_count;
    let mut completed = bvc::logical_const_override(false);
    for (input, output) in &entries {
        if (*output.bv().to_fin().val() == Nat::small(1)) == default_value {
            continue;
        }
        let mut is_input = bvc::logical_const_override(true);
        for (arg_idx, arg) in args.iter().enumerate() {
            let input_val = input.get(arg_idx).cloned().unwrap_or_else(|| {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                <PackedBitVec as lean_types::derive::Inhabited>::default_value()
            });
            is_input = and(is_input, guard(arg_idx, arg, &input_val));
        }
        completed = or(completed, is_input);
    }
    if default_value {
        not(completed)
    } else {
        completed
    }
}

/// `RoundClass`: the values of a (restricted) class's instantiation set in this model, each
/// value's first term, and the projection's else value.
#[derive(Clone)]
struct RoundClass {
    values: Vec<PackedBitVec>,
    inv: RHashMap<String, Expr>,
    else_q: Option<PackedBitVec>,
}

type Round = RHashMap<usize, RoundClass>;

/// `Projection.of? instSets round pred idx`.
fn projection_of(inst_sets: &InstSets, round: &Round, pred: &Expr, i: usize) -> Option<Projection> {
    let root = inst_sets
        .pos_root()
        .get(&Prod::new(pred.clone(), Nat::from_u64(i as u64)))?;
    let cls = round.get(&idx(root))?;
    Some(Projection {
        values: cls.values.clone(),
        else_value: cls.else_q.clone()?,
    })
}

/// The reification state of the CEGAR loop's own reification (`getThe BVDecide.State`).
fn epr_problem(d: &mut CegarM<'_>) -> EprBvProblem {
    d.inner_mut()
        .inner_mut()
        .with_state(|s| s.theory_state().epr_state().problem().clone())
}

fn grind<'a, 'b>(d: &'a mut CegarM<'b>) -> &'a mut GrindM<'b> {
    d.inner_mut().inner_mut().inner_mut()
}

fn sym_c<'a, 'b>(d: &'a mut CegarM<'b>) -> &'a mut lean_types::monad::SymM<'b> {
    grind(d).inner_mut().inner_mut()
}

fn sym_l<'a, 'b>(l: &'a mut LemmaM<'b>) -> &'a mut lean_types::monad::SymM<'b> {
    l.inner_mut().inner_mut().inner_mut().inner_mut()
}

fn bv_sort_info(problem: &EprBvProblem, sort: &SortId) -> BvSortInfo {
    match problem.sort_info().get(sort) {
        Some(i) => i.clone(),
        None => {
            get_panic();
            <BvSortInfo as lean_types::derive::Inhabited>::default_value()
        }
    }
}

/// `BvSortInfo.appToBv info e`.
fn app_to_bv(info: &BvSortInfo, e: &Expr) -> Expr {
    Expr::app(info.to_bv_universe().to_bv().clone(), e.clone())
}

fn cex_get(cex: &CounterExample, e: &Expr) -> PackedBitVec {
    match cex.expr_cex().get(e) {
        Some(v) => v.clone(),
        None => {
            get_panic();
            <PackedBitVec as lean_types::derive::Inhabited>::default_value()
        }
    }
}

/// `mkInstConsts hyp`: an opaque constant per bound variable (shared by the quantifiers that bind
/// the same sort at the same position).
fn mk_inst_consts(d: &mut CegarM<'_>, hyp: &QuantifiedFact) -> Res<Vec<Expr>> {
    let problem = epr_problem(d);
    let mut consts = Vec::with_capacity(hyp.bound_sorts().len());
    for (quant_idx, sort) in hyp.bound_sorts().iter().enumerate() {
        let info = bv_sort_info(&problem, sort);
        let si = info.to_bv_universe();
        let c = crate::data::vocab::expr::mk_app3(
            Expr::r#const(
                INST_CONST.get().clone(),
                lean_types::List::from_vec(vec![si.level().clone()]),
            ),
            si.r#type().clone(),
            crate::data::vocab::expr::mk_nat_lit(Nat::from_u64(quant_idx as u64)),
            si.default().clone(),
        );
        let s = sym_c(d);
        consts.push(crate::sym::sym_m::share(s, c)?);
    }
    Ok(consts)
}

/// `mkAssumption type`: a sorried hypothesis of the shared `type`.
fn mk_assumption(s: &mut lean_types::monad::SymM<'_>, ty: Expr) -> Res<Hyp> {
    let ty = crate::sym::sym_m::share_common(s, ty)?;
    let value = crate::meta::sorry::mk_sorry(s.inner_mut(), ty.clone(), true)?;
    Ok(Hyp::mk(Name::anonymous(), ty, value, HypSource::epr()))
}

/// `EprTemplate.collectPredAtoms.reifyArgs args mask`.
fn reify_args(
    l: &mut LemmaM<'_>,
    args: &LArray<Expr>,
    mask: &LArray<lean_types::Boxed<bool>>,
) -> Res<Option<Vec<Sigma<Nat, Obj>>>> {
    let mut reified = Vec::new();
    for (arg, m) in args.iter().zip(mask.iter()) {
        if !m.get() {
            continue;
        }
        let Some(r) = crate::sym::bv_decide::reflect::reify::bv_expr_of(l, arg)? else {
            return Ok(None);
        };
        reified.push(Sigma::mk(r.width().clone(), r.bv_expr().clone().into_obj()));
    }
    Ok(Some(reified))
}

/// `EprTemplate.collectPredAtoms`: the `Bool` UF atoms registered while reifying the template,
/// by atom number (their patterns are the main problem's `FunModel` keys).
fn collect_pred_atoms(r: &mut ReifyM<'_>) -> Res<HashMap<Nat, PredAtom>> {
    let fs = r.with_state(|s| s.theory_state().fun_state().clone());
    let mut pred_atoms: HashMap<Nat, PredAtom> = HashMap::empty();
    for ((fun_atom, mask), pattern) in fs
        .atoms()
        .iter()
        .zip(fs.masks().iter())
        .zip(fs.patterns().iter())
    {
        if !fun_atom.is_bool_atom() {
            continue;
        }
        let atom_expr = crate::sym::bv_decide::reflect::basic::mk_bool_atom_wrapper(
            r.inner_mut().inner_mut().inner_mut(),
            fun_atom.fun_expr(),
        )?;
        let Some(atom_number) =
            crate::sym::bv_decide::reflect::basic::get_atom_number(r, &atom_expr)
        else {
            continue;
        };
        let args = crate::data::vocab::expr::get_app_args(fun_atom.fun_expr().clone());
        let (res, lemmas) = crate::sym::bv_decide::reflect::basic::lemma_m_run(
            r,
            crate::sym::bv_decide::prover::basic::empty_lemma_state(),
            |l| reify_args(l, &args, mask),
        )?;
        let Some(args) = res else {
            continue;
        };
        if !lemmas.is_empty() {
            continue;
        }
        let pred = crate::sym::bv_decide::epr::inst_sets::to_bv_pred_app_q(fun_atom.fun_expr())
            .map(|p| p.0);
        pred_atoms = pred_atoms.insert(
            atom_number,
            PredAtom::mk(
                lean_types::Option::from_option(pred),
                pattern.clone(),
                LArray::from_vec(args),
            ),
        );
    }
    Ok(pred_atoms)
}

/// `EprTemplate.build`: each quantified fact instantiated with its instantiation constants, its
/// guards and negated body reified once, in a subsolver tracking UF atoms.
fn build_template(d: &mut CegarM<'_>) -> Res<EprTemplate> {
    crate::core::rt::trace::with_trace_node(
        d,
        META_TACTIC_BV_EPR.get(),
        crate::core::rt::trace::default_trace_result,
        |_, _| {
            Ok(crate::core::rt::message::of_str(
                "Reifying quantified facts",
            ))
        },
        |d| {
            let ctx = super::basic::get_tactic_context(d);
            let goal = d.ctx().goal().clone();
            let problem = epr_problem(d);
            let mut sub = subsolver_new(
                &ctx,
                goal,
                crate::sym::bv_decide::reflect::basic::default_state(),
                true,
            );
            let mut quants = Vec::with_capacity(problem.quantified_facts().len());
            for fact in problem.quantified_facts().iter() {
                let qf = fact.to_quantified_fact();
                let inst_consts = mk_inst_consts(d, qf)?;
                let (guards, body) =
                    crate::sym::bv_decide::epr::basic::instantiate_parts(qf, &inst_consts);
                let eq = crate::meta::expr_match::safe::app_args(&body, EQ.get(), 3)
                    .map(|a| (a[0].clone(), a[1].clone(), a[2].clone()));
                let (ty, lhs, rhs) = match eq {
                    Some((ty, lhs, rhs))
                        if crate::meta::expr_match::safe::is_const_of(&ty, BOOL.get())
                            && crate::meta::expr_match::safe::is_const_of(
                                &rhs,
                                BOOL_TRUE.get(),
                            ) =>
                    {
                        (ty, lhs, rhs)
                    }
                    _ => {
                        crate::sym::sym_m::lean_panic(
                            "PANIC at _private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr.0.Lean.Meta.Tactic.BVDecide.Cegar.EprTemplate.build Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr:208:87: unreachable code has been reached",
                        );
                        continue;
                    }
                };
                let negated = crate::data::vocab::expr::mk_app3(
                    Expr::r#const(
                        EQ.get().clone(),
                        lean_types::List::from_vec(vec![lean_types::lean::level::Level::succ(
                            lean_types::lean::level::Level::zero(),
                        )]),
                    ),
                    ty,
                    Expr::app(
                        Expr::r#const(BOOL_NOT.get().clone(), lean_types::List::nil()),
                        lhs,
                    ),
                    rhs,
                );
                let mut hyps = Vec::with_capacity(guards.len() + 1);
                for g in guards.into_iter().chain(std::iter::once(negated)) {
                    hyps.push(mk_assumption(sym_c(d), g)?);
                }
                let exprs = sub.reify_normalized(grind(d), &hyps)?;
                let atoms_in: Vec<(SortId, Expr)> = fact
                    .to_quantified_fact()
                    .bound_sorts()
                    .iter()
                    .cloned()
                    .zip(inst_consts.iter().cloned())
                    .collect();
                let problem2 = problem.clone();
                let inst_const_atoms = sub.lift_reify_m(grind(d), move |r| {
                    let (atoms, _) = crate::sym::bv_decide::reflect::basic::lemma_m_run(
                        r,
                        crate::sym::bv_decide::prover::basic::empty_lemma_state(),
                        move |l| {
                            let mut out = Vec::new();
                            for (sort, c) in &atoms_in {
                                let atom = crate::sym::sym_m::share(
                                    sym_l(l),
                                    app_to_bv(&bv_sort_info(&problem2, sort), c),
                                )?;
                                let Some(r) =
                                    crate::sym::bv_decide::reflect::reify::bv_expr_of(l, &atom)?
                                else {
                                    let msg = crate::m!("Failed to reify MBQI constant ", atom);
                                    return crate::meta::imports::throw_error_meta(
                                        crate::core::rt::trace::MetaStack::meta_m_mut(l),
                                        msg,
                                    );
                                };
                                out.push(Sigma::mk(
                                    r.width().clone(),
                                    r.bv_expr().clone().into_obj(),
                                ));
                            }
                            Ok(out)
                        },
                    )?;
                    Ok(atoms)
                })?;
                quants.push(Quant::mk(
                    fact.clone(),
                    LArray::from_vec(inst_consts),
                    LArray::from_vec(inst_const_atoms),
                    LArray::from_vec(exprs),
                    LArray::new(),
                ));
            }
            let pred_atoms = sub.lift_reify_m(grind(d), collect_pred_atoms)?;
            let reify_state = sub.get_reify_state(grind(d))?;
            Ok(EprTemplate::mk(
                reify_state,
                LArray::from_vec(quants),
                pred_atoms,
            ))
        },
        true,
        "",
    )
}

/// `EprTemplate.atomExpr? template idx`: the expression of atom `idx` (from the reification
/// state's cached assignment map).
fn atom_expr_q(template: &EprTemplate, i: &Nat) -> Option<Expr> {
    let cache = template
        .reify_state()
        .atoms_assignment_map_cache()
        .get()?
        .clone();
    cache.get(i).map(|p| p.snd().fst().clone())
}

/// `EprTemplate.Substitution` as an `AtomSubstitution`.
struct Substitution<'a> {
    template: &'a EprTemplate,
    cex: &'a CounterExample,
    fun_model: &'a FunModel,
    inst_sets: &'a InstSets,
    round: &'a Round,
}

impl slean_init::sat::lean_std::tactic::bv_decide::bitblast::substitute::AtomSubstitution
    for Substitution<'_>
{
    fn bv_atom(&self, w: &Nat, i: &Nat) -> Option<BVExpr> {
        let value = self
            .cex
            .expr_cex()
            .get(&atom_expr_q(self.template, i)?)?
            .clone();
        (*value.w() == *w).then(|| bvc::const_override(w.clone(), value.bv().clone()))
    }

    fn bool_atom(&self, i: &Nat) -> Option<BVLogicalExpr> {
        let atom = self.template.pred_atoms().get(i)?.clone();
        let expr = atom_expr_q(self.template, i)?;
        if self.cex.expr_cex().contains(&expr) {
            return None;
        }
        let pred = atom.pred_q().get().cloned();
        Some(fun_model_completion(self.fun_model, &atom, &|k| {
            pred.as_ref()
                .and_then(|p| projection_of(self.inst_sets, self.round, p, k))
        }))
    }
}

/// `getEprTemplate`: the template, built on the first MBQI round.
fn get_epr_template(d: &mut CegarM<'_>) -> Res<EprTemplate> {
    if let Some(t) = super::basic::get_theory_state(d)
        .epr_state()
        .template()
        .get()
    {
        return Ok(t.clone());
    }
    let template = build_template(d)?;
    let t = template.clone();
    super::basic::modify_theory_state(d, move |s| {
        let e = s
            .epr_state()
            .clone()
            .with_template(lean_types::Option::some(t));
        s.with_epr_state(e)
    });
    Ok(template)
}

/// `EprM`'s reader and state: the model, the instantiation sets, the round, the instances found.
struct EprRun<'a> {
    sub: Subsolver,
    cex: &'a CounterExample,
    inst_sets: &'a InstSets,
    round: &'a Round,
    instances: Vec<(QuantifiedFact, Vec<Expr>)>,
}

fn trace_epr(d: &mut CegarM<'_>, msg: MessageData) -> Res<()> {
    crate::core::rt::trace::trace(d, META_TACTIC_BV_EPR.get(), move || msg)
}

/// `EprM.recordCounterInst hyp quantCex instConsts invs`: the instance of `hyp` at the values
/// `quantCex` gives its constants: the instantiation set's term with that value, else the first
/// element of the sort that has it.
fn record_counter_inst(
    d: &mut CegarM<'_>,
    run: &mut EprRun<'_>,
    hyp: &QuantifiedFact,
    quant_cex: &CounterExample,
    inst_consts: &LArray<Expr>,
    invs: &[Option<RHashMap<String, Expr>>],
) -> Res<()> {
    let problem = epr_problem(d);
    let mut assignment = Vec::new();
    for ((c, sort), inv) in inst_consts
        .iter()
        .zip(hyp.bound_sorts().iter())
        .zip(invs.iter())
    {
        let info = bv_sort_info(&problem, sort);
        let val = cex_get(quant_cex, &app_to_bv(&info, c));
        if let Some(term) = inv.as_ref().and_then(|m| m.get(&pbv_key(&val))) {
            assignment.push(term.clone());
            continue;
        }
        // `recoverValue`
        let mut found = None;
        let elems: Vec<Expr> = problem.sort_map().fold(Vec::new(), |mut acc, e, s| {
            if s.idx() == sort.idx() {
                acc.push(e.clone());
            }
            acc
        });
        for element in &elems {
            if pbv_eq(&val, &cex_get(run.cex, &app_to_bv(&info, element))) {
                found = Some(element.clone());
                break;
            }
        }
        match found {
            Some(e) => assignment.push(e),
            None => {
                let s = slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::bit_vec_to_string(val.w(), val.bv());
                let msg = crate::m!(
                    "Failed to recover sort value for ",
                    crate::core::rt::message::of_text(&s),
                    ", this is a bug."
                );
                return crate::meta::imports::throw_error_meta(d.meta_m_mut(), msg);
            }
        }
    }
    let items: Vec<MessageData> = assignment.iter().map(|e| e.to_message_data()).collect();
    let header = crate::m!(
        "New instance with: ",
        crate::core::rt::message::of_list(lean_types::List::from_vec(items))
    );
    crate::core::rt::trace::with_trace_node(
        d,
        META_TACTIC_BV_EPR.get(),
        crate::core::rt::trace::default_trace_result,
        move |_, _| Ok(header),
        |_| Ok(()),
        true,
        "",
    )?;
    run.instances.push((hyp.clone(), assignment));
    Ok(())
}

/// `EprM.mkRestriction atom values`: `atom == v₁ || … || atom == vₙ`.
fn mk_restriction(atom: &Sigma<Nat, Obj>, values: &[PackedBitVec]) -> BVLogicalExpr {
    let first = values.first().cloned().unwrap_or_else(|| {
        crate::sym::sym_m::lean_panic("Error: index out of bounds");
        <PackedBitVec as lean_types::derive::Inhabited>::default_value()
    });
    values
        .iter()
        .skip(1)
        .fold(mk_eq_const(atom, &first), |disj, v| {
            or(disj, mk_eq_const(atom, v))
        })
}

/// `EprM.checkQuant quantIdx quant exprs`: whether the model violates the quantifier (its
/// reified guards and negated body, the model substituted in, satisfiable); a violation's
/// instance is first looked for within the instantiation sets.
fn check_quant(
    d: &mut CegarM<'_>,
    run: &mut EprRun<'_>,
    quant_idx: usize,
    quant: &Quant,
    exprs: &[BVLogicalExpr],
) -> Res<()> {
    let hyp = quant.fact().to_quantified_fact().clone();
    let t = hyp.hyp().r#type().clone();
    crate::core::rt::trace::with_trace_node(
        d,
        META_TACTIC_BV_EPR.get(),
        crate::core::rt::trace::default_trace_result,
        move |_, _| Ok(crate::m!("MBQI check for ", t)),
        |d| {
            let classes: Vec<Option<RoundClass>> = match run.inst_sets.var_roots().get(quant_idx) {
                Some(roots) => roots
                    .iter()
                    .map(|r| run.round.get(&idx(r)).cloned())
                    .collect(),
                None => hyp.bound_sorts().iter().map(|_| None).collect(),
            };
            crate::core::rt::trace::with_trace_node(
                d,
                META_TACTIC_BV_EPR.get(),
                crate::core::rt::trace::default_trace_result,
                |_, _| {
                    Ok(crate::core::rt::message::of_str(
                        "Running consistency check",
                    ))
                },
                |d| {
                    run.sub.push_reified(grind(d), exprs)?;
                    match run.sub.check(grind(d))? {
                        Ok(()) => trace_epr(
                            d,
                            crate::core::rt::message::of_str("Quantifier is consistent"),
                        )?,
                        Err(quant_cex) => {
                            trace_epr(
                                d,
                                crate::core::rt::message::of_str("Detected quantifier violation"),
                            )?;
                            let invs: Vec<Option<RHashMap<String, Expr>>> = classes
                                .iter()
                                .map(|c| c.as_ref().map(|c| c.inv.clone()))
                                .collect();
                            // `inInstSets`
                            let problem = epr_problem(d);
                            let mut in_sets = true;
                            for ((c, cls), sort) in quant
                                .inst_consts()
                                .iter()
                                .zip(classes.iter())
                                .zip(hyp.bound_sorts().iter())
                            {
                                let Some(cls) = cls else { continue };
                                let v = cex_get(
                                    &quant_cex,
                                    &app_to_bv(&bv_sort_info(&problem, sort), c),
                                );
                                if !cls.inv.contains_key(&pbv_key(&v)) {
                                    in_sets = false;
                                    break;
                                }
                            }
                            if in_sets {
                                record_counter_inst(
                                    d,
                                    run,
                                    &hyp,
                                    &quant_cex,
                                    quant.inst_consts(),
                                    &invs,
                                )?;
                            } else {
                                let mut restrictions = Vec::new();
                                for (atom, cls) in
                                    quant.inst_const_atoms().iter().zip(classes.iter())
                                {
                                    let Some(cls) = cls else { continue };
                                    restrictions.push(mk_restriction(atom, &cls.values));
                                }
                                run.sub.push_reified(grind(d), &restrictions)?;
                                let restricted = run.sub.check(grind(d))?;
                                run.sub.pop(grind(d))?;
                                match restricted {
                                    Ok(()) => {
                                        trace_epr(
                                            d,
                                            crate::core::rt::message::of_str(
                                                "No violation within the instantiation sets",
                                            ),
                                        )?;
                                        record_counter_inst(
                                            d,
                                            run,
                                            &hyp,
                                            &quant_cex,
                                            quant.inst_consts(),
                                            &invs,
                                        )?;
                                    }
                                    Err(rcex) => {
                                        record_counter_inst(
                                            d,
                                            run,
                                            &hyp,
                                            &rcex,
                                            quant.inst_consts(),
                                            &invs,
                                        )?;
                                    }
                                }
                            }
                        }
                    }
                    run.sub.pop(grind(d))
                },
                true,
                "",
            )
        },
        true,
        "",
    )
}

/// `checkModel template`: the model (and the UF model's completions) substituted into every
/// quantifier's reified expressions, each quantifier checked.
fn check_model(d: &mut CegarM<'_>, run: &mut EprRun<'_>, template: &EprTemplate) -> Res<()> {
    let fun_model = super::basic::get_theory_state(d)
        .fun_state()
        .current_model()
        .clone();
    let all: Vec<BVLogicalExpr> = template
        .quants()
        .iter()
        .flat_map(|q| q.exprs().iter().cloned().collect::<Vec<_>>())
        .collect();
    let exprs = {
        let subst = Substitution {
            template,
            cex: run.cex,
            fun_model: &fun_model,
            inst_sets: run.inst_sets,
            round: run.round,
        };
        slean_init::sat::lean_std::tactic::bv_decide::bitblast::substitute::bv_logical_expr_substitute_all(&subst, &all)
    };
    let mut offset = 0;
    for (i, quant) in template.quants().iter().enumerate() {
        let next = offset + quant.exprs().len();
        check_quant(d, run, i, quant, &exprs[offset..next])?;
        offset = next;
    }
    Ok(())
}

/// `mkRound instSets cex problem`: the model dependent instantiation sets (an empty set holds the
/// sort's default element, as in Z3) and the projections' else values: a value of the class, if
/// possible none of its exceptions' or avoided classes' else values, in the classes' order.
fn mk_round(inst_sets: &InstSets, cex: &CounterExample, problem: &EprBvProblem) -> Round {
    let eval = |sort: &SortId, e: &Expr| cex_get(cex, &app_to_bv(&bv_sort_info(problem, sort), e));
    let mut round: Round = RHashMap::new();
    let classes: Vec<(
        Nat,
        lean_types::lean::meta::tactic::bv_decide::epr::inst_sets::InstClass,
    )> = inst_sets.classes().fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    for (root, cls) in &classes {
        if cls.full() {
            continue;
        }
        let info = bv_sort_info(problem, cls.sort());
        let terms: Vec<Expr> = if cls.terms().is_empty() {
            vec![info.to_bv_universe().default().clone()]
        } else {
            cls.terms().iter().cloned().collect()
        };
        let mut values = Vec::new();
        let mut inv: RHashMap<String, Expr> = RHashMap::new();
        for term in &terms {
            let v = eval(cls.sort(), term);
            if !inv.contains_key(&pbv_key(&v)) {
                inv.insert(pbv_key(&v), term.clone());
                values.push(v);
            }
        }
        let sort_elems: Vec<Expr> = problem.sort_map().fold(Vec::new(), |mut acc, e, s| {
            if s.idx() == cls.sort().idx() {
                acc.push(e.clone());
            }
            acc
        });
        let covers = sort_elems
            .iter()
            .all(|e| inv.contains_key(&pbv_key(&eval(cls.sort(), e))));
        if covers {
            continue;
        }
        round.insert(
            idx(root),
            RoundClass {
                values,
                inv,
                else_q: None,
            },
        );
    }
    let mut proj_roots: Vec<usize> = inst_sets.pos_root().fold(Vec::new(), |mut v, _, r| {
        v.push(idx(r));
        v
    });
    proj_roots.sort_unstable();
    proj_roots.dedup();
    for root in proj_roots {
        let Some(round_cls) = round.get(&root).cloned() else {
            continue;
        };
        let cls = match inst_sets.classes().get(&Nat::from_u64(root as u64)) {
            Some(c) => c.clone(),
            None => {
                get_panic();
                <lean_types::lean::meta::tactic::bv_decide::epr::inst_sets::InstClass as lean_types::derive::Inhabited>::default_value()
            }
        };
        let mut avoid: std::collections::HashSet<String> = std::collections::HashSet::new();
        cls.exceptions().fold((), |_, e| {
            avoid.insert(pbv_key(&eval(cls.sort(), e)));
        });
        cls.avoid().fold((), |_, other| {
            if let Some(v) = round.get(&idx(other)).and_then(|c| c.else_q.clone()) {
                avoid.insert(pbv_key(&v));
            }
        });
        let else_value = round_cls
            .values
            .iter()
            .find(|v| !avoid.contains(&pbv_key(v)))
            .cloned()
            .or_else(|| round_cls.values.first().cloned())
            .unwrap_or_else(|| {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                <PackedBitVec as lean_types::derive::Inhabited>::default_value()
            });
        round.insert(
            root,
            RoundClass {
                else_q: Some(else_value),
                ..round_cls
            },
        );
    }
    round
}

/// `getInstSets`: the instantiation sets, analysed on the first MBQI round (with the hypotheses'
/// ground terms).
fn get_inst_sets(d: &mut CegarM<'_>) -> Res<InstSets> {
    if let Some(s) = super::basic::get_theory_state(d)
        .epr_state()
        .inst_sets()
        .get()
    {
        return Ok(s.clone());
    }
    let problem = epr_problem(d);
    let mut sets = crate::sym::bv_decide::epr::inst_sets::build(d.meta_m_mut(), &problem)?;
    let hyps = d.inner_mut().inner_mut().ctx().hypotheses().clone();
    for hyp in hyps.iter() {
        sets = crate::sym::bv_decide::epr::inst_sets::add_ground(sets, hyp.r#type());
    }
    crate::sym::bv_decide::epr::inst_sets::trace_analysis(d.meta_m_mut(), &sets)?;
    let s2 = sets.clone();
    super::basic::modify_theory_state(d, move |s| {
        let e = s
            .epr_state()
            .clone()
            .with_inst_sets(lean_types::Option::some(s2));
        s.with_epr_state(e)
    });
    Ok(sets)
}

/// `instantiateWithoutGuards hyp args`: `hyp` at sort elements, whose guards simplify to `True`
/// on their own: the body, proved from the guards' simplification proofs.
fn instantiate_without_guards(d: &mut CegarM<'_>, hyp: &QuantifiedFact, args: &[Expr]) -> Res<Hyp> {
    let (guards, body) = crate::sym::bv_decide::epr::basic::instantiate_parts(hyp, args);
    let proofs = super::basic::lift_pre_process_m(d, move |p| {
        crate::sym::bv_decide::normalize::rewrite::with_rewrite_rules(
            p,
            move |p, _, _, methods, config| {
                let mut proofs = Vec::with_capacity(guards.len());
                for guard in guards {
                    let guard = crate::sym::sym_m::share_common(
                        crate::sym::bv_decide::normalize::basic::sym(p),
                        guard,
                    )?;
                    let r = crate::sym::bv_decide::normalize::basic::simp_expr(
                    p,
                    lean_types::lean::meta::tactic::bv_decide::normalize::basic::SimpCacheId::Rewrite,
                    methods,
                    config,
                    guard.clone(),
                )?;
                    use lean_types::lean::meta::sym::simp::simp_m::ResultView;
                    match r.view() {
                        ResultView::Step { e_prime, proof, .. }
                            if crate::meta::expr_match::safe::is_const_of(e_prime, TRUE.get())
                                && matches!(e_prime.view(), ExprView::Const { us, .. } if us.iter().next().is_none()) =>
                        {
                            proofs.push(crate::data::vocab::expr::mk_app2(
                                Expr::r#const(OF_EQ_TRUE.get().clone(), lean_types::List::nil()),
                                guard,
                                proof.clone(),
                            ));
                        }
                        _ => {
                            return crate::meta::imports::throw_error_meta(
                                crate::core::rt::trace::MetaStack::meta_m_mut(p),
                                crate::core::rt::message::of_str(
                                    "Failed to simplify guard during instantiation, this is a bug.",
                                ),
                            );
                        }
                    }
                }
                Ok(proofs)
            },
        )
    })?;
    let ty = crate::sym::sym_m::share_common(sym_c(d), body)?;
    let all: Vec<Expr> = args.iter().cloned().chain(proofs).collect();
    let value =
        crate::data::vocab::expr::mk_app_n(hyp.hyp().value().clone(), &LArray::from_vec(all));
    Ok(Hyp::mk(
        Name::str(hyp.hyp().name().clone(), LString::new("inst")),
        ty,
        value,
        hyp.hyp().source().clone(),
    ))
}

/// `throwError m!"Squeezing EPR proofs has not been implemented yet."` closure for EPR proof stub.
fn squeeze_error_pap(_ty: Obj, msg: Obj) -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::MetaFamily>(
        0,
        move |m, _| {
            let msg = MessageData::from_obj(msg.clone());
            crate::meta::imports::throw_error_meta::<Obj>(m, msg)
                .map(lean_obj::Value::into_obj)
                .map_err(lean_obj::Value::into_obj)
        },
    )
}

/// `Cegar.checkEpr cex`: with `epr` on, the quantified facts checked against the model (MBQI)
/// and the instances it finds queued as new, already normalized, hypotheses; whether any was.
pub fn check_epr(d: &mut CegarM<'_>, cex: &CounterExample) -> Res<bool> {
    crate::core::rt::trace::with_trace_node(
        d,
        META_TACTIC_BV.get(),
        crate::core::rt::trace::bool_trace_result,
        |_, _| Ok(crate::core::rt::message::of_str("EPR MBQI")),
        |d| {
            let config = super::basic::get_tactic_context(d).config().clone();
            if !config.epr() {
                return Ok(false);
            }
            let inst_sets = if config.epr_projections() {
                let sets = get_inst_sets(d)?;
                crate::sym::bv_decide::epr::inst_sets::trace_sets(d.meta_m_mut(), &sets)?;
                sets
            } else {
                crate::sym::bv_decide::epr::inst_sets::empty_inst_sets()
            };
            let problem = epr_problem(d);
            let round = mk_round(&inst_sets, cex, &problem);
            let template = get_epr_template(d)?;
            let ctx = super::basic::get_tactic_context(d);
            let goal = d.ctx().goal().clone();
            let mut run = EprRun {
                sub: subsolver_new(&ctx, goal, template.reify_state().clone(), false),
                cex,
                inst_sets: &inst_sets,
                round: &round,
                instances: Vec::new(),
            };
            check_model(d, &mut run, &template)?;
            let instances = std::mem::take(&mut run.instances);
            drop(run);
            let mut sets = inst_sets.clone();
            let msg = crate::core::rt::message::of_str(
                "Squeezing EPR proofs has not been implemented yet.",
            );
            for (hyp, args) in &instances {
                let inst = instantiate_without_guards(d, hyp, args)?;
                let t = inst.r#type().clone();
                trace_epr(d, crate::m!("Instance: ", t))?;
                if config.epr_projections() {
                    sets = crate::sym::bv_decide::epr::inst_sets::add_ground(sets, inst.r#type());
                }
                let proof = squeeze_error_pap(Obj::boxed(0), msg.clone().into_obj()).into_obj();
                super::basic::push_new_hyp(d, CegarHyp::mk(inst, proof.clone(), proof, true));
            }
            if config.epr_projections() {
                super::basic::modify_theory_state(d, move |s| {
                    let e = s
                        .epr_state()
                        .clone()
                        .with_inst_sets(lean_types::Option::some(sets));
                    s.with_epr_state(e)
                });
            }
            Ok(!instances.is_empty())
        },
        true,
        "",
    )
}

/// `Cegar.checkEpr cex`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Cegar.checkEpr", boxed)]
pub fn entry_check_epr(d: &mut CegarM<'_>, cex: CounterExample) -> Res<bool> {
    check_epr(d, &cex)
}

/// The closed constants of the compiled module: `Std.Sat.AIG.empty` at `BVBit`, as
/// `EprM.checkQuant`'s `SubsolverT.check` specializes it.
pub mod lean_consts {
    lean_obj::import! {
        fn f_lean_mk_array(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "lean_mk_array";
    }
    use lean_obj::cst::{boxed, ctor, obj};
    use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit;

    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Internal.Sat.AIG.empty._at_._private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Subsolver.0.Lean.Meta.Tactic.BVDecide.Cegar.SubsolverT.liftBvSolverM._at_.Lean.Meta.Tactic.BVDecide.Cegar.SubsolverT.pushReified._at_._private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr.0.Lean.Meta.Tactic.BVDecide.Cegar.EprM.checkQuant.spec_1.spec_2.spec_3", module = "Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr")] pub c_l_std_sat_aig_empty_at_eprm_checkquant_spec_1 "Std.Internal.Sat.AIG.empty._at_._private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Subsolver.0.Lean.Meta.Tactic.BVDecide.Cegar.SubsolverT.liftBvSolverM._at_.Lean.Meta.Tactic.BVDecide.Cegar.SubsolverT.pushReified._at_._private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr.0.Lean.Meta.Tactic.BVDecide.Cegar.EprM.checkQuant.spec_1.spec_2.spec_3" = {
        lean_obj::Value::into_obj(slean_init::sat::lean_std::sat::aig::basic::aig_empty::<BVBit>())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Cegar.instInhabitedRoundSortInfo.default", module = "Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr")] pub c_l_lean_meta_tactic_bvdecide_cegar_instinhabitedroundsortinfo_default "Lean.Meta.Tactic.BVDecide.Cegar.instInhabitedRoundSortInfo.default" = {
        let x_1 = c_l_lean_meta_tactic_bvdecide_cegar_instinhabitedroundsortinfo_default_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_tactic_bvdecide_cegar_instinhabitedroundsortinfo_default_closed_0 "Lean.Meta.Tactic.BVDecide.Cegar.instInhabitedRoundSortInfo.default._closed_0" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_tactic_bvdecide_cegar_instinhabitedroundsortinfo_default_closed_1 "Lean.Meta.Tactic.BVDecide.Cegar.instInhabitedRoundSortInfo.default._closed_1" = {
        let x_1 = c_l_private_lean_meta_tactic_bvdecide_prover_cegar_epr_0_lean_meta_tactic_bvdecide_cegar_funmodel_funcompletion_closed_1();
        let x_2 = c_l_lean_meta_tactic_bvdecide_cegar_instinhabitedroundsortinfo_default_closed_0();
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_bvdecide_prover_cegar_epr_0_lean_meta_tactic_bvdecide_cegar_funmodel_funcompletion_closed_0 "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr.0.Lean.Meta.Tactic.BVDecide.Cegar.FunModel.funCompletion._closed_0" = {
        let x_1 = boxed(0);
        let x_2 = boxed(16);
        let x_3 = f_lean_mk_array(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_bvdecide_prover_cegar_epr_0_lean_meta_tactic_bvdecide_cegar_funmodel_funcompletion_closed_1 "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr.0.Lean.Meta.Tactic.BVDecide.Cegar.FunModel.funCompletion._closed_1" = {
        let x_1 = c_l_private_lean_meta_tactic_bvdecide_prover_cegar_epr_0_lean_meta_tactic_bvdecide_cegar_funmodel_funcompletion_closed_0();
        let x_2 = boxed(0);
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr.0.Lean.Meta.Tactic.BVDecide.Cegar.instInhabitedRoundSortInfo", module = "Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr")] pub c_l_private_lean_meta_tactic_bvdecide_prover_cegar_epr_0_lean_meta_tactic_bvdecide_cegar_instinhabitedroundsortinfo "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr.0.Lean.Meta.Tactic.BVDecide.Cegar.instInhabitedRoundSortInfo" = {
        let x_1 = c_l_lean_meta_tactic_bvdecide_cegar_instinhabitedroundsortinfo_default();
        x_1
    } }
}
