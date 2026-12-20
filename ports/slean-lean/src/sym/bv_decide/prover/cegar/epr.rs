//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/BVDecide/Prover/Cegar/Epr.lean` (Copyright
//! (c) 2026 Lean FRO, LLC, Apache 2.0): the EPR theory solver of the CEGAR loop, model based
//! quantifier instantiation (MBQI). The quantified facts are instantiated with constants and
//! reified once (the template); each round the model is substituted in at the reified level
//! (predicates and functions between sorts completed from the UF model, through Z3 style
//! projections onto the instantiation sets), a subsolver looks for a violating instance of each
//! quantifier among the introduced elements of its sorts, and the instances found (with the
//! elements they introduce) are queued as new hypotheses.

use std::collections::HashMap as RHashMap;

use crate::core::rt::trace::MetaStack;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::core::{Sigma, SigmaApi};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::lean::meta::tactic::bv_decide::epr::basic::{
    BvQuantifiedFact, BvQuantifiedFactApi, BvSortInfoApi, EprBvProblem, EprBvProblemApi,
    FunInfoApi, IntroducedElement, IntroducedElementApi, IntroducedElements, IntroducedElementsApi,
    QuantifiedFactApi, SortId,
};
use lean_types::lean::meta::tactic::bv_decide::epr::inst_sets::{
    InstClassApi, InstSets, InstSetsApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{Hyp, HypApi, HypSource};
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{
    CegarHyp, CegarHypApi, CounterExample, CounterExampleApi, EntryApi, EprStateApi, EprTemplate,
    EprTemplateApi, FunApp, FunAppApi, FunModel, FunModelApi, FunStateApi, PredAtom, PredAtomApi,
    Quant, QuantApi, TheoryStateApi,
};
use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
    ContextApi as ReifyContextApi, EprStateApi as ReifyEprStateApi, FunAtomApi,
    FunStateApi as ReifyFunStateApi, ReifiedBVExprApi, StateApi as ReifyStateApi,
    TheoryStateApi as ReifyTheoryStateApi,
};
use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContextApi;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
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
use crate::sym::bv_decide::epr::basic as epr_basic;

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
    META_TACTIC_BV_EPR = "Meta.Tactic.bv.epr",
    INST_CONST = "Std.Tactic.BVDecide.EPR.BitVec.instConst",
    EQ = "Eq",
    BOOL = "Bool",
    BOOL_TRUE = "Bool.true",
    BOOL_FALSE = "Bool.false",
    BOOL_NOT = "Bool.not",
    TRUE = "True",
    FALSE = "False",
}

fn idx(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |n| n as usize)
}

fn get_panic() {
    crate::sym::sym_m::lean_panic(
        "PANIC at Std.DHashMap.Internal.AssocList.get! Std.Data.DHashMap.Internal.AssocList.Basic:163:11: key is not present in hash table",
    );
}

fn default_pbv() -> PackedBitVec {
    <PackedBitVec as lean_types::derive::Inhabited>::default_value()
}

fn pbv_eq(a: &PackedBitVec, b: &PackedBitVec) -> bool {
    use lean_types::init::prelude::{BitVecApi as _, FinApi as _};
    a.w() == b.w() && a.bv().to_fin().val() == b.bv().to_fin().val()
}

/// The reified atom `⟨w, e⟩` of a sigma.
fn atom_parts(a: &Sigma<Nat, Obj>) -> (Nat, BVExpr) {
    (a.fst().clone(), BVExpr::cast_ref(a.snd()).clone())
}

/// `Projection`: the values of an instantiation set, the others mapped to `elseValue` (one of
/// them).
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
            "PANIC at _private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr.0.Lean.Meta.Tactic.BVDecide.Cegar.mkEqConst Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr:42:78: unreachable code has been reached",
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

/// `mkInputCheck proj? arg input`: `proj arg = input`.
fn mk_input_check(
    proj: Option<&Projection>,
    arg: &Sigma<Nat, Obj>,
    input: &PackedBitVec,
) -> BVLogicalExpr {
    let Some(proj) = proj else {
        return mk_eq_const(arg, input);
    };
    if proj.else_value.w() != input.w() {
        crate::sym::sym_m::lean_panic(
            "PANIC at _private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr.0.Lean.Meta.Tactic.BVDecide.Cegar.mkInputCheck Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr:60:6: unreachable code has been reached",
        );
        return bvc::logical_const_override(false);
    }
    let mem_inst_set = not(proj
        .values
        .iter()
        .fold(bvc::logical_const_override(true), |acc, v| {
            and(acc, not(mk_eq_const(arg, v)))
        }));
    let default_check = mk_eq_const(arg, input);
    let projected_check = bvc::logical_const_override(pbv_eq(&proj.else_value, input));
    // if arg ∈ instSet then arg == input else elseValue == input
    bvc::logical_ite_override(mem_inst_set, default_check, projected_check)
}

/// `mkInputsCheck proj args inputs`: `∀ i, inputs[i] = proj args[i]`.
fn mk_inputs_check(
    proj: &[Option<Projection>],
    args: &LArray<Sigma<Nat, Obj>>,
    inputs: &LArray<PackedBitVec>,
) -> BVLogicalExpr {
    let mut check = bvc::logical_const_override(true);
    for (i, arg) in args.iter().enumerate() {
        let input = inputs.get(i).cloned().unwrap_or_else(|| {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            default_pbv()
        });
        check = and(
            check,
            mk_input_check(proj.get(i).and_then(|p| p.as_ref()), arg, &input),
        );
    }
    check
}

/// The entries of `model.model[pattern]` (none for a predicate or function that only occurs below
/// quantifiers): each input and its output.
fn model_entries(model: &FunModel, pattern: &Expr) -> Vec<(LArray<PackedBitVec>, PackedBitVec)> {
    let ptr = lean_types::lean::meta::sym::expr_ptr::ExprPtr::mk(pattern.clone());
    match model.model().get(&ptr) {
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
    }
}

/// `FunModel.predCompletion model pred proj`: a total predicate consistent with the model, applied
/// to the predicate's arguments (projected onto their instantiation sets where `proj` has a
/// projection): the minority outputs listed, the majority output the default.
fn pred_completion(
    model: &FunModel,
    pred: &PredAtom,
    proj: &[Option<Projection>],
) -> BVLogicalExpr {
    use lean_types::init::prelude::{BitVecApi as _, FinApi as _};
    let entries = model_entries(model, pred.pattern());
    let (mut zero_count, mut one_count) = (0usize, 0usize);
    for (_, output) in &entries {
        let n = output.bv().to_fin().val();
        if n.is_zero() {
            zero_count += 1;
        } else if *n == Nat::small(1) {
            one_count += 1;
        }
    }
    let default_value = zero_count <= one_count;
    let mut completed = bvc::logical_const_override(false);
    for (input, output) in &entries {
        if (*output.bv().to_fin().val() == Nat::small(1)) == default_value {
            continue;
        }
        completed = or(completed, mk_inputs_check(proj, pred.args(), input));
    }
    if default_value {
        not(completed)
    } else {
        completed
    }
}

/// `FunModel.funCompletion model func proj default`: the application specified equal to a total
/// function consistent with the model (its arguments projected where `proj` has a projection): the
/// most frequent output (`default` when there is none) as the else value, the other recorded
/// outputs by their inputs.
fn fun_completion(
    model: &FunModel,
    func: &FunApp,
    proj: &[Option<Projection>],
    default: &PackedBitVec,
) -> BVLogicalExpr {
    let entries = model_entries(model, func.pattern());
    let mut counts: HashMap<PackedBitVec, Nat> = HashMap::empty();
    for (_, output) in &entries {
        let n = counts.get(output).cloned().unwrap_or_else(|| Nat::small(0));
        counts = counts.insert(
            output.clone(),
            lean_obj::lean_h::nat_add(&n, &Nat::small(1)),
        );
    }
    let (else_value, _) = counts.fold(
        (default.clone(), Nat::small(0)),
        |(best, best_count), value, count| {
            if *count > best_count {
                (value.clone(), count.clone())
            } else {
                (best, best_count)
            }
        },
    );
    let mut completion = mk_eq_const(func.atom(), &else_value);
    for (inputs, output) in &entries {
        if pbv_eq(output, &else_value) {
            continue;
        }
        completion = bvc::logical_ite_override(
            mk_inputs_check(proj, func.args(), inputs),
            mk_eq_const(func.atom(), output),
            completion,
        );
    }
    completion
}

/// The values of `terms` under `eval` without duplicates, and each value's first term
/// (`invertTerms`).
type Inverse = HashMap<PackedBitVec, Expr>;

fn invert_terms(
    terms: &[Expr],
    eval: impl Fn(&Expr) -> PackedBitVec,
) -> (Vec<PackedBitVec>, Inverse) {
    let mut values = Vec::new();
    let mut inv: Inverse = HashMap::empty();
    for term in terms {
        let value = eval(term);
        if !inv.contains(&value) {
            values.push(value.clone());
            inv = inv.insert(value, term.clone());
        }
    }
    (values, inv)
}

/// `RoundSortInfo`: the values of a sort's introduced elements in this model, without duplicates,
/// and each value's first element's encoding.
struct RoundSortInfo {
    values: Vec<PackedBitVec>,
    inv: Inverse,
}

/// `RoundInstSetInfo`: the values of a (restricted) class's instantiation set in this model, each
/// value's first term, and the projection's else value.
#[derive(Clone)]
struct RoundInstSetInfo {
    values: Vec<PackedBitVec>,
    inv: Inverse,
    else_q: Option<PackedBitVec>,
}

type Round = RHashMap<usize, RoundInstSetInfo>;
type RoundSorts = RHashMap<u64, RoundSortInfo>;

fn sort_key(s: &SortId) -> u64 {
    use lean_types::lean::meta::tactic::bv_decide::epr::basic::SortIdApi;
    s.idx().to_u64().unwrap_or(u64::MAX)
}

/// `sorts[sort]!`.
fn round_sort<'a>(sorts: &'a RoundSorts, sort: &SortId) -> Option<&'a RoundSortInfo> {
    let r = sorts.get(&sort_key(sort));
    if r.is_none() {
        get_panic();
    }
    r
}

/// `Projection.of? instSets round f idx`: the projection of argument `idx` of the EPR predicate
/// or function `f` in this round.
fn projection_of(inst_sets: &InstSets, round: &Round, f: &Expr, i: usize) -> Option<Projection> {
    let root = inst_sets
        .pos_root()
        .get(&Prod::new(f.clone(), Nat::from_u64(i as u64)))?;
    let cls = round.get(&idx(root))?;
    Some(Projection {
        values: cls.values.clone(),
        else_value: cls.else_q.clone()?,
    })
}

/// The EPR problem of the reification state (`getThe BVDecide.State`).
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

fn cex_get(cex: &CounterExample, e: &Expr) -> PackedBitVec {
    match cex.expr_cex().get(e) {
        Some(v) => v.clone(),
        None => {
            get_panic();
            default_pbv()
        }
    }
}

/// `mkInstConsts hyp`: a constant per bound variable, `instConst w sort varIdx` (shared by the
/// quantifiers that bind the same sort at the same position).
fn mk_inst_consts(d: &mut CegarM<'_>, hyp: &BvQuantifiedFact) -> Res<Vec<Expr>> {
    use lean_types::lean::meta::tactic::bv_decide::epr::basic::{BvUniverseApi, SortIdApi};
    let problem = epr_problem(d);
    let hyp = hyp.to_quantified_fact();
    let mut consts = Vec::with_capacity(hyp.bound_sorts().len());
    for (var_idx, sort) in hyp.bound_sorts().iter().enumerate() {
        let info = epr_basic::get_bang(problem.sort_info(), sort, || {
            <lean_types::lean::meta::tactic::bv_decide::epr::basic::BvSortInfo as lean_types::derive::Inhabited>::default_value()
        });
        let c = crate::data::vocab::expr::mk_app3(
            Expr::r#const(INST_CONST.get().clone(), lean_types::List::nil()),
            crate::data::vocab::expr::mk_nat_lit(info.to_bv_universe().width().clone()),
            crate::data::vocab::expr::mk_nat_lit(sort.idx().clone()),
            crate::data::vocab::expr::mk_nat_lit(Nat::from_u64(var_idx as u64)),
        );
        consts.push(crate::sym::sym_m::share(sym_c(d), c)?);
    }
    Ok(consts)
}

/// `mkAssumption type`: a sorried hypothesis of the shared `type`.
fn mk_assumption(s: &mut lean_types::monad::SymM<'_>, ty: Expr) -> Res<Hyp> {
    let ty = crate::sym::sym_m::share_common(s, ty)?;
    let value = crate::meta::sorry::mk_sorry(s.inner_mut(), ty.clone(), true)?;
    Ok(Hyp::mk(Name::anonymous(), ty, value, HypSource::epr()))
}

/// `EprTemplate.reifyArgs args mask`: the arguments the mask keeps, reified.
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
/// by atom number (their patterns are the keys of the same predicates in the main problem's
/// `FunModel`).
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

/// `EprTemplate.collectFunApps funInfo body`: the applications of EPR function encodings in the
/// reified `body`, from the UF atoms registered while reifying it (their patterns are the keys
/// of the same functions in the main problem's `FunModel`).
fn collect_fun_apps(
    r: &mut ReifyM<'_>,
    fun_info: &HashMap<Expr, lean_types::lean::meta::tactic::bv_decide::epr::basic::FunInfo>,
    body: &Expr,
) -> Res<Vec<FunApp>> {
    let mut occurring: HashSet<Expr> = HashSet::empty();
    let r0: Result<(), std::convert::Infallible> =
        crate::data::util::for_each_expr_where::for_each_where(
            body,
            |e| crate::sym::bv_decide::epr::inst_sets::to_bv_fun_app_q(e).is_some(),
            |e| {
                occurring = std::mem::replace(&mut occurring, HashSet::empty()).insert(e.clone());
                Ok(())
            },
            false,
        );
    let Ok(()) = r0;
    if occurring.is_empty() {
        return Ok(Vec::new());
    }
    let fs = r.with_state(|s| s.theory_state().fun_state().clone());
    let mut fun_apps = Vec::new();
    for ((fun_atom, mask), pattern) in fs
        .atoms()
        .iter()
        .zip(fs.masks().iter())
        .zip(fs.patterns().iter())
    {
        let expr = fun_atom.fun_expr().clone();
        if !occurring.contains(&expr) {
            continue;
        }
        let Some((f, _)) = crate::sym::bv_decide::epr::inst_sets::to_bv_fun_app_q(&expr) else {
            continue;
        };
        let Some(info) = fun_info.get(&f).cloned() else {
            let msg = crate::m!("Unknown EPR function ", f, ", this is a bug.");
            return crate::meta::imports::throw_error_meta(r.meta_m_mut(), msg);
        };
        // Lemmas should've already been collected in the reified body
        let args = crate::data::vocab::expr::get_app_args(expr.clone());
        let expr2 = expr.clone();
        let (reified, _) = crate::sym::bv_decide::reflect::basic::lemma_m_run(
            r,
            crate::sym::bv_decide::prover::basic::empty_lemma_state(),
            |l| {
                let Some(atom) = crate::sym::bv_decide::reflect::reify::bv_expr_of(l, &expr2)?
                else {
                    return Ok(None);
                };
                let Some(args) = reify_args(l, &args, mask)? else {
                    return Ok(None);
                };
                Ok(Some((
                    Sigma::mk(atom.width().clone(), atom.bv_expr().clone().into_obj()),
                    args,
                )))
            },
        )?;
        let Some((atom, args)) = reified else {
            let msg = crate::m!("Failed to reify EPR function application ", expr);
            return crate::meta::imports::throw_error_meta(r.meta_m_mut(), msg);
        };
        fun_apps.push(FunApp::mk(
            expr,
            f,
            atom,
            pattern.clone(),
            LArray::from_vec(args),
            info.result_sort().clone(),
        ));
    }
    Ok(fun_apps)
}

/// `EprTemplate.build.negate body`: the negation of an instantiated body (`False`, `True`, or
/// `lhs = true` over `Bool`).
fn negate(body: &Expr) -> Expr {
    use crate::meta::expr_match::safe::is_const_of;
    if is_const_of(body, FALSE.get()) {
        return Expr::r#const(TRUE.get().clone(), lean_types::List::nil());
    }
    if is_const_of(body, TRUE.get()) {
        return Expr::r#const(BOOL_FALSE.get().clone(), lean_types::List::nil());
    }
    let eq = crate::meta::expr_match::safe::app_args(body, EQ.get(), 3)
        .map(|a| (a[0].clone(), a[1].clone(), a[2].clone()));
    let is_plain = |e: &Expr, n: &Name| matches!(e.view(), ExprView::Const { decl_name, us } if decl_name == n && us.iter().next().is_none());
    match eq {
        Some((ty, lhs, rhs)) if is_plain(&ty, BOOL.get()) && is_plain(&rhs, BOOL_TRUE.get()) => {
            crate::data::vocab::expr::mk_app3(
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
            )
        }
        _ => {
            crate::sym::sym_m::lean_panic(
                "PANIC at _private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr.0.Lean.Meta.Tactic.BVDecide.Cegar.EprTemplate.build.negate Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr:323:87: unreachable code has been reached",
            );
            epr_basic::default_expr()
        }
    }
}

/// `EprTemplate.build`: each quantified fact instantiated with its instantiation constants, the
/// bounds of the constants by the size of their sorts and its negated body reified once (with
/// the applications of EPR functions in it), in a subsolver tracking UF atoms.
fn build_template(d: &mut CegarM<'_>) -> Res<EprTemplate> {
    use lean_types::lean::meta::tactic::bv_decide::epr::basic::BvSortInfo;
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
                let inst_consts = mk_inst_consts(d, fact)?;
                let body = epr_basic::instantiate_body(fact, &inst_consts);
                let mut hyps = Vec::with_capacity(inst_consts.len() + 1);
                let mut guards = Vec::with_capacity(inst_consts.len());
                for (sort, c) in fact
                    .to_quantified_fact()
                    .bound_sorts()
                    .iter()
                    .zip(inst_consts.iter())
                {
                    let info = epr_basic::get_bang(problem.sort_info(), sort, || {
                        <BvSortInfo as lean_types::derive::Inhabited>::default_value()
                    });
                    guards.push(epr_basic::mk_guard(info.to_bv_universe(), c));
                }
                let negated_body = negate(&body);
                for g in guards
                    .into_iter()
                    .chain(std::iter::once(negated_body.clone()))
                {
                    hyps.push(mk_assumption(sym_c(d), g)?);
                }
                let exprs = sub.reify_normalized(grind(d), &hyps)?;
                let consts = inst_consts.clone();
                let inst_const_atoms = sub.lift_reify_m(grind(d), move |r| {
                    let (atoms, _) = crate::sym::bv_decide::reflect::basic::lemma_m_run(
                        r,
                        crate::sym::bv_decide::prover::basic::empty_lemma_state(),
                        move |l| {
                            let mut out = Vec::with_capacity(consts.len());
                            for c in &consts {
                                let Some(r) =
                                    crate::sym::bv_decide::reflect::reify::bv_expr_of(l, c)?
                                else {
                                    let msg =
                                        crate::m!("Failed to reify MBQI constant ", c.clone());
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
                let fun_info = problem.fun_info().clone();
                let fun_apps = sub.lift_reify_m(grind(d), move |r| {
                    collect_fun_apps(r, &fun_info, &negated_body)
                })?;
                quants.push(Quant::mk(
                    fact.clone(),
                    LArray::from_vec(inst_consts),
                    LArray::from_vec(inst_const_atoms),
                    LArray::from_vec(exprs),
                    LArray::from_vec(fun_apps),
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

/// `EprTemplate.Substitution` as an `AtomSubstitution`: the model's values for the bit vector
/// atoms, the completions of the predicates the model has no value for.
struct Substitution<'a> {
    template: &'a EprTemplate,
    cex: &'a CounterExample,
    fun_model: &'a FunModel,
    inst_sets: &'a InstSets,
    round: &'a Round,
}

impl Substitution<'_> {
    /// `proj f idx`.
    fn proj(&self, f: &Expr, i: usize) -> Option<Projection> {
        projection_of(self.inst_sets, self.round, f, i)
    }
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
        // The completion only when this model has no value for this application already.
        if self.cex.expr_cex().contains(&expr) {
            return None;
        }
        let pred = atom.pred_q().get().cloned();
        let projs: Vec<Option<Projection>> = (0..atom.args().len())
            .map(|k| pred.as_ref().and_then(|p| self.proj(p, k)))
            .collect();
        Some(pred_completion(self.fun_model, &atom, &projs))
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

/// `getIntroduced`: the elements of each sort introduced into the problem so far.
fn get_introduced(d: &mut CegarM<'_>) -> HashMap<SortId, IntroducedElements> {
    super::basic::get_theory_state(d)
        .epr_state()
        .introduced()
        .clone()
}

/// `getInstSets`: the instantiation sets (none without `eprProjections`), analysed on the first
/// MBQI round with the hypotheses' ground terms.
fn get_inst_sets(d: &mut CegarM<'_>) -> Res<InstSets> {
    if !super::basic::get_tactic_context(d)
        .config()
        .epr_projections()
    {
        return Ok(crate::sym::bv_decide::epr::inst_sets::empty_inst_sets());
    }
    if let Some(s) = super::basic::get_theory_state(d)
        .epr_state()
        .inst_sets()
        .get()
    {
        return Ok(s.clone());
    }
    // `initializeInstSets`
    let problem = epr_problem(d);
    let introduced = get_introduced(d);
    let mut sets =
        crate::sym::bv_decide::epr::inst_sets::build(d.meta_m_mut(), &problem, &introduced)?;
    let hyps = d.inner_mut().inner_mut().ctx().hypotheses().clone();
    for hyp in hyps.iter() {
        sets = crate::sym::bv_decide::epr::inst_sets::add_ground(sets, &introduced, hyp.r#type())?;
    }
    let display = |s: &SortId, e: &Expr| epr_basic::display_introduced(&introduced, s, e);
    crate::sym::bv_decide::epr::inst_sets::trace_analysis(d.meta_m_mut(), &sets, &display)?;
    set_inst_sets(d, sets.clone());
    Ok(sets)
}

/// `setInstSets instSets`.
fn set_inst_sets(d: &mut CegarM<'_>, sets: InstSets) {
    super::basic::modify_theory_state(d, move |s| {
        let e = s
            .epr_state()
            .clone()
            .with_inst_sets(lean_types::Option::some(sets));
        s.with_epr_state(e)
    });
}

/// `takeInstSets`.
fn take_inst_sets(d: &mut CegarM<'_>) -> Res<InstSets> {
    let sets = get_inst_sets(d)?;
    super::basic::modify_theory_state(d, move |s| {
        let e = s
            .epr_state()
            .clone()
            .with_inst_sets(lean_types::Option::none());
        s.with_epr_state(e)
    });
    Ok(sets)
}

/// `addGroundToInstSets e`: `e`'s ground terms added to the instantiation sets.
fn add_ground_to_inst_sets(d: &mut CegarM<'_>, e: &Expr) -> Res<()> {
    if !super::basic::get_tactic_context(d)
        .config()
        .epr_projections()
    {
        return Ok(());
    }
    let sets = take_inst_sets(d)?;
    let introduced = get_introduced(d);
    let sets = crate::sym::bv_decide::epr::inst_sets::add_ground(sets, &introduced, e)?;
    set_inst_sets(d, sets);
    Ok(())
}

/// `EprM`'s context and state: the model being validated, the round's instantiation sets and sort
/// values, the restrictions of the instantiation constants, and the instances found.
struct EprRun<'a> {
    sub: Subsolver,
    cex: &'a CounterExample,
    round: &'a Round,
    sorts: &'a RoundSorts,
    inst_const_restrictions: &'a HashMap<Expr, BVLogicalExpr>,
    instances: Vec<(BvQuantifiedFact, Vec<Expr>)>,
}

fn trace_epr(d: &mut CegarM<'_>, msg: MessageData) -> Res<()> {
    crate::core::rt::trace::trace(d, META_TACTIC_BV_EPR.get(), move || msg)
}

/// `EprM.recordCounterInst hyp quantCex instConsts invs`: the instance of `hyp` at the values
/// `quantCex` gives its constants: the instantiation set's term with that value, else the first
/// introduced element of the sort that has it.
fn record_counter_inst(
    d: &mut CegarM<'_>,
    run: &mut EprRun<'_>,
    hyp: &BvQuantifiedFact,
    quant_cex: &CounterExample,
    inst_consts: &LArray<Expr>,
    invs: &[Option<Inverse>],
) -> Res<()> {
    let introduced = get_introduced(d);
    let bound = hyp.to_quantified_fact().bound_sorts().clone();
    let mut assignment = Vec::new();
    for ((c, sort), inv) in inst_consts.iter().zip(bound.iter()).zip(invs.iter()) {
        let val = cex_get(quant_cex, c);
        if let Some(term) = inv.as_ref().and_then(|m| m.get(&val)) {
            assignment.push(term.clone());
        } else if let Some(term) = round_sort(run.sorts, sort).and_then(|r| r.inv.get(&val)) {
            assignment.push(term.clone());
        } else {
            let s = slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::bit_vec_to_string(val.w(), val.bv());
            let msg = crate::m!(
                "Failed to recover sort value for ",
                crate::core::rt::message::of_text(&s),
                ", this is a bug."
            );
            return crate::meta::imports::throw_error_meta(d.meta_m_mut(), msg);
        }
    }
    let display: Vec<MessageData> = assignment
        .iter()
        .zip(bound.iter())
        .map(|(term, sort)| {
            epr_basic::display_introduced(&introduced, sort, term).to_message_data()
        })
        .collect();
    let header = crate::m!(
        "New instance with: ",
        crate::core::rt::message::of_list(lean_types::List::from_vec(display))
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
        default_pbv()
    });
    values
        .iter()
        .skip(1)
        .fold(mk_eq_const(atom, &first), |disj, v| {
            or(disj, mk_eq_const(atom, v))
        })
}

/// `EprM.checkQuant quantIdx quant exprs`: whether the model violates the quantifier (its
/// constants restricted to the values of their sorts' introduced elements, its reified bounds
/// and negated body with the model substituted in, satisfiable); a violation's instance is first
/// looked for within the instantiation sets.
fn check_quant(
    d: &mut CegarM<'_>,
    run: &mut EprRun<'_>,
    quant_idx: usize,
    quant: &Quant,
    exprs: &[BVLogicalExpr],
) -> Res<()> {
    let hyp = quant.fact().clone();
    let t = hyp.to_quantified_fact().hyp().r#type().clone();
    crate::core::rt::trace::with_trace_node(
        d,
        META_TACTIC_BV_EPR.get(),
        crate::core::rt::trace::default_trace_result,
        move |_, _| Ok(crate::m!("MBQI check for ", t)),
        |d| {
            let inst_sets = get_inst_sets(d)?;
            // A variable without an entry in the round is unrestricted; without `eprProjections`
            // there are no classes.
            let classes: Vec<Option<RoundInstSetInfo>> = match inst_sets.var_roots().get(quant_idx)
            {
                Some(roots) => roots
                    .iter()
                    .map(|r| run.round.get(&idx(r)).cloned())
                    .collect(),
                None => hyp
                    .to_quantified_fact()
                    .bound_sorts()
                    .iter()
                    .map(|_| None)
                    .collect(),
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
                    // The constants restricted to the values their sorts have in this round.
                    let restrictions: Vec<BVLogicalExpr> = quant
                        .inst_consts()
                        .iter()
                        .map(|c| match run.inst_const_restrictions.get(c) {
                            Some(r) => r.clone(),
                            None => {
                                get_panic();
                                bvc::logical_const_override(false)
                            }
                        })
                        .collect();
                    run.sub.push_reified(grind(d), &restrictions)?;
                    // The quantifier itself, with the bounds of the constants by the size of
                    // their sorts (measured to help in addition to the restrictions).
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
                            let invs: Vec<Option<Inverse>> = classes
                                .iter()
                                .map(|c| c.as_ref().map(|c| c.inv.clone()))
                                .collect();
                            // `inInstSets`: no restricted check when the violation is inside the
                            // instantiation sets already.
                            let in_sets =
                                quant
                                    .inst_consts()
                                    .iter()
                                    .zip(classes.iter())
                                    .all(|(c, cls)| match cls {
                                        Some(cls) => cls.inv.contains(&cex_get(&quant_cex, c)),
                                        None => true,
                                    });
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
                                let mut inst_set_restrictions = Vec::new();
                                for (atom, cls) in
                                    quant.inst_const_atoms().iter().zip(classes.iter())
                                {
                                    let Some(cls) = cls else { continue };
                                    inst_set_restrictions.push(mk_restriction(atom, &cls.values));
                                }
                                run.sub.push_reified(grind(d), &inst_set_restrictions)?;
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

/// `checkModel template`: the model substituted into every quantifier's reified expressions
/// (with, for each application of an EPR function the model has no value for, the constraint
/// that specifies it by the function's completion), each quantifier checked.
fn check_model(d: &mut CegarM<'_>, run: &mut EprRun<'_>, template: &EprTemplate) -> Res<()> {
    let fun_model = super::basic::get_theory_state(d)
        .fun_state()
        .current_model()
        .clone();
    let inst_sets = get_inst_sets(d)?;
    let quant_exprs: Vec<Vec<BVLogicalExpr>> = {
        let subst = Substitution {
            template,
            cex: run.cex,
            fun_model: &fun_model,
            inst_sets: &inst_sets,
            round: run.round,
        };
        template
            .quants()
            .iter()
            .map(|quant| {
                let mut exprs: Vec<BVLogicalExpr> = quant.exprs().iter().cloned().collect();
                for app in quant.fun_apps().iter() {
                    // Applications with a value in this model are substituted directly.
                    if run.cex.expr_cex().contains(app.expr()) {
                        continue;
                    }
                    // Unlike the predicates' completions the functions' are pushed as
                    // constraints: the reified language has no mutual recursion between its
                    // `Bool` and `BitVec` fragments.
                    let projs: Vec<Option<Projection>> = (0..app.args().len())
                        .map(|k| subst.proj(app.r#fn(), k))
                        .collect();
                    let default = round_sort(run.sorts, app.sort())
                        .and_then(|r| r.values.first().cloned())
                        .unwrap_or_else(|| {
                            crate::sym::sym_m::lean_panic("Error: index out of bounds");
                            default_pbv()
                        });
                    exprs.push(fun_completion(&fun_model, &app, &projs, &default));
                }
                exprs
            })
            .collect()
    };
    let all: Vec<BVLogicalExpr> = quant_exprs.iter().flatten().cloned().collect();
    let exprs = {
        let subst = Substitution {
            template,
            cex: run.cex,
            fun_model: &fun_model,
            inst_sets: &inst_sets,
            round: run.round,
        };
        slean_init::sat::lean_std::tactic::bv_decide::bitblast::substitute::bv_logical_expr_substitute_all(&subst, &all)
    };
    let mut offset = 0;
    for (i, quant) in template.quants().iter().enumerate() {
        let next = offset + quant_exprs[i].len();
        check_quant(d, run, i, quant, &exprs[offset..next])?;
        offset = next;
    }
    Ok(())
}

/// `mkRoundInstSets instSets cex introduced sorts`: the model dependent instantiation sets (an
/// empty set holds the first introduced element of its sort, as in Z3; a set that covers its
/// sort's values needs no projection) and the projections' else values: a value of the class,
/// if possible none of its exceptions' or avoided classes' else values, in the order of the
/// classes.
fn mk_round_inst_sets(
    inst_sets: &InstSets,
    cex: &CounterExample,
    introduced: &HashMap<SortId, IntroducedElements>,
    sorts: &RoundSorts,
) -> Round {
    let eval = |e: &Expr| cex_get(cex, e);
    let mut round: Round = RHashMap::new();
    for (root, cls) in epr_basic::entries(inst_sets.classes()) {
        if cls.full() {
            continue;
        }
        let terms: Vec<Expr> = if cls.terms().is_empty() {
            let first = epr_basic::get_bang(introduced, cls.sort(), epr_basic::introduced_empty)
                .elems()
                .get(0)
                .map(|e| e.bv().clone())
                .unwrap_or_else(|| {
                    crate::sym::sym_m::lean_panic("Error: index out of bounds");
                    epr_basic::default_expr()
                });
            vec![first]
        } else {
            cls.terms().iter().cloned().collect()
        };
        let (values, inv) = invert_terms(&terms, eval);
        // An instantiation set that covers the whole sort: the projections and restrictions are
        // the identity.
        let covers =
            round_sort(sorts, cls.sort()).is_some_and(|r| r.values.iter().all(|v| inv.contains(v)));
        if covers {
            continue;
        }
        round.insert(
            idx(&root),
            RoundInstSetInfo {
                values,
                inv,
                else_q: None,
            },
        );
    }
    let mut proj_roots: Vec<usize> = inst_sets.pos_root().fold(Vec::new(), |mut v, _, r| {
        if !v.contains(&idx(r)) {
            v.push(idx(r));
        }
        v
    });
    crate::sym::bv_decide::normalize::rewrite::qsort(&mut proj_roots, &|a, b| a < b);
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
        let mut avoid: HashSet<PackedBitVec> = HashSet::empty();
        for exception in cls.exceptions().fold(Vec::new(), |mut v, e| {
            v.push(e.clone());
            v
        }) {
            avoid = avoid.insert(eval(&exception));
        }
        for other in cls.avoid().fold(Vec::new(), |mut v, o| {
            v.push(o.clone());
            v
        }) {
            if let Some(value) = round.get(&idx(&other)).and_then(|c| c.else_q.clone()) {
                avoid = avoid.insert(value);
            }
        }
        let else_value = round_cls
            .values
            .iter()
            .find(|v| !avoid.contains(v))
            .cloned()
            .or_else(|| round_cls.values.first().cloned())
            .unwrap_or_else(|| {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                default_pbv()
            });
        round.insert(
            root,
            RoundInstSetInfo {
                else_q: Some(else_value),
                ..round_cls
            },
        );
    }
    round
}

/// `mkRoundSorts cex introduced`: the values of each sort's introduced elements in this model.
fn mk_round_sorts(
    cex: &CounterExample,
    introduced: &HashMap<SortId, IntroducedElements>,
) -> RoundSorts {
    let mut sorts = RHashMap::new();
    for (sort, elems) in epr_basic::entries(introduced) {
        let bvs: Vec<Expr> = elems.elems().iter().map(|e| e.bv().clone()).collect();
        let (values, inv) = invert_terms(&bvs, |e| cex_get(cex, e));
        sorts.insert(sort_key(&sort), RoundSortInfo { values, inv });
    }
    sorts
}

/// `mkInstConstRestrictions template sorts`: each instantiation constant restricted to the values
/// of the introduced elements of its sort.
fn mk_inst_const_restrictions(
    template: &EprTemplate,
    sorts: &RoundSorts,
) -> HashMap<Expr, BVLogicalExpr> {
    let mut restrictions: HashMap<Expr, BVLogicalExpr> = HashMap::empty();
    for quant in template.quants().iter() {
        for ((c, atom), sort) in quant
            .inst_consts()
            .iter()
            .zip(quant.inst_const_atoms().iter())
            .zip(quant.fact().to_quantified_fact().bound_sorts().iter())
        {
            if restrictions.contains(c) {
                continue;
            }
            let values: Vec<PackedBitVec> = round_sort(sorts, sort)
                .map(|r| r.values.clone())
                .unwrap_or_default();
            restrictions = restrictions.insert(c.clone(), mk_restriction(atom, &values));
        }
    }
    restrictions
}

/// `instantiate hyp args`: `hyp` at the introduced elements `args` (their encodings, then their
/// `InImage` proofs).
fn instantiate(d: &mut CegarM<'_>, hyp: &BvQuantifiedFact, args: &[IntroducedElement]) -> Res<Hyp> {
    let bvs: Vec<Expr> = args.iter().map(|a| a.bv().clone()).collect();
    let mut values = bvs.clone();
    values.extend(args.iter().map(|a| a.image_proof().clone()));
    let h = hyp.to_quantified_fact().hyp();
    let ty = crate::sym::sym_m::share_common(sym_c(d), epr_basic::instantiate_body(hyp, &bvs))?;
    let name = slean_init::core_data::init::prelude::name_append(
        h.name().clone(),
        Name::str(Name::anonymous(), LString::new("inst")),
    );
    let value = crate::data::vocab::expr::mk_app_n(h.value().clone(), &LArray::from_vec(values));
    Ok(Hyp::mk(name, ty, value, h.source().clone()))
}

/// `introduceElements hyp args`: the elements the instance of `hyp` with `args` introduces,
/// introduced into the problem unless they were before; the bounds of the new ones by the size of
/// their sorts.
fn introduce_elements(
    d: &mut CegarM<'_>,
    hyp: &BvQuantifiedFact,
    args: &[IntroducedElement],
) -> Res<Vec<Hyp>> {
    use lean_types::lean::meta::tactic::bv_decide::epr::basic::{
        BvSortInfo, IntroductionTemplateApi,
    };
    if hyp.introduction_templates().is_empty() {
        return Ok(Vec::new());
    }
    let problem = epr_problem(d);
    let mut bounds = Vec::new();
    for template in hyp.introduction_templates().iter() {
        let elem = epr_basic::template_instantiate(sym_c(d), template, args)?;
        if epr_basic::is_introduced(&get_introduced(d), template.sort(), elem.bv()) {
            continue;
        }
        let display = elem.display().clone();
        trace_epr(d, crate::m!("New element: ", display))?;
        let sort = template.sort().clone();
        let new_elem = elem.clone();
        super::basic::modify_theory_state(d, move |s| {
            let introduced = s.epr_state().introduced().clone();
            // `introduced.modify sort (·.insert elem)`
            let introduced = match introduced.get(&sort).cloned() {
                Some(elems) => {
                    introduced.insert(sort, epr_basic::introduced_insert(elems, new_elem))
                }
                None => introduced,
            };
            let e = s.epr_state().clone().with_introduced(introduced);
            s.with_epr_state(e)
        });
        let info = epr_basic::get_bang(problem.sort_info(), template.sort(), || {
            <BvSortInfo as lean_types::derive::Inhabited>::default_value()
        });
        let u = info.to_bv_universe();
        let ty = crate::sym::sym_m::share_common(sym_c(d), epr_basic::mk_guard(u, elem.bv()))?;
        bounds.push(Hyp::mk(
            Name::anonymous(),
            ty,
            epr_basic::mk_guard_proof(u, elem.bv(), elem.image_proof()),
            HypSource::epr(),
        ));
    }
    Ok(bounds)
}

/// `throwError m!"Squeezing EPR proofs has not been implemented yet."` closure for EPR proof stub.
fn squeeze_error_pap(msg: Obj) -> lean_obj::closure::Closure {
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

/// `Cegar.checkEpr cex`: with `epr` on (which requires `uf`), the quantified facts checked
/// against the model (MBQI); the instances found queued as new, already normalized, hypotheses,
/// after the bounds of the elements they introduce; whether any was.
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
            if !config.uf() {
                return crate::meta::imports::throw_error_meta(
                    d.meta_m_mut(),
                    crate::core::rt::message::of_str(
                        "bv_decide's EPR support also requires enabling its UF support.",
                    ),
                );
            }
            let introduced = get_introduced(d);
            let inst_sets = get_inst_sets(d)?;
            if config.epr_projections() {
                let display =
                    |s: &SortId, e: &Expr| epr_basic::display_introduced(&introduced, s, e);
                crate::sym::bv_decide::epr::inst_sets::trace_sets(
                    d.meta_m_mut(),
                    &inst_sets,
                    &display,
                )?;
            }
            let sorts = mk_round_sorts(cex, &introduced);
            let round = mk_round_inst_sets(&inst_sets, cex, &introduced, &sorts);
            let template = get_epr_template(d)?;
            let inst_const_restrictions = mk_inst_const_restrictions(&template, &sorts);
            let ctx = super::basic::get_tactic_context(d);
            let goal = d.ctx().goal().clone();
            let mut run = EprRun {
                sub: subsolver_new(&ctx, goal, template.reify_state().clone(), false),
                cex,
                round: &round,
                sorts: &sorts,
                inst_const_restrictions: &inst_const_restrictions,
                instances: Vec::new(),
            };
            check_model(d, &mut run, &template)?;
            let instances = std::mem::take(&mut run.instances);
            drop(run);
            let msg = crate::core::rt::message::of_str(
                "Squeezing EPR proofs has not been implemented yet.",
            );
            let push_hyp = |d: &mut CegarM<'_>, hyp: Hyp| {
                let proof = squeeze_error_pap(msg.clone().into_obj()).into_obj();
                super::basic::push_new_hyp(d, CegarHyp::mk(hyp, proof.clone(), proof, true));
            };
            for (hyp, args) in &instances {
                let bound = hyp.to_quantified_fact().bound_sorts().clone();
                let mut elems = Vec::with_capacity(args.len());
                for (arg, sort) in args.iter().zip(bound.iter()) {
                    let introduced = get_introduced(d);
                    let found = epr_basic::get_bang(&introduced, sort, epr_basic::introduced_empty);
                    let Some(elem) = epr_basic::introduced_get(&found, arg) else {
                        let msg = crate::m!(
                            "Failed to find the introduced element ",
                            arg.clone(),
                            ", this is a bug."
                        );
                        return crate::meta::imports::throw_error_meta(d.meta_m_mut(), msg);
                    };
                    elems.push(elem);
                }
                for bound in introduce_elements(d, hyp, &elems)? {
                    push_hyp(d, bound);
                }
                let inst = instantiate(d, hyp, &elems)?;
                let t = inst.r#type().clone();
                trace_epr(d, crate::m!("Instance: ", t.clone()))?;
                add_ground_to_inst_sets(d, &t)?;
                push_hyp(d, inst);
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
