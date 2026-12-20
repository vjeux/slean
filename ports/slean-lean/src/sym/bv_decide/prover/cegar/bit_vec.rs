//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Cegar/BitVec.lean` (Copyright (c)
//! 2026 Lean FRO, LLC, Apache 2.0): the incremental bitvector theory solver of the CEGAR loop, a
//! general purpose incremental bitblaster with an SMT style push/pop/solve interface
//! (`BvSolverM`: incremental bitblasting, CNF generation and SAT solving under a stack of
//! assumptions), lifted into the CEGAR monad; on UNSAT the LRAT bitblaster rebuilds the proof.

#![forbid(unsafe_code)]

use crate::core::rt::names::name_dotted;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Except, ExceptApi, Name};
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::meta::tactic::bv_decide::counterexample::CounterExample as BvCounterExample;
use lean_types::lean::meta::tactic::bv_decide::prover::basic::ReflectionResult;
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{
    BitVecState, BitVecStateApi, ContextApi, StateApi, TheoryStateApi,
};
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::bit_vec::{
    BitVecSolverState, BitVecSolverStateApi,
};
use lean_types::lean::meta::tactic::bv_decide::reflect::basic::SatAtBVLogicalApi;
use lean_types::lean::meta::tactic::bv_decide::tactic_context::{TacticContext, TacticContextApi};
use lean_types::lean_std::internal::sat::aig::basic::{AIG, AIGApi, EntrypointApi, RefApi};
use lean_types::lean_std::internal::sat::aig::cnf::StateApi as CnfStateApi;
use lean_types::lean_std::internal::sat::cnf::basic::CNFApi;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVBit, BVLogicalExpr, PackedBitVec,
};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::{BvSolverM, CegarM, LemmaM, SymM};
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};

type Res<T> = Result<T, Exception>;

type CexArray = LArray<Prod<Expr, Prod<Boxed<bool>, PackedBitVec>>>;

/// A satisfying assignment: each AIG node's value, with its index.
type Assignment = LArray<Prod<Boxed<bool>, Nat>>;

lean_obj::import! {
    /// `reconstructCounterExample aig assignment atomsAssignment` (Prover/Basic.lean).
    fn reconstruct_counter_example(aig: AIG<BVBit>, assignment: &LArray<Prod<Boxed<bool>, Nat>>, atoms: &Obj) -> CexArray =
        "l_Lean_Meta_Tactic_BVDecide_reconstructCounterExample"(aig, assignment, atoms);
    /// `lratBitblaster ctx g reflectionResult` (Prover/Bitblast.lean).
    fn lrat_bitblaster(l: &mut LemmaM<'_>, ctx: TacticContext, g: MVarId, r: ReflectionResult) -> Result<Except<BvCounterExample, LString>, Exception> =
        "l_Lean_Meta_Tactic_BVDecide_lratBitblaster"(ctx, g, r, l..12);
}

/// `cnfCache.cast h`: the CNF state at an extended AIG (its marks extended to the new size;
/// slean-init's port of `toCNF.State.cast`).
fn cnf_state_cast(
    aig2: &AIG<BVBit>,
    state: lean_types::lean_std::internal::sat::aig::cnf::State<BVBit>,
) -> lean_types::lean_std::internal::sat::aig::cnf::State<BVBit> {
    use lean_obj::Value as _;
    lean_types::lean_std::internal::sat::aig::cnf::State::from_obj(
        slean_init::sat::lean_std::sat::aig::cnf::state_cast(aig2.as_obj(), state.into_obj()),
    )
}

/// An `IO` error lifted into a monad over `CoreM`: an error at the current reference with its
/// text.
fn lift_io<'a, T>(
    m: &mut impl crate::core::rt::trace::MetaStack<'a>,
    r: Result<T, lean_types::init::system::io_error::Error>,
) -> Res<T> {
    r.map_err(|e| {
        let s = slean_init::system::init::system::io_error::to_string(e);
        use lean_types::lean::core_m::ContextApi as _;
        Exception::error(
            m.meta_m_mut().inner_mut().ctx().r#ref().clone(),
            crate::core::rt::message::of_text_string(s),
        )
    })
}

/// `trace[cls] msg` for a plain string.
fn trace_str<'a>(
    m: &mut (impl crate::core::rt::trace::TraceM<'a> + crate::core::rt::trace::MetaStack<'a>),
    cls: &Name,
    msg: String,
) -> Res<()> {
    crate::core::rt::trace::trace(m, cls, move || {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(&msg))
    })
}

/// `throwInterruptException`.
fn interrupt_exception() -> Exception {
    Exception::internal(
        crate::lean_globals::lean::exception::INTERRUPT_EXCEPTION_ID
            .get()
            .clone(),
        lean_types::lean::data::kv_map::KVMap::from_obj(lean_types::List::<Obj>::nil().into_obj()),
    )
}

// ----- `BvSolverM`

/// `BvSolverM.run ctx state x`: `x` over the tactic context, from `state`; its result and the
/// final state.
pub fn bv_solver_m_run<R>(
    s: &mut SymM<'_>,
    ctx: &TacticContext,
    state: BitVecSolverState,
    x: impl for<'b> FnOnce(&mut BvSolverM<'b>) -> Res<R>,
) -> Res<(R, BitVecSolverState)> {
    use lean_obj::monad::{Layer, MonadHandle};
    let (r, state) = Layer::run(ctx, state, s.reborrow(), |b| x(&mut b.reborrow()));
    r.map(|r| (r, state))
}

/// `BvSolverM.takeBVState`: the bitvector state, the empty one left in its place.
fn take_bv_state(b: &mut BvSolverM<'_>) -> BitVecState {
    let state = b.with_state(|s| s.bitvec_state().clone());
    b.state()
        .update(|s| s.with_bitvec_state(super::basic::empty_bitvec_state()));
    state
}

/// `BvSolverM.setBVState bitvecState`.
fn set_bv_state(b: &mut BvSolverM<'_>, bitvec_state: BitVecState) {
    b.state().update(|s| s.with_bitvec_state(bitvec_state));
}

/// `BvSolverM.getSolverTime`.
fn get_solver_time(b: &mut BvSolverM<'_>) -> Nat {
    b.with_state(|s| s.solver_time_budget_ms().clone())
}

/// `BvSolverM.consumeSolverTime ms`.
fn consume_solver_time(b: &mut BvSolverM<'_>, ms: &Nat) {
    b.state().update(|s| {
        let left = s.solver_time_budget_ms().sub(ms);
        s.with_solver_time_budget_ms(left)
    });
}

/// The solver's SAT solver.
fn sat_solver(b: &mut BvSolverM<'_>) -> lean_types::lean::cadical::basic::Solver {
    b.with_state(|s| s.sat_solver().clone())
}

/// `BvSolverM.pushNewCnf prevCnfSize current`: the clauses from `prevCnfSize` on, added to the
/// solver.
pub fn push_new_cnf(
    b: &mut BvSolverM<'_>,
    prev_cnf_size: usize,
    current: &lean_types::lean_std::internal::sat::cnf::basic::CNF<Nat>,
) -> Res<()> {
    let solver = sat_solver(b);
    for clause in current.clauses().iter().skip(prev_cnf_size) {
        let r = crate::sym::cadical::basic::solver_clause(&solver, clause);
        lift_io(b, r)?;
    }
    Ok(())
}

/// `BvSolverM.getAssignment`: the solver's value of every node of the AIG, with its index.
pub fn get_assignment(b: &mut BvSolverM<'_>) -> Res<Assignment> {
    let solver = sat_solver(b);
    let aig_size = b.with_state(|s| s.bitvec_state().aig().decls().len());
    let mut model = Vec::with_capacity(aig_size);
    for idx in 0..aig_size {
        let idx = Nat::from_u64(idx as u64);
        let r = crate::sym::cadical::basic::solver_val(&solver, &idx);
        let value = lift_io(b, r)?;
        model.push(Prod::new(Boxed::new(value), idx));
    }
    Ok(LArray::from_vec(model))
}

/// `BvSolverM.runSatSolver`: the solver run with a terminator that stops it once the time budget
/// is spent or the elaboration is cancelled (the time it took consumed from the budget); an
/// interrupt when it stopped for the cancellation.
pub fn run_sat_solver(b: &mut BvSolverM<'_>) -> Res<lean_types::lean::cadical::basic::Status> {
    use crate::core::rt::trace::MetaStack;
    use lean_types::lean::cadical::basic::Status;
    use lean_types::lean::core_m::{ColdApi, ContextApi as CoreContextApi};
    let solver = sat_solver(b);
    let budget_ms = get_solver_time(b);
    let cancel_tk = b
        .meta_m_mut()
        .inner_mut()
        .ctx()
        .to_cold()
        .cancel_tk_q()
        .get()
        .cloned();
    let start_ms = lean_types::externs::init::system::io::mono_ms_now();
    let terminator = mk_terminator(cancel_tk.clone(), start_ms.clone(), budget_ms);
    let status =
        crate::sym::cadical::basic::solver_solve_with_terminator(&solver, terminator.as_obj());
    let now = lean_types::externs::init::system::io::mono_ms_now();
    consume_solver_time(b, &now.sub(&start_ms));
    if status == Status::Unknown
        && let Some(tk) = cancel_tk
        && slean_init::system::init::system::cancel_token::is_set_export(tk)
    {
        return Err(interrupt_exception());
    }
    Ok(status)
}

/// `runSatSolver.mkTerminator cancelTk? startMs budgetMs` as the `BaseIO Bool` closure the solver
/// polls: `true` once cancelled, or once `budgetMs` passed since `startMs`.
fn mk_terminator(
    cancel_tk: Option<lean_types::init::system::cancel_token::CancelToken>,
    start_ms: Nat,
    budget_ms: Nat,
) -> Closure {
    Closure::from_fn_local(1, move |_world| {
        if let Some(tk) = &cancel_tk
            && slean_init::system::init::system::cancel_token::is_set_export(tk.clone())
        {
            return Obj::boxed(1);
        }
        let now = lean_types::externs::init::system::io::mono_ms_now();
        Obj::boxed((now.sub(&start_ms) >= budget_ms) as usize)
    })
}

/// `BvSolverM.push bvExprs`: each expression bitblasted on top of the AIG so far and its new
/// clauses added to the solver; their roots pushed as one level of assumptions.
pub fn push(b: &mut BvSolverM<'_>, bv_exprs: &[BVLogicalExpr]) -> Res<()> {
    let mut level = Vec::with_capacity(bv_exprs.len());
    for bv_expr in bv_exprs {
        level.push(add_expr(b, bv_expr.clone())?);
    }
    b.state().update(|s| {
        let assumptions = s.assumptions().clone().push(LArray::from_vec(level));
        s.with_assumptions(assumptions)
    });
    Ok(())
}

/// `BvSolverM.push.addExpr bvExpr`: the expression bitblasted with the cache, the CNF extended
/// and its new clauses added to the solver; the root literal (its gate and polarity).
fn add_expr(b: &mut BvSolverM<'_>, bv_expr: BVLogicalExpr) -> Res<Prod<Nat, Boxed<bool>>> {
    let (bv, sat) = (
        name_dotted("Meta.Tactic.bv"),
        name_dotted("Meta.Tactic.sat"),
    );
    let state = take_bv_state(b);
    let (aig, bb_cache, cnf_cache) = (
        state.aig().clone(),
        state.blast_cache().clone(),
        state.cnf_cache().clone(),
    );
    // The fields are the only references left: the AIG is extended in place.
    drop(state);
    let prev_aig_size = aig.decls().len();
    let ret = crate::core::rt::trace::with_trace_node(
        b,
        &bv,
        crate::core::rt::trace::default_trace_result,
        |_, _| {
            Ok(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "Bitblasting BVLogicalExpr to AIG",
                )),
            )
        },
        |_| {
            Ok(
                slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::substructure::bitblast_with_cache(
                    bv_expr,
                    aig,
                    bb_cache,
                ),
            )
        },
        true,
        "",
    )?;
    let (entry, bb_cache) = (ret.fst().clone(), ret.snd().clone());
    drop(ret);
    let aig_size = entry.aig().decls().len();
    trace_str(
        b,
        &bv,
        format!(
            "AIG has {aig_size} nodes, added {} nodes this round",
            aig_size.saturating_sub(prev_aig_size)
        ),
    )?;
    if b.ctx().config().graphviz() {
        let hashable = crate::sym::bv_decide::instances::hashable_bv_bit();
        let to_string = crate::sym::bv_decide::instances::to_string_bv_bit();
        let gv = slean_init::sat::lean_std::sat::aig::basic::to_graphviz(
            &crate::sym::bv_decide::instances::dec_eq_bv_bit().into_obj(),
            ::lean_obj::retype(to_string),
            ::lean_obj::retype_ref(&hashable),
            ::lean_obj::retype(entry.clone()),
        );
        use lean_types::init::system::file_path::{FilePath, FilePathApi};
        let path = slean_init::system::init::system::file_path::join(
            FilePath::mk(LString::new(".")),
            FilePath::mk(LString::new("aig.gv")),
        );
        let r = slean_init::system::init::system::io::write_file(&path, &gv);
        lift_io(b, r)?;
    }
    let prev_cnf_size = cnf_cache.cnf().clauses().len();
    let cnf_cache = cnf_state_cast(entry.aig(), cnf_cache);
    let cnf_cache = crate::core::rt::trace::with_trace_node(
        b,
        &sat,
        crate::core::rt::trace::default_trace_result,
        |_, _| {
            Ok(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "Converting AIG to CNF",
                )),
            )
        },
        |_| {
            let hashable = crate::sym::bv_decide::instances::hashable_bv_bit();
            Ok(::lean_obj::retype::<
                _,
                lean_types::lean_std::internal::sat::aig::cnf::State<BVBit>,
            >(
                slean_init::sat::lean_std::sat::aig::cnf::to_cnf_prime(
                    ::lean_obj::retype_ref(&hashable),
                    &crate::sym::bv_decide::instances::dec_eq_bv_bit().into_obj(),
                    ::lean_obj::retype(entry.clone()),
                    ::lean_obj::retype(cnf_cache),
                ),
            ))
        },
        true,
        "",
    )?;
    let cnf_size = cnf_cache.cnf().clauses().len();
    trace_str(
        b,
        &bv,
        format!(
            "CNF has {cnf_size} clauses, added {} clauses this round",
            cnf_size.saturating_sub(prev_cnf_size)
        ),
    )?;
    set_bv_state(
        b,
        BitVecState::mk(entry.aig().clone(), bb_cache, cnf_cache.clone()),
    );
    push_new_cnf(b, prev_cnf_size, cnf_cache.cnf())?;
    let r = entry.r#ref();
    Ok(Prod::new(r.gate().clone(), Boxed::new(!r.invert())))
}

/// `BvSolverM.pop`: the last level of assumptions dropped.
pub fn pop(b: &mut BvSolverM<'_>) {
    b.state().update(|s| {
        let mut assumptions = s.assumptions().clone();
        assumptions.make_mut().pop();
        s.with_assumptions(assumptions)
    });
}

/// `BvSolverM.solve`: the solver run under every level of assumptions; the assignment when
/// satisfiable (`.error`), `.ok` when not.
pub fn solve(b: &mut BvSolverM<'_>) -> Res<Result<(), Assignment>> {
    use lean_types::lean::cadical::basic::Status;
    let sat = name_dotted("Meta.Tactic.sat");
    let solver = sat_solver(b);
    let assumptions = b.with_state(|s| s.assumptions().clone());
    for level in assumptions.iter() {
        for lit in level.iter() {
            let r = crate::sym::cadical::basic::solver_assume(&solver, lit.fst(), lit.snd().view());
            lift_io(b, r)?;
        }
    }
    let status = crate::core::rt::trace::with_trace_node(
        b,
        &sat,
        crate::core::rt::trace::default_trace_result,
        |_, _| {
            Ok(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "Running incremental SAT solver",
                )),
            )
        },
        run_sat_solver,
        true,
        "",
    )?;
    match status {
        Status::Satisfiable => Ok(Err(get_assignment(b)?)),
        Status::Unsatisfiable => Ok(Ok(())),
        Status::Unknown => {
            use crate::core::rt::trace::MetaStack;
            match crate::sym::bv_decide::external::entry_throw_sat_timeout(
                b.meta_m_mut().inner_mut(),
            ) {
                Err(e) => Err(e),
                Ok(_) => unreachable!("throwSatTimeout throws"),
            }
        }
    }
}

/// `liftBvSolverM x`: `x` run on the CEGAR state's bitvector state, SAT solver and time budget
/// (no assumptions), the bitvector state and the budget left handed back.
pub fn lift_bv_solver_m<R>(
    d: &mut CegarM<'_>,
    x: impl for<'b> FnOnce(&mut BvSolverM<'b>) -> Res<R>,
) -> Res<R> {
    let ctx = super::basic::get_tactic_context(d);
    let (bitvec_state, solver, budget) = d.with_state(|s| {
        (
            s.theory_state().bitvec_state().clone(),
            s.theory_state().sat_solver().clone(),
            s.solver_time_budget_ms().clone(),
        )
    });
    d.state().update(|s| {
        let ts = s
            .theory_state()
            .clone()
            .with_bitvec_state(super::basic::empty_bitvec_state());
        s.with_theory_state(ts)
    });
    let state = BitVecSolverState::mk(bitvec_state, solver, budget, LArray::new());
    let s = d
        .inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut();
    let (r, state) = bv_solver_m_run(s, &ctx, state, x)?;
    d.state().update(|s| {
        let ts = s
            .theory_state()
            .clone()
            .with_bitvec_state(state.bitvec_state().clone());
        s.with_theory_state(ts)
            .with_solver_time_budget_ms(state.solver_time_budget_ms().clone())
    });
    Ok(r)
}

/// `Cegar.checkBitVec`: the abstraction pushed onto the incremental bitblaster and solved: a
/// counterexample's equations when satisfiable, the LRAT certificate (from the LRAT bitblaster)
/// when not.
pub fn check_bit_vec(d: &mut CegarM<'_>) -> Res<Except<CexArray, LString>> {
    let bv = name_dotted("Meta.Tactic.bv");
    crate::core::rt::trace::with_trace_node(
        d,
        &bv,
        crate::core::rt::trace::default_trace_result,
        |_, _| {
            Ok(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "Checking BitVec abstraction",
                )),
            )
        },
        check_bit_vec_body,
        true,
        "",
    )
}

fn check_bit_vec_body(d: &mut CegarM<'_>) -> Res<Except<CexArray, LString>> {
    let bv_expr = d.with_state(|s| s.sat_expr().bv_expr().clone());
    let res = lift_bv_solver_m(d, |b| {
        push(b, &[bv_expr])?;
        solve(b)
    })?;
    match res {
        Ok(()) => {
            // The theory caches go: the LRAT bitblaster rebuilds them from scratch.
            super::basic::clear_caches(d);
            let ctx = super::basic::get_tactic_context(d);
            let goal = d.ctx().goal().clone();
            let reflection = super::basic::get_reflection_result(d);
            match lrat_bitblaster(d.inner_mut(), ctx, goal, reflection)?.view() {
                lean_types::init::prelude::ExceptView::Ok { a0 } => Ok(Except::ok(a0.clone())),
                lean_types::init::prelude::ExceptView::Error { .. } => {
                    use crate::core::rt::trace::MetaStack;
                    crate::meta::imports::throw_error_meta(
                        d.meta_m_mut(),
                        crate::data::vocab::message_format::string_to_message_data_port(
                            LString::new("Error during proof recovery"),
                        ),
                    )
                }
                lean_types::init::prelude::ExceptView::_Phantom(..) => unreachable!(),
            }
        }
        Err(assignment) => {
            let atoms = crate::sym::bv_decide::reflect::basic::entry_atoms_assignment_map(
                d.inner_mut().inner_mut(),
            )?;
            let aig = d.with_state(|s| s.theory_state().bitvec_state().aig().clone());
            let equations = reconstruct_counter_example(aig, &assignment, &atoms.into_obj());
            Ok(Except::error(equations))
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Entries

/// `BvSolverM.push bvExprs`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.BvSolverM.push", boxed)]
pub fn entry_push(b: &mut BvSolverM<'_>, bv_exprs: LArray<BVLogicalExpr>) -> Res<()> {
    let exprs: Vec<BVLogicalExpr> = bv_exprs.iter().cloned().collect();
    push(b, &exprs)
}

/// `BvSolverM.pop`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.BvSolverM.pop", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn entry_pop(b: &mut BvSolverM<'_>) -> Res<()> {
    pop(b);
    Ok(())
}

/// `BvSolverM.solve`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.BvSolverM.solve", boxed)]
pub fn entry_solve(b: &mut BvSolverM<'_>) -> Res<Except<Assignment, Obj>> {
    Ok(match solve(b)? {
        Ok(()) => Except::ok(Obj::boxed(0)),
        Err(assignment) => Except::error(assignment),
    })
}

/// `Cegar.checkBitVec`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Cegar.checkBitVec", boxed)]
pub fn entry_check_bit_vec(d: &mut CegarM<'_>) -> Res<Except<CexArray, LString>> {
    check_bit_vec(d)
}

/// The closed constants of the compiled module: `Std.Sat.AIG.empty` at `BVBit`, as
/// `BvSolverM.push.addExpr` specializes it.
pub mod lean_consts {
    use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit;

    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Internal.Sat.AIG.empty._at_._private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.BitVec.0.Lean.Meta.Tactic.BVDecide.BvSolverM.push.addExpr.spec_0", module = "Lean.Meta.Tactic.BVDecide.Prover.Cegar.BitVec")] pub c_l_std_sat_aig_empty_at_bvsolverm_push_addexpr_spec_0 "Std.Internal.Sat.AIG.empty._at_._private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.BitVec.0.Lean.Meta.Tactic.BVDecide.BvSolverM.push.addExpr.spec_0" = {
        lean_obj::Value::into_obj(slean_init::sat::lean_std::sat::aig::basic::aig_empty::<BVBit>())
    } }
}
