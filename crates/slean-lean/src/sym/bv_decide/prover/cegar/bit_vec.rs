//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Cegar/BitVec.lean` (Copyright (c)
//! 2026 Lean FRO, LLC, Apache 2.0): the incremental bitvector theory solver of the CEGAR loop:
//! incremental bitblasting, CNF generation and SAT solving; on UNSAT the LRAT bitblaster rebuilds
//! the proof.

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
use lean_types::lean::meta::tactic::bv_decide::reflect::basic::SatAtBVLogicalApi;
use lean_types::lean::meta::tactic::bv_decide::tactic_context::{TacticContext, TacticContextApi};
use lean_types::lean_std::sat::aig::basic::{AIG, AIGApi, EntrypointApi, RefApi};
use lean_types::lean_std::sat::aig::cnf::StateApi as CnfStateApi;
use lean_types::lean_std::sat::cnf::basic::CNFApi;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{BVBit, PackedBitVec};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::pred::ReturnApi;
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::{CegarM, LemmaM};
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};

type Res<T> = Result<T, Exception>;

type CexArray = LArray<Prod<Expr, Prod<Boxed<bool>, PackedBitVec>>>;

/// `AIG.empty` (its instances unused): slean-init's Rust (spec 002 FR29).
fn aig_empty(_hashable: &Obj, _dec_eq: &Obj) -> AIG<BVBit> {
    slean_init::sat::lean_std::sat::aig::basic::aig_empty()
}

lean_obj::import! {
    /// `reconstructCounterExample aig assignment atomsAssignment` (Prover/Basic.lean).
    fn reconstruct_counter_example(aig: AIG<BVBit>, assignment: &LArray<Prod<Boxed<bool>, Nat>>, atoms: &Obj) -> CexArray =
        "l_Lean_Meta_Tactic_BVDecide_reconstructCounterExample"(aig, assignment, atoms);
    /// `lratBitblaster ctx g reflectionResult` (Prover/Bitblast.lean).
    fn lrat_bitblaster(l: &mut LemmaM<'_>, ctx: TacticContext, g: MVarId, r: ReflectionResult) -> Result<Except<BvCounterExample, LString>, Exception> =
        "l_Lean_Meta_Tactic_BVDecide_lratBitblaster"(ctx, g, r, l..12);
    /// `Cadical.Solver.solve s` as a `BaseIO` action.
    pap fn solve_pap(s: lean_types::lean::cadical::basic::Solver) -> Closure = "l_Lean_Cadical_Solver_solve___boxed" / 2;
}

/// `cnfCache.cast h`: the CNF state at an extended AIG (its marks extended to the new size;
/// slean-init's port of `toCNF.State.cast`).
fn cnf_state_cast(
    aig2: &AIG<BVBit>,
    state: lean_types::lean_std::sat::aig::cnf::State<BVBit>,
) -> lean_types::lean_std::sat::aig::cnf::State<BVBit> {
    use lean_obj::Value as _;
    lean_types::lean_std::sat::aig::cnf::State::from_obj(
        slean_init::sat::lean_std::sat::aig::cnf::state_cast(aig2.as_obj(), state.into_obj()),
    )
}

/// `BVExpr.Cache.empty` (Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Expr.lean, Copyright (c)
/// 2024 Lean FRO, LLC, Apache 2.0): `⟨{}, _⟩`, a structure whose one field is its map (the AIG it
/// is indexed by is erased), so the empty map (spec 002 FR29: no compiled `Cache.empty`).
fn bv_expr_cache_empty()
-> lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::expr::Cache {
    use lean_obj::Value;
    Value::from_obj(lean_containers::hash_map::raw::empty(8))
}

/// `(fun _ => {})`'s value: the empty bitvector state.
fn empty_bit_vec_state() -> BitVecState {
    let hashable = crate::sym::bv_decide::instances::hashable_bv_bit().into_obj();
    let dec_eq = crate::sym::bv_decide::instances::dec_eq_bv_bit().into_obj();
    let aig = aig_empty(&hashable, &dec_eq);
    let cache = bv_expr_cache_empty();
    let cnf = slean_init::sat::lean_std::sat::aig::cnf::empty(
        &lean_types::init::prelude::Hashable::from_obj(hashable),
        &dec_eq,
        ::lean_obj::retype_ref(&aig),
    );
    BitVecState::mk(aig, cache, ::lean_obj::retype(cnf))
}

/// An `IO` error lifted into the CEGAR monad: an error at the current reference with its text.
fn lift_io<T>(
    d: &mut CegarM<'_>,
    r: Result<T, lean_types::init::system::io_error::Error>,
) -> Res<T> {
    use crate::core::rt::trace::MetaStack;
    r.map_err(|e| {
        let s = slean_init::system::init::system::io_error::to_string(e);
        use lean_types::lean::core_m::ContextApi as _;
        Exception::error(
            d.meta_m_mut().inner_mut().ctx().r#ref().clone(),
            crate::core::rt::message::of_text_string(s),
        )
    })
}

/// `takeBVState`: the bitvector state, the empty one left in its place.
pub fn take_bv_state(d: &mut CegarM<'_>) -> BitVecState {
    let state = d.with_state(|s| s.theory_state().bitvec_state().clone());
    set_bv_state(d, empty_bit_vec_state());
    state
}

/// `setBVState s`.
pub fn set_bv_state(d: &mut CegarM<'_>, bv: BitVecState) {
    d.state().update(|s| {
        let ts = s.theory_state().clone().with_bitvec_state(bv);
        s.with_theory_state(ts)
    });
}

/// `pushNewCnf prevCnfSize current`: the clauses from `prevCnfSize` on, added to the solver.
pub fn push_new_cnf(
    d: &mut CegarM<'_>,
    prev_cnf_size: usize,
    current: &lean_types::lean_std::sat::cnf::basic::CNF<Nat>,
) -> Res<()> {
    let solver = super::basic::get_sat_solver(d);
    for clause in current.clauses().iter().skip(prev_cnf_size) {
        let r = crate::sym::cadical::basic::solver_clause(&solver, clause);
        lift_io(d, r)?;
    }
    Ok(())
}

/// `getAssignment aigSize`: the solver's value of every AIG node, with its index.
pub fn get_assignment(d: &mut CegarM<'_>, aig_size: usize) -> Res<LArray<Prod<Boxed<bool>, Nat>>> {
    let solver = super::basic::get_sat_solver(d);
    let mut model = Vec::with_capacity(aig_size);
    for idx in 0..aig_size {
        let idx = Nat::from_u64(idx as u64);
        let r = crate::sym::cadical::basic::solver_val(&solver, &idx);
        let value = lift_io(d, r)?;
        model.push(Prod::new(Boxed::new(value), idx));
    }
    Ok(LArray::from_vec(model))
}

/// `runSatSolver solver`: the solver run as a dedicated task, polled with a doubling sleep (up to
/// 64 ms) that consumes the solver's time budget; stopped when the budget runs out, and with an
/// interrupt when the elaboration is cancelled.
pub fn run_sat_solver(
    d: &mut CegarM<'_>,
    solver: &lean_types::lean::cadical::basic::Solver,
) -> Res<lean_types::lean::cadical::basic::Status> {
    use crate::core::rt::trace::MetaStack;
    use lean_types::lean::core_m::{ColdApi, ContextApi as CoreContextApi};
    // `.dedicated` is priority 9.
    let solve_task = lean_types::externs::init::system::io::base_io_as_task::<Obj>(
        solve_pap(solver.clone()).into_obj(),
        Nat::small(9),
    );
    let mut sleep_ms: u64 = 1;
    let max_sleep_ms: u64 = 64;
    // `IO.getTaskState`: `finished` is constructor 2.
    while lean_types::externs::init::system::io::get_task_state(&solve_task) != 2 {
        if super::basic::get_solver_time(d).is_zero() {
            crate::sym::cadical::basic::solver_terminate(solver);
            break;
        }
        let cancel = d
            .meta_m_mut()
            .inner_mut()
            .ctx()
            .to_cold()
            .cancel_tk_q()
            .get()
            .cloned();
        if let Some(tk) = cancel
            && slean_init::system::init::system::cancel_token::is_set_export(tk)
        {
            crate::sym::cadical::basic::solver_terminate(solver);
            return Err(Exception::internal(
                crate::lean_globals::lean::exception::INTERRUPT_EXCEPTION_ID
                    .get()
                    .clone(),
                lean_types::lean::data::kv_map::KVMap::from_obj(
                    lean_types::List::<Obj>::nil().into_obj(),
                ),
            ));
        }
        let _ = slean_init::system::init::system::io::sleep(sleep_ms as u32);
        super::basic::consume_solver_time(d, &Nat::from_u64(sleep_ms));
        if sleep_ms < max_sleep_ms {
            sleep_ms *= 2;
        }
    }
    Ok(Boxed::<lean_types::lean::cadical::basic::Status>::from_obj(
        lean_types::externs::init::system::io::io_wait(solve_task),
    )
    .view())
}

/// `Cegar.checkBitVec`: the abstraction bitblasted on top of the previous rounds' AIG, its new
/// clauses added to the incremental solver, and the solver run: a counterexample's equations when
/// satisfiable, the LRAT certificate (from the LRAT bitblaster) when not.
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

/// `trace[cls] msg` for a plain string.
fn trace_str(d: &mut CegarM<'_>, cls: &Name, msg: String) -> Res<()> {
    crate::core::rt::trace::trace(d, cls, move || {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(&msg))
    })
}

fn check_bit_vec_body(d: &mut CegarM<'_>) -> Res<Except<CexArray, LString>> {
    let (bv, sat) = (
        name_dotted("Meta.Tactic.bv"),
        name_dotted("Meta.Tactic.sat"),
    );
    let ctx = super::basic::get_tactic_context(d);
    let bv_expr = d.with_state(|s| s.sat_expr().bv_expr().clone());
    let state = take_bv_state(d);
    let (aig, bb_cache, cnf_cache) = (
        state.aig().clone(),
        state.blast_cache().clone(),
        state.cnf_cache().clone(),
    );
    let prev_aig_size = aig.decls().len();
    let ret = crate::core::rt::trace::with_trace_node(
        d,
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
            // spec 036 FR4: slean-init's port on v4.36, the compiled original where slean-init's
            // ports-compat holds it.
            Ok(
                slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::substructure::bitblast_with_cache(
                    bv_expr,
                    aig,
                    bb_cache,
                )
            )
        },
        true,
        "",
    )?;
    let bb_cache = ret.cache().clone();
    let entry =
        lean_types::lean_std::sat::aig::basic::Entrypoint::<BVBit>::from_obj(ret.result().clone());
    let aig = entry.aig().clone();
    let aig_size = aig.decls().len();
    trace_str(
        d,
        &bv,
        format!(
            "AIG has {aig_size} nodes, added {} nodes this round",
            aig_size.saturating_sub(prev_aig_size)
        ),
    )?;
    if ctx.config().graphviz() {
        let hashable = crate::sym::bv_decide::instances::hashable_bv_bit();
        let to_string = crate::sym::bv_decide::instances::to_string_bv_bit();
        // spec 036 FR4: slean-init's port on v4.36, the compiled original where slean-init's
        // ports-compat holds it.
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
        lift_io(d, r)?;
    }
    let prev_cnf_size = cnf_cache.cnf().clauses().len();
    let cnf_cache = cnf_state_cast(entry.aig(), cnf_cache);
    let cnf_cache = crate::core::rt::trace::with_trace_node(
        d,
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
                lean_types::lean_std::sat::aig::cnf::State<BVBit>,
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
        d,
        &bv,
        format!(
            "CNF has {cnf_size} clauses, added {} clauses this round",
            cnf_size.saturating_sub(prev_cnf_size)
        ),
    )?;
    set_bv_state(
        d,
        BitVecState::mk(entry.aig().clone(), bb_cache, cnf_cache.clone()),
    );
    push_new_cnf(d, prev_cnf_size, cnf_cache.cnf())?;
    let solver = super::basic::get_sat_solver(d);
    let r = entry.r#ref();
    let assumed = crate::sym::cadical::basic::solver_assume(&solver, r.gate(), !r.invert());
    lift_io(d, assumed)?;
    let status = crate::core::rt::trace::with_trace_node(
        d,
        &sat,
        crate::core::rt::trace::default_trace_result,
        |_, _| {
            Ok(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "Running incremental SAT solver",
                )),
            )
        },
        |d| run_sat_solver(d, &solver),
        true,
        "",
    )?;
    use lean_types::lean::cadical::basic::Status;
    match status {
        Status::Satisfiable => {
            trace_str(d, &sat, "SAT solver found a counter example.".to_string())?;
            let assignment = get_assignment(d, aig_size)?;
            let atoms = crate::sym::bv_decide::reflect::basic::entry_atoms_assignment_map(
                d.inner_mut().inner_mut(),
            )?;
            let equations =
                reconstruct_counter_example(entry.aig().clone(), &assignment, &atoms.into_obj());
            Ok(Except::error(equations))
        }
        Status::Unsatisfiable => {
            crate::sym::bv_decide::prover::cegar::basic::entry_clear_caches(d)?;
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
        Status::Unknown => {
            use crate::core::rt::trace::MetaStack;
            ::lean_obj::retype_result(crate::sym::bv_decide::external::entry_throw_sat_timeout(
                d.meta_m_mut().inner_mut(),
            ))
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Entries

/// `takeBVState`.
pub fn entry_take_bv_state(d: &mut CegarM<'_>) -> Res<BitVecState> {
    Ok(take_bv_state(d))
}

/// `setBVState s`.
pub fn entry_set_bv_state(d: &mut CegarM<'_>, s: BitVecState) -> Res<()> {
    set_bv_state(d, s);
    Ok(())
}

/// `pushNewCnf prevCnfSize current`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.BitVec.0.Lean.Meta.Tactic.BVDecide.pushNewCnf",
    boxed
)]
pub fn entry_push_new_cnf(
    d: &mut CegarM<'_>,
    prev_cnf_size: Nat,
    current: lean_types::lean_std::sat::cnf::basic::CNF<Nat>,
) -> Res<()> {
    let prev = prev_cnf_size.to_u64().map_or(usize::MAX, |n| n as usize);
    push_new_cnf(d, prev, &current)
}

/// `getAssignment aigSize`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.BitVec.0.Lean.Meta.Tactic.BVDecide.getAssignment",
    boxed
)]
pub fn entry_get_assignment(
    d: &mut CegarM<'_>,
    aig_size: &Nat,
) -> Res<LArray<Prod<Boxed<bool>, Nat>>> {
    let n = aig_size
        .to_u64()
        .expect("an AIG size that fits a machine word") as usize;
    get_assignment(d, n)
}

/// `runSatSolver solver`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.BitVec.0.Lean.Meta.Tactic.BVDecide.runSatSolver", boxed, ret_repr = u8)]
pub fn entry_run_sat_solver(
    d: &mut CegarM<'_>,
    solver: lean_types::lean::cadical::basic::Solver,
) -> Res<lean_types::lean::cadical::basic::Status> {
    run_sat_solver(d, &solver)
}

/// `Cegar.checkBitVec`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Cegar.checkBitVec", boxed)]
pub fn entry_check_bit_vec(d: &mut CegarM<'_>) -> Res<Except<CexArray, LString>> {
    check_bit_vec(d)
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Sat.AIG.empty._at_.Lean.Meta.Tactic.BVDecide.Cegar.checkBitVec.spec_0", module = "Lean.Meta.Tactic.BVDecide.Prover.Cegar.BitVec")] pub c_l_std_sat_aig_empty_at_00lean_meta_tactic_bvdecide_cegar_checkbitvec_spec_0 "Std.Sat.AIG.empty._at_.Lean.Meta.Tactic.BVDecide.Cegar.checkBitVec.spec_0" = {
        let v2181_x_1 = boxed(0);
        let v2181_x_2 = nat(16);
        let v2182_x_1 = { let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v2181_x_2).to_u64().expect("a replicate count") as usize; obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![v2181_x_1.clone(); n])) };
        let v2182_x_2 = nat(0);
        let v2183_x_1 = ctor(0, [v2182_x_2.clone(), v2182_x_1.clone()], 0).finish();
        let v2180_x_1 = boxed(0);
        let _x_2 = nat(1);
        let v2180_x_3 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v2183_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v2180_x_3.clone()).push(v2180_x_1.clone()));
        ctor(0, [v2183_x_2.clone(), v2183_x_1.clone()], 0).finish()
    } }
}
