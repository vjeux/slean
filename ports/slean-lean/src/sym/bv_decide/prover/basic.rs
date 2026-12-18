//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/BVDecide/Prover/Basic.lean` (Copyright (c) 2024
//! Lean FRO, LLC, Apache 2.0): the propositions of the local context reflected into one
//! `BVLogicalExpr` (`reflectBV`), and the goal closed by an `UnsatProver` over it
//! (`closeWithBVReflection`, which runs `M`).
//!
//! An `UnsatProver α` (`MVarId → ReflectionResult → HashMap Nat (Nat × Expr × Bool) → MetaM
//! (Except CounterExample (UnsatProver.Result α))`) is a Rust closure here; the C entry of
//! `closeWithBVReflection` wraps the Lean closure compiled code passes.

use crate::sym::bv_decide::counterexample::AtomsAssignment;
use crate::sym::bv_decide::reflect::basic::{lemma_m_run, m_run, reify_core, reify_meta};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId, MVarId};
use lean_types::lean::meta::tactic::bv_decide::counterexample::CounterExample;
use lean_types::lean::meta::tactic::bv_decide::prover::basic::{
    ReflectionResult, ReflectionResultApi,
};
use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
    LemmaState, LemmaStateApi, SatAtBVLogical, SatAtBVLogicalApi,
};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::{MetaM, ReifyM};
use lean_types::prelude::*;
use slean_rt::containers::HashSetExt;

type Res<T> = Result<T, Exception>;

lean_obj::import! {
    /// `ShareCommon.shareCommon` (its reduced form).
    fn share_common_pure(a: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_ShareCommon_shareCommon___redArg";
    /// `SatAtBVLogical.proveFalse sat`, the `M` action `reflectBV` stores as `proveFalse`.
    pap fn prove_false_pap(sat: SatAtBVLogical) -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_proveFalse___boxed" / 8;
}

const NO_HYPS: &str = "None of the hypotheses are in the supported BitVec fragment after applying preprocessing.\nThere are three potential reasons for this:\n1. If you are using custom BitVec constructs simplify them to built-in ones.\n2. If your problem is using only built-in ones it might currently be out of reach.\n   Consider expressing it in terms of different operations that are better supported.\n3. The original goal was reduced to False and is thus invalid.";

/// `g.withContext x` in `M`.
fn with_mvar_context<R>(
    m: &mut ReifyM<'_>,
    g: &MVarId,
    f: impl FnOnce(&mut ReifyM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let decl = crate::meta::imports::mvar_id_get_decl(reify_meta(m), g.clone())?;
    let meta_ctx = crate::core::rt::core_m::copy_of(reify_meta(m).ctx())
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());

    let mut m2 = m.map_inner(|meta| meta.rebind(&meta_ctx));
    f(&mut m2)
}

/// `({} : LemmaState)`.
pub(crate) fn empty_lemma_state() -> LemmaState {
    use slean_rt::containers::HashMapExt;
    LemmaState::mk(
        LArray::from_vec(Vec::new()),
        HashMapExt::empty(),
        HashMapExt::empty(),
        HashMapExt::empty(),
    )
}

/// `reflectBV g`: the conjunction of the reflections (with their lemmas) of `g`'s propositional
/// hypotheses, its `proveFalse` and expression, and the hypotheses outside the fragment.
pub fn reflect_bv(m: &mut ReifyM<'_>, g: &MVarId) -> Res<ReflectionResult> {
    with_mvar_context(m, g, |m| {
        let hyps: Vec<FVarId> = crate::meta::tactic_util::get_prop_hyps(reify_meta(m))?;
        let mut sats: Vec<SatAtBVLogical> = Vec::new();
        let mut unused: HashSet<FVarId> = HashSetExt::empty();
        for hyp in hyps {
            crate::env::core_m_ops::check_system(
                reify_core(m),
                lean_obj::LString::new("bv_decide"),
            )?;
            let h = Expr::fvar(hyp.clone());
            let (reflected, lemmas) = lemma_m_run(m, empty_lemma_state(), |d| {
                crate::sym::bv_decide::reflect::reify::entry_sat_of(d, h)
            })?;
            match reflected.get() {
                Some(reflected) => {
                    sats.extend(lemmas.iter().cloned());
                    sats.push(reflected.clone());
                }
                None => unused = unused.insert(hyp),
            }
        }
        let Some((first, rest)) = sats.split_first() else {
            return crate::meta::imports::throw_error_meta(
                reify_meta(m),
                crate::core::rt::message::of_str(NO_HYPS),
            );
        };
        let sat = rest.iter().fold(first.clone(), |acc, s| {
            crate::sym::bv_decide::reflect::reify::sat_and(&acc, s)
        });
        let shared = Value::from_obj(share_common_pure(sat.bv_expr().clone().into_obj()));
        let expr = sat.expr().clone();
        let prove_false = prove_false_pap(sat).into_obj();
        Ok(ReflectionResult::mk(shared, prove_false, unused, expr))
    })
}

/// `reflectBV g`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.reflectBV", boxed)]
pub fn entry_reflect_bv(m: &mut ReifyM<'_>, g: MVarId) -> Res<ReflectionResult> {
    reflect_bv(m, &g)
}

// ----- `closeWithBVReflection`.

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
}

/// `toString` of a `BVLogicalExpr` (`BoolExpr.toString` at `BVPred`'s `ToString`), as
/// `closeWithBVReflection`'s trace interpolates it: slean-init's Rust (spec 002 FR29).
fn bv_logical_to_string(e: &Obj) -> lean_obj::LString {
    use slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::basic as bv;
    lean_obj::LString::new(&bv::bv_logical_expr_to_string(lean_obj::Value::cast_ref(e)))
}

/// `UnsatProver.Result.mk proof cert`: an UNSAT proof of the reflected expression and the
/// prover's certificate.
pub fn unsat_result(proof: Expr, cert: Obj) -> Obj {
    Obj::new_ctor(0, [proof.into_obj(), cert], 0).finish()
}

/// `(← getThe State).atoms` as `closeWithBVReflection` hands them to the prover: atom number ↦
/// (width, expression, synthetic), by `HashMap.ofList` over the atoms' list.
fn atoms_assignment(m: &mut ReifyM<'_>) -> AtomsAssignment {
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{AtomApi, StateApi};
    use slean_rt::containers::HashMapExt;
    let pairs: Vec<(Nat, Nat, Expr, bool)> = m.with_state(|s| {
        s.atoms().fold(Vec::new(), |mut v, k, a| {
            v.push((
                a.atom_number().clone(),
                a.width().clone(),
                k.clone(),
                a.synthetic(),
            ));
            v
        })
    });
    // `toList` is the fold order (`foldRev` consing), and `ofList` inserts in list order.
    let mut map = AtomsAssignment::empty();
    for (n, w, e, syn) in pairs {
        map = map.insert(
            n,
            lean_types::Prod::new(w, lean_types::Prod::new(e, lean_types::Boxed::new(syn))),
        );
    }
    map
}

/// `closeWithBVReflection g unsatProver`: in a fresh `M`, the goal reflected (`reflectBV`, under
/// its context) and handed to `unsatProver` with the atoms; on a proof, `g` is assigned
/// `proveFalse proof` and the prover's certificate returned.
pub fn close_with_bv_reflection(
    m: &mut MetaM<'_>,
    g: &MVarId,
    unsat_prover: impl FnOnce(
        &mut MetaM<'_>,
        &MVarId,
        &ReflectionResult,
        &AtomsAssignment,
    ) -> Res<Except<CounterExample, Obj>>,
) -> Res<Except<CounterExample, Obj>> {
    use crate::core::rt::message::{format_text, of_format, of_str};
    m_run(m, |m| {
        with_mvar_context(m, g, |m| {
            let rr = crate::core::rt::trace::with_trace_node(
                m,
                META_TACTIC_BV.get(),
                crate::core::rt::trace::default_trace_result,
                |_, _| Ok(of_str("Reflecting goal into BVLogicalExpr")),
                |m| reflect_bv(m, g),
                true,
                "",
            )?;
            crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
                let s = bv_logical_to_string(rr.bv_expr().as_obj());
                crate::m!(
                    "Reflected bv logical expression: ",
                    of_format(format_text(s))
                )
            })?;
            let atoms = atoms_assignment(m);
            let res = unsat_prover(reify_meta(m), g, &rr, &atoms)?;
            match res.view() {
                ExceptView::Ok { a0 } => {
                    let ctor = a0.ctor().expect("UnsatProver.Result is a constructor");
                    let proof = ctor.field(0).clone();
                    let cert = ctor.field(1).clone();
                    let prove_false = Closure::from_obj(rr.prove_false().clone())
                        .call(m, vec![proof])
                        .map_err(Exception::from_obj)?;
                    crate::meta::imports::mvar_id_assign(
                        reify_meta(m),
                        g.clone(),
                        Expr::from_obj(prove_false),
                    )?;
                    Ok(Except::ok(cert))
                }
                ExceptView::Error { a0 } => Ok(Except::error(a0.clone())),
                ExceptView::_Phantom(..) => unreachable!(),
            }
        })
    })
}

/// `closeWithBVReflection g unsatProver`, its prover the Lean closure compiled code passes.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.closeWithBVReflection", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn entry_close_with_bv_reflection(
    m: &mut MetaM<'_>,
    g: MVarId,
    unsat_prover: Obj,
) -> Res<Except<CounterExample, Obj>> {
    close_with_bv_reflection(m, &g, |meta, g, rr, atoms| {
        let r = Closure::from_obj(unsat_prover)
            .call(
                meta,
                vec![
                    g.clone().into_obj(),
                    rr.clone().into_obj(),
                    atoms.clone().into_obj(),
                ],
            )
            .map_err(Exception::from_obj)?;
        Ok(Value::from_obj(r))
    })
}
