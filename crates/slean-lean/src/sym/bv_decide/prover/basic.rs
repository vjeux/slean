//! Port of `reflectBV` from Lean v4.36.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Basic.lean`
//! (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0): the hypotheses reflected into one
//! `BVLogicalExpr`, the goal closed by a prover over it, and the provers' `map`.

use lean_containers::HashSetExt;
use lean_obj::{LArray, Value};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::Hyp;
use lean_types::lean::meta::tactic::bv_decide::prover::basic::{
    ReflectionResult, ReflectionResultApi,
};
use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
    ContextApi, LemmaState, LemmaStateApi, SatAtBVLogical, SatAtBVLogicalApi,
};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::ReifyM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

lean_obj::import! {
    /// `ShareCommon.shareCommon` (its reduced form).
    fn share_common_pure(a: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_ShareCommon_shareCommon___redArg";
}

const NO_HYPS: &str = "None of the hypotheses are in the supported BitVec fragment after applying preprocessing.\nThere are three potential reasons for this:\n1. If you are using custom BitVec constructs simplify them to built-in ones.\n2. If your problem is using only built-in ones it might currently be out of reach.\n   Consider expressing it in terms of different operations that are better supported.\n3. The original goal was reduced to False and is thus invalid.";

/// `g.withContext x` in `ReifyM`.
fn with_mvar_context<R>(
    m: &mut ReifyM<'_>,
    g: &MVarId,
    f: impl FnOnce(&mut ReifyM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let decl = crate::meta::imports::mvar_id_get_decl(
        crate::sym::bv_decide::reflect::basic::reify_meta(m),
        g.clone(),
    )?;
    let meta_ctx = crate::core::rt::core_m::copy_of(
        crate::sym::bv_decide::reflect::basic::reify_meta(m).ctx(),
    )
    .with_lctx(decl.lctx().clone())
    .with_local_instances(decl.local_instances().clone());
    slean_version::if_else_ge_4_36!({
        m.with_inner(
            |grind| grind.map_inner(|gl| gl.map_inner(|s| s.map_inner(|meta| meta.rebind(&meta_ctx)))),
            f,
        )
    } else {
        m.with_inner(|s| s.map_inner(|meta| meta.rebind(&meta_ctx)), f)
    })
}

pub(crate) fn empty_lemma_state() -> LemmaState {
    use lean_containers::HashMapExt;
    LemmaState::mk(
        LArray::from_vec(Vec::new()),
        HashMapExt::empty(),
        HashMapExt::empty(),
        HashMapExt::empty(),
    )
}

/// `reflectBV g`: the conjunction of the hypotheses' reflections (with their lemmas), and the
/// hypotheses outside the fragment.
pub fn reflect_bv(m: &mut ReifyM<'_>, g: &MVarId) -> Res<ReflectionResult> {
    with_mvar_context(m, g, |m| {
        let hyps: Vec<Hyp> = m.ctx().hypotheses().iter().cloned().collect();
        let mut sats: Vec<SatAtBVLogical> = Vec::new();
        let mut unused: HashSet<Hyp> = HashSetExt::empty();
        for hyp in hyps {
            crate::env::core_m_ops::check_system(
                crate::sym::bv_decide::reflect::basic::reify_core(m),
                lean_obj::LString::new("bv_decide"),
            )?;
            let h = hyp.clone();
            let (reflected, lemmas) =
                crate::sym::bv_decide::reflect::basic::lemma_m_run(m, empty_lemma_state(), |d| {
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
                crate::sym::bv_decide::reflect::basic::reify_meta(m),
                crate::core::rt::message::of_str(NO_HYPS),
            );
        };
        let mut sat = first.clone();
        for s in rest {
            sat = crate::sym::bv_decide::reflect::reify::entry_sat_and(m, sat, s.clone())?;
        }
        let shared = Value::from_obj(share_common_pure(sat.bv_expr().clone().into_obj()));
        let sat = sat.with_bv_expr(shared);
        Ok(slean_version::if_else_ge_4_36!({
            ReflectionResult::mk(sat, unused)
        } else {
            {
                let bv_expr = sat.bv_expr().clone();
                let expr = sat.expr().clone();
                let sat_for_cl = sat.into_obj();
                let prove_false = lean_obj::closure::Closure::from_monadic_fn_with::<
                    lean_types::monad::ReifyFamily,
                >(vec![sat_for_cl], 1, |r, caps, mut args| {
                    let proof = lean_types::lean::expr::Expr::from_obj(
                        args.pop().expect("proof argument"),
                    );
                    let sat = SatAtBVLogical::cast_ref(&caps[0]).clone();
                    crate::sym::bv_decide::reflect::reify::entry_prove_false(r, sat, proof)
                        .map(Value::into_obj)
                        .map_err(Value::into_obj)
                })
                .into_obj();
                ReflectionResult::mk(bv_expr, prove_false, unused, expr)
            }
        }))
    })
}

/// `reflectBV g`.
pub fn entry_reflect_bv(m: &mut ReifyM<'_>, g: MVarId) -> Res<ReflectionResult> {
    reflect_bv(m, &g)
}

// ----- `UnsatProver.map` and `closeWithBVReflection`.

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
}

slean_version::if_4_36! {
    /// `toString` of a `BVLogicalExpr` (`BoolExpr.toString` at `BVPred`'s `ToString`), as
    /// `closeWithBVReflection` calls it: slean-init's Rust on v4.36 (spec 002 FR29: no compiled
    /// `toString`).
    fn bv_logical_to_string(e: lean_obj::Obj) -> lean_obj::LString {
        use slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::basic as bv;
        lean_obj::LString::new(&bv::bv_logical_expr_to_string(lean_obj::Value::cast_ref(&e)))
    }
}

// `bv_logical_to_string` by Std's compiled code, where slean-init's sat ports are held (spec 036
// FR4: they are v4.36's).
#[allow(unused_macros)]
macro_rules! compiled_bv_logical_to_string {
    () => {
        lean_obj::import! {
            /// `Std.Tactic.BVDecide.BoolExpr.toString` (Std's compiled generic, `_redArg`: the
            /// `ToString` instance of the atoms, then the expression).
            fn bool_expr_to_string(inst: lean_obj::Obj, e: lean_obj::Obj) -> lean_obj::LString =
                "l_Std_Tactic_BVDecide_BoolExpr_toString___redArg"(inst, e);
        }

        lean_obj::global! {
            /// `Std.Tactic.BVDecide.BVPred.instToString`.
            pub static BV_PRED_INST_TO_STRING: lean_obj::Obj = "l_Std_Tactic_BVDecide_BVPred_instToString";
        }

        fn bv_logical_to_string(e: lean_obj::Obj) -> lean_obj::LString {
            bool_expr_to_string(BV_PRED_INST_TO_STRING.get().clone(), e)
        }
    };
}
slean_version::if_lt_4_36! { compiled_bv_logical_to_string!(); }
slean_version::if_ge_4_37! { compiled_bv_logical_to_string!(); }

/// `closeWithBVReflection g unsatProver`: the goal reflected (`reflectBV`, under its context) and
/// handed to `unsatProver`, in a fresh `LemmaM` run (its lemmas dropped).
pub fn close_with_bv_reflection(
    m: &mut ReifyM<'_>,
    g: &MVarId,
    unsat_prover: &lean_obj::closure::Closure,
) -> Res<lean_obj::Obj> {
    use crate::core::rt::message::{format_text, of_format, of_str};
    use lean_types::lean::meta::tactic::bv_decide::prover::basic::ReflectionResultApi;
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::SatAtBVLogicalApi;
    with_mvar_context(m, g, |m| {
        let (r, _lemmas) = crate::sym::bv_decide::reflect::basic::lemma_m_run(
            m,
            empty_lemma_state(),
            |l| {
                let rr = crate::core::rt::trace::with_trace_node(
                    l,
                    META_TACTIC_BV.get(),
                    crate::core::rt::trace::default_trace_result,
                    |_, _| Ok(of_str("Reflecting goal into BVLogicalExpr")),
                    |l| reflect_bv(l.inner_mut(), g),
                    true,
                    "",
                )?;
                crate::core::rt::trace::trace(l, META_TACTIC_BV.get(), || {
                    let bv_expr = slean_version::if_else_ge_4_36!({
                        rr.sat_expr().bv_expr().clone()
                    } else {
                        rr.bv_expr().clone()
                    });
                    let s = bv_logical_to_string(bv_expr.into_obj());
                    crate::m!(
                        "Reflected bv logical expression: ",
                        of_format(format_text(s))
                    )
                })?;
                slean_version::if_else_ge_4_36!({
                    unsat_prover
                        .call(l, vec![g.clone().into_obj(), rr.into_obj()])
                        .map_err(Exception::from_obj)
                } else {
                    {
                        use lean_types::init::prelude::{Except, ExceptApi as _, ExceptView};
                        use lean_types::lean::meta::tactic::bv_decide::prover::basic::{
                            Result as ProverResult, ResultApi as _,
                        };
                        let atoms = crate::sym::bv_decide::reflect::basic::atoms_assignment_map(
                            l.inner_mut(),
                        );
                        let res_obj = unsat_prover
                            .call(
                                crate::sym::bv_decide::reflect::basic::reify_meta(l.inner_mut()),
                                vec![
                                    g.clone().into_obj(),
                                    rr.clone().into_obj(),
                                    atoms.into_obj(),
                                ],
                            )
                            .map_err(Exception::from_obj)?;
                        let ex = Except::<
                            lean_types::lean::meta::tactic::bv_decide::counterexample::CounterExample,
                            ProverResult<lean_obj::Obj>,
                        >::from_obj(res_obj);
                        match ex.view() {
                            ExceptView::Ok { a0: res } => {
                                let proof = res.proof().clone();
                                let cert = res.cert().clone();
                                let prove_false = lean_obj::closure::Closure::from_obj(
                                    rr.prove_false().clone(),
                                )
                                .call(l.inner_mut(), vec![proof.into_obj()])
                                .map_err(Exception::from_obj)?;
                                crate::meta::imports::mvar_id_assign(
                                    crate::sym::bv_decide::reflect::basic::reify_meta(l.inner_mut()),
                                    g.clone(),
                                    lean_types::lean::expr::Expr::from_obj(prove_false),
                                )?;
                                Ok(Except::<
                                    lean_types::lean::meta::tactic::bv_decide::counterexample::CounterExample,
                                    lean_obj::Obj,
                                >::ok(cert)
                                .into_obj())
                            }
                            ExceptView::Error { a0: cex } => Ok(Except::<
                                lean_types::lean::meta::tactic::bv_decide::counterexample::CounterExample,
                                lean_obj::Obj,
                            >::error(cex.clone())
                            .into_obj()),
                            ExceptView::_Phantom(..) => unreachable!(),
                        }
                    }
                })
            },
        )?;
        Ok(r)
    })
}

/// `closeWithBVReflection g unsatProver`.
pub fn entry_close_with_bv_reflection(
    m: &mut ReifyM<'_>,
    g: MVarId,
    unsat_prover: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    close_with_bv_reflection(m, &g, &lean_obj::closure::Closure::from_obj(unsat_prover))
}

/// `UnsatProver.map f x g r`: `x g r`, its `.ok` value mapped by `f`.
pub fn entry_unsat_prover_map(
    l: &mut lean_types::monad::LemmaM<'_>,
    f: lean_obj::Obj,
    x: lean_obj::Obj,
    g: MVarId,
    r: lean_types::lean::meta::tactic::bv_decide::prover::basic::ReflectionResult,
) -> Res<lean_obj::Obj> {
    use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
    let res = lean_obj::closure::Closure::from_obj(x)
        .call(l, vec![g.into_obj(), r.into_obj()])
        .map_err(Exception::from_obj)?;
    let res: Except<lean_obj::Obj, lean_obj::Obj> = lean_obj::Value::from_obj(res);
    Ok(match res.view() {
        ExceptView::Ok { a0 } => {
            let v = lean_obj::closure::Closure::from_obj(f).apply1(a0.clone());
            Except::<lean_obj::Obj, lean_obj::Obj>::ok(v).into_obj()
        }
        ExceptView::Error { .. } | ExceptView::_Phantom(..) => res.into_obj(),
    })
}
