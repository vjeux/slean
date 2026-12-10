//! Port of `reflectBV` from Lean v4.36.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Basic.lean`
//! (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0): the hypotheses reflected into one
//! `BVLogicalExpr`. `closeWithBVReflection` and `UnsatProver.map` stay compiled.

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
    let decl = slean_meta::imports::mvar_id_get_decl(
        m.inner_mut().inner_mut().inner_mut().inner_mut(),
        g.clone(),
    )?;
    let meta_ctx =
        slean_core::rt::core_m::copy_of(m.inner_mut().inner_mut().inner_mut().inner_mut().ctx())
            .with_lctx(decl.lctx().clone())
            .with_local_instances(decl.local_instances().clone());
    m.with_inner(
        |grind| grind.map_inner(|gl| gl.map_inner(|s| s.map_inner(|meta| meta.rebind(&meta_ctx)))),
        f,
    )
}

fn empty_lemma_state() -> LemmaState {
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
            lean_calls::lean::core_m::check_system(
                m.inner_mut()
                    .inner_mut()
                    .inner_mut()
                    .inner_mut()
                    .inner_mut(),
                lean_obj::LString::new("bv_decide"),
            )?;
            // `SatAtBVLogical.of hyp`, a pap of its (exported) code as the compiled `reflectBV` builds it.
            let x = sat_of_pap(hyp.clone().into_obj());
            let p = lean_calls::lean::meta::tactic::bv_decide::reflect::basic::lemma_m_run::<
                lean_types::Option<SatAtBVLogical>,
            >(m, x.into_obj(), empty_lemma_state())?;
            match p.fst().get() {
                Some(reflected) => {
                    sats.extend(p.snd().iter().cloned());
                    sats.push(reflected.clone());
                }
                None => unused = unused.insert(hyp),
            }
        }
        let Some((first, rest)) = sats.split_first() else {
            return slean_meta::imports::throw_error_meta(
                m.inner_mut().inner_mut().inner_mut().inner_mut(),
                slean_core::rt::message::of_str(NO_HYPS),
            );
        };
        let mut sat = first.clone();
        for s in rest {
            sat = lean_calls::lean::meta::tactic::bv_decide::reflect::sat_at_bv_logical::and(
                m,
                sat,
                s.clone(),
            )?;
        }
        let shared = Value::from_obj(share_common_pure(sat.bv_expr().clone().into_obj()));
        let sat = sat.with_bv_expr(shared);
        Ok(ReflectionResult::mk(sat, unused))
    })
}

/// `reflectBV g`.
pub fn entry_reflect_bv(m: &mut ReifyM<'_>, g: MVarId) -> Res<ReflectionResult> {
    reflect_bv(m, &g)
}

lean_obj::import! {
    /// `SatAtBVLogical.of h` as a `LemmaM` action.
    pap fn sat_of_pap(h: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_of___boxed" / 14;
}

// ----- `UnsatProver.map` and `closeWithBVReflection`.

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
}

lean_obj::import! {
    /// `toString` of a `BVLogicalExpr` (`BoolExpr.toString` at `BVPred`), as the compiled
    /// `closeWithBVReflection` specializes it.
    fn bv_logical_to_string(e: lean_obj::Obj) -> lean_obj::LString =
        "l_Std_Tactic_BVDecide_BoolExpr_toString___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0"(e);
}

/// `closeWithBVReflection g unsatProver`: the goal reflected (`reflectBV`, under its context) and
/// handed to `unsatProver`, in a fresh `LemmaM` run (its lemmas dropped).
pub fn close_with_bv_reflection(
    m: &mut ReifyM<'_>,
    g: &MVarId,
    unsat_prover: &lean_obj::closure::Closure,
) -> Res<lean_obj::Obj> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::meta::tactic::bv_decide::prover::basic::ReflectionResultApi;
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::SatAtBVLogicalApi;
    use slean_core::rt::message::{format_text, of_format, of_str};
    with_mvar_context(m, g, |m| {
        let (r, _state) =
            lean_obj::monad::StateLayer::run(empty_lemma_state(), m.reborrow(), |l| {
                let mut l = l.reborrow();
                let rr = slean_core::rt::trace::with_trace_node(
                    &mut l,
                    META_TACTIC_BV.get(),
                    slean_core::rt::trace::default_trace_result,
                    |_, _| Ok(of_str("Reflecting goal into BVLogicalExpr")),
                    |l| reflect_bv(l.inner_mut(), g),
                    true,
                    "",
                )?;
                slean_core::rt::trace::trace(&mut l, META_TACTIC_BV.get(), || {
                    let s = bv_logical_to_string(rr.sat_expr().bv_expr().clone().into_obj());
                    slean_core::m!(
                        "Reflected bv logical expression: ",
                        of_format(format_text(s))
                    )
                })?;
                unsat_prover
                    .call(&mut l, vec![g.clone().into_obj(), rr.into_obj()])
                    .map_err(Exception::from_obj)
            });
        r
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
