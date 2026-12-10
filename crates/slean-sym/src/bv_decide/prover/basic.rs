//! Port of `reflectBV` from Lean v4.36.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Basic.lean`
//! (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0): the hypotheses reflected into one
//! `BVLogicalExpr`. `closeWithBVReflection` and `UnsatProver.map` stay compiled.

use lean_containers::HashSetExt;
use lean_obj::closure::Closure;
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
use lean_types::monad::{LemmaFamily, ReifyM};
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
            let h = hyp.clone();
            let x = Closure::from_monadic_fn::<LemmaFamily>(0, move |d, _| {
                lean_calls::lean::meta::tactic::bv_decide::reflect::sat_at_bv_logical::of(
                    d,
                    h.clone(),
                )
                .map(Value::into_obj)
                .map_err(Value::into_obj)
            });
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
