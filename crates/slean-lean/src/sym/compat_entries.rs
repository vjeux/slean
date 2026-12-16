//! Multi-version C-ABI compatibility entry trampolines for `slean-sym` (spec 036 FR2, FR4).
//!
//! Referenced only from `crates/slean-sym/ports-compat.txt` on non-default Lean versions.

#![forbid(unsafe_code)]

slean_version::if_lt_4_36! {
    use lean_obj::{LArray, LString, Nat, Obj, Value as _};
    use lean_types::init::prelude::{Except, ExceptApi as _, FinApi as _, Name};
    use lean_types::lean::exception::Exception;
    use lean_types::lean::expr::{Expr, FVarId, MVarId};
    use lean_types::lean::meta::sym::d_simp::d_simp_m::Result as DSimpResult;
    use lean_types::lean::meta::tactic::bv_decide::counterexample::CounterExample;
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{Mode, PreProcessContext};
    use lean_types::lean::meta::tactic::bv_decide::prover::basic::{
        ReflectionResult, Result as ProverResult, ResultApi as ProverResultApi,
    };
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
        ReifiedBVExpr, ReifiedBVLogical, ReifiedBVPred,
    };
    use lean_types::lean::meta::tactic::bv_decide::tactic_context::{
        TacticContext, TacticContextApi as _,
    };
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    use lean_types::lean_std::data::tree_set::basic::TreeSet;
    use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
        BVBit, BVBitApi as _, PackedBitVec,
    };
    use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfig;
    use lean_types::monad::{DSimpM, MetaM, PreProcessM, ReifyM};
    use lean_types::{Boxed, BoxedApi as _, Option as LOption, Prod, ProdApi as _};

    type Res<T> = Result<T, Exception>;
    type AtomMap = HashMap<Nat, Prod<Nat, Prod<Expr, Boxed<bool>>>>;

    pub fn d_simp_zeta_delta(
        d: &mut DSimpM<'_>,
        to_unfold: &TreeSet<FVarId>,
        e: Expr,
    ) -> Res<DSimpResult> {
        crate::sym::d_simp::reduce::zeta_delta(d, to_unfold.clone(), e)
    }

    pub fn get_simp_theorem_names(m: &mut MetaM<'_>, decl_name: Name) -> Res<LArray<Name>> {
        let (mut thms, unfold_q) =
            crate::sym::simp::theorems::get_simp_theorem_names_parts(m, &decl_name)?;
        if let Some(u) = unfold_q {
            thms.push(u);
        }
        Ok(LArray::from_vec(thms))
    }

    pub fn reconstruct_counter_example(
        cache: HashMap<BVBit, Nat>,
        assignment: &LArray<Prod<Boxed<bool>, Nat>>,
        _num_vars: &Nat,
        atoms: &AtomMap,
    ) -> LArray<Prod<Expr, PackedBitVec>> {
        let bits = lean_containers::hash_map::raw::fold(cache.obj(), Vec::new(), |mut v, k, idx| {
            let bit = BVBit::cast_ref(k);
            let idx = Nat::cast_ref(idx);
            let idx_usize = idx.to_u64().map_or(usize::MAX, |n| n as usize);
            v.push((idx_usize, bit.var().clone(), bit.idx().val().clone()));
            v
        });
        let raw = crate::sym::bv_decide::counterexample::reconstruct_counter_example_of_bits(
            bits.into_iter(),
            assignment,
            atoms,
        );
        let filtered: Vec<_> = raw
            .iter()
            .filter(|p| !p.snd().fst().get())
            .map(|p| Prod::new(p.fst().clone(), p.snd().snd().clone()))
            .collect();
        LArray::from_vec(filtered)
    }

    pub fn bv_normalize(p: &mut PreProcessM<'_>) -> Res<bool> {
        crate::sym::bv_decide::normalize::bv_normalize(p, None)
    }

    pub fn pre_process_context_new(mode: Mode, config: BVDecideConfig) -> PreProcessContext {
        crate::sym::bv_decide::normalize::basic::pre_process_context_new(&mode, &config, None)
    }

    pub fn lrat_checker(
        m: &mut MetaM<'_>,
        ctx: TacticContext,
        _goal: &MVarId,
        rr: ReflectionResult,
        _atoms: &AtomMap,
    ) -> Res<Except<CounterExample, ProverResult<Obj>>> {
        let trim = ctx.config().view().trim_proofs;
        let cert =
            crate::sym::bv_decide::lrat::cert::of_file(m.inner_mut(), ctx.lrat_path(), trim)?;
        let proof =
            crate::sym::bv_decide::prover::bitblast::to_reflection_proof_compat(m, &cert, &ctx, &rr)?;
        Ok(Except::ok(ProverResult::mk(proof, Obj::boxed(0))))
    }

    pub fn lrat_bitblaster(
        m: &mut MetaM<'_>,
        ctx: TacticContext,
        goal: MVarId,
        rr: ReflectionResult,
        atoms: &AtomMap,
    ) -> Res<Except<CounterExample, ProverResult<LString>>> {
        crate::sym::bv_decide::prover::bitblast::lrat_bitblaster_v35(m, &ctx, &goal, &rr, atoms)
    }

    pub fn bit_vec_atom(
        m: &mut ReifyM<'_>,
        e: Expr,
        synthetic: bool,
    ) -> Res<LOption<ReifiedBVExpr>> {
        let (r, _) = crate::sym::bv_decide::reflect::basic::lemma_m_run(
            m,
            crate::sym::bv_decide::prover::basic::empty_lemma_state(),
            |l| crate::sym::bv_decide::reflect::reify::entry_bit_vec_atom(l, e, synthetic),
        )?;
        Ok(r)
    }

    pub fn logical_bool_atom(m: &mut ReifyM<'_>, e: Expr) -> Res<LOption<ReifiedBVLogical>> {
        let (r, _) = crate::sym::bv_decide::reflect::basic::lemma_m_run(
            m,
            crate::sym::bv_decide::prover::basic::empty_lemma_state(),
            |l| crate::sym::bv_decide::reflect::reify::entry_logical_bool_atom(l, e),
        )?;
        Ok(r)
    }

    pub fn pred_bool_atom(m: &mut ReifyM<'_>, e: Expr) -> Res<LOption<ReifiedBVPred>> {
        let (r, _) = crate::sym::bv_decide::reflect::basic::lemma_m_run(
            m,
            crate::sym::bv_decide::prover::basic::empty_lemma_state(),
            |l| crate::sym::bv_decide::reflect::reify::entry_pred_bool_atom(l, e),
        )?;
        Ok(r)
    }

    pub fn go_bv_lit(m: &mut ReifyM<'_>, e: Expr) -> Res<LOption<ReifiedBVExpr>> {
        let (r, _) = crate::sym::bv_decide::reflect::basic::lemma_m_run(
            m,
            crate::sym::bv_decide::prover::basic::empty_lemma_state(),
            |l| crate::sym::bv_decide::reflect::reify::entry_go_bv_lit(l, e),
        )?;
        Ok(r)
    }
}
