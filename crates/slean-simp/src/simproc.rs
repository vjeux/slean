//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Simproc.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: running simprocs (`simprocCore`,
//! `simprocArrayCore`, the user simproc steps and their `dsimp` forms).

use crate::main::with_simp_index_config;
use crate::runtime::*;
use crate::types::{self as st, R, mk_result};
use lean_calls::lean as lc;
use lean_containers::PersistentHashSetExt;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::core::SumView;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::meta::discr_tree::types::DiscrTree;
use lean_types::lean::meta::tactic::simp::types::{
    SimprocEntry, SimprocEntryApi, SimprocOLeanEntryApi, Simprocs, SimprocsApi, StepView,
};
use lean_types::lean::meta::transform::{TransformStep, TransformStepApi, TransformStepView};
use slean_core::m;
use slean_core::rt::trace::{add_trace, is_tracing_enabled_for};
use slean_core::rt::views::*;

slean_core::static_name! {
    C_DEBUG_SIMP = "Debug.Meta.Tactic.simp";
}

/// `SimprocsArray`.
pub type SimprocsArray = LArray<Simprocs>;

fn trace_debug(m: &mut SimpM<'_>, msg: impl FnOnce() -> MessageData) -> R<()> {
    if is_tracing_enabled_for(m.meta_m().inner(), C_DEBUG_SIMP.get()) {
        add_trace(m.meta_m(), C_DEBUG_SIMP.get(), msg())?;
    }
    Ok(())
}

fn call_proc<T: Value>(m: &mut SimpM<'_>, proc: &Obj, e: Expr) -> R<T> {
    let f = lean_obj::closure::Closure::cast_ref(proc).clone();
    let r = f.call(m, vec![e.into_obj()]).map_err(Exception::from_obj)?;
    Ok(T::from_obj(r))
}

fn split_extra_args(e: &Expr, num_extra_args: usize) -> (Expr, Vec<Expr>) {
    let mut extra_args = Vec::with_capacity(num_extra_args);
    let mut e = e.clone();
    for _ in 0..num_extra_args {
        extra_args.push(lc::expr::app_arg_bang(&e));
        e = lc::expr::app_fn_bang(&e);
    }
    extra_args.reverse();
    (e, extra_args)
}

/// `DStep.addExtraArgs s extraArgs`.
pub fn dstep_add_extra_args(s: &TransformStep, extra_args: &[Expr]) -> TransformStep {
    let app = |e: &Expr| {
        extra_args
            .iter()
            .fold(e.clone(), |f, a| Expr::app(f, a.clone()))
    };
    match s.view() {
        TransformStepView::Visit { e } => TransformStep::visit(app(e)),
        TransformStepView::Done { e } => TransformStep::done(app(e)),
        TransformStepView::Continue { e_q } => match e_q.get() {
            None => TransformStep::r#continue(lean_types::Option::from_option(None)),
            Some(e) => TransformStep::r#continue(lean_types::Option::from_option(Some(app(e)))),
        },
    }
}

/// `SimprocEntry.try s numExtraArgs e`.
pub fn simproc_entry_try(
    m: &mut SimpM<'_>,
    s: &SimprocEntry,
    num_extra_args: usize,
    e: &Expr,
) -> R<Step> {
    let (e, extra_args) = split_extra_args(e, num_extra_args);
    match s.proc().view() {
        SumView::Inl { val: proc } => {
            let step: Step = call_proc(m, proc, e)?;
            st::step_add_extra_args(m.meta_m(), &step, &extra_args)
        }
        SumView::Inr { val: proc } => {
            let step: TransformStep = call_proc(m, proc, e)?;
            st::step_add_extra_args(m.meta_m(), &st::transform_step_to_step(&step), &extra_args)
        }
        _ => unreachable!("Sum: a constructor"),
    }
}

/// `SimprocEntry.tryD s numExtraArgs e`.
pub fn simproc_entry_try_d(
    m: &mut SimpM<'_>,
    s: &SimprocEntry,
    num_extra_args: usize,
    e: &Expr,
) -> R<TransformStep> {
    let (e, extra_args) = split_extra_args(e, num_extra_args);
    match s.proc().view() {
        SumView::Inl { .. } => Ok(TransformStep::r#continue(lean_types::Option::from_option(
            None,
        ))),
        SumView::Inr { val: proc } => {
            let step: TransformStep = call_proc(m, proc, e)?;
            Ok(dstep_add_extra_args(&step, &extra_args))
        }
        _ => unreachable!("Sum: a constructor"),
    }
}

fn erased_contains(erased: &Obj, n: &Name) -> bool {
    PersistentHashSet::<Name>::cast_ref(erased).contains(n)
}

fn origin_decl_post(
    n: Name,
    post: bool,
) -> lean_types::lean::meta::tactic::simp::simp_theorems::Origin {
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
    lean_types::lean::meta::tactic::simp::simp_theorems::Origin::decl(n, post, false)
}

/// `simprocCore post s erased e`.
pub fn simproc_core(
    m: &mut SimpM<'_>,
    post: bool,
    s: &DiscrTree<SimprocEntry>,
    erased: &Obj,
    e: &Expr,
) -> R<Step> {
    let candidates = with_simp_index_config(m, |m| {
        slean_meta::discr_tree::main::get_match_with_extra(m.meta_m(), s, e.clone())
    })?;
    if candidates.is_empty() {
        let tag = if post { "post" } else { "pre" };
        trace_debug(m, || m!("no ", tag, "-simprocs found for ", e.clone()))?;
        return Ok(Step::r#continue(lean_types::Option::from_option(None)));
    }
    for c in candidates.iter() {
        let entry = c.fst();
        let num_extra_args = c.snd().to_small().unwrap_or(usize::MAX);
        let decl_name = entry.to_simproc_o_lean_entry().decl_name().clone();
        if erased_contains(erased, &decl_name) {
            continue;
        }
        let step = simproc_entry_try(m, entry, num_extra_args, e)?;
        let r = match step.view() {
            StepView::Visit { e: r } | StepView::Done { r } => Some(r.clone()),
            StepView::Continue { e_q } => e_q.get().cloned(),
        };
        if let Some(r) = r {
            trace_debug(m, || {
                m!("simproc result ", e.clone(), " => ", r.expr().clone())
            })?;
            st::record_simp_theorem(m, origin_decl_post(decl_name, post))?;
            return Ok(step);
        }
    }
    Ok(Step::r#continue(lean_types::Option::from_option(None)))
}

/// `dsimprocCore post s erased e`.
pub fn dsimproc_core(
    m: &mut SimpM<'_>,
    post: bool,
    s: &DiscrTree<SimprocEntry>,
    erased: &Obj,
    e: &Expr,
) -> R<TransformStep> {
    let candidates = with_simp_index_config(m, |m| {
        slean_meta::discr_tree::main::get_match_with_extra(m.meta_m(), s, e.clone())
    })?;
    if candidates.is_empty() {
        let tag = if post { "post" } else { "pre" };
        trace_debug(m, || m!("no ", tag, "-simprocs found for ", e.clone()))?;
        return Ok(TransformStep::r#continue(lean_types::Option::from_option(
            None,
        )));
    }
    for c in candidates.iter() {
        let entry = c.fst();
        let num_extra_args = c.snd().to_small().unwrap_or(usize::MAX);
        let decl_name = entry.to_simproc_o_lean_entry().decl_name().clone();
        if erased_contains(erased, &decl_name) {
            continue;
        }
        let step = simproc_entry_try_d(m, entry, num_extra_args, e)?;
        let e_new = match step.view() {
            TransformStepView::Visit { e } | TransformStepView::Done { e } => Some(e.clone()),
            TransformStepView::Continue { e_q } => e_q.get().cloned(),
        };
        if let Some(e_new) = e_new {
            trace_debug(m, || {
                m!("simproc result ", e.clone(), " => ", e_new.clone())
            })?;
            st::record_simp_theorem(m, origin_decl_post(decl_name, post))?;
            return Ok(step);
        }
    }
    Ok(TransformStep::r#continue(lean_types::Option::from_option(
        None,
    )))
}

/// `simprocArrayCore post ss e`.
pub fn simproc_array_core(m: &mut SimpM<'_>, post: bool, ss: &SimprocsArray, e: &Expr) -> R<Step> {
    let mut found = false;
    let mut e = e.clone();
    let mut proof: Option<Expr> = None;
    let mut cache = true;
    for s in ss.iter() {
        let tree = if post { s.post() } else { s.pre() };
        let step = simproc_core(m, post, tree, s.erased(), &e)?;
        match step.view() {
            StepView::Visit { e: r } => {
                return Ok(Step::visit(st::mk_eq_trans_opt_proof_result(
                    m.meta_m(),
                    proof,
                    cache,
                    r.clone(),
                )?));
            }
            StepView::Done { r } => {
                return Ok(Step::done(st::mk_eq_trans_opt_proof_result(
                    m.meta_m(),
                    proof,
                    cache,
                    r.clone(),
                )?));
            }
            StepView::Continue { e_q } => {
                if let Some(r) = e_q.get() {
                    e = r.expr().clone();
                    proof = slean_meta::app_builder::exports::mk_eq_trans_q(
                        m.meta_m(),
                        lean_types::Option::from_option(proof),
                        r.proof_q().clone(),
                    )?
                    .get()
                    .cloned();
                    cache = cache && r.cache();
                    found = true;
                }
            }
        }
    }
    if found {
        // `{ expr := e, proof? }`: Lean leaves `cache` at its default here.
        Ok(Step::r#continue(lean_types::Option::from_option(Some(
            mk_result(e, proof, true),
        ))))
    } else {
        Ok(Step::r#continue(lean_types::Option::from_option(None)))
    }
}

/// `dsimprocArrayCore post ss e`.
pub fn dsimproc_array_core(
    m: &mut SimpM<'_>,
    post: bool,
    ss: &SimprocsArray,
    e: &Expr,
) -> R<TransformStep> {
    let mut found = false;
    let mut e = e.clone();
    for s in ss.iter() {
        let tree = if post { s.post() } else { s.pre() };
        let step = dsimproc_core(m, post, tree, s.erased(), &e)?;
        match step.view() {
            TransformStepView::Visit { e } => return Ok(TransformStep::visit(e.clone())),
            TransformStepView::Done { e } => return Ok(TransformStep::done(e.clone())),
            TransformStepView::Continue { e_q } => {
                if let Some(e_new) = e_q.get() {
                    e = e_new.clone();
                    found = true;
                }
            }
        }
    }
    if found {
        Ok(TransformStep::r#continue(lean_types::Option::from_option(
            Some(e),
        )))
    } else {
        Ok(TransformStep::r#continue(lean_types::Option::from_option(
            None,
        )))
    }
}

/// `simprocs.get (← getOptions)`.
fn simprocs_enabled(m: &mut SimpM<'_>) -> bool {
    use lean_types::lean::data::options::OptionApi as _;
    let opt = lc::meta::tactic::simp::simproc::SIMPROCS.get();
    let opts = m.meta_m().options().clone();
    slean_core::rt::imports::options_get_bool(&opts, opt.name(), opt.def_value().get())
}

/// `userPreSimprocs s e`.
pub fn user_pre_simprocs(m: &mut SimpM<'_>, s: &SimprocsArray, e: &Expr) -> R<Step> {
    if !simprocs_enabled(m) {
        return Ok(Step::r#continue(lean_types::Option::from_option(None)));
    }
    simproc_array_core(m, false, s, e)
}

/// `userPostSimprocs s e`.
pub fn user_post_simprocs(m: &mut SimpM<'_>, s: &SimprocsArray, e: &Expr) -> R<Step> {
    if !simprocs_enabled(m) {
        return Ok(Step::r#continue(lean_types::Option::from_option(None)));
    }
    simproc_array_core(m, true, s, e)
}

/// `userPreDSimprocs s e`.
pub fn user_pre_dsimprocs(m: &mut SimpM<'_>, s: &SimprocsArray, e: &Expr) -> R<TransformStep> {
    if !simprocs_enabled(m) {
        return Ok(TransformStep::r#continue(lean_types::Option::from_option(
            None,
        )));
    }
    dsimproc_array_core(m, false, s, e)
}

/// `userPostDSimprocs s e`.
pub fn user_post_dsimprocs(m: &mut SimpM<'_>, s: &SimprocsArray, e: &Expr) -> R<TransformStep> {
    if !simprocs_enabled(m) {
        return Ok(TransformStep::r#continue(lean_types::Option::from_option(
            None,
        )));
    }
    dsimproc_array_core(m, true, s, e)
}

// ---------------------------------------------------------------------------------------------
// The simproc sets' accessors

fn name_set(o: &Obj) -> PersistentHashSet<Name> {
    Value::from_obj(o.clone())
}

/// `Simprocs.erase s declName`.
pub fn simprocs_erase(s: Simprocs, decl_name: &Name) -> Simprocs {
    let erased = name_set(s.erased()).insert(decl_name.clone());
    let names = name_set(s.simproc_names()).erase(decl_name);
    s.with_erased(erased.into_obj())
        .with_simproc_names(names.into_obj())
}

/// `SimprocsArray.erase ss declName`.
pub fn simprocs_array_erase(ss: LArray<Simprocs>, decl_name: &Name) -> LArray<Simprocs> {
    LArray::from_vec(
        ss.iter()
            .map(|s| simprocs_erase(s.clone(), decl_name))
            .collect(),
    )
}

/// `SimprocsArray.isErased ss declName`.
pub fn simprocs_array_is_erased(ss: &LArray<Simprocs>, decl_name: &Name) -> bool {
    ss.iter().any(|s| name_set(s.erased()).contains(decl_name))
}

fn scoped_state(
    ext: &lean_types::lean::scoped_env_extension::ScopedEnvExtension<
        lean_types::lean::meta::tactic::simp::types::SimprocOLeanEntry,
        lean_types::lean::meta::tactic::simp::types::SimprocEntry,
        Simprocs,
    >,
    env: lean_types::lean::environment::LeanEnvironment,
) -> Simprocs {
    use lean_types::lean::environment::EnvExtensionApi as _;
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    let async_mode = ext.ext().to_env_extension().async_mode().clone();
    lc::scoped_env_extension::get_state(
        lc::meta::tactic::simp::types::INST_INHABITED_SIMPROCS.get(),
        ext,
        env,
        &async_mode,
        false,
    )
}

/// `simpAttrNameToSimprocAttrName attrName`.
pub fn simp_attr_name_to_simproc_attr_name(attr_name: Name) -> Name {
    slean_core::static_name! {
        N_SIMP = "simp";
        N_SEVAL = "seval";
        N_SIMPROC_ATTR = "simprocAttr";
        N_SEVALPROC_ATTR = "sevalprocAttr";
    }
    if attr_name == *N_SIMP.get() {
        N_SIMPROC_ATTR.get().clone()
    } else if attr_name == *N_SEVAL.get() {
        N_SEVALPROC_ATTR.get().clone()
    } else {
        lean_calls::init::meta::defs::append_after(attr_name, lean_obj::LString::new("_proc"))
    }
}

/// `isBuiltinSimproc declName`: in `simprocDeclExt`'s builtin table.
pub fn is_builtin_simproc(
    env: lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
) -> bool {
    use lean_containers::HashMapExt as _;
    use lean_types::lean::environment::EnvExtensionApi as _;
    use lean_types::lean::meta::tactic::simp::simproc::SimprocDeclExtStateApi as _;
    let ext = lc::meta::tactic::simp::simproc::SIMPROC_DECL_EXT.get();
    let async_mode = {
        use lean_types::lean::environment::PersistentEnvExtensionApi as _;
        ext.to_env_extension().async_mode().clone()
    };
    let st = lc::environment::get_state(
        lc::meta::tactic::simp::simproc::INST_INHABITED_SIMPROC_DECL_EXT_STATE
            .get()
            .clone(),
        ext,
        env,
        &async_mode,
        Name::anonymous(),
        false,
    );
    st.builtin().contains(decl_name)
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    // The simproc sets' accessors.

    pub fn simprocs_erase(s: super::Simprocs, decl_name: Name) -> super::Simprocs {
        super::simprocs_erase(s, &decl_name)
    }
    pub fn simprocs_array_erase(
        ss: LArray<super::Simprocs>,
        decl_name: Name,
    ) -> LArray<super::Simprocs> {
        super::simprocs_array_erase(ss, &decl_name)
    }
    pub fn simprocs_array_is_erased(ss: &LArray<super::Simprocs>, decl_name: &Name) -> bool {
        super::simprocs_array_is_erased(ss, decl_name)
    }
    pub fn get_simprocs(m: &mut slean_core::rt::core_m::CoreM<'_>) -> R<super::Simprocs> {
        use slean_core::rt::core_m::CoreOps as _;
        Ok(super::scoped_state(
            lc::meta::tactic::simp::simproc::SIMPROC_EXTENSION.get(),
            m.env(),
        ))
    }
    pub fn get_seval_simprocs(m: &mut slean_core::rt::core_m::CoreM<'_>) -> R<super::Simprocs> {
        use slean_core::rt::core_m::CoreOps as _;
        Ok(super::scoped_state(
            lc::meta::tactic::simp::simproc::SIMPROC_S_EVAL_EXTENSION.get(),
            m.env(),
        ))
    }
    pub fn simproc_extension_get_simprocs(
        m: &mut slean_core::rt::core_m::CoreM<'_>,
        ext: &lean_types::lean::scoped_env_extension::ScopedEnvExtension<
            lean_types::lean::meta::tactic::simp::types::SimprocOLeanEntry,
            lean_types::lean::meta::tactic::simp::types::SimprocEntry,
            super::Simprocs,
        >,
    ) -> R<super::Simprocs> {
        use slean_core::rt::core_m::CoreOps as _;
        Ok(super::scoped_state(ext, m.env()))
    }
    pub fn simp_attr_name_to_simproc_attr_name(attr_name: Name) -> Name {
        super::simp_attr_name_to_simproc_attr_name(attr_name)
    }
    pub fn is_builtin_simproc(
        m: &mut slean_core::rt::core_m::CoreM<'_>,
        decl_name: &Name,
    ) -> R<bool> {
        use slean_core::rt::core_m::CoreOps as _;
        Ok(super::is_builtin_simproc(m.env(), decl_name))
    }
    pub fn is_simproc(m: &mut slean_core::rt::core_m::CoreM<'_>, decl_name: Name) -> R<bool> {
        Ok(
            lc::meta::tactic::simp::simproc::get_simproc_decl_keys_q(m, decl_name)?
                .get()
                .is_some(),
        )
    }
    use super::*;
    type St = R<Step>;
    type DSt = R<TransformStep>;

    pub fn simproc_entry_try(
        m: &mut SimpM<'_>,
        s: SimprocEntry,
        num_extra_args: &lean_obj::Nat,
        e: Expr,
    ) -> St {
        super::simproc_entry_try(m, &s, num_extra_args.to_small().unwrap_or(usize::MAX), &e)
    }
    pub fn simproc_entry_try_d(
        m: &mut SimpM<'_>,
        s: SimprocEntry,
        num_extra_args: &lean_obj::Nat,
        e: Expr,
    ) -> DSt {
        super::simproc_entry_try_d(m, &s, num_extra_args.to_small().unwrap_or(usize::MAX), &e)
    }
    pub fn simproc_core(
        m: &mut SimpM<'_>,
        post: bool,
        s: &DiscrTree<SimprocEntry>,
        erased: &Obj,
        e: Expr,
    ) -> St {
        super::simproc_core(m, post, s, erased, &e)
    }
    pub fn dsimproc_core(
        m: &mut SimpM<'_>,
        post: bool,
        s: &DiscrTree<SimprocEntry>,
        erased: &Obj,
        e: Expr,
    ) -> DSt {
        super::dsimproc_core(m, post, s, erased, &e)
    }
    pub fn simproc_array_core(m: &mut SimpM<'_>, post: bool, ss: &SimprocsArray, e: Expr) -> St {
        super::simproc_array_core(m, post, ss, &e)
    }
    pub fn dsimproc_array_core(m: &mut SimpM<'_>, post: bool, ss: &SimprocsArray, e: Expr) -> DSt {
        super::dsimproc_array_core(m, post, ss, &e)
    }
    pub fn user_pre_simprocs(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> St {
        super::user_pre_simprocs(m, s, &e)
    }
    pub fn user_post_simprocs(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> St {
        super::user_post_simprocs(m, s, &e)
    }
    pub fn user_pre_dsimprocs(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> DSt {
        super::user_pre_dsimprocs(m, s, &e)
    }
    pub fn user_post_dsimprocs(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> DSt {
        super::user_post_dsimprocs(m, s, &e)
    }
}
