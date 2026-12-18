//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Simproc.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: running simprocs (`simprocCore`,
//! `simprocArrayCore`, the user simproc steps and their `dsimp` forms).

use crate::core::rt::trace::{add_trace, is_tracing_enabled_for};
use crate::core::rt::views::*;
use crate::m;
use crate::simp::main::with_simp_index_config;
use crate::simp::runtime::*;
use crate::simp::types::{self as st, R, mk_result};
use lean_obj::{LArray, Obj, Value};
use lean_types::init::core::SumView;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::meta::discr_tree::types::DiscrTree;
use lean_types::lean::meta::tactic::simp::types::{
    SimprocEntry, SimprocEntryApi, SimprocOLeanEntryApi, Simprocs, SimprocsApi, StepView,
};
use lean_types::lean::meta::transform::{TransformStep, TransformStepApi, TransformStepView};
use slean_rt::containers::PersistentHashSetExt;

crate::static_name! {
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
        extra_args.push(crate::data::vocab::expr::app_arg_bang(&e));
        e = crate::data::vocab::expr::app_fn_bang(&e);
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
        crate::meta::discr_tree::main::get_match_with_extra(m.meta_m(), s, e.clone())
    })?;
    if candidates.is_empty() {
        let tag = if post { "post" } else { "pre" };
        trace_debug(m, || m!("no ", tag, "-simprocs found for ", e.clone()))?;
        return Ok(Step::r#continue(lean_types::Option::from_option(None)));
    }

    simproc_core_all(m, post, erased, e, &candidates)
}

/// [`simproc_core`]'s loop: each candidate tried in turn on the current expression; a `.visit` or
/// `.done` ends it (its proof chained after the rewrites so far), a `.continue` with a result
/// rewrites the expression and goes on.
fn simproc_core_all(
    m: &mut SimpM<'_>,
    post: bool,
    erased: &Obj,
    e: &Expr,
    candidates: &LArray<lean_types::Prod<SimprocEntry, Nat>>,
) -> R<Step> {
    let mut e = e.clone();
    let mut proof: Option<Expr> = None;
    let mut found = false;
    let mut cache = true;
    for c in candidates.iter() {
        let entry = c.fst();
        let num_extra_args = c.snd().to_small().unwrap_or(usize::MAX);
        let decl_name = entry.to_simproc_o_lean_entry().decl_name().clone();
        if erased_contains(erased, &decl_name) {
            continue;
        }
        let step = simproc_entry_try(m, entry, num_extra_args, &e)?;
        match step.view() {
            StepView::Visit { e: r } | StepView::Done { r } => {
                let done = matches!(step.view(), StepView::Done { .. });
                trace_debug(m, || {
                    m!("simproc result ", e.clone(), " => ", r.expr().clone())
                })?;
                st::record_simp_theorem(m, origin_decl_post(decl_name, post))?;
                let r = st::mk_eq_trans_opt_proof_result(m.meta_m(), proof, cache, r.clone())?;
                return Ok(if done { Step::done(r) } else { Step::visit(r) });
            }
            StepView::Continue { e_q } => {
                if let Some(r) = e_q.get().cloned() {
                    trace_debug(m, || {
                        m!("simproc result ", e.clone(), " => ", r.expr().clone())
                    })?;
                    st::record_simp_theorem(m, origin_decl_post(decl_name, post))?;
                    e = r.expr().clone();
                    proof = crate::meta::app_builder::mk_eq_trans_q(
                        m.meta_m(),
                        proof,
                        st::proof_of(&r),
                    )?;
                    cache = cache && r.cache();
                    found = true;
                }
            }
        }
    }
    Ok(Step::r#continue(lean_types::Option::from_option(
        found.then(|| mk_result(e, proof, cache)),
    )))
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
        crate::meta::discr_tree::main::get_match_with_extra(m.meta_m(), s, e.clone())
    })?;
    if candidates.is_empty() {
        let tag = if post { "post" } else { "pre" };
        trace_debug(m, || m!("no ", tag, "-simprocs found for ", e.clone()))?;
        return Ok(TransformStep::r#continue(lean_types::Option::from_option(
            None,
        )));
    }

    dsimproc_core_all(m, post, erased, e, &candidates)
}

/// [`dsimproc_core`]'s loop: each candidate tried in turn on the current expression; a `.visit`
/// or `.done` ends it, a `.continue` with a result rewrites the expression and goes on.
fn dsimproc_core_all(
    m: &mut SimpM<'_>,
    post: bool,
    erased: &Obj,
    e: &Expr,
    candidates: &LArray<lean_types::Prod<SimprocEntry, Nat>>,
) -> R<TransformStep> {
    let mut e = e.clone();
    let mut found = false;
    for c in candidates.iter() {
        let entry = c.fst();
        let num_extra_args = c.snd().to_small().unwrap_or(usize::MAX);
        let decl_name = entry.to_simproc_o_lean_entry().decl_name().clone();
        if erased_contains(erased, &decl_name) {
            continue;
        }
        let step = simproc_entry_try_d(m, entry, num_extra_args, &e)?;
        match step.view() {
            TransformStepView::Visit { e: e_new } | TransformStepView::Done { e: e_new } => {
                trace_debug(m, || {
                    m!("simproc result ", e.clone(), " => ", e_new.clone())
                })?;
                st::record_simp_theorem(m, origin_decl_post(decl_name, post))?;
                return Ok(step);
            }
            TransformStepView::Continue { e_q } => {
                if let Some(e_new) = e_q.get().cloned() {
                    trace_debug(m, || {
                        m!("simproc result ", e.clone(), " => ", e_new.clone())
                    })?;
                    st::record_simp_theorem(m, origin_decl_post(decl_name, post))?;
                    e = e_new;
                    found = true;
                }
            }
        }
    }
    Ok(TransformStep::r#continue(lean_types::Option::from_option(
        found.then_some(e),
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
                    proof = crate::meta::app_builder::exports::mk_eq_trans_q(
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
    let opt = crate::lean_globals::lean::meta::tactic::simp::simproc::SIMPROCS.get();
    let opts = m.meta_m().options().clone();
    crate::data::data::options::get_bool(&opts, opt.name(), opt.def_value().get())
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
    crate::core::rt::compat::scoped_ext_get_state(
        crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_SIMPROCS.get(),
        ext,
        env,
        &async_mode,
    )
}

/// `simpAttrNameToSimprocAttrName attrName`.
pub fn simp_attr_name_to_simproc_attr_name(attr_name: Name) -> Name {
    crate::static_name! {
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
        slean_init::core_data::init::meta::defs::name_append_after(
            attr_name,
            lean_obj::LString::new("_proc"),
        )
    }
}

/// `isBuiltinSimproc declName`: in `simprocDeclExt`'s builtin table.
pub fn is_builtin_simproc(
    env: lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
) -> bool {
    use lean_types::lean::environment::EnvExtensionApi as _;
    use lean_types::lean::meta::tactic::simp::simproc::SimprocDeclExtStateApi as _;
    use slean_rt::containers::HashMapExt as _;
    let ext = crate::lean_globals::lean::meta::tactic::simp::simproc::SIMPROC_DECL_EXT.get();
    let async_mode = {
        use lean_types::lean::environment::PersistentEnvExtensionApi as _;
        ext.to_env_extension().async_mode().clone()
    };
    let st = crate::core::rt::compat::persistent_ext_get_state(
        crate::lean_globals::lean::meta::tactic::simp::simproc::INST_INHABITED_SIMPROC_DECL_EXT_STATE
            .get()
            .clone(),
        ext,
        env,
        &async_mode,
        Name::anonymous(),
    );
    st.builtin().contains(decl_name)
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    // The simproc sets' accessors.

    #[lean_obj::lean_export("Lean.Meta.Simp.Simprocs.erase")]
    pub fn simprocs_erase(s: super::Simprocs, decl_name: Name) -> super::Simprocs {
        super::simprocs_erase(s, &decl_name)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.SimprocsArray.erase")]
    pub fn simprocs_array_erase(
        ss: LArray<super::Simprocs>,
        decl_name: Name,
    ) -> LArray<super::Simprocs> {
        super::simprocs_array_erase(ss, &decl_name)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.SimprocsArray.isErased", boxed)]
    pub fn simprocs_array_is_erased(ss: &LArray<super::Simprocs>, decl_name: &Name) -> bool {
        super::simprocs_array_is_erased(ss, decl_name)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.getSimprocs", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_simprocs(m: &mut crate::core::rt::core_m::CoreM<'_>) -> R<super::Simprocs> {
        use crate::core::rt::core_m::CoreOps as _;
        Ok(super::scoped_state(
            crate::lean_globals::lean::meta::tactic::simp::simproc::SIMPROC_EXTENSION.get(),
            m.env(),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.getSEvalSimprocs", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_seval_simprocs(m: &mut crate::core::rt::core_m::CoreM<'_>) -> R<super::Simprocs> {
        use crate::core::rt::core_m::CoreOps as _;
        Ok(super::scoped_state(
            crate::lean_globals::lean::meta::tactic::simp::simproc::SIMPROC_S_EVAL_EXTENSION.get(),
            m.env(),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.SimprocExtension.getSimprocs", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn simproc_extension_get_simprocs(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        ext: &lean_types::lean::scoped_env_extension::ScopedEnvExtension<
            lean_types::lean::meta::tactic::simp::types::SimprocOLeanEntry,
            lean_types::lean::meta::tactic::simp::types::SimprocEntry,
            super::Simprocs,
        >,
    ) -> R<super::Simprocs> {
        use crate::core::rt::core_m::CoreOps as _;
        Ok(super::scoped_state(ext, m.env()))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simpAttrNameToSimprocAttrName")]
    pub fn simp_attr_name_to_simproc_attr_name(attr_name: Name) -> Name {
        super::simp_attr_name_to_simproc_attr_name(attr_name)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.isBuiltinSimproc", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn is_builtin_simproc(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        decl_name: &Name,
    ) -> R<bool> {
        use crate::core::rt::core_m::CoreOps as _;
        Ok(super::is_builtin_simproc(m.env(), decl_name))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.isSimproc", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn is_simproc(m: &mut crate::core::rt::core_m::CoreM<'_>, decl_name: Name) -> R<bool> {
        Ok(
            crate::simp::simproc::entry_get_simproc_decl_keys_q(m, decl_name)?
                .get()
                .is_some(),
        )
    }
    use super::*;
    type St = R<Step>;
    type DSt = R<TransformStep>;

    #[lean_obj::lean_export("Lean.Meta.Simp.SimprocEntry.try", monad = MetaSimpM, boxed)]
    pub fn simproc_entry_try(
        m: &mut SimpM<'_>,
        s: SimprocEntry,
        num_extra_args: &lean_obj::Nat,
        e: Expr,
    ) -> St {
        super::simproc_entry_try(m, &s, num_extra_args.to_small().unwrap_or(usize::MAX), &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.SimprocEntry.tryD", monad = MetaSimpM, boxed)]
    pub fn simproc_entry_try_d(
        m: &mut SimpM<'_>,
        s: SimprocEntry,
        num_extra_args: &lean_obj::Nat,
        e: Expr,
    ) -> DSt {
        super::simproc_entry_try_d(m, &s, num_extra_args.to_small().unwrap_or(usize::MAX), &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simprocCore", monad = MetaSimpM, boxed)]
    pub fn simproc_core(
        m: &mut SimpM<'_>,
        post: bool,
        s: &DiscrTree<SimprocEntry>,
        erased: &Obj,
        e: Expr,
    ) -> St {
        super::simproc_core(m, post, s, erased, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.dsimprocCore", monad = MetaSimpM, boxed)]
    pub fn dsimproc_core(
        m: &mut SimpM<'_>,
        post: bool,
        s: &DiscrTree<SimprocEntry>,
        erased: &Obj,
        e: Expr,
    ) -> DSt {
        super::dsimproc_core(m, post, s, erased, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.simprocArrayCore", monad = MetaSimpM, boxed)]
    pub fn simproc_array_core(m: &mut SimpM<'_>, post: bool, ss: &SimprocsArray, e: Expr) -> St {
        super::simproc_array_core(m, post, ss, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.dsimprocArrayCore", monad = MetaSimpM, boxed)]
    pub fn dsimproc_array_core(m: &mut SimpM<'_>, post: bool, ss: &SimprocsArray, e: Expr) -> DSt {
        super::dsimproc_array_core(m, post, ss, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.userPreSimprocs", monad = MetaSimpM, boxed)]
    pub fn user_pre_simprocs(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> St {
        super::user_pre_simprocs(m, s, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.userPostSimprocs", monad = MetaSimpM, boxed)]
    pub fn user_post_simprocs(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> St {
        super::user_post_simprocs(m, s, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.userPreDSimprocs", monad = MetaSimpM, boxed)]
    pub fn user_pre_dsimprocs(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> DSt {
        super::user_pre_dsimprocs(m, s, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.userPostDSimprocs", monad = MetaSimpM, boxed)]
    pub fn user_post_dsimprocs(m: &mut SimpM<'_>, s: &SimprocsArray, e: Expr) -> DSt {
        super::user_post_dsimprocs(m, s, &e)
    }
}

// Builtin simproc registration (`Simproc.lean`): the startup half of the module, run by the
// builtin initializers of every module declaring a `builtin_simproc`.

/// `Sum Simproc DSimproc`.
pub(crate) type Proc = lean_types::init::core::Sum<Obj, Obj>;
/// An `IO` result.
pub(crate) type IoRes<T> = Result<T, lean_types::init::system::io_error::Error>;

/// `toString (privateToUserName declName)`.
fn user_name_string(decl_name: &Name) -> String {
    let n = crate::core::private_name::private_to_user_name(decl_name.clone());
    slean_init::core_data::init::meta::defs::name_internal_meta_to_string(n, true)
        .as_str()
        .to_string()
}

/// `throw (IO.userError msg)`.
fn user_error<T>(msg: String) -> IoRes<T> {
    Err(slean_init::system::init::system::io_error::user_error(
        lean_obj::LString::new(&msg),
    ))
}

/// `builtinSimprocDeclsRef`.
fn builtin_simproc_decls_ref()
-> lean_obj::monad::LeanRef<lean_types::lean::meta::tactic::simp::simproc::BuiltinSimprocs> {
    lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::meta::tactic::simp::simproc::BUILTIN_SIMPROC_DECLS_REF
            .get()
            .clone(),
    )
    .expect("builtinSimprocDeclsRef: an IO.Ref")
}

/// `Simprocs.addCore s keys declName post proc`: `declName` recorded (and no longer erased), its
/// entry in the `post` or `pre` tree.
#[lean_obj::lean_export("Lean.Meta.Simp.Simprocs.addCore", boxed)]
pub fn simprocs_add_core(
    s: Simprocs,
    keys: LArray<lean_types::lean::meta::discr_tree::types::Key>,
    decl_name: Name,
    post: bool,
    proc: Proc,
) -> Simprocs {
    // `{ pre, post, simprocNames, erased }`: the fields move out of an exclusive `s` and back, as
    // compiled code reuses the structure (a shared `s` is copied first, one level), so the tree
    // and the sets are updated in place instead of copied.
    use lean_types::lean::meta::tactic::simp::types::SimprocOLeanEntry;
    let entry = SimprocEntry::mk(
        SimprocOLeanEntry::mk(decl_name.clone(), post, keys.clone()),
        proc,
    );
    let beq = crate::lean_globals::lean::meta::tactic::simp::simproc::INST_B_EQ_SIMPROC_ENTRY
        .get()
        .clone();
    let mut o = s.into_obj();
    {
        let mut c = o
            .make_mut()
            .unwrap_or_else(|| unreachable!("a Simprocs structure"));
        let names = PersistentHashSet::<Name>::from_obj(c.take(2)).insert(decl_name.clone());
        c.set(2, names.into_obj());
        let erased = PersistentHashSet::<Name>::from_obj(c.take(3)).erase(&decl_name);
        c.set(3, erased.into_obj());
        let i = if post { 1 } else { 0 };
        let tree = lean_types::lean::meta::discr_tree::types::DiscrTree::from_obj(c.take(i));
        let tree = crate::meta::discr_tree::basic::exports::insert_key_value(
            ::lean_obj::retype(beq),
            tree,
            keys,
            ::lean_obj::retype(entry),
        );
        c.set(i, tree.into_obj());
    }
    Simprocs::from_obj(o)
}

/// `registerBuiltinSimprocCore declName key proc`: only while initializing, once per name.
#[lean_obj::lean_export("Lean.Meta.Simp.registerBuiltinSimprocCore", io, boxed)]
pub fn register_builtin_simproc_core(
    decl_name: Name,
    key: LArray<lean_types::lean::meta::discr_tree::types::Key>,
    proc: Proc,
) -> IoRes<()> {
    use lean_types::lean::meta::tactic::simp::simproc::BuiltinSimprocsApi;
    use slean_rt::containers::HashMapExt;
    if !lean_types::externs::init::system::io::initializing() {
        return user_error(
            "Invalid builtin simproc declaration: It can only be registered during initialization"
                .to_string(),
        );
    }
    let r = builtin_simproc_decls_ref();
    if r.get().keys().contains(&decl_name) {
        return user_error(format!(
            "Invalid builtin simproc declaration `{}`: This builtin simproc has already been declared",
            user_name_string(&decl_name)
        ));
    }
    r.modify(|b| {
        let keys = b.keys().clone().insert(decl_name.clone(), key);
        let procs = b.procs().clone().insert(decl_name, proc);
        b.with_keys(keys).with_procs(procs)
    });
    Ok(())
}

/// `registerBuiltinSimproc declName key proc`.
#[lean_obj::lean_export("Lean.Meta.Simp.registerBuiltinSimproc", io, boxed)]
pub fn register_builtin_simproc(
    decl_name: Name,
    key: LArray<lean_types::lean::meta::discr_tree::types::Key>,
    proc: Obj,
) -> IoRes<()> {
    register_builtin_simproc_core(decl_name, key, Proc::inl(proc))
}

/// `registerBuiltinDSimproc declName key proc`.
#[lean_obj::lean_export("Lean.Meta.Simp.registerBuiltinDSimproc", io, boxed)]
pub fn register_builtin_dsimproc(
    decl_name: Name,
    key: LArray<lean_types::lean::meta::discr_tree::types::Key>,
    proc: Obj,
) -> IoRes<()> {
    register_builtin_simproc_core(decl_name, key, Proc::inr(proc))
}

/// `addSimprocBuiltinAttrCore ref declName post proc` (the `builtin_simproc` and
/// `builtin_sevalproc` attributes): the keys `builtin_simproc_pattern%` registered.
#[lean_obj::lean_export("Lean.Meta.Simp.addSimprocBuiltinAttrCore", io, boxed)]
pub fn add_simproc_builtin_attr_core(
    r: &Obj,
    decl_name: Name,
    post: bool,
    proc: Proc,
) -> IoRes<()> {
    use lean_types::lean::meta::tactic::simp::simproc::BuiltinSimprocsApi;
    use slean_rt::containers::HashMapExt;
    let Some(keys) = builtin_simproc_decls_ref()
        .get()
        .keys()
        .get(&decl_name)
        .cloned()
    else {
        return user_error(format!(
            "Invalid `[builtin_simproc]` attribute: `{}` is not a builtin simproc",
            user_name_string(&decl_name)
        ));
    };
    lean_obj::monad::LeanRef::<Simprocs>::new(r.clone())
        .expect("a simprocs IO.Ref")
        .modify(|s| simprocs_add_core(s, keys, decl_name, post, proc));
    Ok(())
}

/// `addSimprocBuiltinAttr declName post proc`: into `builtinSimprocsRef`.
#[lean_obj::lean_export("Lean.Meta.Simp.addSimprocBuiltinAttr", io, boxed)]
pub fn add_simproc_builtin_attr(decl_name: Name, post: bool, proc: Proc) -> IoRes<()> {
    add_simproc_builtin_attr_core(
        crate::lean_globals::lean::meta::tactic::simp::simproc::BUILTIN_SIMPROCS_REF.get(),
        decl_name,
        post,
        proc,
    )
}

/// `addSEvalprocBuiltinAttr declName post proc`: into `builtinSEvalprocsRef`.
#[lean_obj::lean_export("Lean.Meta.Simp.addSEvalprocBuiltinAttr", io, boxed)]
pub fn add_seval_proc_builtin_attr(decl_name: Name, post: bool, proc: Proc) -> IoRes<()> {
    add_simproc_builtin_attr_core(
        crate::lean_globals::lean::meta::tactic::simp::simproc::BUILTIN_S_EVALPROCS_REF.get(),
        decl_name,
        post,
        proc,
    )
}

/// The `SimprocExtension` type.
pub type SimprocExtension = lean_types::lean::scoped_env_extension::ScopedEnvExtension<
    lean_types::lean::meta::tactic::simp::types::SimprocOLeanEntry,
    SimprocEntry,
    Simprocs,
>;

/// `simprocDeclExt`, untyped.
fn simproc_decl_ext()
-> &'static lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj> {
    lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
        crate::lean_globals::lean::meta::tactic::simp::simproc::SIMPROC_DECL_EXT
            .get()
            .as_obj(),
    )
}

/// `simprocDeclExt.getState env`.
fn simproc_decl_state(
    env: &lean_types::lean::environment::LeanEnvironment,
) -> lean_types::lean::meta::tactic::simp::simproc::SimprocDeclExtState {
    let ext = simproc_decl_ext();
    let inst = lean_types::init::prelude::Inhabited::mk(
        crate::lean_globals::lean::meta::tactic::simp::simproc::INST_INHABITED_SIMPROC_DECL_EXT_STATE_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    Value::from_obj(crate::env::environment::persistent_get_state(
        inst,
        ext,
        env.clone(),
        &ext.to_env_extension().async_mode().clone(),
        Name::anonymous(),
    ))
}

/// `as.binSearch k lt` (`Array.binSearch` with its default bounds) for `lt` comparing declaration
/// names by `Name.quickLt` (`SimprocDecl.lt`).
fn bin_search_decl(
    es: &LArray<Obj>,
    decl_name: &Name,
) -> Option<lean_types::lean::meta::tactic::simp::simproc::SimprocDecl> {
    use lean_types::lean::meta::tactic::simp::simproc::{SimprocDecl, SimprocDeclApi};
    let lt = |a: &Name, b: &Name| crate::data::data::name::quick_lt(a, b);
    let n = es.len();
    if n == 0 {
        return None;
    }
    let (mut lo, mut hi) = (0usize, n - 1);
    loop {
        let m = (lo + hi) / 2;
        let a = SimprocDecl::cast_ref(es.get(m).expect("in bounds"));
        if lt(a.decl_name(), decl_name) {
            if m + 1 <= hi {
                lo = m + 1;
            } else {
                return None;
            }
        } else if lt(decl_name, a.decl_name()) {
            if m == 0 || m - 1 < lo {
                return None;
            }
            hi = m - 1;
        } else {
            return Some(a.clone());
        }
    }
}

/// `getSimprocDeclKeys? declName`: an imported declaration's keys from its module's entries, a
/// local one's from the new entries, else a builtin's.
pub fn get_simproc_decl_keys_q(
    c: &mut lean_types::monad::CoreM<'_>,
    decl_name: &Name,
) -> R<lean_types::Option<LArray<lean_types::lean::meta::discr_tree::types::Key>>> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::containers::OptionApi as _;
    use lean_types::lean::meta::tactic::simp::simproc::{SimprocDeclApi, SimprocDeclExtStateApi};
    use slean_rt::containers::{HashMapExt, PersistentHashMapExt};
    let env = c.env().clone();
    let state = simproc_decl_state(&env);
    let keys = match crate::env::environment::get_module_idx_for_q(&env, decl_name).get() {
        Some(mod_idx) => {
            let inst = lean_types::init::prelude::Inhabited::mk(
                crate::lean_globals::lean::meta::tactic::simp::simproc::INST_INHABITED_SIMPROC_DECL_EXT_STATE_DEFAULT
                    .get()
                    .clone()
                    .into_obj(),
            );
            let es = crate::env::environment::get_module_entries(
                inst,
                simproc_decl_ext(),
                &env,
                mod_idx,
                lean_types::lean::environment::OLeanLevel::Exported,
            );
            bin_search_decl(&es, decl_name).map(|d| d.keys().clone())
        }
        None => lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            Name,
            LArray<lean_types::lean::meta::discr_tree::types::Key>,
        >::from_obj(state.new_entries().clone())
        .find(decl_name)
        .cloned(),
    };
    if let Some(keys) = keys {
        return Ok(lean_types::Option::some(keys));
    }
    Ok(lean_types::Option::from_option(
        state.builtin().get(decl_name).cloned(),
    ))
}

/// `registerSimproc declName keys`: a local, not yet declared simproc's keys into
/// `simprocDeclExt`'s new entries.
#[lean_obj::lean_export("Lean.Meta.Simp.registerSimproc", boxed)]
pub fn register_simproc(
    c: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
    keys: LArray<lean_types::lean::meta::discr_tree::types::Key>,
) -> R<()> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::meta::tactic::simp::simproc::SimprocDeclExtStateApi;
    use slean_rt::containers::PersistentHashMapExt;
    let env = c.env().clone();
    if crate::env::environment::get_module_idx_for_q(&env, &decl_name)
        .get()
        .is_some()
    {
        return core_throw_error(
            c,
            m!(
                "Invalid simproc declaration `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "`: This function is declared in an imported module"
            ),
        );
    }
    if get_simproc_decl_keys_q(c, &decl_name)?.get().is_some() {
        return core_throw_error(
            c,
            m!(
                "Invalid simproc declaration `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "`: This simproc has already been declared"
            ),
        );
    }
    // The state transformer may run in another thread: the Lean values it uses are the closure's
    // own fixed arguments (spec 003 FR13).
    let f = lean_obj::closure::Closure::from_fn_with(
        vec![decl_name.clone().into_obj(), keys.clone().into_obj()],
        1,
        |caps, mut args| {
            let s = lean_types::lean::meta::tactic::simp::simproc::SimprocDeclExtState::from_obj(
                args.pop().expect("the state"),
            );
            let entries = lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
                Name,
                LArray<lean_types::lean::meta::discr_tree::types::Key>,
            >::from_obj(s.new_entries().clone())
            .insert(
                Name::cast_ref(&caps[0]).clone(),
                LArray::<lean_types::lean::meta::discr_tree::types::Key>::cast_ref(&caps[1])
                    .clone(),
            );
            s.with_new_entries(entries.into_obj()).into_obj()
        },
    )
    .into_obj();
    let ext = simproc_decl_ext().clone();
    let mode = ext.to_env_extension().async_mode().clone();
    crate::core::rt::core_m::CoreOps::modify_env(c, |env| {
        crate::env::environment::persistent_modify_state(ext, env, f, &mode, Name::anonymous())
    });
    Ok(())
}

/// `throwError msg` at `CoreM`: the current reference and `CoreM`'s message context.
fn core_throw_error<T>(c: &mut lean_types::monad::CoreM<'_>, msg: MessageData) -> R<T> {
    use crate::core::rt::trace::TraceM;
    let r = c.ctx().r#ref().clone();
    let msg = c.add_message_context(msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

crate::static_name! {
    N_SIMPROC_TYPE = "Lean.Meta.Simp.Simproc";
    N_DSIMPROC_TYPE = "Lean.Meta.Simp.DSimproc";
}

/// `IO.ofExcept` of a `String` error: `IO.userError` of it.
fn of_except<T: Value>(e: lean_types::init::prelude::Except<lean_obj::LString, T>) -> IoRes<T> {
    use lean_types::init::prelude::ExceptView;
    match e.view() {
        ExceptView::Error { a0 } => user_error(a0.as_str().to_string()),
        ExceptView::Ok { a0 } => Ok(a0.clone()),
    }
}

/// `getSimprocFromDeclImpl declName` (the `implemented_by` of `getSimprocFromDecl`, in
/// `ImportM`): the declaration's value evaluated as a `Simproc` or a `DSimproc` by its type.
pub fn get_simproc_from_decl_impl(
    env: &lean_types::lean::environment::LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    decl_name: &Name,
) -> IoRes<Proc> {
    let Some(info) = crate::env::environment::find_q(env.clone(), decl_name.clone(), false)
        .get()
        .cloned()
    else {
        let s = slean_init::core_data::init::meta::defs::name_internal_meta_to_string(
            decl_name.clone(),
            true,
        );
        return user_error(format!("Unknown constant `{}`", s.as_str()));
    };
    let ty = crate::data::vocab::declaration::ci_type(&info);
    if let ExprView::Const { decl_name: c, .. } = ty.view() {
        if c == N_SIMPROC_TYPE.get() {
            return Ok(Proc::inl(of_except(crate::env::environment::eval_const(
                env, opts, decl_name, true,
            ))?));
        }
        if c == N_DSIMPROC_TYPE.get() {
            return Ok(Proc::inr(of_except(crate::env::environment::eval_const(
                env, opts, decl_name, true,
            ))?));
        }
    }
    user_error(format!(
        "Simproc `{}` has an unexpected type: Expected `Simproc` or `DSimproc`, but found `{}`",
        user_name_string(decl_name),
        slean_leanobj::print::dbg_to_string(&ty).as_str()
    ))
}

/// The export of `getSimprocFromDeclImpl` (its `ImportM` context).
#[lean_obj::lean_export("Lean.Meta.Simp.getSimprocFromDeclImpl", io, boxed)]
pub fn entry_get_simproc_from_decl_impl(
    decl_name: Name,
    ctx: &lean_types::lean::environment::Context,
) -> IoRes<Proc> {
    use lean_types::lean::environment::ContextApi;
    get_simproc_from_decl_impl(ctx.env(), ctx.opts(), &decl_name)
}

/// `Simprocs.add s declName post`: the procedure from the declaration (a builtin's registered one
/// when that fails), under the declaration's keys.
#[lean_obj::lean_export("Lean.Meta.Simp.Simprocs.add", boxed)]
pub fn simprocs_add(
    c: &mut lean_types::monad::CoreM<'_>,
    s: Simprocs,
    decl_name: Name,
    post: bool,
) -> R<Simprocs> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::meta::tactic::simp::simproc::BuiltinSimprocsApi;
    use slean_rt::containers::HashMapExt;
    let env = c.env().clone();
    let opts = c.ctx().to_cold().options().clone();
    // v4.37 takes a builtin simproc from the builtin table first (a builtin simproc is missing
    // from environments that do not import its module), then `getSimprocFromDecl`.
    let builtin_first = None;
    // `getSimprocFromDecl` lifted from `ImportM` (`liftIOCore`: an IO error at the current ref).
    let from_decl = match builtin_first {
        Some(p) => Ok(p),
        None => get_simproc_from_decl_impl(&env, &opts, &decl_name),
    };
    let proc = match from_decl {
        Ok(p) => p,
        Err(err) => {
            if is_builtin_simproc(env.clone(), &decl_name) {
                match builtin_simproc_decls_ref()
                    .get()
                    .procs()
                    .get(&decl_name)
                    .cloned()
                {
                    Some(p) => p,
                    None => {
                        return core_throw_error(
                            c,
                            m!(
                                "Invalid `[simproc]` attribute: `",
                                crate::data::vocab::message_format::of_const_name_port(
                                    decl_name.clone(),
                                    false
                                ),
                                "` is not a simproc"
                            ),
                        );
                    }
                }
            } else {
                use lean_types::init::data::format::basic::{Format, FormatApi};
                let r = c.ctx().r#ref().clone();
                let msg = crate::data::vocab::message::message_of_format(Format::text(
                    slean_init::system::init::system::io_error::to_string(err),
                ));
                return Err(lean_types::lean::exception::Exception::error(r, msg));
            }
        }
    };
    let Some(keys) = get_simproc_decl_keys_q(c, &decl_name)?.get().cloned() else {
        return core_throw_error(
            c,
            m!(
                "Invalid `[simproc]` attribute: `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "` is not a simproc"
            ),
        );
    };
    Ok(simprocs_add_core(s, keys, decl_name, post, proc))
}

/// `{} : Simprocs`.
pub fn simprocs_empty() -> Simprocs {
    let empty_tree = || {
        lean_obj::retype::<_, lean_types::lean::meta::discr_tree::types::DiscrTree<SimprocEntry>>(
            crate::meta::discr_tree::basic::exports::empty(),
        )
    };
    let empty_set = || PersistentHashSet::<Name>::empty().into_obj();
    Simprocs::mk(
        empty_tree(),
        empty_tree(),
        Value::from_obj(empty_set()),
        Value::from_obj(empty_set()),
    )
}

/// `SimprocsArray.add ss declName post`: into the first set (a new one when there is none).
#[lean_obj::lean_export("Lean.Meta.Simp.SimprocsArray.add", boxed)]
pub fn simprocs_array_add(
    c: &mut lean_types::monad::CoreM<'_>,
    ss: SimprocsArray,
    decl_name: Name,
    post: bool,
) -> R<SimprocsArray> {
    if ss.is_empty() {
        let s = simprocs_add(c, simprocs_empty(), decl_name, post)?;
        Ok(LArray::from_vec(vec![s]))
    } else {
        let s0 = ss.get(0).expect("nonempty").clone();
        let s0 = simprocs_add(c, s0, decl_name, post)?;
        Ok(ss.set(0, s0))
    }
}

/// `getSimprocExtensionCore? attrName`.
#[lean_obj::lean_export("Lean.Meta.Simp.getSimprocExtensionCore?", io, boxed)]
pub fn get_simproc_extension_core_q(
    attr_name: &Name,
) -> IoRes<lean_types::Option<SimprocExtension>> {
    use lean_types::containers::OptionApi as _;
    use slean_rt::containers::HashMapExt;
    let r = lean_obj::monad::LeanRef::<
        lean_types::lean_std::data::hash_map::basic::HashMap<Name, SimprocExtension>,
    >::new(
        crate::lean_globals::lean::meta::tactic::simp::simproc::SIMPROC_EXTENSION_MAP_REF
            .get()
            .clone(),
    )
    .expect("simprocExtensionMapRef: an IO.Ref");
    Ok(lean_types::Option::from_option(
        r.get().get(attr_name).cloned(),
    ))
}

/// `getSimprocExtension? name`: the extension of a simproc attribute name, or of the simproc
/// attribute a `simp` attribute name implies.
pub fn get_simproc_extension_q(n: &Name) -> IoRes<lean_types::Option<SimprocExtension>> {
    let r = get_simproc_extension_core_q(n)?;
    if r.get().is_some() {
        return Ok(r);
    }
    get_simproc_extension_core_q(
        &crate::simp::simproc::exports::simp_attr_name_to_simproc_attr_name(n.clone()),
    )
}

/// The export of `getSimprocDeclKeys?` (the name owned).
#[lean_obj::lean_export("Lean.Meta.Simp.getSimprocDeclKeys?", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn entry_get_simproc_decl_keys_q(
    c: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
) -> R<lean_types::Option<LArray<lean_types::lean::meta::discr_tree::types::Key>>> {
    get_simproc_decl_keys_q(c, &decl_name)
}

/// The export of `getSimprocExtension?` (the name owned).
#[lean_obj::lean_export("Lean.Meta.Simp.getSimprocExtension?", io, boxed)]
pub fn entry_get_simproc_extension_q(n: Name) -> IoRes<lean_types::Option<SimprocExtension>> {
    get_simproc_extension_q(&n)
}

crate::static_name! {
    N_SIMP_POST = "Lean.Parser.Tactic.simpPost";
}

/// `SimprocDecl.lt decl₁ decl₂`: `Name.quickLt` on their names.
#[lean_obj::lean_export("Lean.Meta.Simp.SimprocDecl.lt", boxed)]
pub fn simproc_decl_lt(
    d1: &lean_types::lean::meta::tactic::simp::simproc::SimprocDecl,
    d2: &lean_types::lean::meta::tactic::simp::simproc::SimprocDecl,
) -> bool {
    use lean_types::lean::meta::tactic::simp::simproc::SimprocDeclApi;
    crate::data::data::name::quick_lt(d1.decl_name(), d2.decl_name())
}

/// `toSimprocEntry e` (`ImportM`): the entry with its declaration's procedure.
#[lean_obj::lean_export("Lean.Meta.Simp.toSimprocEntry", io, boxed)]
pub fn to_simproc_entry(
    e: lean_types::lean::meta::tactic::simp::types::SimprocOLeanEntry,
    ctx: &lean_types::lean::environment::Context,
) -> IoRes<SimprocEntry> {
    use lean_types::lean::environment::ContextApi;
    let proc = get_simproc_from_decl_impl(ctx.env(), ctx.opts(), e.decl_name())?;
    Ok(SimprocEntry::mk(e, proc))
}

/// `ext.getState env` with the extension's own asynchronous mode.
fn ext_state(
    ext: &SimprocExtension,
    env: &lean_types::lean::environment::LeanEnvironment,
) -> Simprocs {
    let e = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<Obj, Obj, Obj>::cast_ref(
        ext.as_obj(),
    );
    let mode = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
        e.ext().as_obj(),
    )
    .to_env_extension()
    .async_mode()
    .clone();
    let inst = lean_types::init::prelude::Inhabited::mk(simprocs_empty().into_obj());
    Value::from_obj(crate::env::scoped_env_extension::get_state(
        &inst,
        e,
        env.clone(),
        &mode,
    ))
}

/// `eraseSimprocAttr ext declName` (`AttrM`).
#[lean_obj::lean_export("Lean.Meta.Simp.eraseSimprocAttr", boxed)]
pub fn erase_simproc_attr(
    c: &mut lean_types::monad::CoreM<'_>,
    ext: SimprocExtension,
    decl_name: Name,
) -> R<()> {
    use crate::core::rt::core_m::CoreOps as _;
    let env = c.env().clone();
    let s = ext_state(&ext, &env);
    if !PersistentHashSet::<Name>::from_obj(s.simproc_names().clone().into_obj())
        .contains(&decl_name)
    {
        return core_throw_error(
            c,
            m!(
                "`",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "` does not have a [simproc] attribute"
            ),
        );
    }
    // The state transformer may run in another thread: the Lean values it uses are the closure's
    // own fixed arguments (spec 003 FR13).
    let f = lean_obj::closure::Closure::from_fn_with(
        vec![decl_name.clone().into_obj()],
        1,
        |caps, mut args| {
            simprocs_erase(
                Simprocs::from_obj(args.pop().expect("the state")),
                Name::cast_ref(&caps[0]),
            )
            .into_obj()
        },
    )
    .into_obj();
    let e = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<Obj, Obj, Obj>::from_obj(
        ext.into_obj(),
    );
    c.modify_env(|env| crate::env::scoped_env_extension::modify_state(e, env, f));
    Ok(())
}

/// `addSimprocAttrCore ext declName kind post` (`CoreM`).
#[lean_obj::lean_export("Lean.Meta.Simp.addSimprocAttrCore", boxed, repr(x2 = u8))]
pub fn add_simproc_attr_core(
    c: &mut lean_types::monad::CoreM<'_>,
    ext: SimprocExtension,
    decl_name: Name,
    kind: lean_types::lean::attributes::AttributeKind,
    post: bool,
) -> R<()> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::meta::tactic::simp::types::SimprocOLeanEntry;
    let env = c.env().clone();
    let opts = c.ctx().to_cold().options().clone();
    let proc = match get_simproc_from_decl_impl(&env, &opts, &decl_name) {
        Ok(p) => p,
        Err(err) => {
            use lean_types::init::data::format::basic::{Format, FormatApi};
            let r = c.ctx().r#ref().clone();
            let msg = crate::data::vocab::message::message_of_format(Format::text(
                slean_init::system::init::system::io_error::to_string(err),
            ));
            return Err(lean_types::lean::exception::Exception::error(r, msg));
        }
    };
    let Some(keys) = get_simproc_decl_keys_q(c, &decl_name)?.get().cloned() else {
        return core_throw_error(
            c,
            m!(
                "Invalid `[simproc]` attribute: `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "` is not a simproc"
            ),
        );
    };
    let entry = SimprocEntry::mk(SimprocOLeanEntry::mk(decl_name, post, keys), proc);
    // `ext.add entry kind`: under the current namespace.
    let ns = c.ctx().to_cold().curr_namespace().clone();
    let e = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<Obj, Obj, Obj>::from_obj(
        ext.into_obj(),
    );
    c.modify_env(|env| {
        crate::env::scoped_env_extension::add_core(env, e, entry.into_obj(), kind, ns)
    });
    Ok(())
}

/// `addSimprocAttr attrName ext declName stx attrKind` (`AttrM`): a `meta` declaration's simproc
/// entry, `post` unless the syntax says `↓`.
#[lean_obj::lean_export("Lean.Meta.Simp.addSimprocAttr", boxed, repr(x4 = u8))]
pub fn add_simproc_attr(
    c: &mut lean_types::monad::CoreM<'_>,
    attr_name: Name,
    ext: SimprocExtension,
    decl_name: Name,
    stx: &lean_types::init::prelude::Syntax,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> R<()> {
    crate::env::attributes::ensure_attr_decl_is_meta(
        c,
        attr_name,
        decl_name.clone(),
        lean_types::lean::attributes::AttributeKind::from_repr(attr_kind as u8),
    )?;
    let s1 = stx_arg(stx, 1);
    let post = if stx_is_none(&s1) {
        true
    } else {
        stx_kind(&stx_arg(&s1, 0)) == *N_SIMP_POST.get()
    };
    add_simproc_attr_core(c, ext, decl_name, attr_kind, post)
}

crate::static_name! {
    N_NULL_KIND = "null";
    N_IDENT_KIND = "ident";
    N_MISSING_KIND = "missing";
}

/// `stx[i]`: a node's argument, `Syntax.missing` past the end or off a node.
pub(crate) fn stx_arg(
    stx: &lean_types::init::prelude::Syntax,
    i: usize,
) -> lean_types::init::prelude::Syntax {
    use lean_types::init::prelude::{Syntax, SyntaxApi, SyntaxView};
    match stx.view() {
        SyntaxView::Node { args, .. } => args.get(i).cloned().unwrap_or_else(Syntax::missing),
        _ => Syntax::missing(),
    }
}

/// `stx.isNone`: an empty null node, or missing.
pub(crate) fn stx_is_none(stx: &lean_types::init::prelude::Syntax) -> bool {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => kind == N_NULL_KIND.get() && args.is_empty(),
        SyntaxView::Missing => true,
        _ => false,
    }
}

/// `stx.getKind`.
pub(crate) fn stx_kind(stx: &lean_types::init::prelude::Syntax) -> Name {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { kind, .. } => kind.clone(),
        SyntaxView::Missing => N_MISSING_KIND.get().clone(),
        SyntaxView::Atom { val, .. } => Name::str(Name::anonymous(), val.clone()),
        SyntaxView::Ident { .. } => N_IDENT_KIND.get().clone(),
        _ => unreachable!("a syntax view"),
    }
}

// `mkSimprocExt`, `mkSimprocAttr`, `registerSimprocAttr`: the simproc attributes' extension and
// attribute. Their descriptors keep closures (compacted with the environment), so each closure
// is an `import!` pap of an exported Rust function, never a Rust closure.

/// `mkSimprocExt`'s `exportEntry?` (the field's default `fun _ a => .uniform (some a)`).
#[lean_obj::lean_export("Lean.Meta.Simp.mkSimprocExt._lam_0", boxed)]
pub fn mk_simproc_ext_lam_0(_env: &Obj, a: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi};
    // `OLeanEntries.uniform (some a)`: one `some a` in the three fields.
    let s = lean_types::Option::<Obj>::some(a);
    OLeanEntries::<lean_types::Option<Obj>>::mk(s.clone(), s.clone(), s).into_obj()
}

/// `mkSimprocExt`'s `addEntry`: `fun s e => s.addCore e.keys e.declName e.post e.proc`.
#[lean_obj::lean_export("Lean.Meta.Simp.mkSimprocExt._lam_1")]
pub fn mk_simproc_ext_lam_1(s: Obj, e: Obj) -> Obj {
    let (s, e) = (Simprocs::from_obj(s), SimprocEntry::from_obj(e));
    let o = e.to_simproc_o_lean_entry().clone();
    simprocs_add_core(
        s,
        o.keys().clone(),
        o.decl_name().clone(),
        o.post(),
        e.proc().clone(),
    )
    .into_obj()
}

/// `mkSimprocExt`'s `toOLeanEntry`: `fun e => e.toSimprocOLeanEntry`.
#[lean_obj::lean_export("Lean.Meta.Simp.mkSimprocExt._lam_2", boxed)]
pub fn mk_simproc_ext_lam_2(e: &Obj) -> Obj {
    SimprocEntry::cast_ref(e)
        .to_simproc_o_lean_entry()
        .clone()
        .into_obj()
}

/// `mkSimprocExt`'s `ofOLeanEntry`: `fun _ => toSimprocEntry`.
#[lean_obj::lean_export("Lean.Meta.Simp.mkSimprocExt._lam_3", world, boxed)]
pub fn mk_simproc_ext_lam_3(_s: &Obj, e: Obj, ctx: &Obj) -> Obj {
    let e = lean_types::lean::meta::tactic::simp::types::SimprocOLeanEntry::from_obj(e);
    let ctx = lean_types::lean::environment::Context::cast_ref(ctx);
    lean_obj::closure::est_out(
        to_simproc_entry(e, ctx)
            .map(Value::into_obj)
            .map_err(Value::into_obj),
    )
}

/// `mkSimprocExt`'s `mkInitial`: the builtin set's reference read, else `{}`.
#[lean_obj::lean_export("Lean.Meta.Simp.mkSimprocExt._lam_4", world, boxed)]
pub fn mk_simproc_ext_lam_4(ref_q: Obj) -> Obj {
    let s = match lean_types::Option::<Obj>::from_obj(ref_q).get() {
        Some(r) => lean_obj::monad::LeanRef::<Simprocs>::new(r.clone())
            .expect("a simprocs IO.Ref")
            .get(),
        None => simprocs_empty(),
    };
    lean_obj::closure::est_out(Ok(s.into_obj()))
}

/// `mkSimprocExt`'s `finalizeImport` (the field's default `id`).
#[lean_obj::lean_export("Lean.Meta.Simp.mkSimprocExt._lam_5", boxed)]
pub fn mk_simproc_ext_lam_5(y: &Obj) -> Obj {
    y.clone()
}

lean_obj::import! {
    /// `mkSimprocExt`'s `exportEntry?` (its export).
    pap fn mk_simproc_ext_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_mkSimprocExt___lam__0___boxed" / 2;
    /// `mkSimprocExt`'s `addEntry` (its export).
    pap fn mk_simproc_ext_lam_1_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_mkSimprocExt___lam__1" / 2;
    /// `mkSimprocExt`'s `toOLeanEntry` (its export).
    pap fn mk_simproc_ext_lam_2_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_mkSimprocExt___lam__2___boxed" / 1;
    /// `mkSimprocExt`'s `ofOLeanEntry` (its export).
    pap fn mk_simproc_ext_lam_3_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_mkSimprocExt___lam__3___boxed" / 4;
    /// `mkSimprocExt`'s `mkInitial` over `ref?` (its export).
    pap fn mk_simproc_ext_lam_4_pap(ref_q: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_mkSimprocExt___lam__4___boxed" / 2;
    /// `mkSimprocExt`'s `finalizeImport` (its export).
    pap fn mk_simproc_ext_lam_5_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_mkSimprocExt___lam__5___boxed" / 1;
    /// `addSimprocAttr attrName ext` (its export).
    pap fn add_simproc_attr_pap(attr_name: Obj, ext: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_addSimprocAttr___boxed" / 8;
    /// `eraseSimprocAttr ext` (its export).
    pap fn erase_simproc_attr_pap(ext: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Simp_eraseSimprocAttr___boxed" / 5;
}

/// `mkSimprocExt name ref?`: the scoped extension of a simproc attribute, initially the builtin
/// set `ref?` holds (or empty).
#[lean_obj::lean_export("Lean.Meta.Simp.mkSimprocExt", io, boxed)]
pub fn mk_simproc_ext(name: Name, ref_q: lean_types::Option<Obj>) -> IoRes<SimprocExtension> {
    let descr = lean_types::compat::scoped_env_ext_descr_mk::<Obj, Obj, Obj>(
        name,
        mk_simproc_ext_lam_4_pap(ref_q.into_obj()).into_obj(),
        mk_simproc_ext_lam_3_pap().into_obj(),
        mk_simproc_ext_lam_2_pap().into_obj(),
        mk_simproc_ext_lam_1_pap().into_obj(),
        mk_simproc_ext_lam_5_pap().into_obj(),
        mk_simproc_ext_lam_0_pap().into_obj(),
    );
    let ext = crate::env::scoped_env_extension::register_scoped_env_extension_unsafe(descr)?;
    Ok(Value::from_obj(ext.into_obj()))
}

/// `mkSimprocAttr attrName attrDescr ext name`: the attribute adding to and erasing from `ext`,
/// applied after compilation.
#[lean_obj::lean_export("Lean.Meta.Simp.mkSimprocAttr", io, boxed)]
pub fn mk_simproc_attr(
    attr_name: Name,
    attr_descr: lean_obj::LString,
    ext: SimprocExtension,
    name: Name,
) -> IoRes<()> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi, AttributeImplCore,
        AttributeImplCoreApi,
    };
    let core = AttributeImplCore::mk(
        name,
        attr_name.clone(),
        attr_descr,
        AttributeApplicationTime::AfterCompilation,
    );
    let add = add_simproc_attr_pap(attr_name.into_obj(), ext.clone().into_obj()).into_obj();
    let erase = erase_simproc_attr_pap(ext.into_obj()).into_obj();
    crate::env::attributes::register_builtin_attribute(AttributeImpl::mk(core, add, erase))?;
    Ok(())
}

/// `registerSimprocAttr attrName attrDescr ref? name`: the extension and its attribute, recorded in
/// `simprocExtensionMapRef` under the attribute's name.
#[lean_obj::lean_export("Lean.Meta.Simp.registerSimprocAttr", io, boxed)]
pub fn register_simproc_attr(
    attr_name: Name,
    attr_descr: lean_obj::LString,
    ref_q: lean_types::Option<Obj>,
    name: Name,
) -> IoRes<SimprocExtension> {
    use slean_rt::containers::HashMapExt;
    let ext = mk_simproc_ext(name.clone(), ref_q)?;
    mk_simproc_attr(attr_name.clone(), attr_descr, ext.clone(), name)?;
    lean_obj::monad::LeanRef::<
        lean_types::lean_std::data::hash_map::basic::HashMap<Name, SimprocExtension>,
    >::new(
        crate::lean_globals::lean::meta::tactic::simp::simproc::SIMPROC_EXTENSION_MAP_REF
            .get()
            .clone(),
    )
    .expect("simprocExtensionMapRef: an IO.Ref")
    .modify(|map| map.insert(attr_name, ext.clone()));
    Ok(ext)
}

/// `MetaM.run' x` from `CoreM` on Meta.Context/State `{}` (their derived `Inhabited` values).
fn run_meta_default<T>(
    core: &mut lean_types::monad::CoreM<'_>,
    f: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> R<T>,
) -> R<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

crate::static_name! {
    N_SUM_INL = "Sum.inl";
    N_SUM_INR = "Sum.inr";
    N_DECLARE = "declare";
    N_BOOL_TRUE = "Bool.true";
    N_BOOL_FALSE = "Bool.false";
}

/// `addBuiltin declName stx addDeclName` (private, `AttrM`): a builtin simproc's registration
/// `addDeclName declName post proc`, declared as a builtin initializer of a fresh
/// `declName.declare` name (`post` unless the syntax says `↓`; `proc` the declaration as a
/// `Simproc ⊕ DSimproc`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.addBuiltin",
    boxed
)]
pub fn add_builtin(
    c: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
    stx: &lean_types::init::prelude::Syntax,
    add_decl_name: Name,
) -> R<()> {
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::expr::ExprView;
    run_meta_default(c, |m| {
        let post = builtin_simproc_post(stx);
        let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
        let info_ty = crate::data::vocab::declaration::to_constant_val(&info)
            .r#type()
            .clone();
        let sum_ctor = match info_ty.view() {
            ExprView::Const { decl_name: n, .. } if n == N_SIMPROC_TYPE.get() => Some(&N_SUM_INL),
            ExprView::Const { decl_name: n, .. } if n == N_DSIMPROC_TYPE.get() => Some(&N_SUM_INR),
            _ => None,
        };
        let Some(sum_ctor) = sum_ctor else {
            let tp = info_ty.clone();
            let msg = m!(
                "Unexpected simproc type: Expected ",
                crate::data::vocab::message_format::of_const_name_port(
                    N_SIMPROC_TYPE.get().clone(),
                    false
                ),
                " or ",
                crate::data::vocab::message_format::of_const_name_port(
                    N_DSIMPROC_TYPE.get().clone(),
                    false
                ),
                ", but `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "` has type",
                crate::core::rt::message::indent_expr(&tp)
            );
            return crate::meta::synth_instance::throw_error(m, msg);
        };
        declare_simproc_builtin(
            m.inner_mut(),
            decl_name,
            post,
            sum_ctor.get(),
            add_decl_name,
        )
    })
}

/// A builtin simproc attribute's `post`: `stx[1].isNone || stx[1][0].getKind == ``simpPost`.
pub(crate) fn builtin_simproc_post(stx: &lean_types::init::prelude::Syntax) -> bool {
    let s1 = stx_arg(stx, 1);
    stx_is_none(&s1) || stx_kind(&stx_arg(&s1, 0)) == *N_SIMP_POST.get()
}

/// The registration a builtin simproc attribute's `addBuiltin` declares (Simp.Simproc's, and
/// Lean v4.33's BVDecide.Attr's): `declareBuiltin (← mkFreshUserName (declName ++ `declare))
/// (mkAppN (mkConst addDeclName) #[toExpr declName, toExpr post, procExpr])`, `procExpr` the
/// declaration under `sum_ctor` (`Sum.inl`/`Sum.inr` at `Simproc ⊕ DSimproc`).
pub(crate) fn declare_simproc_builtin(
    core: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
    post: bool,
    sum_ctor: &Name,
    add_decl_name: Name,
) -> R<()> {
    use lean_types::lean::expr::{Expr, ExprApi as _};
    use lean_types::lean::level::{Level, LevelApi as _};
    let konst = |n: &Name, us: Vec<Level>| Expr::r#const(n.clone(), lean_types::List::from_vec(us));
    let proc_expr = Expr::app(
        Expr::app(
            Expr::app(
                konst(sum_ctor, vec![Level::zero(), Level::zero()]),
                konst(N_SIMPROC_TYPE.get(), vec![]),
            ),
            konst(N_DSIMPROC_TYPE.get(), vec![]),
        ),
        konst(&decl_name, vec![]),
    );
    let post_expr = konst(
        if post {
            N_BOOL_TRUE.get()
        } else {
            N_BOOL_FALSE.get()
        },
        vec![],
    );
    let val = Expr::app(
        Expr::app(
            Expr::app(
                konst(&add_decl_name, vec![]),
                crate::data::vocab::to_expr::name_to_expr_aux(decl_name.clone()),
            ),
            post_expr,
        ),
        proc_expr,
    );
    let init_decl_name = crate::env::core_m_ops::mk_fresh_user_name(
        core,
        slean_init::core_data::init::prelude::name_append(decl_name, N_DECLARE.get().clone()),
    )?;
    crate::compiler_ir::compiler::init_attr::declare_builtin(core, init_decl_name, val).map(drop)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Simp.mkSimprocExt._auto_1", module = "Lean.Meta.Tactic.Simp.Simproc")] pub c_l_lean_meta_simp_mksimprocext_auto_1 "Lean.Meta.Simp.mkSimprocExt._auto_1" = { c_l_lean_meta_simp_mksimprocext_auto_1_closed_26() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_simp_mksimprocext_auto_1_closed_0 "Lean.Meta.Simp.mkSimprocExt._auto_1._closed_0" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_simp_mksimprocext_auto_1_closed_26 "Lean.Meta.Simp.mkSimprocExt._auto_1._closed_26" = {
        let v1077_x_1 = s("decl_name%");
        let v1078_x_1 = f_l_lean_mkatom(v1077_x_1.clone());
        let v1078_x_2 = c_l_lean_meta_simp_mksimprocext_auto_1_closed_3();
        let v1079_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1078_x_2.clone()).push(v1078_x_1.clone()));
        let v1075_x_1 = s("declName");
        let v1075_x_2 = s("Term");
        let v1075_x_3 = c_l_lean_meta_simp_mksimprocext_auto_1_closed_0();
        let v1075_x_4 = c_l_private_lean_meta_tactic_simp_simproc_0_lean_meta_simp_initfn_closed_5_00_x40_lean_meta_tactic_simp_simproc_1881898657_hygctx_hyg_2();
        let v1079_x_2 = f_l_lean_name_mkstr4(v1075_x_4.clone(), v1075_x_3.clone(), v1075_x_2.clone(), v1075_x_1.clone());
        let v1079_x_3 = boxed(2);
        let v1080_x_1 = ctor(1, [v1079_x_3.clone(), v1079_x_2.clone(), v1079_x_1.clone()], 0).finish();
        let v1071_x_1 = c_l_lean_meta_simp_mksimprocext_auto_1_closed_8();
        let v1072_x_1 = f_l_lean_mkatom(v1071_x_1.clone());
        let v1072_x_2 = c_l_lean_meta_simp_mksimprocext_auto_1_closed_3();
        let v1080_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1072_x_2.clone()).push(v1072_x_1.clone()));
        let v1082_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1080_x_2.clone()).push(v1080_x_1.clone()));
        let v1092_x_1 = c_l_lean_meta_simp_mksimprocext_auto_1_closed_8();
        let v1092_x_2 = c_l_private_init_data_array_basic_0_array_forin_x27unsafe_loop_at_00lean_meta_simp_simproccore_spec_1_closed_2();
        let v1092_x_3 = c_l_lean_meta_simp_mksimprocext_auto_1_closed_0();
        let v1092_x_4 = c_l_private_lean_meta_tactic_simp_simproc_0_lean_meta_simp_initfn_closed_5_00_x40_lean_meta_tactic_simp_simproc_1881898657_hygctx_hyg_2();
        let v1082_x_2 = f_l_lean_name_mkstr4(v1092_x_4.clone(), v1092_x_3.clone(), v1092_x_2.clone(), v1092_x_1.clone());
        let v1082_x_3 = boxed(2);
        let v1083_x_1 = ctor(1, [v1082_x_3.clone(), v1082_x_2.clone(), v1082_x_1.clone()], 0).finish();
        let v1083_x_2 = c_l_lean_meta_simp_mksimprocext_auto_1_closed_3();
        let v1084_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1083_x_2.clone()).push(v1083_x_1.clone()));
        let v1091_x_1 = s("null");
        let v1084_x_2 = f_l_lean_name_mkstr1(v1091_x_1.clone());
        let v1084_x_3 = boxed(2);
        let v1085_x_1 = ctor(1, [v1084_x_3.clone(), v1084_x_2.clone(), v1084_x_1.clone()], 0).finish();
        let v1085_x_2 = c_l_lean_meta_simp_mksimprocext_auto_1_closed_3();
        let v1086_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1085_x_2.clone()).push(v1085_x_1.clone()));
        let v1089_x_1 = s("tacticSeq1Indented");
        let v1089_x_2 = c_l_private_init_data_array_basic_0_array_forin_x27unsafe_loop_at_00lean_meta_simp_simproccore_spec_1_closed_2();
        let v1089_x_3 = c_l_lean_meta_simp_mksimprocext_auto_1_closed_0();
        let v1089_x_4 = c_l_private_lean_meta_tactic_simp_simproc_0_lean_meta_simp_initfn_closed_5_00_x40_lean_meta_tactic_simp_simproc_1881898657_hygctx_hyg_2();
        let v1086_x_2 = f_l_lean_name_mkstr4(v1089_x_4.clone(), v1089_x_3.clone(), v1089_x_2.clone(), v1089_x_1.clone());
        let v1086_x_3 = boxed(2);
        let v1087_x_1 = ctor(1, [v1086_x_3.clone(), v1086_x_2.clone(), v1086_x_1.clone()], 0).finish();
        let v1087_x_2 = c_l_lean_meta_simp_mksimprocext_auto_1_closed_3();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1087_x_2.clone()).push(v1087_x_1.clone()));
        let v1081_x_1 = s("tacticSeq");
        let v1081_x_2 = c_l_private_init_data_array_basic_0_array_forin_x27unsafe_loop_at_00lean_meta_simp_simproccore_spec_1_closed_2();
        let v1081_x_3 = c_l_lean_meta_simp_mksimprocext_auto_1_closed_0();
        let v1081_x_4 = c_l_private_lean_meta_tactic_simp_simproc_0_lean_meta_simp_initfn_closed_5_00_x40_lean_meta_tactic_simp_simproc_1881898657_hygctx_hyg_2();
        let x_2 = f_l_lean_name_mkstr4(v1081_x_4.clone(), v1081_x_3.clone(), v1081_x_2.clone(), v1081_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_simp_mksimprocext_auto_1_closed_3 "Lean.Meta.Simp.mkSimprocExt._auto_1._closed_3" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_simp_mksimprocext_auto_1_closed_8 "Lean.Meta.Simp.mkSimprocExt._auto_1._closed_8" = { s("exact") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Simp.registerSimprocAttr._auto_1", module = "Lean.Meta.Tactic.Simp.Simproc")] pub c_l_lean_meta_simp_registersimprocattr_auto_1 "Lean.Meta.Simp.registerSimprocAttr._auto_1" = { c_l_lean_meta_simp_mksimprocext_auto_1_closed_26() } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_array_basic_0_array_forin_x27unsafe_loop_at_00lean_meta_simp_simproccore_spec_1_closed_2 "_private.Init.Data.Array.Basic.0.Array.forIn'Unsafe.loop._at_.Lean.Meta.Simp.simprocCore.spec_1._closed_2" = {
        s("Tactic")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_simp_simproc_0_lean_meta_simp_initfn_closed_5_00_x40_lean_meta_tactic_simp_simproc_1881898657_hygctx_hyg_2 "_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.initFn._closed_5._@.Lean.Meta.Tactic.Simp.Simproc.1881898657._hygCtx._hyg.2" = {
        s("Lean")
    } }
}
