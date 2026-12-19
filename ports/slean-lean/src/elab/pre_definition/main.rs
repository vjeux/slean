//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/Main.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): the predefinition queries (`isNonRecursive`, `shouldUse*`) and
//! transformations (`setLevelMVarsAtPreDef`, `betaReduceLetRecApps`). `addPreDefinitions` and the
//! other phases stay compiled for now.

use crate::core::rt::names::name as name_of;
use lean_obj::{HashEq, LArray, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
use lean_types::lean::elab::pre_definition::termination_hint::{
    TerminationByApi, TerminationHintsApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::{Level, LevelApi, LevelView};
use lean_types::monad::MetaM;
use lean_types::{Option as LOption, OptionApi};

type MetaResult<T> = Result<T, Exception>;

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

/// `isNonRecursive preDef`: the value does not mention the definition, read from its summary
/// (spec 023 FR9).
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Main.0.Lean.Elab.isNonRecursive",
    boxed
)]
pub fn is_non_recursive(pre_def: PreDefinition) -> bool {
    let n = pre_def.decl_name().clone();
    !crate::data::util::fold_consts::summary(pre_def.value()).has_const(|c| name_beq(&n, c))
}

/// `setLevelMVarsAtPreDef preDef`: lingering universe metavariables set to zero, for error
/// recovery.
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Main.0.Lean.Elab.setLevelMVarsAtPreDef")]
pub fn set_level_mvars_at_pre_def(pre_def: PreDefinition) -> PreDefinition {
    if !crate::data::vocab::expr::has_level_mvar(pre_def.value()) {
        return pre_def;
    }
    let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, |args| {
        let l = Level::cast_ref(&args[0]);
        match l.view() {
            LevelView::Mvar { .. } => LOption::some(Level::zero()).into_obj(),
            _ => LOption::<Level>::none().into_obj(),
        }
    });
    let value =
        crate::data::util::replace_level::replace_level(f.into_obj(), pre_def.value().clone());
    pre_def.with_value(value)
}

fn is_rec_fn_const(e: &Expr, pre_defs: &LArray<PreDefinition>) -> bool {
    match e.view() {
        ExprView::Const { decl_name, .. } => {
            pre_defs.iter().any(|p| name_beq(p.decl_name(), decl_name))
        }
        _ => false,
    }
}

/// `betaReduceLetRecApps preDefs`: `(fun .. => ..) d` with `d` an application of one of the
/// functions beta-reduced, so that the recursion modules can eliminate it.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Main.0.Lean.Elab.betaReduceLetRecApps",
    boxed
)]
pub fn beta_reduce_let_rec_apps(
    m: &mut MetaM<'_>,
    pre_defs: LArray<PreDefinition>,
) -> MetaResult<LArray<PreDefinition>> {
    let mut out = Vec::with_capacity(pre_defs.len());
    for pre_def in pre_defs.iter() {
        // `preDef.value.find? (·.isConstOf …)` from the value's summary (spec 023 FR9)
        if !crate::data::util::fold_consts::summary(pre_def.value())
            .has_const(|c| pre_defs.iter().any(|p| name_beq(p.decl_name(), c)))
        {
            out.push(pre_def.clone());
            continue;
        }
        // `Core.transform preDef.value (pre := ...) (post := fun e => return .done e)` (slean-meta's)
        let pds = pre_defs.clone();
        let mut pre = move |_m: &mut CoreM<'_>, e: &Expr| {
            let redex = matches!(e.view(), ExprView::App { .. })
                && matches!(
                    crate::data::vocab::expr::get_app_fn(e).view(),
                    ExprView::Lam { .. }
                )
                && crate::data::vocab::expr::get_app_args(e.clone())
                    .iter()
                    .all(|a| is_rec_fn_const(&crate::data::vocab::expr::get_app_fn(a), &pds));
            Ok(if redex {
                crate::meta::transform::Step::Visit(crate::data::vocab::expr2::head_beta(e.clone()))
            } else {
                crate::meta::transform::Step::Continue(None)
            })
        };
        let mut post = crate::meta::transform::core_done;
        let value = crate::meta::transform::core_transform(
            m.inner_mut(),
            pre_def.value(),
            &mut pre,
            &mut post,
        )?;
        out.push(pre_def.clone().with_value(value));
    }
    Ok(LArray::from_vec(out))
}

/// `shouldUseStructural preDefs`: some function asks for `termination_by structural`.
#[lean_obj::lean_export("Lean.Elab.shouldUseStructural", boxed)]
pub fn should_use_structural(pre_defs: &LArray<PreDefinition>) -> bool {
    pre_defs.iter().any(|p| {
        p.termination()
            .termination_by_q()
            .get()
            .is_some_and(|t| t.structural())
    })
}

/// `shouldUsePartialFixpoint preDefs`: some function is a `partial_fixpoint`.
#[lean_obj::lean_export("Lean.Elab.shouldUsePartialFixpoint", boxed)]
pub fn should_use_partial_fixpoint(pre_defs: &LArray<PreDefinition>) -> bool {
    pre_defs
        .iter()
        .any(|p| p.termination().partial_fixpoint_q().get().is_some())
}

/// `shouldUseWF preDefs`: some function asks for `termination_by` (not structural) or
/// `decreasing_by`.
#[lean_obj::lean_export("Lean.Elab.shouldUseWF", boxed)]
pub fn should_use_wf(pre_defs: &LArray<PreDefinition>) -> bool {
    pre_defs.iter().any(|p| {
        let t = p.termination();
        t.termination_by_q().get().is_some_and(|t| !t.structural())
            || t.decreasing_by_q().get().is_some()
    })
}

// ------------------------------------------------------------------ adding the predefinitions

use crate::core::rt::CoreOps;
use crate::core::rt::trace::TraceM;
use crate::elab::pre_definition::basic::DocCtx;
use lean_obj::{LString, Nat};
use lean_types::init::prelude::InhabitedApi as _;
use lean_types::init::prelude::Syntax;
use lean_types::lean::attributes::AttributeApplicationTime;
use lean_types::lean::declaration::{
    ConstantVal, ConstantValApi, Declaration, DeclarationApi, DefinitionSafety, DefinitionVal,
    DefinitionValApi, ReducibilityHints, ReducibilityHintsApi, TheoremVal, TheoremValApi,
};
use lean_types::lean::elab::decl_modifiers::ModifiersApi as _;
use lean_types::lean::elab::def_view::DefKind;
use lean_types::lean::elab::pre_definition::termination_hint::{
    DecreasingByApi as _, PartialFixpointApi as _,
};
use lean_types::lean::elab::pre_definition::termination_measure::TerminationMeasure;
use lean_types::lean::exception::{ExceptionApi as _, ExceptionView};
use lean_types::lean::expr::MVarId;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::lean::meta::basic::ContextApi as _;
use lean_types::monad::{CoreM, TermFamily, TermM};
use lean_types::{List, ListApi as _};

lean_obj::import! {
    /// `mkInhabitantFor failedToMessage xs type`.
    fn mk_inhabitant_for(m: &mut MetaM<'_>, msg: MessageData, xs: LArray<Expr>, ty: Expr) -> MetaResult<Expr> = "l_Lean_Elab_mkInhabitantFor"(msg, xs, ty, m..4);
    /// `wfRecursion docCtx preDefs termMeasure?s`.
    fn wf_recursion(m: &mut TermM<'_>, doc_ctx: DocCtx, pre_defs: LArray<PreDefinition>, term_measures: LArray<LOption<TerminationMeasure>>) -> MetaResult<Obj> = "l_Lean_Elab_wfRecursion"(doc_ctx, pre_defs, term_measures, m..6);
}

/// An `m!` literal chunk: `stringToMessageData s`.
fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

fn msg_cat(parts: &[MessageData]) -> MessageData {
    let mut it = parts.iter().cloned();
    let first = it.next().unwrap_or_else(|| text(""));
    it.fold(first, MessageData::compose)
}

/// `preDefs[i]!`.
fn get_pre_def(pre_defs: &LArray<PreDefinition>, i: usize) -> PreDefinition {
    match pre_defs.get(i) {
        Some(p) => p.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(
                crate::lean_globals::lean::elab::pre_definition::basic::DEFAULT
                    .get()
                    .clone(),
            ),
            LString::new("Error: index out of bounds"),
        ),
    }
}

/// `trace[cls] msg` (the message built only when the class is enabled).
fn trace<'a, M: TraceM<'a>>(
    m: &mut M,
    cls: &[&str],
    msg: impl FnOnce() -> MessageData,
) -> MetaResult<()> {
    let cls = name_of(cls);
    if crate::core::rt::trace::is_tracing_enabled_for(m.trace_core(), &cls) {
        crate::core::rt::trace::add_trace(m, &cls, msg())?;
    }
    Ok(())
}

/// `throwErrorAt ref msg`.
fn throw_error_at<T>(m: &mut CoreM<'_>, r: &Syntax, msg: MessageData) -> MetaResult<T> {
    let r = slean_init::core_data::init::prelude::replace_ref(r, &m.ref_());
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `logErrorAt ref msg` in `CoreM`.
fn log_error_at(m: &mut CoreM<'_>, r: &Syntax, msg: MessageData) -> MetaResult<()> {
    crate::core::rt::log::log_at(
        m,
        r,
        msg,
        lean_types::lean::message::MessageSeverity::Error,
        false,
    )
}

/// `throwAbortCommand`.
fn throw_abort_command<T>() -> MetaResult<T> {
    Err(Exception::internal(
        crate::lean_globals::lean::elab::exception::ABORT_COMMAND_EXCEPTION_ID
            .get()
            .clone(),
        crate::lean_globals::lean::data::kv_map::EMPTY.get().clone(),
    ))
}

/// Whether `try .. catch` (`Core.tryCatch`) lets the exception through to its handler.
fn catchable(ex: &Exception) -> bool {
    !(crate::core::rt::trace::is_uncatchable(ex))
}

/// `withRef ref x` in `MetaM`.
fn with_ref_meta<R>(m: &mut MetaM<'_>, r: &Syntax, f: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
    use lean_types::lean::core_m::ContextApi as _;
    let core_ctx = m.inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(|core| core.rebind(&core_ctx), |m| f(m))
}

/// `instantiateMVars e` in `MetaM`.
fn instantiate_mvars(m: &mut MetaM<'_>, e: Expr) -> Expr {
    crate::elab::port_util::instantiate_mvars_meta(m, e)
}

/// `Meta.collectMVars e`: the unassigned metavariables of `e` (instantiated), and those of the
/// pending terms of the delayed-assigned ones.
fn meta_collect_mvars(
    m: &mut MetaM<'_>,
    s: lean_types::lean::util::collect_m_vars::State,
    e: Expr,
) -> MetaResult<lean_types::lean::util::collect_m_vars::State> {
    use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi as _;
    use lean_types::lean::util::collect_m_vars::StateApi as _;
    let e = instantiate_mvars(m, e);
    let saved = s.result().len();
    let mut s = crate::data::util::collect_mvars::collect_mvars(s, e);
    let added: Vec<MVarId> = s.result().iter().skip(saved).cloned().collect();
    for mvar_id in added {
        let mctx = m.with_state(|st| {
            use lean_types::lean::meta::basic::StateApi as _;
            st.mctx().clone()
        });
        if let Some(d) =
            crate::data::vocab::metavar_context::get_delayed_mvar_assignment_core_q(&mctx, &mvar_id)
                .get()
        {
            let pending = crate::data::vocab::expr::mk_mvar(d.mvar_id_pending().clone());
            s = meta_collect_mvars(m, s, pending)?;
        }
    }
    Ok(s)
}

/// `getMVarsAtPreDef preDef`: the unassigned metavariables of the value and the type.
/// `collectMVarsAtPreDef preDef`: the metavariables of the value, then of the type, added to the
/// `StateRefT CollectMVars.State` (here passed through; its only caller is ported).
fn collect_mvars_at_pre_def(
    m: &mut MetaM<'_>,
    s: lean_types::lean::util::collect_m_vars::State,
    pre_def: &PreDefinition,
) -> MetaResult<lean_types::lean::util::collect_m_vars::State> {
    let s = meta_collect_mvars(m, s, pre_def.value().clone())?;
    meta_collect_mvars(m, s, pre_def.r#type().clone())
}

#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Main.0.Lean.Elab.getMVarsAtPreDef",
    boxed
)]
pub fn get_mvars_at_pre_def(
    m: &mut MetaM<'_>,
    pre_def: PreDefinition,
) -> MetaResult<LArray<MVarId>> {
    use lean_types::init::prelude::InhabitedApi;
    use lean_types::lean::util::collect_m_vars::StateApi as _;
    let s = crate::lean_globals::lean::util::collect_m_vars::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    let s = collect_mvars_at_pre_def(m, s, &pre_def)?;
    Ok(s.result().clone())
}

/// `ensureNoUnassignedLevelMVarsAtPreDef preDef`: lingering universe metavariables reported
/// (through their error infos, or the first expression exposing one) and set to zero.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Main.0.Lean.Elab.ensureNoUnassignedLevelMVarsAtPreDef",
    boxed
)]
pub fn ensure_no_unassigned_level_mvars_at_pre_def(
    m: &mut TermM<'_>,
    pre_def: PreDefinition,
) -> MetaResult<PreDefinition> {
    use lean_types::lean::util::collect_level_m_vars::StateApi as _;
    if !crate::data::vocab::expr::has_level_mvar(pre_def.value()) {
        return Ok(pre_def);
    }
    let v = instantiate_mvars(m.inner_mut(), pre_def.value().clone());
    let empty = {
        use lean_types::init::prelude::InhabitedApi;
        crate::lean_globals::lean::util::collect_level_m_vars::INST_INHABITED_STATE
            .get()
            .default()
            .clone()
    };
    let pending = crate::data::util::collect_level_mvars::collect_level_mvars(empty, v)
        .result()
        .clone();
    if crate::elab::term::term_elab_m::log_unassigned_level_mvars_using_error_infos(m, &pending)? {
        return Ok(set_level_mvars_at_pre_def(pre_def));
    }
    let has_errors = {
        use lean_types::lean::core_m::StateApi as _;
        let msgs = m.inner().inner().with_state(|s| s.messages().clone());
        crate::data::vocab::message::has_errors(&msgs)
    };
    if has_errors {
        return Ok(set_level_mvars_at_pre_def(pre_def));
    }
    let (name, value) = (pre_def.decl_name().clone(), pre_def.value().clone());
    let (f, _scope_f) = crate::elab::scoped::scoped_monadic_fn::<TermFamily>(1, move |m, args| {
        let e = Expr::cast_ref(&args[0]).clone();
        let r: MetaResult<()> = (|| {
            let exposed =
                crate::elab::term::term_elab_m::expose_level_mvars(m.inner_mut(), value.clone())?;
            let msg = msg_cat(&[
                text("declaration `"),
                crate::data::vocab::message::message_of_name(name.clone()),
                text("` contains universe level metavariables at the expression"),
                crate::data::vocab::message_format::indent_expr_port(e),
                text("\nin the declaration body"),
                crate::data::vocab::message_format::indent_expr_port(exposed),
            ]);
            // TermElabM's `throwError` (its macro stack too)
            crate::elab::term::term_elab_m::throw_error_spec(m, msg).map(|_| ())
        })();
        r.map(|()| Obj::boxed(0)).map_err(|e| e.into_obj())
    });
    match crate::elab::term::term_elab_m::for_each_expr_with_exposed_level_mvars(
        m,
        pre_def.value().clone(),
        f.into_obj(),
    ) {
        Ok(_) => throw_abort_command(),
        Err(e) if catchable(&e) => {
            crate::core::rt::log::log_exception(m, &e)?;
            Ok(set_level_mvars_at_pre_def(pre_def))
        }
        Err(e) => Err(e),
    }
}

/// `ensureNoUnassignedMVarsAtPreDef preDef`: unassigned metavariables reported and the value
/// replaced by `sorry`, or the universe metavariables checked.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Main.0.Lean.Elab.ensureNoUnassignedMVarsAtPreDef",
    boxed
)]
pub fn ensure_no_unassigned_mvars_at_pre_def(
    m: &mut TermM<'_>,
    pre_def: PreDefinition,
) -> MetaResult<PreDefinition> {
    let pending = get_mvars_at_pre_def(m.inner_mut(), pre_def.clone())?;
    if !crate::elab::term::term_elab_m::log_unassigned_using_error_infos(
        m,
        &pending,
        LOption::none(),
    )? {
        return ensure_no_unassigned_level_mvars_at_pre_def(m, pre_def);
    }
    let ty = pre_def.r#type().clone();
    let sorry = crate::elab::term::term_elab_m::with_ref(m, &pre_def.r#ref().clone(), |m| {
        crate::meta::sorry::exports::mk_labeled_sorry(m.inner_mut(), ty, true, true)
    })?;
    let pre_def = pre_def.with_value(sorry);
    if get_mvars_at_pre_def(m.inner_mut(), pre_def.clone())?.is_empty() {
        Ok(pre_def)
    } else {
        throw_abort_command()
    }
}

fn constant_val(pre_def: &PreDefinition) -> ConstantVal {
    ConstantVal::mk(
        pre_def.decl_name().clone(),
        pre_def.level_params().clone(),
        pre_def.r#type().clone(),
    )
}

/// `addSorried docCtx preDefs`: the predefinitions not yet declared added with `sorry` values.
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Main.0.Lean.Elab.addSorried", boxed)]
pub fn add_sorried(
    m: &mut TermM<'_>,
    doc_ctx: DocCtx,
    pre_defs: &LArray<PreDefinition>,
) -> MetaResult<()> {
    use crate::elab::pre_definition::basic as b;
    for pre_def in pre_defs.iter() {
        let env = m.inner().inner().env();
        if crate::env::environment::contains(env, pre_def.decl_name().clone(), true) {
            continue;
        }
        let value =
            crate::meta::sorry::exports::mk_sorry(m.inner_mut(), pre_def.r#type().clone(), true)?;
        let all = List::from_vec(vec![pre_def.decl_name().clone()]);
        let decl = if crate::elab::def_view::def_kind_is_theorem(pre_def.kind()) {
            Declaration::thm_decl(TheoremVal::mk(constant_val(pre_def), value, all))
        } else {
            Declaration::defn_decl(DefinitionVal::mk(
                constant_val(pre_def),
                value,
                ReducibilityHints::r#abbrev(),
                DefinitionSafety::Safe,
                all,
            ))
        };
        crate::env::add_decl::add_decl(m.inner_mut().inner_mut(), decl, false)?;
        let one = LArray::from_vec(vec![pre_def.clone()]);
        b::apply_attributes_of(m, &one, AttributeApplicationTime::AfterTypeChecking)?;
        b::add_pre_def_docs(m, doc_ctx.clone(), pre_def.clone())?;
        b::apply_attributes_of(m, &one, AttributeApplicationTime::AfterCompilation)?;
        b::add_pre_def_info(m, pre_def.clone())?;
    }
    Ok(())
}

/// `addAndCompilePartial docCtx preDefs useSorry`: each `partial` function added as an opaque
/// constant with an inhabitant (or `sorry`) of its type, then its implementation.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Main.0.Lean.Elab.addAndCompilePartial",
    boxed
)]
pub fn add_and_compile_partial(
    m: &mut TermM<'_>,
    doc_ctx: DocCtx,
    pre_defs: LArray<PreDefinition>,
    use_sorry: bool,
) -> MetaResult<()> {
    for pre_def in pre_defs.iter() {
        trace(m, &["Elab", "definition"], || {
            msg_cat(&[
                text("processing "),
                crate::data::vocab::message::message_of_name(pre_def.decl_name().clone()),
            ])
        })?;
        let all = List::from_vec(pre_defs.iter().map(|p| p.decl_name().clone()).collect());
        let (ctx, xs, ty) = crate::elab::port_util::forall_telescope_ctx(
            m.inner_mut(),
            pre_def.r#type().clone(),
            false,
        )?;
        crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx, |m| -> MetaResult<()> {
            let value = if use_sorry {
                let s =
                    crate::elab::term::term_elab_m::with_ref(m, &pre_def.r#ref().clone(), |m| {
                        crate::meta::sorry::exports::mk_labeled_sorry(
                            m.inner_mut(),
                            ty.clone(),
                            true,
                            true,
                        )
                    })?;
                crate::meta::binding::exports::mk_lambda_fvars(
                    m.inner_mut(),
                    &xs,
                    s,
                    false,
                    true,
                    false,
                    true,
                    lean_types::lean::expr::BinderInfo::from_repr(1),
                )?
            } else {
                let msg = msg_cat(&[
                    text("failed to compile 'partial' definition `"),
                    crate::data::vocab::message::message_of_name(pre_def.decl_name().clone()),
                    text("`"),
                ]);
                mk_inhabitant_for(m.inner_mut(), msg, xs.clone(), ty.clone())?
            };
            let p = pre_def.clone().with_kind(DefKind::Opaque).with_value(value);
            crate::elab::pre_definition::basic::add_non_rec(
                m,
                doc_ctx.clone(),
                p,
                true,
                all,
                true,
                false,
                false,
                true,
            )
        })?;
    }
    crate::elab::pre_definition::basic::add_and_compile_partial_rec(m, doc_ctx, pre_defs)
}

/// `partitionPreDefs preDefs`: the strongly connected components of the call graph, in
/// `Lean.SCC.scc`'s order.
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Main.0.Lean.Elab.partitionPreDefs")]
pub fn partition_pre_defs(pre_defs: LArray<PreDefinition>) -> LArray<LArray<PreDefinition>> {
    let get_pre_def = |n: &Name| -> PreDefinition {
        match pre_defs.iter().find(|p| name_beq(p.decl_name(), n)) {
            Some(p) => p.clone(),
            None => lean_types::externs::init::prelude::panic_core(
                &lean_types::init::prelude::Inhabited::mk(
                    crate::lean_globals::lean::elab::pre_definition::basic::DEFAULT
                        .get()
                        .clone(),
                ),
                LString::new("value is none"),
            ),
        }
    };
    let vertices: Vec<Name> = pre_defs.iter().map(|p| p.decl_name().clone()).collect();
    let successors_of = |n: &Name| -> Vec<Name> {
        // `foldConsts [] fun c cs => if .. then c :: cs else cs`: the used constants, reversed
        let used: Vec<Name> =
            crate::data::util::fold_consts::get_used_constants(get_pre_def(n).value().clone())
                .iter()
                .cloned()
                .collect();
        used.iter()
            .rev()
            .filter(|c| pre_defs.iter().any(|p| name_beq(p.decl_name(), c)))
            .cloned()
            .collect()
    };
    let sccs = scc(&vertices, successors_of);
    LArray::from_vec(
        sccs.into_iter()
            .map(|c| LArray::from_vec(c.iter().map(|n| get_pre_def(n)).collect()))
            .collect(),
    )
}

/// `Lean.SCC.scc vertices successorsOf`: Tarjan's algorithm, as Lean runs it.
fn scc(vertices: &[Name], successors_of: impl Fn(&Name) -> Vec<Name>) -> Vec<Vec<Name>> {
    #[derive(Clone, Copy, Default)]
    struct Data {
        index: Option<usize>,
        lowlink: Option<usize>,
        on_stack: bool,
    }
    struct St {
        stack: Vec<Name>,
        next_index: usize,
        data: Vec<(Name, Data)>,
        sccs: Vec<Vec<Name>>,
    }
    impl St {
        fn get(&self, a: &Name) -> Data {
            self.data
                .iter()
                .find(|(n, _)| name_beq(n, a))
                .map(|(_, d)| *d)
                .unwrap_or_default()
        }
        fn set(&mut self, a: &Name, d: Data) {
            match self.data.iter_mut().find(|(n, _)| name_beq(n, a)) {
                Some(e) => e.1 = d,
                None => self.data.push((a.clone(), d)),
            }
        }
        fn modify(&mut self, a: &Name, f: impl FnOnce(Data) -> Data) {
            if let Some(e) = self.data.iter_mut().find(|(n, _)| name_beq(n, a)) {
                e.1 = f(e.1);
            }
        }
    }
    fn aux(st: &mut St, successors_of: &dyn Fn(&Name) -> Vec<Name>, a: &Name) {
        // `push a`
        st.stack.push(a.clone());
        let i = st.next_index;
        st.next_index += 1;
        st.set(
            a,
            Data {
                index: Some(i),
                lowlink: Some(i),
                on_stack: true,
            },
        );
        let update = |st: &mut St, v: Option<usize>| {
            st.modify(a, |d| Data {
                lowlink: match (d.lowlink, v) {
                    (i, None) => i,
                    (None, j) => j,
                    (Some(i), Some(j)) => Some(if i < j { i } else { j }),
                },
                ..d
            })
        };
        for b in successors_of(a) {
            let bd = st.get(&b);
            if bd.index.is_none() {
                aux(st, successors_of, &b);
                let bd = st.get(&b);
                update(st, bd.lowlink);
            } else if bd.on_stack {
                update(st, bd.index);
            }
        }
        let ad = st.get(a);
        if ad.lowlink == ad.index {
            // `addSCC a`: pop up to and including `a` (the stack's top is its last element)
            let mut new_scc: Vec<Name> = Vec::new();
            loop {
                let Some(b) = st.stack.pop() else {
                    break;
                };
                st.modify(&b, |d| Data {
                    on_stack: false,
                    ..d
                });
                let done = name_beq(&b, a);
                new_scc.insert(0, b);
                if done {
                    break;
                }
            }
            st.sccs.push(new_scc);
        }
    }
    let mut st = St {
        stack: Vec::new(),
        next_index: 0,
        data: Vec::new(),
        sccs: Vec::new(),
    };
    for a in vertices {
        if st.get(a).index.is_none() {
            aux(&mut st, &successors_of, a);
        }
    }
    st.sccs
}

/// `ensureFunIndReservedNamesAvailable preDefs`: the functional induction principles' names are
/// free.
#[lean_obj::lean_export("Lean.Elab.ensureFunIndReservedNamesAvailable", boxed)]
pub fn ensure_fun_ind_reserved_names_available(
    m: &mut MetaM<'_>,
    pre_defs: &LArray<PreDefinition>,
) -> MetaResult<()> {
    for p in pre_defs.iter() {
        with_ref_meta(m, p.r#ref(), |m| {
            ensure_reserved_name_available(m, p.decl_name().clone(), "induct")
        })?;
    }
    let first = get_pre_def(pre_defs, 0);
    with_ref_meta(m, first.r#ref(), |m| {
        ensure_reserved_name_available(m, first.decl_name().clone(), "mutual_induct")
    })?;
    Ok(())
}

/// `checkTerminationByHints preDefs`: a clique's termination hints are consistent.
#[lean_obj::lean_export("Lean.Elab.checkTerminationByHints", boxed)]
pub fn check_termination_by_hints(
    m: &mut CoreM<'_>,
    pre_defs: &LArray<PreDefinition>,
) -> MetaResult<()> {
    use crate::elab::pre_definition::termination_hint::{
        is_coinductive_fixpoint, is_inductive_fixpoint, is_lattice_theoretic, is_partial_fixpoint,
        termination_hints_is_not_none,
    };
    let Some(with) = pre_defs
        .iter()
        .find(|p| termination_hints_is_not_none(p.termination()))
        .cloned()
    else {
        return Ok(());
    };
    let without: Vec<PreDefinition> = pre_defs
        .iter()
        .filter(|p| p.termination().termination_by_q().get().is_none())
        .cloned()
        .collect();
    let structural = with
        .termination()
        .termination_by_q()
        .get()
        .is_some_and(|t| t.structural());
    let fp_any = |p: &PreDefinition,
                  f: fn(
        lean_types::lean::elab::pre_definition::termination_hint::PartialFixpointType,
    ) -> bool| {
        p.termination()
            .partial_fixpoint_q()
            .get()
            .is_some_and(|x| f(x.fixpoint_type()))
    };
    let partial = fp_any(&with, is_partial_fixpoint);
    let inductive = fp_any(&with, is_inductive_fixpoint);
    let coinductive = fp_any(&with, is_coinductive_fixpoint);
    let with_name = || crate::data::vocab::message::message_of_name(with.decl_name().clone());
    for p in pre_defs.iter() {
        if let Some(term_by) = p.termination().termination_by_q().get().cloned() {
            if let Some(pf) = p.termination().partial_fixpoint_q().get().cloned() {
                use lean_types::lean::elab::pre_definition::termination_hint::PartialFixpointType as T;
                let what = match pf.fixpoint_type() {
                    T::PartialFixpoint => "a partial fixpoint",
                    T::InductiveFixpoint => "an inductive fixpoint",
                    T::CoinductiveFixpoint => "a coinductive fixpoint",
                };
                return throw_error_at(
                    m,
                    pf.r#ref(),
                    text(&format!(
                        "conflicting annotations: this function cannot be both terminating and {what}"
                    )),
                );
            }
            if !structural && !partial && !inductive && !coinductive && !without.is_empty() {
                let names: Vec<MessageData> = without
                    .iter()
                    .map(|q| crate::data::vocab::message::message_of_name(q.decl_name().clone()))
                    .collect();
                let list = crate::data::vocab::message::message_and_list(List::from_vec(names));
                let does = if without.len() == 1 { "does" } else { "do" };
                log_error_at(
                    m,
                    term_by.r#ref(),
                    msg_cat(&[
                        text(
                            "incomplete set of termination hints:\nThis function is mutually recursive with ",
                        ),
                        list,
                        text(&format!(
                            ", which {does} not have a termination hint.\nThe present clause is ignored."
                        )),
                    ]),
                )?;
            }
            if structural && !term_by.structural() {
                return throw_error_at(
                    m,
                    term_by.r#ref(),
                    msg_cat(&[
                        text(
                            "Incompatible termination hint; this function is mutually recursive with ",
                        ),
                        with_name(),
                        text(
                            ", which is marked as `termination_by structural` so this one also needs to be marked `structural`.",
                        ),
                    ]),
                );
            }
            if !structural && term_by.structural() {
                return throw_error_at(
                    m,
                    term_by.r#ref(),
                    msg_cat(&[
                        text(
                            "Incompatible termination hint; this function is mutually recursive with ",
                        ),
                        with_name(),
                        text(
                            ", which is not marked as `structural` so this one cannot be `structural` either.",
                        ),
                    ]),
                );
            }
            if term_by.structural() {
                if let Some(decr) = p.termination().decreasing_by_q().get().cloned() {
                    log_error_at(
                        m,
                        decr.r#ref(),
                        text(
                            "Incompatible termination hint; this function is marked as structurally recursive, so no explicit termination proof is needed.",
                        ),
                    )?;
                }
            }
        }
        if partial && !fp_any(p, is_partial_fixpoint) {
            return throw_error_at(
                m,
                p.r#ref(),
                msg_cat(&[
                    text(
                        "Incompatible termination hint; this function is mutually recursive with ",
                    ),
                    with_name(),
                    text(
                        ", which is marked as `partial_fixpoint` so this one also needs to be marked `partial_fixpoint`.",
                    ),
                ]),
            );
        }
        if inductive && !fp_any(p, is_lattice_theoretic) {
            return throw_error_at(
                m,
                p.r#ref(),
                msg_cat(&[
                    text(
                        "Incompatible termination hint; this function is mutually recursive with ",
                    ),
                    with_name(),
                    text(
                        ", which is marked as\n        `inductive_fixpoint` so this one also needs to be marked `inductive_fixpoint` or `coinductive_fixpoint`.",
                    ),
                ]),
            );
        }
        if coinductive && !fp_any(p, is_lattice_theoretic) {
            return throw_error_at(
                m,
                p.r#ref(),
                msg_cat(&[
                    text(
                        "Incompatible termination hint; this function is mutually recursive with ",
                    ),
                    with_name(),
                    text(
                        ", which is marked as `coinductive_fixpoint` so this one also needs to be marked `inductive_fixpoint` or `coinductive_fixpoint`.",
                    ),
                ]),
            );
        }
        if fp_any(p, is_partial_fixpoint) {
            if let Some(decr) = p.termination().decreasing_by_q().get().cloned() {
                log_error_at(
                    m,
                    decr.r#ref(),
                    text(
                        "Invalid `decreasing_by`; this function is marked as partial_fixpoint, so no explicit termination proof is needed.",
                    ),
                )?;
            }
        }
        if fp_any(p, is_inductive_fixpoint) {
            if let Some(decr) = p.termination().decreasing_by_q().get().cloned() {
                log_error_at(
                    m,
                    decr.r#ref(),
                    text(
                        "Invalid `decreasing_by`; this function is marked as inductive_fixpoint, so no explicit termination proof is needed.",
                    ),
                )?;
            }
        }
        if fp_any(p, is_inductive_fixpoint) {
            if let Some(decr) = p.termination().decreasing_by_q().get().cloned() {
                log_error_at(
                    m,
                    decr.r#ref(),
                    text(
                        "Invalid `decreasing_by`; this function is marked as coinductive_fixpoint, so no explicit termination proof is needed.",
                    ),
                )?;
            }
        }
        if !partial {
            if let Some(stx) = p.termination().partial_fixpoint_q().get().cloned() {
                if is_partial_fixpoint(stx.fixpoint_type()) {
                    return throw_error_at(
                        m,
                        stx.r#ref(),
                        msg_cat(&[
                            text(
                                "Incompatible termination hint; this function is mutually recursive with ",
                            ),
                            with_name(),
                            text(
                                ", which is not also marked as `partial_fixpoint`, so this one cannot be either.",
                            ),
                        ]),
                    );
                }
            }
        }
        if !(inductive || coinductive) {
            if let Some(stx) = p.termination().partial_fixpoint_q().get().cloned() {
                if is_lattice_theoretic(stx.fixpoint_type()) {
                    return throw_error_at(
                        m,
                        stx.r#ref(),
                        msg_cat(&[
                            text(
                                "Incompatible termination hint; this function is mutually recursive with ",
                            ),
                            with_name(),
                            text(
                                ", which is not also marked as `inductive_fixpoint` or `coinductive_fixpoint`, so this one cannot be either.",
                            ),
                        ]),
                    );
                }
            }
        }
    }
    Ok(())
}

/// `elabTerminationByHints preDefs`: each `termination_by` elaborated to a measure.
#[lean_obj::lean_export("Lean.Elab.elabTerminationByHints", boxed)]
pub fn elab_termination_by_hints(
    m: &mut TermM<'_>,
    pre_defs: LArray<PreDefinition>,
) -> MetaResult<LArray<LOption<TerminationMeasure>>> {
    let mut out = Vec::with_capacity(pre_defs.len());
    for p in pre_defs.iter() {
        // `lambdaTelescope preDef.value fun xs _ => pure xs.size` (fresh ids for its variables)
        let arity =
            crate::elab::port_util::lambda_telescope_ctx(m.inner_mut(), p.value().clone(), false)?
                .1
                .len();
        let hints = p.termination().clone();
        let r = match hints.termination_by_q().get().cloned() {
            None => LOption::none(),
            Some(t) => LOption::some(crate::sym::elab::pre_definition::termination_measure::elab(
                m,
                p.decl_name().clone(),
                p.r#type().clone(),
                Nat::from_u64(arity as u64),
                hints.extra_params().clone(),
                t,
            )?),
        };
        out.push(r);
    }
    Ok(LArray::from_vec(out))
}

/// `orelseMergeErrors x y` in `TermElabM`: `y` after `x` fails with an error (the environment and
/// metavariable context restored), the two messages merged when both fail.
fn orelse_merge_errors(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> MetaResult<()>,
    y: impl FnOnce(&mut TermM<'_>) -> MetaResult<()>,
) -> MetaResult<()> {
    use lean_types::lean::meta::basic::StateApi as _;
    let env = m.inner().inner().env();
    let mctx = m.inner().with_state(|s| s.mctx().clone());
    let ex = match x(m) {
        Ok(()) => return Ok(()),
        Err(ex) if !catchable(&ex) => return Err(ex),
        Err(ex) => ex,
    };
    crate::elab::port_util::meta_modify_env(m.inner_mut(), |_| env);
    m.inner_mut().state().update(|s| s.with_mctx(mctx));
    let (ref1, msg1) = match ex.view() {
        ExceptionView::Error { r#ref, msg } => (r#ref.clone(), msg.clone()),
        _ => return Err(ex),
    };
    match y(m) {
        Ok(()) => Ok(()),
        Err(ex2) if !catchable(&ex2) => Err(ex2),
        Err(ex2) => match ex2.view() {
            ExceptionView::Error { msg, .. } => {
                use lean_types::init::data::format::basic::{Format, FormatApi};
                // the public `orelseMergeErrors`' `m₁ ++ Format.line ++ Format.line ++ m₂`
                let line = || crate::data::vocab::message::message_of_format(Format::line());
                let merged = MessageData::compose(
                    MessageData::compose(MessageData::compose(msg1, line()), line()),
                    msg.clone(),
                );
                Err(Exception::error(ref1, merged))
            }
            _ => Err(ex2),
        },
    }
}

/// `mapError x f`: an error's message mapped by `f`.
fn map_error(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> MetaResult<()>,
    f: impl FnOnce(MessageData) -> MessageData,
) -> MetaResult<()> {
    match x(m) {
        Err(ex) if catchable(&ex) => match ex.view() {
            ExceptionView::Error { r#ref, msg } => {
                Err(Exception::error(r#ref.clone(), f(msg.clone())))
            }
            _ => Err(ex),
        },
        r => r,
    }
}

/// `addPreDefinitions docCtx preDefs`: the elaborated definitions of a declaration added to the
/// environment, clique by clique: non-recursive, `unsafe`, `partial`, or by structural,
/// well-founded or fixpoint recursion (with `sorry` or as an axiom on failure).
#[lean_obj::lean_export("Lean.Elab.addPreDefinitions", boxed)]
pub fn add_pre_definitions(
    m: &mut TermM<'_>,
    doc_ctx: DocCtx,
    pre_defs: LArray<PreDefinition>,
) -> MetaResult<()> {
    let ctx = m
        .inner()
        .ctx()
        .clone()
        .with_lctx(
            crate::lean_globals::lean::local_context::EMPTY
                .get()
                .clone(),
        )
        .with_local_instances(LArray::new());
    let doc_ctx = lean_obj::Shared::new(doc_ctx);
    let pre_defs = lean_obj::Shared::new(pre_defs);
    crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx, move |m| {
        crate::elab::pre_definition::basic::profileit_t(
            m,
            "process pre-definitions",
            name_of(&["Lean", "Elab", "addPreDefinitions"]),
            move |m| {
                let (doc_ctx, pre_defs) = (doc_ctx.get().clone(), pre_defs.get().clone());
                crate::core::rt::trace::with_trace_node(
                    m,
                    &name_of(&["Elab", "def", "processPreDef"]),
                    crate::core::rt::trace::default_trace_result,
                    |_, _| Ok(text("process pre-definitions")),
                    move |m| add_pre_definitions_core(m, doc_ctx, pre_defs).map(|()| Obj::boxed(0)),
                    true,
                    "",
                )
            },
        )
        .map(|_| ())
    })
}

fn add_pre_definitions_core(
    m: &mut TermM<'_>,
    doc_ctx: DocCtx,
    pre_defs: LArray<PreDefinition>,
) -> MetaResult<()> {
    use crate::elab::pre_definition::basic as b;
    for p in pre_defs.iter() {
        trace(m, &["Elab", "definition", "body"], || {
            msg_cat(&[
                crate::data::vocab::message::message_of_name(p.decl_name().clone()),
                text(" : "),
                crate::data::vocab::message_format::of_expr_port(p.r#type().clone()),
                text(" :=\n"),
                crate::data::vocab::message_format::of_expr_port(p.value().clone()),
            ])
        })?;
    }
    let mut ensured = Vec::with_capacity(pre_defs.len());
    for p in pre_defs.iter() {
        ensured.push(ensure_no_unassigned_mvars_at_pre_def(m, p.clone())?);
    }
    let pre_defs = beta_reduce_let_rec_apps(m.inner_mut(), LArray::from_vec(ensured))?;
    let cliques = partition_pre_defs(pre_defs);
    for pre_defs in cliques.iter() {
        let pre_defs = pre_defs.clone();
        trace(m, &["Elab", "definition", "scc"], || {
            let names: Vec<Name> = pre_defs.iter().map(|p| p.decl_name().clone()).collect();
            crate::data::vocab::message::message_of_list(List::from_vec(
                names
                    .into_iter()
                    .map(crate::data::vocab::message::message_of_name)
                    .collect(),
            ))
        })?;
        if pre_defs.len() == 1 && is_non_recursive(get_pre_def(&pre_defs, 0)) {
            let pre_def =
                b::erase_rec_app_syntax(m.inner_mut().inner_mut(), get_pre_def(&pre_defs, 0))?;
            crate::meta::eqns::exports::ensure_eqn_reserved_names_available(
                m.inner_mut().inner_mut(),
                pre_def.decl_name().clone(),
            )?;
            let all = List::from_vec(vec![pre_def.decl_name().clone()]);
            if crate::elab::decl_modifiers::modifiers_is_noncomputable(pre_def.modifiers()) {
                b::add_non_rec(
                    m,
                    doc_ctx.clone(),
                    pre_def.clone(),
                    true,
                    all,
                    true,
                    true,
                    false,
                    true,
                )?;
            } else {
                b::add_and_compile_non_rec(m, doc_ctx.clone(), pre_def.clone(), all, true, false)?;
            }
            crate::elab::pre_definition::termination_hint::termination_hints_ensure_none(
                m.inner_mut().inner_mut(),
                pre_def.termination().clone(),
                LString::new("not recursive"),
            )?;
        } else if pre_defs.iter().any(|p| p.modifiers().is_unsafe()) {
            b::add_and_compile_unsafe(
                m,
                doc_ctx.clone(),
                pre_defs.clone(),
                DefinitionSafety::Unsafe,
            )?;
            for p in pre_defs.iter() {
                crate::elab::pre_definition::termination_hint::termination_hints_ensure_none(
                    m.inner_mut().inner_mut(),
                    p.termination().clone(),
                    LString::new("unsafe"),
                )?;
            }
        } else if pre_defs
            .iter()
            .any(|p| crate::elab::decl_modifiers::modifiers_is_partial(p.modifiers()))
        {
            for p in pre_defs.iter() {
                // `(← whnfD preDef.type)` runs before the `isPartial` test (`do` lifts it)
                let t =
                    crate::meta::meta_basic::exports::whnf_d(m.inner_mut(), p.r#type().clone())?;
                if crate::elab::decl_modifiers::modifiers_is_partial(p.modifiers()) {
                    if !matches!(t.view(), ExprView::ForallE { .. }) {
                        let msg = msg_cat(&[
                            text("invalid use of `partial`, `"),
                            crate::data::vocab::message::message_of_name(p.decl_name().clone()),
                            text("` is not a function"),
                            crate::data::vocab::message_format::indent_expr_port(
                                p.r#type().clone(),
                            ),
                        ]);
                        return crate::elab::term::term_elab_m::with_ref(
                            m,
                            &p.r#ref().clone(),
                            |m| {
                                // TermElabM's `throwError` (its macro stack too)
                                crate::elab::term::term_elab_m::throw_error_spec(m, msg)?;
                                unreachable!("throwError returned")
                            },
                        );
                    }
                }
            }
            add_and_compile_partial(m, doc_ctx.clone(), pre_defs.clone(), false)?;
            for p in pre_defs.iter() {
                crate::elab::pre_definition::termination_hint::termination_hints_ensure_none(
                    m.inner_mut().inner_mut(),
                    p.termination().clone(),
                    LString::new("partial"),
                )?;
            }
        } else {
            ensure_fun_ind_reserved_names_available(m.inner_mut(), &pre_defs)?;
            let attempt = (|| -> MetaResult<()> {
                b::check_codomains_level(m.inner_mut(), pre_defs.clone())?;
                check_termination_by_hints(m.inner_mut().inner_mut(), &pre_defs)?;
                let measures = elab_termination_by_hints(m, pre_defs.clone())?;
                if should_use_structural(&pre_defs) {
                    crate::sym::elab::pre_definition::structural::main::entry_structural_recursion(
                        m,
                        doc_ctx.clone(),
                        pre_defs.clone(),
                        measures,
                    )?;
                } else if should_use_partial_fixpoint(&pre_defs) {
                    crate::sym::elab::pre_definition::partial_fixpoint::driver::partial_fixpoint(
                        m,
                        doc_ctx.clone(),
                        pre_defs.clone(),
                    )?;
                } else if should_use_wf(&pre_defs) {
                    wf_recursion(m, doc_ctx.clone(), pre_defs.clone(), measures)?;
                } else {
                    let first_ref = get_pre_def(&pre_defs, 0).r#ref().clone();
                    let (pd1, pd2, pd3) = (pre_defs.clone(), pre_defs.clone(), pre_defs.clone());
                    let (dc1, dc2) = (doc_ctx.clone(), doc_ctx.clone());
                    let (ms1, ms2) = (measures.clone(), measures);
                    crate::elab::term::term_elab_m::with_ref(m, &first_ref, move |m| {
                        map_error(
                            m,
                            move |m| {
                                orelse_merge_errors(
                                    m,
                                    move |m| {
                                        crate::sym::elab::pre_definition::structural::main::entry_structural_recursion(
                                            m, dc1, pd1, ms1,
                                        )
                                        .map(|_| ())
                                    },
                                    move |m| wf_recursion(m, dc2, pd2, ms2).map(|_| ()),
                                )
                            },
                            move |msg| {
                                use lean_types::init::data::format::basic::{Format, FormatApi};
                                let names: Vec<MessageData> = pd3
                                    .iter()
                                    .map(|p| {
                                        crate::data::vocab::message_format::of_const_name_port(
                                            p.decl_name().clone(),
                                            false,
                                        )
                                    })
                                    .collect();
                                let joined = crate::data::vocab::message::message_join_sep(
                                    List::from_vec(names),
                                    crate::data::vocab::message::message_of_format(Format::line()),
                                );
                                msg_cat(&[
                                    text("fail to show termination for"),
                                    crate::data::vocab::message::indent_d(joined),
                                    text("\nwith errors\n"),
                                    msg,
                                ])
                            },
                        )
                    })?;
                }
                Ok(())
            })();
            match attempt {
                Ok(()) => {}
                Err(ex) if !catchable(&ex) => return Err(ex),
                Err(ex) => {
                    crate::core::rt::log::log_exception(m, &ex)?;
                    let s = crate::elab::term::term_elab_m::save_state(m)?;
                    let fallback = (|| -> MetaResult<()> {
                        let def_or_inst = pre_defs
                            .iter()
                            .all(|p| matches!(p.kind(), DefKind::Def | DefKind::Instance));
                        let all_abbrev = pre_defs.iter().all(|p| p.kind() == DefKind::Abbrev);
                        if def_or_inst || all_abbrev {
                            let (dc, pd, s2) = (doc_ctx.clone(), pre_defs.clone(), s.clone());
                            crate::elab::port_util::with_options_t(
                                m,
                                |o| {
                                    crate::data::data::options::set_bool(
                                        o,
                                        name_of(&["Elab", "async"]),
                                        false,
                                    )
                                },
                                move |m| -> MetaResult<()> {
                                    match add_and_compile_partial(m, dc.clone(), pd.clone(), true) {
                                        Ok(()) => Ok(()),
                                        Err(e) if !catchable(&e) => Err(e),
                                        Err(_) => {
                                            crate::elab::term::term_elab_m::saved_state_restore(
                                                m, s2, false,
                                            )?;
                                            add_sorried(m, dc, &pd)
                                        }
                                    }
                                },
                            )
                        } else if pre_defs.iter().all(|p| p.kind() == DefKind::Theorem) {
                            add_sorried(m, doc_ctx.clone(), &pre_defs)
                        } else {
                            Ok(())
                        }
                    })();
                    match fallback {
                        Ok(()) => {}
                        Err(e) if !catchable(&e) => return Err(e),
                        Err(_) => crate::elab::term::term_elab_m::saved_state_restore(m, s, false)?,
                    }
                }
            }
        }
    }
    Ok(())
}

/// `ensureReservedNameAvailable declName suffix` at `MetaM` (src/Lean/ResolveName.lean).
fn ensure_reserved_name_available(
    m: &mut MetaM<'_>,
    decl_name: Name,
    suffix: &str,
) -> MetaResult<()> {
    crate::env::resolve_name::direct::ensure_reserved_name_available(
        m,
        &decl_name,
        suffix,
        &mut crate::core::rt::monad_env::default_add,
    )
}
