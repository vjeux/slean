//! Port of Lean v4.37.0's `src/Lean/Elab/Tactic/Grind/Main.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the `grind_pattern`, `reset_grind_attrs` and `init_grind_norm`
//! commands, the parameter, suggestion and local-theorem elaboration, `grind`, `evalGrindCore`,
//! `grind?` with its replay filter, and the tactic evaluators.
//!
//! Safe code over lean-types handles; each entry is its function's `#[lean_export]`.

use crate::name;
use crate::tactic::syntax::{arg, args, atom, get_id, match_optional};
use crate::tactic_meta::grind_elab::runtime::Res;
use crate::tactic_meta::grind_elab::runtime::{stx_is_none as is_none, stx_kind as kind};
use lean_obj::{LArray, Nat, Obj};
use lean_types::init::prelude::{Syntax, TSyntax};
use lean_types::lean::core_m::ContextApi as CoreContextApi;
use lean_types::lean::expr::MVarId;
use lean_types::monad::TacticM;
use lean_types::prelude::*;

name! {
    TERMINAL_AS_SORRY = "debug.terminalTacticsAsSorry",
    GRIND = "Lean.Parser.Tactic.grind",
    POS_CONFIG_ITEM = "Lean.Parser.Tactic.posConfigItem",
    SUGGESTIONS = "suggestions",
    LOCALS = "locals",
}

/// `grindParamsPos`: the `[..]` child of `grind`.
pub const GRIND_PARAMS_POS: usize = 3;

/// `grindOnlyPos`: the `only` child of `grind`.
pub const GRIND_ONLY_POS: usize = 2;

/// `checkTerminalAsSorry mvarId`: with `debug.terminalTacticsAsSorry`, the goal admitted.
#[lean_obj::lean_export("Lean.Elab.Tactic.checkTerminalAsSorry", boxed, red_arg(x0, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn check_terminal_as_sorry(t: &mut TacticM<'_>, mvar_id: MVarId) -> Res<bool> {
    let opts = t.inner().inner().inner().ctx().to_cold().options().clone();
    if crate::core::rt::options::get_bool(&opts, TERMINAL_AS_SORRY.get(), false) {
        crate::tactic::meta::tactic::util::exports::admit(
            t.inner_mut().inner_mut(),
            mvar_id,
            true,
        )?;
        crate::tactic::elab::tactic::basic::exports::replace_main_goal(t, lean_types::List::nil())?;
        return Ok(true);
    }
    Ok(false)
}

/// `isGrindOnly stx`.
#[lean_obj::lean_export("Lean.Elab.Tactic.isGrindOnly", boxed)]
pub fn is_grind_only(stx: TSyntax) -> bool {
    let s = Syntax::from_obj(stx.into_obj());
    &kind(&s) == GRIND.get() && !is_none(&arg(&s, GRIND_ONLY_POS))
}

/// `setGrindParams stx params`: the `[..]` child replaced (removed when `params` is empty).
#[lean_obj::lean_export("Lean.Elab.Tactic.setGrindParams", boxed)]
pub fn set_grind_params(stx: TSyntax, params: &LArray<Syntax>) -> TSyntax {
    let s = Syntax::from_obj(stx.into_obj());
    let pos = Nat::small(GRIND_PARAMS_POS);
    let node = if params.len() == 0 {
        slean_init::core_data::init::prelude::mk_null_node(LArray::new())
    } else {
        let sep = slean_init::core_data::init::meta::defs::syntax_mk_sep(params, atom(","));
        slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![
            atom("["),
            sep,
            atom("]"),
        ]))
    };
    TSyntax::from_obj(slean_init::core_data::init::syntax::syntax_set_arg(s, &pos, node).into_obj())
}

/// `getGrindParams stx`.
#[lean_obj::lean_export("Lean.Elab.Tactic.getGrindParams", boxed)]
pub fn get_grind_params(stx: &TSyntax) -> LArray<Syntax> {
    let s = Syntax::from_obj(stx.clone().into_obj());
    slean_init::core_data::init::meta::defs::syntax_get_sep_args(&arg(
        &arg(&s, GRIND_PARAMS_POS),
        1,
    ))
}

/// `filterSuggestionsAndLocalsFromGrindConfig config`: `+suggestions` and `+locals` dropped.
#[lean_obj::lean_export("Lean.Elab.Tactic.filterSuggestionsAndLocalsFromGrindConfig")]
pub fn filter_suggestions_and_locals_from_grind_config(config: TSyntax) -> TSyntax {
    let c = Syntax::from_obj(config.into_obj());
    // `config.raw[0]!`: the null node of config items.
    let null_node = arg(&c, 0);
    let items = args(&null_node);
    let kept: Vec<Syntax> = items
        .iter()
        .filter(|item| {
            // `configItem[0]?` and `posConfigItem[1]?` are always `some` (`Syntax`'s `GetElem`
            // has a trivially true domain): a missing child reads as `missing`.
            let pos = arg(item, 0);
            let id = slean_init::core_data::init::prelude::name_erase_macro_scopes(&get_id(&arg(
                &pos, 1,
            )));
            !(&kind(&pos) == POS_CONFIG_ITEM.get()
                && (&id == SUGGESTIONS.get() || &id == LOCALS.get()))
        })
        .cloned()
        .collect();
    let node =
        slean_init::core_data::init::syntax::syntax_set_args(null_node, LArray::from_vec(kept));
    TSyntax::from_obj(
        slean_init::core_data::init::syntax::syntax_set_arg(c, &Nat::small(0), node).into_obj(),
    )
}

crate::name! {
    TRACE_SUGGESTIONS = "grind.debug.suggestions",
    TRACE_LOCALS = "grind.debug.locals",
}

/// `parseModifier s` (private here): Param's twin, the same code.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Main.0.Lean.Elab.Tactic.parseModifier",
    boxed
)]
pub fn parse_modifier(
    c: &mut lean_types::monad::CoreM<'_>,
    s: lean_obj::LString,
) -> Res<lean_types::lean::meta::tactic::grind::attr::AttrKind> {
    crate::tactic_meta::grind_elab::param::parse_modifier(c, s)
}

/// `{added}` for an `Array Name`: `MessageData.ofList` of the names.
fn names_message(
    added: &[lean_types::init::prelude::Name],
) -> lean_types::lean::message::MessageData {
    crate::core::rt::message::of_list(lean_types::List::from_vec(
        added
            .iter()
            .map(crate::core::rt::message::of_name)
            .collect(),
    ))
}

/// `trace[cls] msg` at `MetaM`.
fn trace_meta(
    m: &mut lean_types::monad::MetaM<'_>,
    cls: &lean_types::init::prelude::Name,
    msg: impl FnOnce() -> lean_types::lean::message::MessageData,
) -> Res<()> {
    crate::core::rt::trace::trace(m, cls, msg)
}

/// `elabGrindSuggestions params suggestions`: each library suggestion added as an E-matching
/// theorem (a bad one skipped).
#[lean_obj::lean_export("Lean.Elab.Tactic.elabGrindSuggestions", boxed)]
pub fn elab_grind_suggestions(
    m: &mut lean_types::monad::MetaM<'_>,
    params: lean_types::lean::meta::tactic::grind::main::Params,
    suggestions: &LArray<lean_types::lean::library_suggestions::basic::Suggestion>,
) -> Res<lean_types::lean::meta::tactic::grind::main::Params> {
    use lean_types::lean::library_suggestions::basic::SuggestionApi;
    use lean_types::lean::meta::tactic::grind::attr::{AttrKind, AttrKindApi, AttrKindView};
    use lean_types::lean::meta::tactic::grind::extension::{
        EMatchTheoremKind, EMatchTheoremKindApi,
    };
    let mut params = params;
    let mut added = Vec::new();
    for p in suggestions.iter() {
        let attr = match p.flag().get() {
            Some(flag) => parse_modifier(m.inner_mut(), flag.clone())?,
            None => AttrKind::ematch(EMatchTheoremKind::default(false)),
        };
        match attr.view() {
            AttrKindView::Ematch { k } => {
                let k = k.clone();
                let name = p.name().clone();
                let id = slean_init::core_data::init::meta::defs::mk_ident(name.clone());
                let r = lean_obj::except::try_catch(
                    m,
                    |m| {
                        crate::tactic_meta::grind_elab::param::add_e_match_theorem(
                            m,
                            params.clone(),
                            id,
                            name.clone(),
                            k,
                            false,
                            false,
                            false,
                        )
                        .map(Some)
                    },
                    |_, _| Ok(None),
                )?;
                if let Some(p2) = r {
                    params = p2;
                    added.push(name);
                }
            }
            _ => {
                let flag = match p.flag().get() {
                    None => crate::data::vocab::message_format::string_to_message_data_port(
                        lean_obj::LString::new("none"),
                    ),
                    Some(s) => crate::m!(
                        "some (",
                        crate::data::vocab::message_format::string_to_message_data_port(s.clone()),
                        ")"
                    ),
                };
                return crate::tactic::meta::tactic::util::throw_error(
                    m,
                    crate::m!("unexpected modifier ", flag),
                );
            }
        }
    }
    if !added.is_empty() {
        trace_meta(m, TRACE_SUGGESTIONS.get(), || names_message(&added))?;
    }
    Ok(params)
}

/// `elabGrindLocals params`: the current file's definitions added as E-matching theorems.
#[lean_obj::lean_export("Lean.Elab.Tactic.elabGrindLocals", boxed)]
pub fn elab_grind_locals(
    m: &mut lean_types::monad::MetaM<'_>,
    params: lean_types::lean::meta::tactic::grind::main::Params,
) -> Res<lean_types::lean::meta::tactic::grind::main::Params> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::environment::{AsyncConstantInfoApi, ConstantKind};
    use lean_types::lean::meta::tactic::grind::extension::{
        EMatchTheoremKind, EMatchTheoremKindApi,
    };
    let env = m.inner().env();
    let mut params = params;
    let mut added = Vec::new();
    for c in crate::env::environment::get_local_constant_infos(&env, true).iter() {
        let name = c.name().clone();
        if crate::data::data::name::is_internal_detail(name.clone())
            && !crate::core::private_name::is_private_name(&name)
        {
            continue;
        }
        if c.kind() != ConstantKind::Defn {
            continue;
        }
        let env = m.inner().env();
        if crate::env::reducibility_attrs::is_instance_reducible_core(env, name.clone()) {
            continue;
        }
        let id = slean_init::core_data::init::meta::defs::mk_ident(name.clone());
        let r = lean_obj::except::try_catch(
            m,
            |m| {
                crate::tactic_meta::grind_elab::param::add_e_match_theorem(
                    m,
                    params.clone(),
                    id,
                    name.clone(),
                    EMatchTheoremKind::default(false),
                    false,
                    false,
                    false,
                )
                .map(Some)
            },
            |_, _| Ok(None),
        )?;
        if let Some(p2) = r {
            params = p2;
            added.push(name);
        }
    }
    if !added.is_empty() {
        trace_meta(m, TRACE_LOCALS.get(), || names_message(&added))?;
    }
    Ok(params)
}

crate::name! {
    OPT_UNUSED_LEMMA_THRESHOLD = "grind.unusedLemmaThreshold",
    OPT_GRIND_WARNING = "grind.warning",
}

/// `grind mvarId config only ps seq? extensions? head? identity`: `grind`, or `grind => seq` on a
/// goal the protected metavariable context restores when it fails.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.Tactic.grind", boxed)]
pub fn grind(
    t: &mut TacticM<'_>,
    mvar_id: MVarId,
    config: lean_types::init::grind::config::Config,
    only: bool,
    ps: lean_obj::Obj,
    seq: lean_types::Option<TSyntax>,
    extensions: lean_types::Option<
        LArray<lean_types::lean::meta::tactic::grind::extension::ExtensionState>,
    >,
    head: lean_types::Option<Syntax>,
    identity: lean_types::init::prelude::Name,
) -> Res<()> {
    use crate::tactic::runtime::TacticOps;
    use lean_obj::Value;
    use lean_types::init::grind::config::ConfigApi;
    use lean_types::lean::meta::tactic::grind::main::ParamsApi;
    if check_terminal_as_sorry(t, mvar_id.clone())? {
        return Ok(());
    }
    t.with_mvar_context_tactic(&mvar_id.clone(), move |t| {
        let params = crate::tactic_meta::grind_elab::main_::entry_mk_grind_params(
            t.inner_mut(),
            config.clone(),
            only,
            &ps,
            mvar_id.clone(),
            extensions,
            identity,
        )?;
        let opts = t.inner().inner().inner().ctx().to_cold().options().clone();
        let params =
            if crate::core::rt::options::get_nat(&opts, OPT_UNUSED_LEMMA_THRESHOLD.get(), 0) > 0 {
                let c = params.config().clone().with_mark_instances(true);
                params.with_config(c)
            } else {
                params
            };
        let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TacticFamily>(
            vec![params.into_obj(), seq.into_obj(), head.into_obj()],
            1,
            |t, caps, mut args| {
                let mvar_id2 = MVarId::from_obj(args.remove(0));
                let params =
                    lean_types::lean::meta::tactic::grind::main::Params::cast_ref(&caps[0]).clone();
                let seq = lean_types::Option::<TSyntax>::cast_ref(&caps[1]).clone();
                let head = lean_types::Option::<Syntax>::cast_ref(&caps[2]).clone();
                grind_protected(t, mvar_id2, params, seq, head)
                    .map(|()| lean_obj::Obj::boxed(0))
                    .map_err(|e| e.into_obj())
            },
        );
        with_protected_mctx(t, config, mvar_id, k.into_obj()).map(drop)
    })
}

/// `withNewMCtxDepth k` at `TacticM` (`controlAt MetaM`): the metavariable context one level
/// deeper and no postponed constraints while `k` runs, both put back afterwards whatever happens
/// (`withNewMCtxDepthImp`'s `try … finally`).
fn with_new_mctx_depth_tactic<R>(t: &mut TacticM<'_>, k: impl FnOnce(&mut TacticM<'_>) -> R) -> R {
    use lean_types::lean::meta::basic::StateApi as _;
    let mm = t.inner_mut().inner_mut();
    let (saved_mctx, saved_postponed) =
        mm.with_state(|s| (s.mctx().clone(), s.postponed().clone()));
    mm.state().update(|s| {
        let mctx = s.mctx().clone();
        s.with_mctx(crate::meta::imports::metavar_context_inc_depth(mctx, false))
            .with_postponed(crate::core::rt::imports::persistent_array_empty())
    });
    let r = k(t);
    t.inner_mut()
        .inner_mut()
        .state()
        .update(|s| s.with_mctx(saved_mctx).with_postponed(saved_postponed));
    r
}

/// `Grind.withProtectedMCtx config mvarId k` at `TacticM` (Lean/Meta/Tactic/Grind/Main.lean): `k`
/// on a fresh synthetic opaque goal of the goal's type (its metavariables instantiated, its
/// implementation details cleared under `revert`), one metavariable-context level deeper; the
/// proof found, finalized, assigns the goal. An exception (runtime ones too, `tryCatchRuntimeEx`)
/// admits the goal first.
fn with_protected_mctx(
    t: &mut TacticM<'_>,
    config: lean_types::init::grind::config::Config,
    mvar_id: MVarId,
    k: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    use lean_types::init::grind::config::ConfigApi as _;
    let mut mvar_id =
        crate::grind::util::mvar_id_instantiate_goal_mvars(t.inner_mut().inner_mut(), mvar_id)?;
    if config.revert() {
        mvar_id =
            crate::grind::util::mvar_id_clear_impl_details(t.inner_mut().inner_mut(), mvar_id)?;
    }
    let k = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(k);
    match with_protected_mctx_main(t, &config, &mvar_id, &k) {
        Ok(a) => Ok(a),
        Err(ex) => {
            crate::tactic::meta::tactic::util::admit(t.inner_mut().inner_mut(), &mvar_id, true)?;
            Err(ex)
        }
    }
}

/// `withProtectedMCtx.main mvarId`.
fn with_protected_mctx_main(
    t: &mut TacticM<'_>,
    config: &lean_types::init::grind::config::Config,
    mvar_id: &MVarId,
    k: &lean_obj::closure::Closure,
) -> Res<lean_obj::Obj> {
    use crate::meta::basic::MetaOps as _;
    use crate::tactic::runtime::TacticOps as _;
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    t.with_mvar_context_tactic(mvar_id, |t| {
        let ty = t
            .inner_mut()
            .inner_mut()
            .get_mvar_decl(mvar_id)?
            .r#type()
            .clone();
        let (a, val) = with_new_mctx_depth_tactic(
            t,
            |t| -> Res<(lean_obj::Obj, lean_types::lean::expr::Expr)> {
                let mvar2 = crate::tactic::calls::mk_fresh_expr_synthetic_opaque_mvar(
                    t.inner_mut().inner_mut(),
                    ty,
                    lean_types::init::prelude::Name::anonymous(),
                )?;
                let id2 = crate::data::vocab::expr::mvar_id_bang(&mvar2);
                let a = k
                    .call(t, vec![lean_obj::Value::into_obj(id2)])
                    .map_err(lean_types::lean::exception::Exception::from_obj)?;
                let val = crate::meta::basic_misc::instantiate_mvars_profiling(
                    t.inner_mut().inner_mut(),
                    mvar2,
                )?;
                let val = crate::grind::main_hyps::resolve_delayed_mvar_assignments(
                    t.inner_mut().inner_mut(),
                    val,
                )?;
                Ok((a, val))
            },
        )?;
        let val = crate::grind::main_hyps::with_protected_mctx_finalize(
            t.inner_mut().inner_mut(),
            config,
            val,
        )?;
        crate::tactic::calls::assign(t.inner_mut().inner_mut(), mvar_id, val);
        Ok(a)
    })
}

/// The body of `grind` under `withProtectedMCtx`: the tactic script or `Grind.main` on
/// `mvarId'`, then `finalize`.
fn grind_protected(
    t: &mut TacticM<'_>,
    mvar_id2: MVarId,
    params: lean_types::lean::meta::tactic::grind::main::Params,
    seq: lean_types::Option<TSyntax>,
    head: lean_types::Option<Syntax>,
) -> Res<()> {
    use lean_obj::Value;
    let result = match seq.get().cloned() {
        Some(seq) => {
            let k = lean_obj::closure::Closure::from_monadic_fn_with::<
                lean_types::monad::GrindTacticFamily,
            >(
                vec![
                    params.clone().into_obj(),
                    mvar_id2.clone().into_obj(),
                    seq.into_obj(),
                    head.into_obj(),
                ],
                0,
                |gt, caps, _| {
                    let params2 =
                        lean_types::lean::meta::tactic::grind::main::Params::cast_ref(&caps[0]);
                    let mvar_id3 = MVarId::cast_ref(&caps[1]);
                    let seq = TSyntax::cast_ref(&caps[2]);
                    let head = lean_types::Option::<Syntax>::cast_ref(&caps[3]);
                    grind_script(gt, params2, mvar_id3, seq, head)
                        .map(|r| r.into_obj())
                        .map_err(|e| e.into_obj())
                },
            );
            let r: lean_types::Prod<
                lean_types::lean::meta::tactic::grind::main::Result,
                lean_types::lean::elab::tactic::grind::basic::State,
            > = ::lean_obj::retype(
                crate::tactic_meta::grind_elab::basic::entry_grind_tactic_m_run_at_goal(
                    t,
                    mvar_id2,
                    params,
                    k.into_obj(),
                    false,
                )?,
            );
            r.fst().clone()
        }
        None => crate::grind::main_run::main(t.inner_mut().inner_mut(), mvar_id2, params)?,
    };
    // `finalize result`
    if crate::grind::main_result::entry_result_has_failed(&result) {
        return throw_result_error(t, &result, None);
    }
    crate::tactic::elab::tactic::basic::exports::replace_main_goal(t, lean_types::List::nil())
        .map(drop)
}

/// `throwError (← result.toErrorMessageData tacticName)`, the tactic name `result.identity` when
/// none is given (the argument's default).
fn throw_result_error<T>(
    t: &mut TacticM<'_>,
    result: &lean_types::lean::meta::tactic::grind::main::Result,
    tactic_name: Option<lean_types::init::prelude::Name>,
) -> Res<T> {
    use lean_types::lean::meta::tactic::grind::main::ResultApi;
    let m = t.inner_mut().inner_mut();
    let tactic_name = tactic_name.unwrap_or_else(|| result.identity().clone());
    let msg = crate::grind::main_result::result_to_error_message_data(m, result, tactic_name)?;
    crate::tactic::meta::tactic::util::throw_error(m, msg)
}

/// The `grind => seq` script: the sequence (with the head's info node), then the result for the
/// first goal left.
fn grind_script(
    gt: &mut lean_types::monad::GrindTacticM<'_>,
    params: &lean_types::lean::meta::tactic::grind::main::Params,
    mvar_id2: &MVarId,
    seq: &TSyntax,
    head: &lean_types::Option<Syntax>,
) -> Res<lean_types::lean::meta::tactic::grind::main::Result> {
    use lean_types::lean::elab::tactic::grind::basic::StateApi;
    use lean_types::lean::meta::tactic::grind::main::ResultApi;
    let seq = Syntax::from_obj(seq.clone().into_obj());
    match head.get() {
        Some(h) => {
            let seq2 = seq.clone();
            crate::tactic_meta::grind_elab::basic::with_tactic_info_context(gt, h, move |gt| {
                crate::tactic_meta::grind_elab::basic::eval_grind_tactic(gt, seq2)
            })?
        }
        None => crate::tactic_meta::grind_elab::basic::eval_grind_tactic(gt, seq)?,
    }
    let goal = crate::tactic_meta::grind_elab::runtime::get(gt)
        .goals()
        .iter()
        .next()
        .cloned();
    let goal_q = lean_types::Option::from_option(goal);
    let params = params.clone();
    let none_left = goal_q.get().is_none();
    let result = crate::tactic_meta::grind_elab::basic::lift_grind_m(gt, move |g| {
        crate::grind::main_run::mk_result(g, &params, goal_q)
    })?;
    if none_left {
        let counters = result.counters().clone();
        let mvar_id2 = mvar_id2.clone();
        crate::tactic_meta::grind_elab::basic::lift_grind_m(gt, move |g| {
            crate::grind::main_run::check_unused_activations(g, mvar_id2, &counters).map(drop)
        })?;
    }
    Ok(result)
}

/// `evalGrindCore ref config only params? seq? extensions? head? identity`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.Tactic.evalGrindCore", boxed)]
pub fn eval_grind_core(
    t: &mut TacticM<'_>,
    r: &Syntax,
    config: lean_types::init::grind::config::Config,
    only: &lean_types::Option<Syntax>,
    params: &lean_types::Option<lean_types::init::prelude::TSepArray>,
    seq: lean_types::Option<TSyntax>,
    extensions: lean_types::Option<
        LArray<lean_types::lean::meta::tactic::grind::extension::ExtensionState>,
    >,
    head: lean_types::Option<Syntax>,
    identity: lean_types::init::prelude::Name,
) -> Res<()> {
    use lean_obj::Value;
    let only = only.get().is_some();
    // `params.getElems`: the elements at even positions of the separated array.
    let ps: Vec<Syntax> = match params.get() {
        Some(a) => LArray::<Syntax>::from_obj(a.clone().into_obj())
            .iter()
            .step_by(2)
            .cloned()
            .collect(),
        None => Vec::new(),
    };
    let opts = t.inner().inner().inner().ctx().to_cold().options().clone();
    if crate::core::rt::options::get_bool(&opts, OPT_GRIND_WARNING.get(), false) {
        crate::core::rt::log::log_warning_at(
            t,
            r,
            crate::m!(
                "The `grind` tactic is new and its behavior may change in the future. This project has used `set_option grind.warning true` to discourage its use."
            ),
        )?;
    }
    let goal = crate::tactic::elab::tactic::basic::exports::get_main_goal(t)?;
    grind(
        t,
        goal,
        config,
        only,
        LArray::from_vec(ps).into_obj(),
        seq,
        extensions,
        head,
        identity,
    )
}

crate::name! {
    INIT_GRIND_TACTICS = "Init.Grind.Tactics",
    K_OPT_CONFIG = "Lean.Parser.Tactic.optConfig",
    K_SYM = "Lean.Parser.Tactic.sym",
    K_LIA = "Lean.Parser.Tactic.lia",
    K_CUTSAT = "Lean.Parser.Tactic.cutsat",
    K_GRIND_ORDER = "Lean.Parser.Tactic.grind_order",
    K_GRIND_LINARITH = "Lean.Parser.Tactic.grind_linarith",
    K_GROBNER = "Lean.Parser.Tactic.grobner",
    K_NULL = "null",
    // The `identity` each evaluator gives `grind` (`Grind.Params.identity`).
    ID_GRIND = "grind",
    ID_SYM = "sym",
    ID_LIA = "lia",
    ID_GRIND_ORDER = "grind_order",
    ID_GRIND_LINARITH = "grind_linarith",
    ID_GROBNER = "grobner",
}

/// `({} : Grind.Config)`: the derived `Inhabited` instance, the structure's declared defaults
/// (`Init.Grind.Config`), built in Rust (spec 002 FR29: no call into Init's compiled code).
pub fn default_config() -> lean_types::init::grind::config::Config {
    <lean_types::init::grind::config::Config as lean_types::derive::Inhabited>::default_value()
}

/// `({} : NoopConfig)`, as the `Config` it is represented by.
fn default_noop_config() -> lean_types::init::grind::config::Config {
    use lean_types::init::grind::config::ConfigApi;
    default_config()
        .with_branches(Nat::small(0))
        .with_ematch(Nat::small(0))
        .with_ext(false)
        .with_ext_all(false)
        .with_eta_struct(false)
        .with_funext(false)
        .with_fun_cc(false)
        .with_ring(false)
        .with_linarith(false)
        .with_lia(false)
        .with_ac(false)
        .with_order(false)
        .with_mbtc(false)
}

/// The syntax of a `grind`-like tactic: `tk config only? [params,*]? (=> seq)?`, as its
/// quotation patterns bind it.
struct GrindSyntax {
    tk: Syntax,
    config: Syntax,
    only: lean_types::Option<Syntax>,
    params: lean_types::Option<lean_types::init::prelude::TSepArray>,
    arrow: Option<Syntax>,
    seq: lean_types::Option<TSyntax>,
}

/// `$[only%$only]?`: the `only` token, `None` (the outer) when the group is partial.
fn opt(stx: &Syntax) -> Option<lean_types::Option<Syntax>> {
    Some(match match_optional(stx, 1)? {
        None => lean_types::Option::none(),
        Some(g) => lean_types::Option::some(arg(&g, 0)),
    })
}

/// `$[ [$params:grindParam,*] ]?`: the separated array inside the optional brackets, `None` (the
/// outer) when the group is partial.
fn opt_params(stx: &Syntax) -> Option<lean_types::Option<lean_types::init::prelude::TSepArray>> {
    use lean_obj::Value;
    Some(match match_optional(stx, 3)? {
        None => lean_types::Option::none(),
        Some(g) => lean_types::Option::some(lean_types::init::prelude::TSepArray::from_obj(
            args(&arg(&g, 1)).into_obj(),
        )),
    })
}

/// `grind $config:optConfig $[only%$only]? $[ [$params:grindParam,*] ]? $[=> $seq:grindSeq]?`
/// (`$[=> …]?` under `with_arrow`), `None` when a group is partial: the pattern fails.
fn grind_syntax(stx: &Syntax, with_arrow: bool) -> Option<GrindSyntax> {
    let (arrow, seq) = match with_arrow.then(|| match_optional(&arg(stx, 4), 2)) {
        Some(None) => return None,
        Some(Some(Some(a))) => (
            Some(arg(&a, 0)),
            lean_types::Option::some(TSyntax::from_obj(arg(&a, 1).into_obj())),
        ),
        _ => (None, lean_types::Option::none()),
    };
    Some(GrindSyntax {
        tk: arg(stx, 0),
        config: arg(stx, 1),
        only: opt(&arg(stx, GRIND_ONLY_POS))?,
        params: opt_params(&arg(stx, GRIND_PARAMS_POS))?,
        arrow,
        seq,
    })
}

/// `mkNullNode #[a, b]`.
fn null_node2(a: Syntax, b: Syntax) -> Syntax {
    slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![a, b]))
}

/// `elabGrindConfig' config interactive`.
fn elab_grind_config_prime(
    t: &mut TacticM<'_>,
    config: Syntax,
    interactive: bool,
) -> Res<lean_types::init::grind::config::Config> {
    use lean_types::init::grind::config::ConfigApi;
    if interactive {
        let init = lean_types::init::grind::config::ConfigInteractive::from_obj(
            default_config().with_clean(false).into_obj(),
        );
        crate::tactic_meta::grind_elab::config::elab_grind_config_interactive(t, config, init, true)
    } else {
        crate::tactic_meta::grind_elab::config::elab_grind_config(t, config, default_config(), true)
    }
}

/// `evalGrind`: `grind config only? [params,*]? (=> seq)?`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.grind",
    decl = "Lean.Elab.Tactic.evalGrind",
    lean_src = "Lean/Elab/Tactic/Grind/Main.lean:355"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.evalGrind", boxed)]
pub fn eval_grind(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    crate::env::extra_mod_uses::record_extra_mod_use_core(
        t,
        INIT_GRIND_TACTICS.get().clone(),
        false,
        &lean_types::init::prelude::Name::anonymous(),
    )?;
    if &kind(&stx) != GRIND.get()
        || !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(
            &arg(&stx, 1),
            K_OPT_CONFIG.get(),
        )
    {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let Some(s) = grind_syntax(&stx, true) else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let interactive = s.seq.get().is_some();
    let config = elab_grind_config_prime(t, s.config.clone(), interactive)?;
    let head = match s.arrow {
        Some(a) => lean_types::Option::some(null_node2(s.tk.clone(), a)),
        None => lean_types::Option::none(),
    };
    eval_grind_core(
        t,
        &stx,
        config,
        &s.only,
        &s.params,
        s.seq,
        lean_types::Option::none(),
        head,
        ID_GRIND.get().clone(),
    )
}

/// `evalLia`: `lia config [params,*]?`, `grind` with the `lia` configuration and lemma set.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.lia",
    decl = "Lean.Elab.Tactic.evalLia",
    lean_src = "Lean/Elab/Tactic/Grind/Main.lean:503"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.evalLia", boxed)]
pub fn eval_lia(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    if &kind(&stx) != K_LIA.get()
        || !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(
            &arg(&stx, 1),
            K_OPT_CONFIG.get(),
        )
    {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let Some(params) = opt_params(&arg(&stx, 2)) else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let config = crate::tactic_meta::grind_elab::config::elab_cutsat_config(
        t,
        arg(&stx, 1),
        lean_types::init::grind::config::CutsatConfig::from_obj(default_cutsat_config().into_obj()),
        true,
    )?;
    let extensions =
        crate::grind::main_driver::exports::get_lia_extensions(t.inner_mut().inner_mut())?;
    eval_grind_core(
        t,
        &stx,
        config,
        &lean_types::Option::none(),
        &params,
        lean_types::Option::none(),
        lean_types::Option::some(extensions),
        lean_types::Option::none(),
        ID_LIA.get().clone(),
    )
}

/// `({} : CutsatConfig)`, as its `Config`.
fn default_cutsat_config() -> lean_types::init::grind::config::Config {
    use lean_types::init::grind::config::ConfigApi;
    let d = default_config();
    default_noop_config()
        .with_lia(true)
        .with_branches(d.branches().clone())
        .with_ematch(d.ematch().clone())
        .with_gen_local(Nat::small(0))
}

/// `evalOrder`: `grind_order config`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.grind_order",
    decl = "Lean.Elab.Tactic.evalOrder",
    lean_src = "Lean/Elab/Tactic/Grind/Main.lean:521"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.evalOrder", boxed)]
pub fn eval_order(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::init::grind::config::ConfigApi;
    if &kind(&stx) != K_GRIND_ORDER.get()
        || !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(
            &arg(&stx, 1),
            K_OPT_CONFIG.get(),
        )
    {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let init = default_noop_config()
        .with_order(true)
        .with_branches(default_config().branches().clone());
    let config = crate::tactic_meta::grind_elab::config::elab_order_config(
        t,
        arg(&stx, 1),
        lean_types::init::grind::config::OrderConfig::from_obj(init.into_obj()),
        true,
    )?;
    eval_grind_core(
        t,
        &stx,
        config,
        &lean_types::Option::none(),
        &lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        ID_GRIND_ORDER.get().clone(),
    )
}

/// `evalLinarith`: `grind_linarith config`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.grind_linarith",
    decl = "Lean.Elab.Tactic.evalLinarith",
    lean_src = "Lean/Elab/Tactic/Grind/Main.lean:526"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.evalLinarith", boxed)]
pub fn eval_linarith(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::init::grind::config::ConfigApi;
    if &kind(&stx) != K_GRIND_LINARITH.get()
        || !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(
            &arg(&stx, 1),
            K_OPT_CONFIG.get(),
        )
    {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let init = default_noop_config()
        .with_linarith(true)
        .with_branches(default_config().branches().clone());
    let config = crate::tactic_meta::grind_elab::config::elab_linarith_config(
        t,
        arg(&stx, 1),
        lean_types::init::grind::config::LinarithConfig::from_obj(init.into_obj()),
        true,
    )?;
    eval_grind_core(
        t,
        &stx,
        config,
        &lean_types::Option::none(),
        &lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        ID_GRIND_LINARITH.get().clone(),
    )
}

/// `evalGrobner`: `grobner config [params,*]?`; with parameters, E-matching runs on them alone.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.grobner",
    decl = "Lean.Elab.Tactic.evalGrobner",
    lean_src = "Lean/Elab/Tactic/Grind/Main.lean:531"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.evalGrobner", boxed)]
pub fn eval_grobner(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::init::grind::config::ConfigApi;
    use lean_types::lean::meta::tactic::grind::extension::ExtensionStateApi;
    if &kind(&stx) != K_GROBNER.get()
        || !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(
            &arg(&stx, 1),
            K_OPT_CONFIG.get(),
        )
    {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let Some(params) = opt_params(&arg(&stx, 2)) else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let noop = default_noop_config().with_ring(true);
    if params.get().is_some() {
        // `init := { ematch := ({} : Grind.Config).ematch, genLocal := 0 }`
        let init = noop
            .with_ematch(default_config().ematch().clone())
            .with_gen_local(Nat::small(0));
        let config = crate::tactic_meta::grind_elab::config::elab_grobner_config(
            t,
            arg(&stx, 1),
            lean_types::init::grind::config::GrobnerConfig::from_obj(init.into_obj()),
            true,
        )?;
        let ext = crate::grind::main_driver::exports::get_default_extension_state(
            t.inner_mut().inner_mut(),
        )?;
        let ext = ext.with_ematch(::lean_obj::retype(crate::grind::theorems::mk_empty()));
        eval_grind_core(
            t,
            &stx,
            config,
            &lean_types::Option::none(),
            &params,
            lean_types::Option::none(),
            lean_types::Option::some(LArray::from_vec(vec![ext])),
            lean_types::Option::none(),
            ID_GROBNER.get().clone(),
        )
    } else {
        let config = crate::tactic_meta::grind_elab::config::elab_grobner_config(
            t,
            arg(&stx, 1),
            lean_types::init::grind::config::GrobnerConfig::from_obj(noop.into_obj()),
            true,
        )?;
        eval_grind_core(
            t,
            &stx,
            config,
            &lean_types::Option::none(),
            &params,
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            ID_GROBNER.get().clone(),
        )
    }
}

crate::name! {
    CAT_TACTIC = "tactic",
}

/// `evalCutsat`: the deprecated `cutsat config`, which warns, suggests `lia config` and runs it.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.cutsat",
    decl = "Lean.Elab.Tactic.evalCutsat",
    lean_src = "Lean/Elab/Tactic/Grind/Main.lean:509"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.evalCutsat", boxed)]
pub fn eval_cutsat(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    let config = arg(&stx, 1);
    if &kind(&stx) != K_CUTSAT.get()
        || !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&config, K_OPT_CONFIG.get())
    {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    crate::core::rt::log::log_warning(
        t,
        crate::m!("`cutsat` has been deprecated, use `lia` instead"),
    )?;
    // `(tactic| lia $config:optConfig)`
    let q = crate::tactic_meta::grind_elab::quote::Quote::new(t.inner().inner().inner().ctx());
    let lia_tac = q.node(
        K_LIA.get(),
        vec![q.atom("lia"), config.clone(), q.node(K_NULL.get(), vec![])],
    );
    let s = Suggestion::mk(
        SuggestionText::tsyntax(
            CAT_TACTIC.get().clone(),
            TSyntax::from_obj(lia_tac.into_obj()),
        ),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    );
    crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
        t.inner_mut().inner_mut().inner_mut(),
        stx.clone(),
        s,
        lean_types::Option::none(),
        lean_obj::LString::new("Try this:"),
        lean_types::Option::none(),
        lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
        crate::lean_globals::lean::message::NIL.get().clone(),
    )?;
    let config = crate::tactic_meta::grind_elab::config::elab_cutsat_config(
        t,
        config,
        lean_types::init::grind::config::CutsatConfig::from_obj(default_cutsat_config().into_obj()),
        true,
    )?;
    let extensions =
        crate::grind::main_driver::exports::get_lia_extensions(t.inner_mut().inner_mut())?;
    eval_grind_core(
        t,
        &stx,
        config,
        &lean_types::Option::none(),
        &lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::some(extensions),
        lean_types::Option::none(),
        ID_LIA.get().clone(),
    )
}

/// `evalSym`: `sym config only? [params,*]? => seq`, the `grind` script in `sym` mode on a
/// goal the protected metavariable context restores when it fails.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.sym",
    decl = "Lean.Elab.Tactic.evalSym",
    lean_src = "Lean/Elab/Tactic/Grind/Main.lean:364"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.evalSym", boxed)]
pub fn eval_sym(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    use crate::tactic::runtime::TacticOps;
    use lean_obj::Value;
    crate::env::extra_mod_uses::record_extra_mod_use_core(
        t,
        INIT_GRIND_TACTICS.get().clone(),
        false,
        &lean_types::init::prelude::Name::anonymous(),
    )?;
    let config_stx = arg(&stx, 1);
    let seq = arg(&stx, 5);
    if &kind(&stx) != K_SYM.get()
        || !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&config_stx, K_OPT_CONFIG.get())
    {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let (tk, arrow) = (arg(&stx, 0), arg(&stx, 4));
    let config = elab_grind_config_prime(t, config_stx, true)?;
    let (Some(only), Some(params)) = (
        opt(&arg(&stx, GRIND_ONLY_POS)),
        opt_params(&arg(&stx, GRIND_PARAMS_POS)),
    ) else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let only = only.get().is_some();
    let params: Vec<Syntax> = match params.get() {
        Some(a) => LArray::<Syntax>::from_obj(a.clone().into_obj())
            .iter()
            .step_by(2)
            .cloned()
            .collect(),
        None => Vec::new(),
    };
    let ps = LArray::from_vec(params).into_obj();
    let mvar_id = crate::tactic::elab::tactic::basic::exports::get_main_goal(t)?;
    if check_terminal_as_sorry(t, mvar_id.clone())? {
        return Ok(());
    }
    t.with_mvar_context_tactic(&mvar_id.clone(), move |t| {
        let params = crate::tactic_meta::grind_elab::main_::entry_mk_grind_params(
            t.inner_mut(),
            config.clone(),
            only,
            &ps,
            mvar_id.clone(),
            lean_types::Option::none(),
            ID_SYM.get().clone(),
        )?;
        let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TacticFamily>(
            vec![
                params.into_obj(),
                tk.clone().into_obj(),
                arrow.clone().into_obj(),
                seq.clone().into_obj(),
            ],
            1,
            |t, caps, mut args| {
                let mvar_id2 = MVarId::from_obj(args.remove(0));
                sym_protected(
                    t,
                    mvar_id2,
                    lean_types::lean::meta::tactic::grind::main::Params::cast_ref(&caps[0]).clone(),
                    Syntax::from_obj(caps[1].clone()),
                    Syntax::from_obj(caps[2].clone()),
                    Syntax::from_obj(caps[3].clone()),
                )
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
            },
        );
        with_protected_mctx(t, config, mvar_id, k.into_obj()).map(drop)
    })
}

/// The body of `evalSym` under `withProtectedMCtx`.
fn sym_protected(
    t: &mut TacticM<'_>,
    mvar_id2: MVarId,
    params: lean_types::lean::meta::tactic::grind::main::Params,
    tk: Syntax,
    arrow: Syntax,
    seq: Syntax,
) -> Res<()> {
    use lean_obj::Value;
    use lean_types::lean::elab::tactic::grind::basic::StateApi;
    let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::GrindTacticFamily>(
        vec![
            tk.into_obj(),
            arrow.into_obj(),
            seq.into_obj(),
            params.clone().into_obj(),
        ],
        0,
        |gt, caps, _| {
            let info = null_node2(
                Syntax::from_obj(caps[0].clone()),
                Syntax::from_obj(caps[1].clone()),
            );
            let seq = Syntax::from_obj(caps[2].clone());
            let params2 =
                lean_types::lean::meta::tactic::grind::main::Params::cast_ref(&caps[3]).clone();
            let r = crate::tactic_meta::grind_elab::basic::with_tactic_info_context(
                gt,
                &info,
                move |gt| crate::tactic_meta::grind_elab::basic::eval_grind_tactic(gt, seq),
            )
            .and_then(|()| {
                let goal = crate::tactic_meta::grind_elab::runtime::get(gt)
                    .goals()
                    .iter()
                    .next()
                    .cloned();
                let goal_q = lean_types::Option::from_option(goal);
                crate::tactic_meta::grind_elab::basic::lift_grind_m(gt, move |g| {
                    crate::grind::main_run::mk_result(g, &params2, goal_q)
                })
            });
            r.map(|res| res.into_obj()).map_err(|e| e.into_obj())
        },
    );
    let r: lean_types::Prod<
        lean_types::lean::meta::tactic::grind::main::Result,
        lean_types::lean::elab::tactic::grind::basic::State,
    > = ::lean_obj::retype(
        crate::tactic_meta::grind_elab::basic::entry_grind_tactic_m_run_at_goal(
            t,
            mvar_id2,
            params,
            k.into_obj(),
            true,
        )?,
    );
    let result = r.fst().clone();
    if crate::grind::main_result::entry_result_has_failed(&result) {
        return throw_result_error(t, &result, None);
    }
    Ok(())
}

crate::name! {
    K_GRIND_TRACE = "Lean.Parser.Tactic.grindTrace",
}

/// `[$ps,*]` inside a quotation, for an array: `[`, the elements separated by `mkAtom ","` atoms
/// (the array's coercion to a separated array, `mkSepArray`), `]`.
fn quote_params(q: &crate::tactic_meta::grind_elab::quote::Quote, ps: &LArray<TSyntax>) -> Syntax {
    let mut elems = Vec::new();
    for (i, p) in ps.iter().enumerate() {
        if i > 0 {
            elems.push(slean_init::core_data::init::prelude::mk_atom(
                lean_obj::LString::new(","),
            ));
        }
        elems.push(Syntax::from_obj(p.clone().into_obj()));
    }
    q.node(
        K_NULL.get(),
        vec![q.atom("["), q.node(K_NULL.get(), elems), q.atom("]")],
    )
}

/// `[$ps,*]` inside a quotation, for a separated array: `[`, its elements and separators as
/// written, `]`.
fn quote_sep_params(
    q: &crate::tactic_meta::grind_elab::quote::Quote,
    elems_and_seps: &LArray<Syntax>,
) -> Syntax {
    q.node(
        K_NULL.get(),
        vec![
            q.atom("["),
            q.node(K_NULL.get(), elems_and_seps.iter().cloned().collect()),
            q.atom("]"),
        ],
    )
}

/// `(tactic| grind $cfg:optConfig $[only]? $[[$ps,*]]? $[=> $seq]?)`: `only` the `only` token,
/// `ps` the bracketed parameters ([`quote_params`], [`quote_sep_params`]).
fn quote_grind(
    q: &crate::tactic_meta::grind_elab::quote::Quote,
    cfg: &Syntax,
    only: Option<Syntax>,
    ps: Option<Syntax>,
    seq: Option<Syntax>,
) -> TSyntax {
    let only = match only {
        Some(tk) => q.node(K_NULL.get(), vec![tk]),
        None => q.node(K_NULL.get(), vec![]),
    };
    let ps = ps.unwrap_or_else(|| q.node(K_NULL.get(), vec![]));
    let seq = match seq {
        Some(seq) => q.node(K_NULL.get(), vec![q.atom("=>"), seq]),
        None => q.node(K_NULL.get(), vec![]),
    };
    TSyntax::from_obj(
        q.node(
            GRIND.get(),
            vec![q.atom("grind"), cfg.clone(), only, ps, seq],
        )
        .into_obj(),
    )
}

crate::name! {
    OPT_DEBUG_DROP_STEPS = "grind.debug.dropSteps",
    OPT_DEBUG_BAD_ANCHORS = "grind.debug.badAnchors",
    K_ANCHOR = "Lean.Parser.Tactic.anchor",
    K_HEXNUM = "hexnum",
    TACTIC_NAME_GRIND_TRACE = "grind?",
}

/// `addUsedInjParams params mvarId ps` (private): `ps` followed by the `inj` parameters the proof
/// assigned to `mvarId` uses (`Grind.getUsedInjParams`) that `ps` does not have already.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Main.0.Lean.Elab.Tactic.addUsedInjParams",
    boxed
)]
pub fn add_used_inj_params(
    m: &mut lean_types::monad::MetaM<'_>,
    params: &lean_types::lean::meta::tactic::grind::main::Params,
    mvar_id: MVarId,
    ps: LArray<TSyntax>,
) -> Res<LArray<TSyntax>> {
    use crate::meta::basic::MetaOps;
    use lean_obj::Value;
    let proof = m.instantiate_mvars(lean_types::lean::expr::Expr::mvar(mvar_id));
    let inj_params = crate::tactic_meta::grind_elab::param::get_used_inj_params(m, params, proof)?;
    let raw = |p: &TSyntax| Syntax::cast_ref(p.as_obj()).clone();
    let mut out: Vec<TSyntax> = ps.iter().cloned().collect();
    for p in inj_params.iter() {
        if !ps
            .iter()
            .any(|q| slean_init::core_data::init::meta::defs::syntax_struct_eq(&raw(q), &raw(p)))
        {
            out.push(p.clone());
        }
    }
    Ok(LArray::from_vec(out))
}

/// `closesGoal mvarId tac` (private): whether `tac` closes `mvarId` with no error message and no
/// synthetic `sorry` (explicit `sorry`s are allowed: `grind?` marks with them where the search got
/// stuck). Everything it does is undone, trace messages included.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Main.0.Lean.Elab.Tactic.closesGoal",
    boxed
)]
pub fn closes_goal(t: &mut TacticM<'_>, mvar_id: MVarId, tac: TSyntax) -> Res<bool> {
    use crate::meta::basic::MetaOps;
    use crate::tactic::runtime::TacticOps;
    use lean_types::lean::core_m::StateApi as _;
    let core_state = |t: &mut TacticM<'_>| t.inner().inner().inner().with_state(|s| s.clone());
    let trace_state = core_state(t).trace_state().clone();
    // `withoutModifyingState`: `Tactic.saveState`, then `restoreState` whatever happens.
    let saved = t.save_state()?;
    let r =
        (|| -> Res<bool> {
            t.inner_mut().inner_mut().inner_mut().state().update(|s| {
                s.with_messages(crate::lean_globals::lean::message::EMPTY.get().clone())
            });
            // `try … catch _ => return false`: TacticM's backtracking `try`.
            t.try_catch_restore(
                |t| {
                    use crate::meta::term::TermOps as _;
                    let tac = Syntax::from_obj(tac.clone().into_obj());
                    let gs = t.inner_mut().without_err_to_sorry(|m| {
                        crate::tactic::elab::tactic::basic::run(m, &mvar_id, |t| {
                            crate::tactic::elab::tactic::basic::eval_tactic(t, tac)
                        })
                    })?;
                    // The nested actions run before the conjunction is evaluated.
                    let log = core_state(t).messages().clone();
                    let proof = t
                        .inner_mut()
                        .inner_mut()
                        .instantiate_mvars(lean_types::lean::expr::Expr::mvar(mvar_id.clone()));
                    Ok(gs.iter().next().is_none()
                        && !crate::data::vocab::message::has_errors(&log)
                        && !crate::data::util::sorry::has_synthetic_sorry(&proof))
                },
                |_, _| Ok(false),
            )
        })();
    t.restore(&saved, false)?;
    let result = r?;
    // `setTraceState traceState`
    t.inner_mut()
        .inner_mut()
        .inner_mut()
        .state()
        .update(|s| s.with_trace_state(trace_state));
    Ok(result)
}

/// `filterClosingTactics s mvarId tacs warn`: the tactics of `tacs` that close `mvarId` from the
/// saved state `s` (`mvarId` not assigned yet there), the state put back afterwards; with `warn`,
/// a warning lists the others.
#[lean_obj::lean_export("Lean.Elab.Tactic.filterClosingTactics", boxed)]
pub fn filter_closing_tactics(
    t: &mut TacticM<'_>,
    s: lean_types::lean::elab::term::term_elab_m::TacticSavedState,
    mvar_id: MVarId,
    tacs: &LArray<TSyntax>,
    warn: bool,
) -> Res<LArray<TSyntax>> {
    use crate::tactic::runtime::TacticOps;
    let current = t.save_state()?;
    t.restore(&s, false)?;
    let mut ok = Vec::new();
    let mut failed = Vec::new();
    for tac in tacs.iter() {
        if closes_goal(t, mvar_id.clone(), tac.clone())? {
            ok.push(tac.clone());
        } else {
            failed.push(tac.clone());
        }
    }
    t.restore(&current, false)?;
    if warn && !failed.is_empty() {
        let header = if failed.len() == 1 {
            "generated tactic cannot close the goal"
        } else {
            "generated tactics cannot close the goal"
        };
        let msg = failed.iter().fold(crate::m!(header), |msg, tac| {
            let tac = Syntax::from_obj(tac.clone().into_obj());
            lean_types::lean::message::MessageDataApi::compose(
                msg,
                crate::core::rt::message::indent_d(crate::m!(tac)),
            )
        });
        crate::core::rt::log::log_warning(t, msg)?;
    }
    Ok(LArray::from_vec(ok))
}

/// `evalGrindTraceCore stx trace verbose useSorry`: `grind?` run with tracing, then the `grind`
/// calls that replay it (`grind only [...]` and the `grind => ...` script).
#[lean_obj::lean_export("Lean.Elab.Tactic.evalGrindTraceCore", boxed)]
pub fn eval_grind_trace_core(
    t: &mut TacticM<'_>,
    stx: Syntax,
    trace: bool,
    verbose: bool,
    use_sorry: bool,
) -> Res<LArray<TSyntax>> {
    use lean_obj::Value;
    use lean_types::init::grind::config::ConfigApi;
    crate::tactic::elab::tactic::basic::with_main_context(t, move |t| {
        let config_stx = arg(&stx, 1);
        if &kind(&stx) != K_GRIND_TRACE.get()
            || !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(
                &config_stx,
                K_OPT_CONFIG.get(),
            )
        {
            return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        }
        let config = crate::tactic_meta::grind_elab::config::elab_grind_config(
            t,
            config_stx.clone(),
            default_config(),
            true,
        )?;
        let config = config
            .with_clean(false)
            .with_trace(trace)
            .with_verbose(verbose)
            .with_use_sorry(use_sorry);
        let (Some(only), Some(params)) = (
            opt(&arg(&stx, GRIND_ONLY_POS)),
            opt_params(&arg(&stx, GRIND_PARAMS_POS)),
        ) else {
            return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        };
        let only = only.get().is_some();
        let param_stxs: Vec<TSyntax> = match params.get() {
            Some(a) => LArray::<Syntax>::from_obj(a.clone().into_obj())
                .iter()
                .step_by(2)
                .map(|s| TSyntax::from_obj(s.clone().into_obj()))
                .collect(),
            None => Vec::new(),
        };
        let param_stxs = LArray::from_vec(param_stxs);
        let term_param_stxs = crate::tactic_meta::grind_elab::param::get_preserved_params(
            t.inner_mut(),
            &param_stxs,
        )?;
        let mvar_id = crate::tactic::elab::tactic::basic::exports::get_main_goal(t)?;
        let params = crate::tactic_meta::grind_elab::main_::entry_mk_grind_params(
            t.inner_mut(),
            config.clone(),
            only,
            &param_stxs.into_obj(),
            mvar_id.clone(),
            lean_types::Option::none(),
            ID_GRIND.get().clone(),
        )?;
        let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TacticFamily>(
            vec![
                params.into_obj(),
                config_stx.clone().into_obj(),
                term_param_stxs.clone().into_obj(),
                config.ematch().clone().into_obj(),
            ],
            1,
            |t, caps, mut args| {
                let mvar_id2 = MVarId::from_obj(args.remove(0));
                grind_trace_protected(
                    t,
                    mvar_id2,
                    lean_types::lean::meta::tactic::grind::main::Params::cast_ref(&caps[0]).clone(),
                    Syntax::from_obj(caps[1].clone()),
                    LArray::<TSyntax>::cast_ref(&caps[2]).clone(),
                    Nat::cast_ref(&caps[3]).clone(),
                )
                .map(|tacs| tacs.into_obj())
                .map_err(|e| e.into_obj())
            },
        );
        let tacs = with_protected_mctx(t, config, mvar_id, k.into_obj())?;
        Ok(LArray::<TSyntax>::from_obj(tacs))
    })
}

/// The body of `evalGrindTraceCore` under `withProtectedMCtx`.
fn grind_trace_protected(
    t: &mut TacticM<'_>,
    mvar_id2: MVarId,
    params: lean_types::lean::meta::tactic::grind::main::Params,
    config_stx: Syntax,
    term_param_stxs: LArray<TSyntax>,
    ematch: Nat,
) -> Res<LArray<TSyntax>> {
    use lean_obj::Value;
    let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::GrindTacticFamily>(
        vec![
            params.clone().into_obj(),
            config_stx.into_obj(),
            term_param_stxs.into_obj(),
            mvar_id2.clone().into_obj(),
            ematch.into_obj(),
        ],
        0,
        |gt, caps, _| {
            let params2 = lean_types::lean::meta::tactic::grind::main::Params::cast_ref(&caps[0]);
            let config_stx = Syntax::cast_ref(&caps[1]);
            let term_param_stxs = LArray::<TSyntax>::cast_ref(&caps[2]);
            let mvar_id2 = MVarId::cast_ref(&caps[3]);
            let ematch = Nat::cast_ref(&caps[4]);
            grind_trace_script(gt, params2, config_stx, term_param_stxs, mvar_id2, ematch)
                .map(|r| r.into_obj())
                .map_err(|e| e.into_obj())
        },
    );
    let r: lean_types::Prod<LArray<TSyntax>, lean_types::lean::elab::tactic::grind::basic::State> =
        ::lean_obj::retype(
            crate::tactic_meta::grind_elab::basic::entry_grind_tactic_m_run_at_goal(
                t,
                mvar_id2,
                params,
                k.into_obj(),
                false,
            )?,
        );
    Ok(r.fst().clone())
}

/// `(Parser.Tactic.anchor| #$(⟨mkNode `hexnum #[mkAtom "0000"]⟩))`, the invalid anchor
/// `grind.debug.badAnchors` puts in the suggestions.
fn bad_anchor(q: &crate::tactic_meta::grind_elab::quote::Quote) -> Syntax {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi, SyntaxApi};
    let none = SourceInfo::none();
    let hexnum = Syntax::node(
        none.clone(),
        K_HEXNUM.get().clone(),
        LArray::from_vec(vec![Syntax::atom(none, lean_obj::LString::new("0000"))]),
    );
    q.node(K_ANCHOR.get(), vec![q.atom("#"), hexnum])
}

/// The `grind?` script: each goal finished, and the suggested calls.
fn grind_trace_script(
    gt: &mut lean_types::monad::GrindTacticM<'_>,
    params: &lean_types::lean::meta::tactic::grind::main::Params,
    config_stx: &Syntax,
    term_param_stxs: &LArray<TSyntax>,
    mvar_id2: &MVarId,
    ematch: &Nat,
) -> Res<LArray<TSyntax>> {
    use lean_types::lean::meta::tactic::grind::types::ActionResultView;
    // `Grind.Action.mkFinish` (`IO`, lifted as `liftIOCore` does).
    let finish = crate::tactic_meta::helpers::lift_io_core(
        crate::tactic_meta::grind_elab::runtime::core(gt),
        crate::grind::finish::entry_mk_finish(
            crate::lean_globals::lean::meta::tactic::grind::finish::MAX_ITERATIONS_DEFAULT
                .get()
                .clone(),
        ),
    )?;
    let goals: Vec<lean_types::lean::meta::tactic::grind::types::Goal> =
        crate::tactic_meta::grind_elab::basic::get_goals(gt)?
            .iter()
            .cloned()
            .collect();
    if goals.is_empty() {
        // The goal was closed during initialization.
        let cfg2 = Syntax::from_obj(
            filter_suggestions_and_locals_from_grind_config(TSyntax::from_obj(
                config_stx.clone().into_obj(),
            ))
            .into_obj(),
        );
        let only_params = add_used_inj_params(
            crate::tactic_meta::grind_elab::runtime::meta(gt),
            params,
            mvar_id2.clone(),
            term_param_stxs.clone(),
        )?;
        let q = crate::tactic_meta::grind_elab::quote::Quote::new(
            crate::tactic_meta::grind_elab::runtime::core_ctx(gt),
        );
        let only = Some(q.atom("only"));
        let tac = if only_params.len() == 0 {
            quote_grind(&q, &cfg2, only, None, None)
        } else {
            let ps = quote_params(&q, &only_params);
            quote_grind(&q, &cfg2, only, Some(ps), None)
        };
        return Ok(LArray::from_vec(vec![tac]));
    }
    let params = params.clone();
    let config_stx = config_stx.clone();
    let term_param_stxs = term_param_stxs.clone();
    let mvar_id2 = mvar_id2.clone();
    let ematch = ematch.clone();
    crate::tactic_meta::grind_elab::basic::lift_grind_m(gt, move |g| {
        let mut seqs: Vec<lean_types::List<TSyntax>> = Vec::new();
        for goal in goals {
            let r = crate::grind::action::entry_run(g, goal, finish.clone())?;
            match r.view() {
                ActionResultView::Closed { seq } => seqs.push(seq.clone()),
                ActionResultView::Stuck { gs } => {
                    let Some(goal) = gs.iter().next().cloned() else {
                        return crate::tactic::meta::tactic::util::throw_error(
                            g.inner_mut().inner_mut().inner_mut(),
                            crate::m!("`grind?` failed, but resulting goal is not available"),
                        );
                    };
                    let result = crate::grind::main_run::mk_result(
                        g,
                        &params,
                        lean_types::Option::some(goal),
                    )?;
                    let meta = g.inner_mut().inner_mut().inner_mut();
                    let msg = crate::grind::main_result::result_to_error_message_data(
                        meta,
                        &result,
                        TACTIC_NAME_GRIND_TRACE.get().clone(),
                    )?;
                    return crate::tactic::meta::tactic::util::throw_error(meta, msg);
                }
                _ => unreachable!("an ActionResult"),
            }
        }
        let seq = if seqs.len() == 1 {
            seqs.remove(0)
        } else {
            let core = g.inner_mut().inner_mut().inner_mut().inner_mut();
            let mut nexts = Vec::new();
            for s in seqs {
                nexts.push(crate::grind::action::entry_mk_grind_next(core, s)?);
            }
            lean_types::List::from_vec(nexts)
        };
        let cfg2 = filter_suggestions_and_locals_from_grind_config(TSyntax::from_obj(
            config_stx.clone().into_obj(),
        ));
        let extra = add_used_inj_params(
            g.inner_mut().inner_mut().inner_mut(),
            &params,
            mvar_id2,
            term_param_stxs.clone(),
        )?;
        let core = g.inner_mut().inner_mut().inner_mut().inner_mut();
        let tacs = crate::grind::collect_params::mk_grind_only_tactics(
            core,
            cfg2.clone(),
            seq.clone(),
            &extra,
            &ematch,
        )?;
        let opts = core.ctx().to_cold().options().clone();
        let seq = if crate::core::rt::options::get_bool(&opts, OPT_DEBUG_DROP_STEPS.get(), false) {
            // `seq.dropLast`
            let mut v: Vec<TSyntax> = seq.iter().cloned().collect();
            v.pop();
            lean_types::List::from_vec(v)
        } else {
            seq
        };
        let seq = Syntax::from_obj(crate::grind::action::entry_mk_grind_seq(seq).into_obj());
        let q = crate::tactic_meta::grind_elab::quote::Quote::new(core.ctx());
        let cfg2 = Syntax::from_obj(cfg2.into_obj());
        let tac = if term_param_stxs.len() == 0 {
            quote_grind(&q, &cfg2, None, None, Some(seq))
        } else {
            let ps = quote_params(&q, &term_param_stxs);
            quote_grind(&q, &cfg2, None, Some(ps), Some(seq))
        };
        let tacs = tacs.push(tac);
        if crate::core::rt::options::get_bool(&opts, OPT_DEBUG_BAD_ANCHORS.get(), false) {
            let bad = bad_anchor(&q);
            let replaced: Vec<TSyntax> = tacs
                .iter()
                .map(|tac| {
                    let raw = Syntax::from_obj(tac.clone().into_obj());
                    let r = crate::data::vocab::syntax::replace(&raw, &|stx: &Syntax| {
                        crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(stx, K_ANCHOR.get())
                            .then(|| bad.clone())
                    });
                    TSyntax::from_obj(r.into_obj())
                })
                .collect();
            return Ok(LArray::from_vec(replaced));
        }
        Ok(tacs)
    })
}

/// `evalGrindTrace`: `grind?`, with its suggestions.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.grindTrace",
    decl = "Lean.Elab.Tactic.evalGrindTrace",
    lean_src = "Lean/Elab/Tactic/Grind/Main.lean:488"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.evalGrindTrace", boxed)]
pub fn eval_grind_trace(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    use crate::tactic::runtime::TacticOps;
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    let config_stx = arg(&stx, 1);
    if &kind(&stx) != K_GRIND_TRACE.get()
        || !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&config_stx, K_OPT_CONFIG.get())
    {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    // `$[only%$only]?` and `$[ [$params?:grindParam,*] ]?`, as written.
    let only_stx = arg(&stx, GRIND_ONLY_POS);
    let only = (!crate::tactic_meta::grind_elab::runtime::stx_is_none(&only_stx))
        .then(|| arg(&only_stx, 0));
    let params_stx = arg(&stx, GRIND_PARAMS_POS);
    let params = (!crate::tactic_meta::grind_elab::runtime::stx_is_none(&params_stx))
        .then(|| args(&arg(&params_stx, 1)));
    let mvar_id = crate::tactic::elab::tactic::basic::exports::get_main_goal(t)?;
    let saved = t.save_state()?;
    let tacs = eval_grind_trace_core(t, stx.clone(), true, true, true)?;
    let tacs = filter_closing_tactics(t, saved, mvar_id, &tacs, true)?;
    let tacs = if tacs.len() == 0 {
        let q = crate::tactic_meta::grind_elab::quote::Quote::new(t.inner().inner().inner().ctx());
        let ps = params.map(|ps| quote_sep_params(&q, &ps));
        LArray::from_vec(vec![quote_grind(&q, &config_stx, only, ps, None)])
    } else {
        tacs
    };
    let mk = |tac: TSyntax| {
        Suggestion::mk(
            SuggestionText::tsyntax(CAT_TACTIC.get().clone(), tac),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
        )
    };
    let core = t.inner_mut().inner_mut().inner_mut();
    if tacs.len() == 1 {
        crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
            core,
            stx,
            mk(tacs
                .iter()
                .next()
                .cloned()
                .unwrap_or_else(|| unreachable!("one tactic"))),
            lean_types::Option::none(),
            lean_obj::LString::new("Try this:"),
            lean_types::Option::none(),
            lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
            crate::lean_globals::lean::message::NIL.get().clone(),
        )
        .map(drop)
    } else {
        let ss: Vec<Suggestion> = tacs.iter().cloned().map(mk).collect();
        crate::tactic_meta::meta::tactic::try_this::exports::add_suggestions(
            core,
            stx,
            LArray::from_vec(ss),
            lean_types::Option::none(),
            lean_obj::LString::new("Try these:"),
            &lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
            crate::lean_globals::lean::message::NIL.get().clone(),
        )
        .map(drop)
    }
}

/// `elabResetGrindAttrs`: `reset_grind_attrs%`, grind's `cases` types, injectivity and
/// E-matching theorems emptied (symbol priorities and homomorphisms kept).
#[lean_obj::builtin_command_elab(
    "Lean.Parser.resetGrindAttrs",
    decl = "Lean.Elab.Tactic.elabResetGrindAttrs",
    lean_src = "Lean/Elab/Tactic/Grind/Main.lean:142"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.elabResetGrindAttrs", boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn elab_reset_grind_attrs(c: &mut lean_types::monad::CommandM<'_>, _stx: &Syntax) -> Res<()> {
    use lean_obj::Value;
    use lean_types::lean::meta::tactic::grind::extension::{ExtensionState, ExtensionStateApi};
    let x = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
        0,
        |m, _| {
            crate::meta::imports::meta_modify_env(m.inner_mut(), |env| {
                let f = lean_obj::closure::Closure::from_fn(1, |mut args| {
                    let ext = ExtensionState::from_obj(args.remove(0));
                    ext.with_cases_types(crate::lean_globals::lean::meta::tactic::grind::extension::INST_INHABITED_CASES_TYPES_DEFAULT.get().clone())
                    .with_inj(::lean_obj::retype(crate::grind::theorems::mk_empty()))
                    .with_ematch(::lean_obj::retype(crate::grind::theorems::mk_empty()))
                    .into_obj()
                });
                let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
                    Obj,
                    Obj,
                    ExtensionState,
                >::from_obj(
                    crate::lean_globals::lean::meta::tactic::grind::attr::GRIND_EXT
                        .get()
                        .clone(),
                );
                crate::env::scoped_env_extension::modify_state(
                    ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(ext)),
                    env,
                    f.into_obj(),
                )
            });
            Ok(Obj::boxed(0))
        },
    );
    crate::elab::command::lift_term_elab_m(c, x.into_obj()).map(drop)
}

crate::name! {
    K_GRIND_PATTERN = "Lean.Parser.Command.grindPattern",
    K_GRIND_PATTERN_CNSTRS = "Lean.Parser.Command.grindPatternCnstrs",
    K_SCOPED = "Lean.Parser.Term.scoped",
    K_LOCAL = "Lean.Parser.Term.local",
    C_NOT_DEF_EQ = "Lean.Parser.Command.GrindCnstr.notDefEq",
    C_DEF_EQ = "Lean.Parser.Command.GrindCnstr.defEq",
    C_GEN_LT = "Lean.Parser.Command.GrindCnstr.genLt",
    C_SIZE_LT = "Lean.Parser.Command.GrindCnstr.sizeLt",
    C_DEPTH_LT = "Lean.Parser.Command.GrindCnstr.depthLt",
    C_MAX_INSTS = "Lean.Parser.Command.GrindCnstr.maxInsts",
    C_IS_VALUE = "Lean.Parser.Command.GrindCnstr.isValue",
    C_IS_STRICT_VALUE = "Lean.Parser.Command.GrindCnstr.isStrictValue",
    C_NOT_VALUE = "Lean.Parser.Command.GrindCnstr.notValue",
    C_NOT_STRICT_VALUE = "Lean.Parser.Command.GrindCnstr.notStrictValue",
    C_IS_GROUND = "Lean.Parser.Command.GrindCnstr.isGround",
    C_CHECK = "Lean.Parser.Command.GrindCnstr.check",
    C_GUARD = "Lean.Parser.Command.GrindCnstr.guard",
    ATTR_GRIND = "grind",
}

type TermM<'a> = lean_types::monad::TermM<'a>;
type Constraint = lean_types::lean::meta::tactic::grind::extension::EMatchTheoremConstraint;

/// `elabGrindPattern.findLHS xs lhs`: the theorem's local `lhs` and its de Bruijn index.
pub fn elab_grind_pattern_find_lhs(
    m: &mut TermM<'_>,
    xs: &LArray<lean_types::lean::expr::Expr>,
    lhs: &Syntax,
) -> Res<(lean_types::lean::local_context::LocalDecl, Nat)> {
    use lean_types::lean::expr::ExprView;

    let lhs_id = get_id(lhs);
    for (i, x) in xs.iter().enumerate() {
        let ExprView::Fvar { fvar_id } = x.view() else {
            // `x.fvarId!` on a non-variable panics; the telescope's binders are variables.
            unreachable!("a telescope binder")
        };
        let decl =
            crate::meta::meta_basic::exports::fvar_id_get_decl(m.inner_mut(), fvar_id.clone())?;
        if crate::data::vocab::local_context::user_name(&decl) == lhs_id {
            return Ok((decl, Nat::small(xs.len() - i - 1)));
        }
    }
    crate::tactic::calls::throw_error_at(
        m.inner_mut(),
        lhs,
        crate::m!(
            "invalid constraint, `",
            crate::core::rt::message::of_name(&lhs_id),
            "` is not local variable of the theorem"
        ),
    )
}

/// `elabGrindPattern.elabCnstrRHS xs rhs expectedType`.
pub fn elab_grind_pattern_elab_cnstr_rhs(
    m: &mut TermM<'_>,
    xs: &LArray<lean_types::lean::expr::Expr>,
    rhs: &Syntax,
    expected_type: lean_types::lean::expr::Expr,
) -> Res<lean_types::lean::meta::tactic::grind::extension::CnstrRHS> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::meta::basic::AbstractMVarsResultApi;
    use lean_types::lean::meta::tactic::grind::extension::{CnstrRHS, CnstrRHSApi};
    let e = crate::elab::term::term_elab_m::elab_term(
        m,
        rhs.clone(),
        lean_types::Option::some(expected_type),
        true,
        true,
    )?;
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
        m,
        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
        true,
    )?;
    let e = m.inner_mut().instantiate_mvars(e);
    if crate::data::util::sorry::has_synthetic_sorry(&e) {
        return crate::tactic::calls::throw_error_at(
            m.inner_mut(),
            rhs,
            crate::m!("invalid constraint, rhs contains a synthetic `sorry`"),
        );
    }
    let e = crate::data::vocab::expr3::eta(e);
    let r = crate::meta::abstract_mvars::exports::abstract_mvars(m.inner_mut(), e, true)?;
    let num_mvars = Nat::small(r.mvars().len());
    let rhs = slean_leanobj::abstract_::abstract_(r.expr(), xs);
    Ok(CnstrRHS::mk(r.param_names().clone(), num_mvars, rhs))
}

/// `elabGrindPattern.elabProp xs term`.
pub fn elab_grind_pattern_elab_prop(
    m: &mut TermM<'_>,
    xs: &LArray<lean_types::lean::expr::Expr>,
    term: &Syntax,
) -> Res<lean_types::lean::expr::Expr> {
    use crate::meta::basic::MetaOps;
    let prop = lean_types::lean::expr::Expr::sort(lean_types::lean::level::Level::zero());
    let e = crate::elab::synthetic_m_vars::elab_term_and_synthesize(
        m,
        term.clone(),
        lean_types::Option::some(prop),
    )?;
    let e = m.inner_mut().instantiate_mvars(e);
    if crate::data::util::sorry::has_synthetic_sorry(&e) {
        return crate::tactic::calls::throw_error_at(
            m.inner_mut(),
            term,
            crate::m!("invalid proposition, it contains a synthetic `sorry`"),
        );
    }
    if crate::core::rt::views::ExprExt::has_mvar(&e) {
        return crate::tactic::calls::throw_error_at(
            m.inner_mut(),
            term,
            crate::m!(
                "invalid proposition, it contains metavariables",
                crate::core::rt::message::indent_expr(&e)
            ),
        );
    }
    Ok(slean_leanobj::abstract_::abstract_(&e, xs))
}

/// `elabGrindPattern.elabNotDefEq xs lhs rhs`.
pub fn elab_grind_pattern_elab_not_def_eq(
    m: &mut TermM<'_>,
    xs: &LArray<lean_types::lean::expr::Expr>,
    lhs: &Syntax,
    rhs: &Syntax,
) -> Res<Constraint> {
    use crate::meta::basic::LocalDeclExt;
    use lean_types::lean::meta::tactic::grind::extension::EMatchTheoremConstraintApi;
    let (decl, idx) = elab_grind_pattern_find_lhs(m, xs, lhs)?;
    let rhs = elab_grind_pattern_elab_cnstr_rhs(m, xs, rhs, decl.type_().clone())?;
    Ok(Constraint::not_def_eq(idx, rhs))
}

/// `elabGrindPattern.elabDefEq xs lhs rhs`.
pub fn elab_grind_pattern_elab_def_eq(
    m: &mut TermM<'_>,
    xs: &LArray<lean_types::lean::expr::Expr>,
    lhs: &Syntax,
    rhs: &Syntax,
) -> Res<Constraint> {
    use crate::meta::basic::LocalDeclExt;
    use lean_types::lean::meta::tactic::grind::extension::EMatchTheoremConstraintApi;
    let (decl, idx) = elab_grind_pattern_find_lhs(m, xs, lhs)?;
    let rhs = elab_grind_pattern_elab_cnstr_rhs(m, xs, rhs, decl.type_().clone())?;
    Ok(Constraint::def_eq(idx, rhs))
}

/// `elabGrindPattern.elabCnstrs xs cnstrs?`.
pub fn elab_grind_pattern_elab_cnstrs(
    m: &mut TermM<'_>,
    xs: &LArray<lean_types::lean::expr::Expr>,
    cnstrs: Option<&Syntax>,
) -> Res<lean_types::List<Constraint>> {
    use lean_types::lean::meta::tactic::grind::extension::EMatchTheoremConstraintApi;
    let Some(cnstrs) = cnstrs else {
        return Ok(lean_types::List::nil());
    };
    let to_nat = |s: &Syntax| slean_init::core_data::init::meta::defs::syntax_to_nat(s);
    let mut out = Vec::new();
    for c in args(&arg(cnstrs, 1)).iter() {
        let k = kind(c);
        let lhs_idx =
            |m: &mut TermM<'_>| elab_grind_pattern_find_lhs(m, xs, &arg(c, 1)).map(|(_, i)| i);
        let r = if &k == C_NOT_DEF_EQ.get() {
            elab_grind_pattern_elab_not_def_eq(m, xs, &arg(c, 0), &arg(c, 2))?
        } else if &k == C_DEF_EQ.get() {
            elab_grind_pattern_elab_def_eq(m, xs, &arg(c, 0), &arg(c, 2))?
        } else if &k == C_GEN_LT.get() {
            Constraint::gen_lt(to_nat(&arg(c, 2)))
        } else if &k == C_SIZE_LT.get() {
            let lhs = lhs_idx(m)?;
            Constraint::size_lt(lhs, to_nat(&arg(c, 3)))
        } else if &k == C_DEPTH_LT.get() {
            let lhs = lhs_idx(m)?;
            Constraint::depth_lt(lhs, to_nat(&arg(c, 3)))
        } else if &k == C_MAX_INSTS.get() {
            Constraint::max_insts(to_nat(&arg(c, 2)))
        } else if &k == C_IS_VALUE.get() {
            Constraint::is_value(lhs_idx(m)?, false)
        } else if &k == C_IS_STRICT_VALUE.get() {
            Constraint::is_value(lhs_idx(m)?, true)
        } else if &k == C_NOT_VALUE.get() {
            Constraint::not_value(lhs_idx(m)?, false)
        } else if &k == C_NOT_STRICT_VALUE.get() {
            Constraint::not_value(lhs_idx(m)?, true)
        } else if &k == C_IS_GROUND.get() {
            Constraint::is_ground(lhs_idx(m)?)
        } else if &k == C_CHECK.get() {
            Constraint::check(elab_grind_pattern_elab_prop(m, xs, &arg(c, 1))?)
        } else if &k == C_GUARD.get() {
            Constraint::guard(elab_grind_pattern_elab_prop(m, xs, &arg(c, 1))?)
        } else {
            return crate::tactic::calls::throw_error_at(
                m.inner_mut(),
                c,
                crate::m!("unexpected constraint"),
            );
        };
        out.push(r);
    }
    Ok(lean_types::List::from_vec(out))
}

/// `elabGrindPattern.go attrName? thmName terms cnstrs? kind`: the theorem registered as an
/// E-matching theorem of the attribute with the given patterns and constraints.
pub fn elab_grind_pattern_go(
    c: &mut lean_types::monad::CommandM<'_>,
    attr_name: Option<Syntax>,
    thm_name: Syntax,
    terms: Vec<Syntax>,
    cnstrs: Option<Syntax>,
    attr_kind: u8,
) -> Res<()> {
    use lean_obj::Value;
    let x = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![
            lean_types::Option::from_option(attr_name).into_obj(),
            thm_name.into_obj(),
            LArray::from_vec(terms).into_obj(),
            lean_types::Option::from_option(cnstrs).into_obj(),
        ],
        0,
        move |m, caps, _| {
            elab_grind_pattern_go_term(
                m,
                lean_types::Option::<Syntax>::cast_ref(&caps[0])
                    .get()
                    .cloned(),
                Syntax::from_obj(caps[1].clone()),
                LArray::<Syntax>::cast_ref(&caps[2])
                    .iter()
                    .cloned()
                    .collect(),
                lean_types::Option::<Syntax>::cast_ref(&caps[3])
                    .get()
                    .cloned(),
                attr_kind,
            )
            .map(|()| Obj::boxed(0))
            .map_err(|e| e.into_obj())
        },
    );
    crate::elab::command::lift_term_elab_m(c, x.into_obj()).map(drop)
}

/// The `liftTermElabM` body of `elabGrindPattern.go`.
fn elab_grind_pattern_go_term(
    m: &mut TermM<'_>,
    attr_name: Option<Syntax>,
    thm_name: Syntax,
    terms: Vec<Syntax>,
    cnstrs: Option<Syntax>,
    attr_kind: u8,
) -> Res<()> {
    use crate::core::rt::core_m::CoreOps;
    use crate::meta::basic::MetaOps;
    use lean_obj::Value;
    use lean_types::lean::declaration::ConstantValApi;
    use lean_types::lean::meta::tactic::grind::extension::{
        EMatchTheoremKind, EMatchTheoremKindApi,
    };
    let attr = match &attr_name {
        Some(a) => get_id(a),
        None => ATTR_GRIND.get().clone(),
    };
    let Some(ext) = crate::grind::attr::get_extension_q(m.inner_mut().inner_mut(), &attr)?
        .get()
        .cloned()
    else {
        return crate::tactic::meta::tactic::util::throw_error(
            m.inner_mut(),
            crate::m!(
                "unknown `grind` attribute `",
                crate::core::rt::message::of_name(&attr),
                "`"
            ),
        );
    };
    let thm_name_stx = thm_name.clone();
    let decl_name = crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
        m.inner_mut().inner_mut(),
        thm_name,
        lean_types::Option::none(),
    )?;
    crate::tactic_meta::grind_elab::param::check_deprecated_at(
        m.inner_mut(),
        &thm_name_stx,
        &decl_name,
    )?;
    // `getConstVal declName`
    let env = m.inner().inner().env();
    let info = match crate::env::environment::find_const_val_q(env, decl_name.clone(), false)
        .get()
        .cloned()
    {
        Some(v) => v,
        None => {
            return crate::meta::imports::throw_unknown_constant::<Obj>(m.inner_mut(), decl_name)
                .map(drop);
        }
    };
    let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![
            LArray::from_vec(terms).into_obj(),
            lean_types::Option::from_option(cnstrs).into_obj(),
            ext.into_obj(),
            decl_name.into_obj(),
        ],
        2,
        move |m, caps, mut args| {
            let _ty = args.pop();
            let xs = LArray::<lean_types::lean::expr::Expr>::from_obj(args.remove(0));
            let terms = LArray::<Syntax>::cast_ref(&caps[0]);
            let cnstrs = lean_types::Option::<Syntax>::cast_ref(&caps[1])
                .get()
                .cloned();
            let ext = caps[2].clone();
            let decl_name = lean_types::init::prelude::Name::cast_ref(&caps[3]);
            let r: Res<()> = (|| {
                let mut patterns = Vec::new();
                for term in terms.iter() {
                    let p = crate::elab::term::term_elab_m::elab_term(
                        m,
                        term.clone(),
                        lean_types::Option::none(),
                        true,
                        true,
                    )?;
                    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_using_default(m)?;
                    let p = m.inner_mut().instantiate_mvars(p);
                    let p = crate::grind::emt_collect::preprocess_pattern(m.inner_mut(), p, true)?;
                    patterns.push(slean_leanobj::abstract_::abstract_(&p, &xs));
                }
                let cnstrs = elab_grind_pattern_elab_cnstrs(m, &xs, cnstrs.as_ref())?;
                crate::grind::e_match_theorem::extension_add_e_match_theorem(
                    m.inner_mut(),
                    ext.clone(),
                    decl_name.clone(),
                    Nat::small(xs.len()),
                    lean_types::List::from_vec(patterns),
                    EMatchTheoremKind::user(),
                    false,
                    lean_types::lean::attributes::AttributeKind::from_repr(attr_kind),
                    cnstrs,
                )
                .map(drop)
            })();
            r.map(|()| Obj::boxed(0)).map_err(|e| e.into_obj())
        },
    );
    crate::elab::term::term_elab_m::forall_telescope(m, info.r#type().clone(), k.into_obj(), false)
        .map(drop)
}

/// `elabGrindPattern`: `(scoped|local)? grind_pattern [attr]? thm => terms,* (where cnstrs)?`.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.grindPattern",
    decl = "Lean.Elab.Tactic.elabGrindPattern",
    lean_src = "Lean/Elab/Tactic/Grind/Main.lean:23"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.elabGrindPattern", boxed)]
pub fn elab_grind_pattern(c: &mut lean_types::monad::CommandM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::attributes::AttributeKind;
    if &kind(&stx) != K_GRIND_PATTERN.get() {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let attr_kind_stx = arg(&arg(&stx, 0), 0);
    let attr_kind = if num_args_of(&attr_kind_stx) == 0
        && crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&attr_kind_stx, K_NULL.get())
    {
        AttributeKind::Global
    } else if crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&attr_kind_stx, K_NULL.get())
        && num_args_of(&attr_kind_stx) == 1
    {
        let k = arg(&attr_kind_stx, 0);
        if crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&k, K_SCOPED.get()) {
            AttributeKind::Scoped
        } else if crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&k, K_LOCAL.get()) {
            AttributeKind::Local
        } else {
            return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        }
    } else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    // `$[[ $attr?:ident ]]?`
    let attr_opt = arg(&stx, 2);
    let attr = if crate::tactic_meta::grind_elab::runtime::stx_is_none(&attr_opt) {
        None
    } else {
        Some(arg(&attr_opt, 1))
    };
    let thm_name = arg(&stx, 3);
    let attr_ok = attr.as_ref().is_none_or(crate::tactic::syntax::is_ident);
    // `$[$cnstrs?:grindPatternCnstrs]?`
    let cnstrs_opt = arg(&stx, 6);
    let cnstrs = if crate::tactic_meta::grind_elab::runtime::stx_is_none(&cnstrs_opt) {
        None
    } else {
        Some(arg(&cnstrs_opt, 0))
    };
    let cnstrs_ok = cnstrs.as_ref().is_none_or(|c| {
        crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(c, K_GRIND_PATTERN_CNSTRS.get())
    });
    if !attr_ok || !crate::tactic::syntax::is_ident(&thm_name) || !cnstrs_ok {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    // `terms.getElems`
    let terms: Vec<Syntax> = args(&arg(&stx, 5)).iter().step_by(2).cloned().collect();
    elab_grind_pattern_go(c, attr, thm_name, terms, cnstrs, attr_kind as u8)
}

fn num_args_of(stx: &Syntax) -> usize {
    args(stx).len()
}

/// `LibrarySuggestions.Config`'s default `filter`, `fun _ => pure true`, as a `MetaM` closure.
fn suggestions_filter_all() -> Obj {
    lean_obj::Value::into_obj(lean_obj::closure::Closure::from_monadic_fn_with::<
        lean_types::monad::MetaFamily,
    >(vec![], 1, |_, _, _| Ok(Obj::boxed(1))))
}

crate::name! {
    TRACE_GRIND_DEBUG_INJ = "grind.debug.inj",
}

/// `mkGrindParams config only ps mvarId extensions? identity`: the parameters of a `grind` call
/// (its theorem arguments, library suggestions and local theorems), named `identity` in messages.
pub fn mk_grind_params(
    m: &mut lean_types::monad::TermM<'_>,
    config: lean_types::init::grind::config::Config,
    only: bool,
    ps: &Obj,
    mvar_id: lean_types::lean::expr::MVarId,
    extensions: Option<LArray<lean_types::lean::meta::tactic::grind::extension::ExtensionState>>,
    identity: lean_types::init::prelude::Name,
) -> Res<lean_types::lean::meta::tactic::grind::main::Params> {
    use lean_types::init::grind::config::ConfigApi;
    use lean_types::lean::library_suggestions::basic::{
        Config as LsConfig, ConfigApi as LsConfigApi,
    };
    use lean_types::lean::meta::tactic::grind::extension::ExtensionStateApi;
    use lean_types::lean::meta::tactic::grind::main::ParamsApi;
    let params = match extensions {
        Some(exts) => {
            crate::grind::main_driver::exports::mk_params(m.inner_mut(), config.clone(), exts)?
        }
        None if only => {
            crate::grind::main_driver::exports::mk_only_params(m.inner_mut(), config.clone())?
        }
        None => {
            crate::grind::main_driver::exports::mk_default_params(m.inner_mut(), config.clone())?
        }
    };
    let mut params = crate::tactic_meta::grind_elab::param::elab_grind_params(
        m,
        params.with_identity(identity),
        ps,
        only,
        config.lax(),
        false,
    )?;
    if config.suggestions() {
        let filter = suggestions_filter_all();
        let max = match config.max_suggestions().get() {
            Some(n) => n.clone(),
            None => Nat::small(100),
        };
        let ls_config = LsConfig::mk(
            max,
            lean_types::Option::some(lean_obj::LString::new("grind")),
            filter,
            lean_types::Option::none(),
        );
        let suggestions =
            crate::server::library_suggestions::basic::select(m.inner_mut(), mvar_id, ls_config)?;
        params = elab_grind_suggestions(m.inner_mut(), params, &suggestions)?;
    }
    if config.locals() {
        params = elab_grind_locals(m.inner_mut(), params)?;
    }
    if crate::core::rt::trace::is_tracing_enabled_for(
        m.inner().inner(),
        TRACE_GRIND_DEBUG_INJ.get(),
    ) {
        // `params.extensions[0]!` (the default extension state when there is none)
        let ext0 = match params.extensions().iter().next() {
            Some(e) => e.clone(),
            None => crate::lean_globals::lean::meta::tactic::grind::extension::INST_INHABITED_EXTENSION_STATE_DEFAULT.get().clone(),
        };
        let origins = crate::grind::theorems::get_origins(::lean_obj::Value::cast_ref(
            ::lean_obj::Value::as_obj(ext0.inj()),
        ));
        let pps: Vec<lean_types::lean::message::MessageData> = origins
            .iter()
            .map(|o| crate::grind::theorems::pp(o.clone()))
            .collect();
        let msg = crate::data::vocab::message::message_of_list(lean_types::List::from_vec(pps));
        crate::core::rt::trace::add_trace(m.inner_mut(), TRACE_GRIND_DEBUG_INJ.get(), msg)?;
    }
    if params.anchor_refs_q().get().is_some() {
        let cfg = params.config().clone().with_clean(false);
        params = params.with_config(cfg);
    }
    Ok(params)
}

/// The export of `mkGrindParams`.
#[lean_obj::lean_export("Lean.Elab.Tactic.mkGrindParams", boxed)]
pub fn entry_mk_grind_params(
    m: &mut lean_types::monad::TermM<'_>,
    config: lean_types::init::grind::config::Config,
    only: bool,
    ps: &Obj,
    mvar_id: lean_types::lean::expr::MVarId,
    extensions: lean_types::Option<
        LArray<lean_types::lean::meta::tactic::grind::extension::ExtensionState>,
    >,
    identity: lean_types::init::prelude::Name,
) -> Res<lean_types::lean::meta::tactic::grind::main::Params> {
    mk_grind_params(
        m,
        config,
        only,
        ps,
        mvar_id,
        extensions.get().cloned(),
        identity,
    )
}

crate::name! {
    K_INIT_GRIND_NORM = "Lean.Parser.Command.initGrindNorm",
    LEAN_GRIND = "Lean.Grind",
}

/// `elabInitGrindNorm`: `init_grind_norm pre* | post*`, grind's normalization theorems
/// registered (exporting, aux declarations named under `Lean.Grind`).
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.initGrindNorm",
    decl = "Lean.Elab.Tactic.elabInitGrindNorm",
    lean_src = "Lean/Elab/Tactic/Grind/Main.lean:154"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.elabInitGrindNorm", boxed)]
pub fn elab_init_grind_norm(c: &mut lean_types::monad::CommandM<'_>, stx: Syntax) -> Res<()> {
    crate::tactic_meta::grind_elab::runtime::command_with_exporting(c, true, |c| {
        elab_init_grind_norm_body(c, &stx)
    })
}

/// The `withExporting` body of `elabInitGrindNorm`.
fn elab_init_grind_norm_body(c: &mut lean_types::monad::CommandM<'_>, stx: &Syntax) -> Res<()> {
    use lean_obj::Value;
    let pre: Vec<Syntax> = args(&arg(stx, 1)).iter().cloned().collect();
    let post: Vec<Syntax> = args(&arg(stx, 3)).iter().cloned().collect();
    if &kind(stx) != K_INIT_GRIND_NORM.get() || !pre.iter().all(crate::tactic::syntax::is_ident) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let x = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![
            LArray::from_vec(pre).into_obj(),
            LArray::from_vec(post).into_obj(),
        ],
        0,
        |m, caps, _| {
            let pre = LArray::<Syntax>::cast_ref(&caps[0]);
            let post = LArray::<Syntax>::cast_ref(&caps[1]);
            let r: Res<()> = (|| {
                let mut pre_names = Vec::with_capacity(pre.len());
                for id in pre.iter() {
                    pre_names.push(crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                    m.inner_mut().inner_mut(),
                    id.clone(),
                    lean_types::Option::none(),
                )?);
                }
                let mut post_names = Vec::with_capacity(post.len());
                for id in post.iter() {
                    post_names.push(crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                    m.inner_mut().inner_mut(),
                    id.clone(),
                    lean_types::Option::none(),
                )?);
                }
                let (pre_names, post_names) =
                    (LArray::from_vec(pre_names), LArray::from_vec(post_names));
                crate::tactic_meta::grind_elab::runtime::term_with_decl_name_for_aux_naming(
                    m,
                    LEAN_GRIND.get(),
                    |m| {
                        crate::grind::simp_util::register_norm_theorems(
                            m.inner_mut(),
                            &pre_names,
                            &post_names,
                        )
                        .map(drop)
                    },
                )
            })();
            r.map(|()| Obj::boxed(0)).map_err(|e| e.into_obj())
        },
    );
    crate::elab::command::lift_term_elab_m(c, x.into_obj()).map(drop)
}

/// `grindParamsPos`: the position of the parameter list in the `grind` tactic's syntax.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.grindParamsPos",
    module = "Lean.Elab.Tactic.Grind.Main"
)]
pub fn grind_params_pos() -> lean_obj::Nat {
    lean_obj::Nat::small(3)
}

/// `grindOnlyPos`: the position of the `only` child in the `grind` tactic's syntax.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.grindOnlyPos",
    module = "Lean.Elab.Tactic.Grind.Main"
)]
pub fn grind_only_pos() -> lean_obj::Nat {
    lean_obj::Nat::small(2)
}

/// The export of `elabGrindPattern.go attrName? thmName terms cnstrs? kind` (private; `terms` the
/// separated array, its elements at even positions).
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Main.0.Lean.Elab.Tactic.elabGrindPattern.go", boxed, repr(x4 = u8))]
pub fn entry_elab_grind_pattern_go(
    c: &mut lean_types::monad::CommandM<'_>,
    attr_name: &lean_types::Option<lean_types::init::prelude::TSyntax>,
    thm_name: lean_types::init::prelude::TSyntax,
    terms: lean_types::init::prelude::TSepArray,
    cnstrs: lean_types::Option<lean_types::init::prelude::TSyntax>,
    kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    use lean_types::init::prelude::TSepArrayApi as _;
    let syn = |t: &lean_types::init::prelude::TSyntax| Syntax::from_obj(t.clone().into_obj());
    let terms: Vec<Syntax> = terms.elems_and_seps().iter().step_by(2).cloned().collect();
    elab_grind_pattern_go(
        c,
        attr_name.get().map(syn),
        syn(&thm_name),
        terms,
        cnstrs.get().map(syn),
        kind as u8,
    )
}
