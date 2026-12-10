//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Main.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0), first part: `checkTerminalAsSorry` and the `grind` syntax helpers
//! (`only`, the parameter list, the `+suggestions`/`+locals` filter).
//!
//! Stay Lean's for now: the `grind_pattern` and `reset_grind_attrs` commands, the parameter and
//! suggestion elaboration, `grind`, `evalGrindCore` and the tactic evaluators (they build or
//! match syntax quotations).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::runtime::Res;
use crate::runtime::{stx_is_none as is_none, stx_kind as kind};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::{Syntax, TSyntax};
use lean_types::lean::core_m::ContextApi as CoreContextApi;
use lean_types::lean::expr::MVarId;
use lean_types::monad::TacticM;
use lean_types::prelude::*;
use slean_sym::name;
use slean_tactic::syntax::{arg, args, atom, get_id};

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
pub fn check_terminal_as_sorry(t: &mut TacticM<'_>, mvar_id: MVarId) -> Res<bool> {
    let opts = t.inner().inner().inner().ctx().to_cold().options().clone();
    if slean_core::rt::options::get_bool(&opts, TERMINAL_AS_SORRY.get(), false) {
        lean_calls::lean::meta::tactic::util::admit(t.inner_mut().inner_mut(), mvar_id, true)?;
        lean_calls::lean::elab::tactic::basic::replace_main_goal(t, lean_types::List::nil())?;
        return Ok(true);
    }
    Ok(false)
}

/// `isGrindOnly stx`.
pub fn is_grind_only(stx: TSyntax) -> bool {
    let s = Syntax::from_obj(stx.into_obj());
    &kind(&s) == GRIND.get() && !is_none(&arg(&s, GRIND_ONLY_POS))
}

/// `setGrindParams stx params`: the `[..]` child replaced (removed when `params` is empty).
pub fn set_grind_params(stx: TSyntax, params: &LArray<Syntax>) -> TSyntax {
    let s = Syntax::from_obj(stx.into_obj());
    let pos = Nat::small(GRIND_PARAMS_POS);
    let node = if params.len() == 0 {
        lean_calls::init::prelude::mk_null_node(LArray::new())
    } else {
        let sep = lean_calls::init::meta::defs::mk_sep(params, atom(","));
        lean_calls::init::prelude::mk_null_node(LArray::from_vec(vec![atom("["), sep, atom("]")]))
    };
    TSyntax::from_obj(lean_calls::init::syntax::set_arg(s, &pos, node).into_obj())
}

/// `getGrindParams stx`.
pub fn get_grind_params(stx: &TSyntax) -> LArray<Syntax> {
    let s = Syntax::from_obj(stx.clone().into_obj());
    lean_calls::init::meta::defs::get_sep_args(&arg(&arg(&s, GRIND_PARAMS_POS), 1))
}

/// `filterSuggestionsAndLocalsFromGrindConfig config`: `+suggestions` and `+locals` dropped.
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
            let id = lean_calls::init::prelude::erase_macro_scopes(&get_id(&arg(&pos, 1)));
            !(&kind(&pos) == POS_CONFIG_ITEM.get()
                && (&id == SUGGESTIONS.get() || &id == LOCALS.get()))
        })
        .cloned()
        .collect();
    let node = lean_calls::init::syntax::set_args(null_node, LArray::from_vec(kept));
    TSyntax::from_obj(lean_calls::init::syntax::set_arg(c, &Nat::small(0), node).into_obj())
}

slean_sym::name! {
    TRACE_SUGGESTIONS = "grind.debug.suggestions",
    TRACE_LOCALS = "grind.debug.locals",
}

/// `parseModifier s` (private here): Param's twin, the same code.
pub fn parse_modifier(
    c: &mut lean_types::monad::CoreM<'_>,
    s: lean_obj::LString,
) -> Res<lean_types::lean::meta::tactic::grind::attr::AttrKind> {
    crate::param::parse_modifier(c, s)
}

/// `{added}` for an `Array Name`: `MessageData.ofList` of the names.
fn names_message(
    added: &[lean_types::init::prelude::Name],
) -> lean_types::lean::message::MessageData {
    slean_core::rt::message::of_list(lean_types::List::from_vec(
        added.iter().map(slean_core::rt::message::of_name).collect(),
    ))
}

/// `trace[cls] msg` at `MetaM`.
fn trace_meta(
    m: &mut lean_types::monad::MetaM<'_>,
    cls: &lean_types::init::prelude::Name,
    msg: impl FnOnce() -> lean_types::lean::message::MessageData,
) -> Res<()> {
    slean_core::rt::trace::trace(m, cls, msg)
}

/// `elabGrindSuggestions params suggestions`: each library suggestion added as an E-matching
/// theorem (a bad one skipped).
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
                let id = lean_calls::init::meta::defs::lean_mk_ident(name.clone());
                let r = lean_obj::except::try_catch(
                    m,
                    |m| {
                        crate::param::add_e_match_theorem(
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
                    None => lean_calls::lean::message::string_to_message_data(
                        lean_obj::LString::new("none"),
                    ),
                    Some(s) => slean_core::m!(
                        "some (",
                        lean_calls::lean::message::string_to_message_data(s.clone()),
                        ")"
                    ),
                };
                return slean_tactic::meta::tactic::util::throw_error(
                    m,
                    slean_core::m!("unexpected modifier ", flag),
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
pub fn elab_grind_locals(
    m: &mut lean_types::monad::MetaM<'_>,
    params: lean_types::lean::meta::tactic::grind::main::Params,
) -> Res<lean_types::lean::meta::tactic::grind::main::Params> {
    use lean_types::lean::environment::{AsyncConstantInfoApi, ConstantKind};
    use lean_types::lean::meta::tactic::grind::extension::{
        EMatchTheoremKind, EMatchTheoremKindApi,
    };
    use slean_core::rt::core_m::CoreOps;
    let env = m.inner().env();
    let mut params = params;
    let mut added = Vec::new();
    for c in lean_calls::lean::environment::get_local_constant_infos(&env, true).iter() {
        let name = c.name().clone();
        if lean_calls::lean::data::name::is_internal_detail(name.clone())
            && !lean_calls::lean::private_name::is_private_name(&name)
        {
            continue;
        }
        if c.kind() != ConstantKind::Defn {
            continue;
        }
        let env = m.inner().env();
        if lean_calls::lean::reducibility_attrs::is_instance_reducible_core(env, name.clone()) {
            continue;
        }
        let id = lean_calls::init::meta::defs::lean_mk_ident(name.clone());
        let r = lean_obj::except::try_catch(
            m,
            |m| {
                crate::param::add_e_match_theorem(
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

slean_sym::name! {
    OPT_UNUSED_LEMMA_THRESHOLD = "grind.unusedLemmaThreshold",
    OPT_GRIND_WARNING = "grind.warning",
}

/// `grind mvarId config only ps seq? extensions? head?`: `grind`, or `grind => seq` on a goal
/// the protected metavariable context restores when it fails.
#[allow(clippy::too_many_arguments)]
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
) -> Res<()> {
    use lean_obj::Value;
    use lean_types::init::grind::config::ConfigApi;
    use lean_types::lean::meta::tactic::grind::main::ParamsApi;
    use slean_tactic::runtime::TacticOps;
    if check_terminal_as_sorry(t, mvar_id.clone())? {
        return Ok(());
    }
    t.with_mvar_context_tactic(&mvar_id.clone(), move |t| {
        let params = lean_calls::lean::elab::tactic::grind::main::mk_grind_params(
            t.inner_mut(),
            config.clone(),
            only,
            &ps,
            mvar_id.clone(),
            extensions,
        )?;
        let opts = t.inner().inner().inner().ctx().to_cold().options().clone();
        let params =
            if slean_core::rt::options::get_nat(&opts, OPT_UNUSED_LEMMA_THRESHOLD.get(), 0) > 0 {
                let c = params.config().clone().with_mark_instances(true);
                params.with_config(c)
            } else {
                params
            };
        let k = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TacticFamily>(
            1,
            move |t, mut args| {
                let mvar_id2 = MVarId::from_obj(args.remove(0));
                grind_protected(t, mvar_id2, params.clone(), seq.clone(), head.clone())
                    .map(|()| lean_obj::Obj::boxed(0))
                    .map_err(|e| e.into_obj())
            },
        );
        lean_calls::lean::elab::tactic::grind::main::tactic_with_protected_mctx(
            t,
            config,
            mvar_id,
            k.into_obj(),
        )
        .map(drop)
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
            let params2 = params.clone();
            let mvar_id3 = mvar_id2.clone();
            let k = lean_obj::closure::Closure::from_monadic_fn::<
                lean_types::monad::GrindTacticFamily,
            >(0, move |gt, _| {
                grind_script(gt, &params2, &mvar_id3, &seq, &head)
                    .map(|r| r.into_obj())
                    .map_err(|e| e.into_obj())
            });
            let r: lean_types::Prod<
                lean_types::lean::meta::tactic::grind::main::Result,
                lean_types::lean::elab::tactic::grind::basic::State,
            > = lean_calls::lean::elab::tactic::grind::basic::run_at_goal(
                t,
                mvar_id2,
                params,
                k.into_obj(),
                false,
            )?;
            r.fst().clone()
        }
        None => lean_calls::lean::meta::tactic::grind::main::grind_main(
            t.inner_mut().inner_mut(),
            mvar_id2,
            params,
        )?,
    };
    // `finalize result`
    if lean_calls::lean::meta::tactic::grind::main::has_failed(&result) {
        let msg = lean_calls::lean::meta::tactic::grind::main::to_message_data(
            t.inner_mut().inner_mut(),
            result,
        )?;
        return slean_tactic::meta::tactic::util::throw_error(
            t.inner_mut().inner_mut(),
            slean_core::m!("`grind` failed\n", msg),
        );
    }
    lean_calls::lean::elab::tactic::basic::replace_main_goal(t, lean_types::List::nil()).map(drop)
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
            crate::basic::with_tactic_info_context(gt, h, move |gt| {
                crate::basic::eval_grind_tactic(gt, seq2)
            })?
        }
        None => crate::basic::eval_grind_tactic(gt, seq)?,
    }
    let goal = crate::runtime::get(gt).goals().iter().next().cloned();
    let goal_q = lean_types::Option::from_option(goal);
    let params = params.clone();
    let none_left = goal_q.get().is_none();
    let result = crate::basic::lift_grind_m(gt, move |g| {
        lean_calls::lean::meta::tactic::grind::main::mk_result(g, &params, goal_q)
    })?;
    if none_left {
        let counters = result.counters().clone();
        let mvar_id2 = mvar_id2.clone();
        crate::basic::lift_grind_m(gt, move |g| {
            lean_calls::lean::meta::tactic::grind::main::check_unused_activations(
                g, mvar_id2, &counters,
            )
            .map(drop)
        })?;
    }
    Ok(result)
}

/// `evalGrindCore ref config only params? seq? extensions? head?`.
#[allow(clippy::too_many_arguments)]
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
    if slean_core::rt::options::get_bool(&opts, OPT_GRIND_WARNING.get(), false) {
        lean_calls::lean::elab::tactic::grind::main::tactic_log_warning_at(
            t,
            r,
            slean_core::m!(
                "The `grind` tactic is new and its behavior may change in the future. This project has used `set_option grind.warning true` to discourage its use."
            ),
        )?;
    }
    let goal = lean_calls::lean::elab::tactic::basic::get_main_goal(t)?;
    grind(
        t,
        goal,
        config,
        only,
        LArray::from_vec(ps).into_obj(),
        seq,
        extensions,
        head,
    )
}
