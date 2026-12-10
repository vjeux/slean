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

slean_sym::name! {
    INIT_GRIND_TACTICS = "Init.Grind.Tactics",
    K_OPT_CONFIG = "Lean.Parser.Tactic.optConfig",
    K_SYM = "Lean.Parser.Tactic.sym",
    K_LIA = "Lean.Parser.Tactic.lia",
    K_CUTSAT = "Lean.Parser.Tactic.cutsat",
    K_GRIND_ORDER = "Lean.Parser.Tactic.grind_order",
    K_GRIND_LINARITH = "Lean.Parser.Tactic.grind_linarith",
    K_GROBNER = "Lean.Parser.Tactic.grobner",
    K_NULL = "null",
}

/// `({} : Grind.Config)` (the derived `Inhabited` instance is the structure's defaults).
pub fn default_config() -> lean_types::init::grind::config::Config {
    lean_types::init::grind::config::Config::from_obj(
        lean_calls::init::grind::config::INST_INHABITED_CONFIG
            .get()
            .clone()
            .into_obj(),
    )
}

/// `({} : NoopConfig)`, as the `Config` it is represented by.
fn default_noop_config() -> lean_types::init::grind::config::Config {
    use lean_types::init::grind::config::ConfigApi;
    default_config()
        .with_splits(Nat::small(0))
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

fn opt(stx: &Syntax) -> lean_types::Option<Syntax> {
    if crate::runtime::stx_is_none(stx) {
        lean_types::Option::none()
    } else {
        lean_types::Option::some(arg(stx, 0))
    }
}

/// `$[ [$params:grindParam,*] ]?`: the separated array inside the optional brackets.
fn opt_params(stx: &Syntax) -> lean_types::Option<lean_types::init::prelude::TSepArray> {
    use lean_obj::Value;
    if crate::runtime::stx_is_none(stx) {
        lean_types::Option::none()
    } else {
        lean_types::Option::some(lean_types::init::prelude::TSepArray::from_obj(
            args(&arg(stx, 1)).into_obj(),
        ))
    }
}

fn grind_syntax(stx: &Syntax, with_arrow: bool) -> GrindSyntax {
    let (arrow, seq) = if with_arrow {
        let a = arg(stx, 4);
        if crate::runtime::stx_is_none(&a) {
            (None, lean_types::Option::none())
        } else {
            (
                Some(arg(&a, 0)),
                lean_types::Option::some(TSyntax::from_obj(arg(&a, 1).into_obj())),
            )
        }
    } else {
        (None, lean_types::Option::none())
    };
    GrindSyntax {
        tk: arg(stx, 0),
        config: arg(stx, 1),
        only: opt(&arg(stx, GRIND_ONLY_POS)),
        params: opt_params(&arg(stx, GRIND_PARAMS_POS)),
        arrow,
        seq,
    }
}

/// `mkNullNode #[a, b]`.
fn null_node2(a: Syntax, b: Syntax) -> Syntax {
    lean_calls::init::prelude::mk_null_node(LArray::from_vec(vec![a, b]))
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
        lean_calls::lean::elab::tactic::grind::config::elab_grind_config_interactive(
            t, config, init, true,
        )
    } else {
        lean_calls::lean::elab::tactic::grind::config::elab_grind_config(
            t,
            config,
            default_config(),
            true,
        )
    }
}

/// `evalGrind`: `grind config only? [params,*]? (=> seq)?`.
pub fn eval_grind(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    lean_calls::lean::elab::tactic::grind::main::tactic_record_extra_mod_use(
        t,
        INIT_GRIND_TACTICS.get().clone(),
        false,
    )?;
    if &kind(&stx) != GRIND.get()
        || !crate::runtime::stx_is_of_kind(&arg(&stx, 1), K_OPT_CONFIG.get())
    {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let s = grind_syntax(&stx, true);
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
    )
}

/// `evalLia`: `lia config [params,*]?`, `grind` with the `lia` configuration and lemma set.
pub fn eval_lia(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    if &kind(&stx) != K_LIA.get()
        || !crate::runtime::stx_is_of_kind(&arg(&stx, 1), K_OPT_CONFIG.get())
    {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let params = opt_params(&arg(&stx, 2));
    let config = lean_calls::lean::elab::tactic::grind::config::elab_cutsat_config(
        t,
        arg(&stx, 1),
        lean_types::init::grind::config::CutsatConfig::from_obj(default_cutsat_config().into_obj()),
        true,
    )?;
    let extensions =
        lean_calls::lean::meta::tactic::grind::main::get_lia_extensions(t.inner_mut().inner_mut())?;
    eval_grind_core(
        t,
        &stx,
        config,
        &lean_types::Option::none(),
        &params,
        lean_types::Option::none(),
        lean_types::Option::some(extensions),
        lean_types::Option::none(),
    )
}

/// `({} : CutsatConfig)`, as its `Config`.
fn default_cutsat_config() -> lean_types::init::grind::config::Config {
    use lean_types::init::grind::config::ConfigApi;
    let d = default_config();
    default_noop_config()
        .with_lia(true)
        .with_splits(d.splits().clone())
        .with_ematch(d.ematch().clone())
        .with_gen_local(Nat::small(0))
}

/// `evalOrder`: `grind_order config`.
pub fn eval_order(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::init::grind::config::ConfigApi;
    if &kind(&stx) != K_GRIND_ORDER.get()
        || !crate::runtime::stx_is_of_kind(&arg(&stx, 1), K_OPT_CONFIG.get())
    {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let init = default_noop_config()
        .with_order(true)
        .with_splits(default_config().splits().clone());
    let config = lean_calls::lean::elab::tactic::grind::config::elab_order_config(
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
    )
}

/// `evalLinarith`: `grind_linarith config`.
pub fn eval_linarith(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::init::grind::config::ConfigApi;
    if &kind(&stx) != K_GRIND_LINARITH.get()
        || !crate::runtime::stx_is_of_kind(&arg(&stx, 1), K_OPT_CONFIG.get())
    {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let init = default_noop_config()
        .with_linarith(true)
        .with_splits(default_config().splits().clone());
    let config = lean_calls::lean::elab::tactic::grind::config::elab_linarith_config(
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
    )
}

/// `evalGrobner`: `grobner config [params,*]?`; with parameters, E-matching runs on them alone.
pub fn eval_grobner(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::init::grind::config::ConfigApi;
    use lean_types::lean::meta::tactic::grind::extension::ExtensionStateApi;
    if &kind(&stx) != K_GROBNER.get()
        || !crate::runtime::stx_is_of_kind(&arg(&stx, 1), K_OPT_CONFIG.get())
    {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let params = opt_params(&arg(&stx, 2));
    let noop = default_noop_config().with_ring(true);
    if params.get().is_some() {
        // `init := { ematch := ({} : Grind.Config).ematch, genLocal := 0 }`
        let init = noop
            .with_ematch(default_config().ematch().clone())
            .with_gen_local(Nat::small(0));
        let config = lean_calls::lean::elab::tactic::grind::config::elab_grobner_config(
            t,
            arg(&stx, 1),
            lean_types::init::grind::config::GrobnerConfig::from_obj(init.into_obj()),
            true,
        )?;
        let ext = lean_calls::lean::meta::tactic::grind::main::get_default_extension_state(
            t.inner_mut().inner_mut(),
        )?;
        let ext = ext.with_ematch(lean_calls::lean::meta::tactic::grind::theorems::mk_empty());
        eval_grind_core(
            t,
            &stx,
            config,
            &lean_types::Option::none(),
            &params,
            lean_types::Option::none(),
            lean_types::Option::some(LArray::from_vec(vec![ext])),
            lean_types::Option::none(),
        )
    } else {
        let config = lean_calls::lean::elab::tactic::grind::config::elab_grobner_config(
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
        )
    }
}

slean_sym::name! {
    CAT_TACTIC = "tactic",
}

/// `evalCutsat`: the deprecated `cutsat config`, which warns, suggests `lia config` and runs it.
pub fn eval_cutsat(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    let config = arg(&stx, 1);
    if &kind(&stx) != K_CUTSAT.get() || !crate::runtime::stx_is_of_kind(&config, K_OPT_CONFIG.get())
    {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    lean_calls::lean::elab::tactic::grind::main::tactic_log_warning(
        t,
        slean_core::m!("`cutsat` has been deprecated, use `lia` instead"),
    )?;
    // `(tactic| lia $config:optConfig)`
    let q = crate::quote::Quote::new(t.inner().inner().inner().ctx());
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
    lean_calls::lean::meta::tactic::try_this::add_suggestion(
        t.inner_mut().inner_mut().inner_mut(),
        stx.clone(),
        s,
        lean_types::Option::none(),
        lean_obj::LString::new("Try this:"),
        lean_types::Option::none(),
        4,
        lean_calls::lean::message::NIL.get().clone(),
    )?;
    let config = lean_calls::lean::elab::tactic::grind::config::elab_cutsat_config(
        t,
        config,
        lean_types::init::grind::config::CutsatConfig::from_obj(default_cutsat_config().into_obj()),
        true,
    )?;
    let extensions =
        lean_calls::lean::meta::tactic::grind::main::get_lia_extensions(t.inner_mut().inner_mut())?;
    eval_grind_core(
        t,
        &stx,
        config,
        &lean_types::Option::none(),
        &lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::some(extensions),
        lean_types::Option::none(),
    )
}

/// `evalSym`: `sym config only? [params,*]? => seq`, the `grind` script in `sym` mode on a
/// goal the protected metavariable context restores when it fails.
pub fn eval_sym(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_obj::Value;
    use slean_tactic::runtime::TacticOps;
    lean_calls::lean::elab::tactic::grind::main::tactic_record_extra_mod_use(
        t,
        INIT_GRIND_TACTICS.get().clone(),
        false,
    )?;
    let config_stx = arg(&stx, 1);
    let seq = arg(&stx, 5);
    if &kind(&stx) != K_SYM.get()
        || !crate::runtime::stx_is_of_kind(&config_stx, K_OPT_CONFIG.get())
    {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let (tk, arrow) = (arg(&stx, 0), arg(&stx, 4));
    let config = elab_grind_config_prime(t, config_stx, true)?;
    let only = !crate::runtime::stx_is_none(&arg(&stx, GRIND_ONLY_POS));
    let params: Vec<Syntax> = match opt_params(&arg(&stx, GRIND_PARAMS_POS)).get() {
        Some(a) => LArray::<Syntax>::from_obj(a.clone().into_obj())
            .iter()
            .step_by(2)
            .cloned()
            .collect(),
        None => Vec::new(),
    };
    let ps = LArray::from_vec(params).into_obj();
    let mvar_id = lean_calls::lean::elab::tactic::basic::get_main_goal(t)?;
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
            lean_types::Option::none(),
        )?;
        let k = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TacticFamily>(
            1,
            move |t, mut args| {
                let mvar_id2 = MVarId::from_obj(args.remove(0));
                sym_protected(
                    t,
                    mvar_id2,
                    params.clone(),
                    tk.clone(),
                    arrow.clone(),
                    seq.clone(),
                )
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
    let params2 = params.clone();
    let k = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::GrindTacticFamily>(
        0,
        move |gt, _| {
            let info = null_node2(tk.clone(), arrow.clone());
            let seq = seq.clone();
            let r = crate::basic::with_tactic_info_context(gt, &info, move |gt| {
                crate::basic::eval_grind_tactic(gt, seq)
            })
            .and_then(|()| {
                let goal = crate::runtime::get(gt).goals().iter().next().cloned();
                let goal_q = lean_types::Option::from_option(goal);
                let params = params2.clone();
                crate::basic::lift_grind_m(gt, move |g| {
                    lean_calls::lean::meta::tactic::grind::main::mk_result(g, &params, goal_q)
                })
            });
            r.map(|res| res.into_obj()).map_err(|e| e.into_obj())
        },
    );
    let r: lean_types::Prod<
        lean_types::lean::meta::tactic::grind::main::Result,
        lean_types::lean::elab::tactic::grind::basic::State,
    > = lean_calls::lean::elab::tactic::grind::basic::run_at_goal(
        t,
        mvar_id2,
        params,
        k.into_obj(),
        true,
    )?;
    let result = r.fst().clone();
    if lean_calls::lean::meta::tactic::grind::main::has_failed(&result) {
        let msg = lean_calls::lean::meta::tactic::grind::main::to_message_data(
            t.inner_mut().inner_mut(),
            result,
        )?;
        return slean_tactic::meta::tactic::util::throw_error(
            t.inner_mut().inner_mut(),
            slean_core::m!("`sym` failed\n", msg),
        );
    }
    Ok(())
}

slean_sym::name! {
    K_GRIND_TRACE = "Lean.Parser.Tactic.grindTrace",
}

/// `[$ps,*]` inside a quotation: `[`, the elements separated by `mkAtom ","` atoms, `]`.
fn quote_params(q: &crate::quote::Quote, ps: &LArray<TSyntax>) -> Syntax {
    let mut elems = Vec::new();
    for (i, p) in ps.iter().enumerate() {
        if i > 0 {
            elems.push(lean_calls::init::prelude::mk_atom(lean_obj::LString::new(
                ",",
            )));
        }
        elems.push(Syntax::from_obj(p.clone().into_obj()));
    }
    q.node(
        K_NULL.get(),
        vec![q.atom("["), q.node(K_NULL.get(), elems), q.atom("]")],
    )
}

/// `(tactic| grind $cfg:optConfig only? [$ps,*]? (=> $seq)?)`.
fn quote_grind(
    q: &crate::quote::Quote,
    cfg: &Syntax,
    only: bool,
    ps: Option<&LArray<TSyntax>>,
    seq: Option<Syntax>,
) -> TSyntax {
    let only = if only {
        q.node(K_NULL.get(), vec![q.atom("only")])
    } else {
        q.node(K_NULL.get(), vec![])
    };
    let ps = match ps {
        Some(ps) => quote_params(q, ps),
        None => q.node(K_NULL.get(), vec![]),
    };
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

/// `evalGrindTraceCore stx trace verbose useSorry`: `grind?` run with tracing, then the `grind`
/// calls that replay it (`grind only [...]` and the `grind => ...` script).
pub fn eval_grind_trace_core(
    t: &mut TacticM<'_>,
    stx: Syntax,
    trace: bool,
    verbose: bool,
    use_sorry: bool,
) -> Res<LArray<TSyntax>> {
    use lean_obj::Value;
    use lean_types::init::grind::config::ConfigApi;
    slean_tactic::elab::tactic::basic::with_main_context(t, move |t| {
        let config_stx = arg(&stx, 1);
        if &kind(&stx) != K_GRIND_TRACE.get()
            || !crate::runtime::stx_is_of_kind(&config_stx, K_OPT_CONFIG.get())
        {
            return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        }
        let config = lean_calls::lean::elab::tactic::grind::config::elab_grind_config(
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
        let only = !crate::runtime::stx_is_none(&arg(&stx, GRIND_ONLY_POS));
        let param_stxs: Vec<TSyntax> = match opt_params(&arg(&stx, GRIND_PARAMS_POS)).get() {
            Some(a) => LArray::<Syntax>::from_obj(a.clone().into_obj())
                .iter()
                .step_by(2)
                .map(|s| TSyntax::from_obj(s.clone().into_obj()))
                .collect(),
            None => Vec::new(),
        };
        let param_stxs = LArray::from_vec(param_stxs);
        let term_param_stxs = crate::param::get_preserved_params(t.inner_mut(), &param_stxs)?;
        let mvar_id = lean_calls::lean::elab::tactic::basic::get_main_goal(t)?;
        let params = lean_calls::lean::elab::tactic::grind::main::mk_grind_params(
            t.inner_mut(),
            config.clone(),
            only,
            &param_stxs.into_obj(),
            mvar_id.clone(),
            lean_types::Option::none(),
        )?;
        let k = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TacticFamily>(
            1,
            move |t, mut args| {
                let mvar_id2 = MVarId::from_obj(args.remove(0));
                grind_trace_protected(
                    t,
                    mvar_id2,
                    params.clone(),
                    config_stx.clone(),
                    term_param_stxs.clone(),
                )
                .map(|tacs| tacs.into_obj())
                .map_err(|e| e.into_obj())
            },
        );
        let tacs = lean_calls::lean::elab::tactic::grind::main::tactic_with_protected_mctx(
            t,
            config,
            mvar_id,
            k.into_obj(),
        )?;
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
) -> Res<LArray<TSyntax>> {
    use lean_obj::Value;
    let params2 = params.clone();
    let k = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::GrindTacticFamily>(
        0,
        move |gt, _| {
            grind_trace_script(gt, &params2, &config_stx, &term_param_stxs)
                .map(|r| r.into_obj())
                .map_err(|e| e.into_obj())
        },
    );
    let r: lean_types::Prod<LArray<TSyntax>, lean_types::lean::elab::tactic::grind::basic::State> =
        lean_calls::lean::elab::tactic::grind::basic::run_at_goal(
            t,
            mvar_id2,
            params,
            k.into_obj(),
            false,
        )?;
    Ok(r.fst().clone())
}

/// The `grind?` script: each goal finished with the replay check, and the suggested calls.
fn grind_trace_script(
    gt: &mut lean_types::monad::GrindTacticM<'_>,
    params: &lean_types::lean::meta::tactic::grind::main::Params,
    config_stx: &Syntax,
    term_param_stxs: &LArray<TSyntax>,
) -> Res<LArray<TSyntax>> {
    use lean_obj::Value;
    use lean_types::lean::meta::tactic::grind::types::ActionResultView;
    // `Grind.Action.checkTactic (warnOnly := true) >> (← Grind.Action.mkFinish)`
    let fin = match lean_calls::lean::meta::tactic::grind::finish::mk_finish(
        lean_calls::lean::meta::tactic::grind::finish::MAX_ITERATIONS_DEFAULT
            .get()
            .clone(),
    ) {
        Ok(a) => a,
        Err(err) => {
            let msg = lean_calls::init::system::io_error::to_string(err);
            let r = crate::runtime::core_ctx(gt).r#ref().clone();
            return Err(<lean_types::lean::exception::Exception as lean_types::lean::exception::ExceptionApi>::error(
                r,
                lean_calls::lean::message::string_to_message_data(msg),
            ));
        }
    };
    let check = crate::builtin_tactic::action(|g, goal, kna, kp| {
        lean_calls::lean::meta::tactic::grind::action::check_tactic(g, true, goal, &kna, kp)
    });
    let finish = crate::builtin_tactic::action(move |g, goal, kna, kp| {
        lean_calls::lean::meta::tactic::grind::action::and_then(
            g,
            check.clone().into_obj(),
            fin.clone(),
            goal,
            kna,
            kp,
        )
    });
    let goals: Vec<lean_types::lean::meta::tactic::grind::types::Goal> =
        crate::basic::get_goals(gt)?.iter().cloned().collect();
    if goals.is_empty() {
        // The goal was closed during initialization.
        let cfg2 = Syntax::from_obj(
            filter_suggestions_and_locals_from_grind_config(TSyntax::from_obj(
                config_stx.clone().into_obj(),
            ))
            .into_obj(),
        );
        let q = crate::quote::Quote::new(crate::runtime::core_ctx(gt));
        let tac = if term_param_stxs.len() == 0 {
            quote_grind(&q, &cfg2, true, None, None)
        } else {
            quote_grind(&q, &cfg2, true, Some(term_param_stxs), None)
        };
        return Ok(LArray::from_vec(vec![tac]));
    }
    let params = params.clone();
    let config_stx = config_stx.clone();
    let term_param_stxs = term_param_stxs.clone();
    crate::basic::lift_grind_m(gt, move |g| {
        let mut seqs: Vec<lean_types::List<TSyntax>> = Vec::new();
        for goal in goals {
            let r = lean_calls::lean::meta::tactic::grind::action::run(
                g,
                goal,
                finish.clone().into_obj(),
            )?;
            match r.view() {
                ActionResultView::Closed { seq } => seqs.push(seq.clone()),
                ActionResultView::Stuck { gs } => {
                    let Some(goal) = gs.iter().next().cloned() else {
                        return slean_tactic::meta::tactic::util::throw_error(
                            g.inner_mut().inner_mut().inner_mut(),
                            slean_core::m!("`grind?` failed, but resulting goal is not available"),
                        );
                    };
                    let result = lean_calls::lean::meta::tactic::grind::main::mk_result(
                        g,
                        &params,
                        lean_types::Option::some(goal),
                    )?;
                    let meta = g.inner_mut().inner_mut().inner_mut();
                    let msg =
                        lean_calls::lean::meta::tactic::grind::main::to_message_data(meta, result)?;
                    return slean_tactic::meta::tactic::util::throw_error(
                        meta,
                        slean_core::m!("`grind?` failed\n", msg),
                    );
                }
                _ => unreachable!("an ActionResult"),
            }
        }
        let core = g.inner_mut().inner_mut().inner_mut().inner_mut();
        let seq = if seqs.len() == 1 {
            seqs.remove(0)
        } else {
            let mut nexts = Vec::new();
            for s in seqs {
                nexts.push(lean_calls::lean::meta::tactic::grind::action::mk_grind_next(core, s)?);
            }
            lean_types::List::from_vec(nexts)
        };
        let cfg2 = filter_suggestions_and_locals_from_grind_config(TSyntax::from_obj(
            config_stx.clone().into_obj(),
        ));
        let tacs = lean_calls::lean::meta::tactic::grind::collect_params::mk_grind_only_tactics(
            core,
            cfg2.clone(),
            seq.clone(),
            &term_param_stxs,
        )?;
        let seq = Syntax::from_obj(
            lean_calls::lean::meta::tactic::grind::action::mk_grind_seq(seq).into_obj(),
        );
        let q = crate::quote::Quote::new(core.ctx());
        let cfg2 = Syntax::from_obj(cfg2.into_obj());
        let tac = if term_param_stxs.len() == 0 {
            quote_grind(&q, &cfg2, false, None, Some(seq))
        } else {
            quote_grind(&q, &cfg2, false, Some(&term_param_stxs), Some(seq))
        };
        Ok(tacs.push(tac))
    })
}

/// `evalGrindTrace`: `grind?`, with its suggestions.
pub fn eval_grind_trace(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    let tacs = eval_grind_trace_core(t, stx.clone(), true, true, true)?;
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
        lean_calls::lean::meta::tactic::try_this::add_suggestion(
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
            4,
            lean_calls::lean::message::NIL.get().clone(),
        )
        .map(drop)
    } else {
        let ss: Vec<Suggestion> = tacs.iter().cloned().map(mk).collect();
        lean_calls::lean::meta::tactic::try_this::add_suggestions(
            core,
            stx,
            LArray::from_vec(ss),
            lean_types::Option::none(),
            lean_obj::LString::new("Try these:"),
            &lean_types::Option::none(),
            lean_types::Option::none(),
            4,
            lean_calls::lean::message::NIL.get().clone(),
        )
        .map(drop)
    }
}
