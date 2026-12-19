//! `Lean.Elab.Tactic.SimpTrace` (`Lean/Elab/Tactic/SimpTrace.lean`): `simp?`, `simp_all?` and
//! `dsimp?`, which run the simp call and suggest the equivalent `simp only [...]`.
//!
//! Ported: `filterSuggestionsAndLocalsFromSimpConfig`, `mkSimpCallStx` and `dsimpLocation'`.
//! The three tactic elaborators build their syntax with quotations and stay compiled.

use crate::meta::imports::MetaResult;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::init::prelude::{Syntax, TSyntax, TSyntaxApi};
use lean_types::lean::elab::tactic::location::{Location, LocationView};
use lean_types::lean::expr::FVarId;
use lean_types::lean::meta::tactic::simp::types::{
    Context as SimpContext, Simprocs, Stats, UsedSimps,
};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

crate::name! {
    SIMP_TRACE = "Lean.Parser.Tactic.simpTrace",
    SIMP_TRACE_ARGS_REST = "Lean.Parser.Tactic.simpTraceArgsRest",
    SIMP_ALL_TRACE = "Lean.Parser.Tactic.simpAllTrace",
    SIMP_ALL_TRACE_ARGS_REST = "Lean.Parser.Tactic.simpAllTraceArgsRest",
    DSIMP_TRACE = "Lean.Parser.Tactic.dsimpTrace",
    DSIMP_TRACE_ARGS_REST = "Lean.Parser.Tactic.dsimpTraceArgsRest",
    OPT_CONFIG = "Lean.Parser.Tactic.optConfig",
    SIMP_ARGS = "Lean.Parser.Tactic.simpArgs",
    DSIMP_ARGS = "Lean.Parser.Tactic.dsimpArgs",
    SIMP = "Lean.Parser.Tactic.simp",
    SIMP_AUTO_UNFOLD = "Lean.Parser.Tactic.simpAutoUnfold",
    SIMP_ALL = "Lean.Parser.Tactic.simpAll",
    SIMP_ALL_AUTO_UNFOLD = "Lean.Parser.Tactic.simpAllAutoUnfold",
    DSIMP = "Lean.Parser.Tactic.dsimp",
    DSIMP_AUTO_UNFOLD = "Lean.Parser.Tactic.dsimpAutoUnfold",
    SIMP_LEMMA = "Lean.Parser.Tactic.simpLemma",
    TACTIC = "tactic",
    CONFIG_ITEM = "Lean.Parser.Tactic.configItem",
    POS_CONFIG_ITEM = "Lean.Parser.Tactic.posConfigItem",
    SUGGESTIONS = "suggestions",
    LOCALS = "locals",
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `stx[i]?`.
fn arg_q(stx: &Syntax, i: usize) -> Option<Syntax> {
    if i < syntax::num_args(stx) {
        Some(syntax::arg(stx, i))
    } else {
        None
    }
}

/// `filterSuggestionsAndLocalsFromSimpConfig cfg`: the configuration without its `+suggestions`
/// and `+locals` items.
pub fn filter_suggestions_and_locals_from_simp_config(cfg: &TSyntax) -> TSyntax {
    // The config has one argument: a null node of configItem nodes.
    let null_node = syntax::arg(cfg.raw(), 0);
    let config_items = syntax::args(&null_node);
    let filtered: Vec<Syntax> = config_items
        .iter()
        .filter(
            |item| match (arg_q(item, 0), syntax::is_of_kind(item, CONFIG_ITEM.get())) {
                (Some(pos_config_item), true) => {
                    match (
                        arg_q(&pos_config_item, 1),
                        syntax::is_of_kind(&pos_config_item, POS_CONFIG_ITEM.get()),
                    ) {
                        (Some(ident), true) => {
                            let id = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                                &syntax::get_id(&ident),
                            );
                            !crate::tactic::calls::name_beq(&id, SUGGESTIONS.get())
                                && !crate::tactic::calls::name_beq(&id, LOCALS.get())
                        }
                        _ => true,
                    }
                }
                _ => true,
            },
        )
        .cloned()
        .collect();
    // The config rebuilt from the kept items.
    let new_null_node =
        slean_init::core_data::init::syntax::syntax_set_args(null_node, LArray::from_vec(filtered));
    let raw = slean_init::core_data::init::syntax::syntax_set_arg(
        cfg.raw().clone(),
        &Nat::small(0),
        new_null_node,
    );
    TSyntax::from_obj(lean_obj::Value::into_obj(raw))
}

/// `mkSimpCallStx stx usedSimps`: the `simp only [...]` call for `simp?`'s suggestion.
pub fn mk_simp_call_stx(
    m: &mut MetaM<'_>,
    stx: &Syntax,
    used_simps: &UsedSimps,
) -> MetaResult<TSyntax> {
    let stx = slean_init::core_data::init::meta::defs::syntax_unset_trailing(stx.clone());
    crate::tactic::elab::tactic::simp::exports::mk_simp_only(m, stx, used_simps)
        .map(|s| TSyntax::from_obj(lean_obj::Value::into_obj(s)))
}

/// `dsimpLocation' ctx simprocs loc`: `dsimp?` at `loc`, returning the statistics.
pub fn dsimp_location_prime(
    t: &mut TacticM<'_>,
    ctx: &SimpContext,
    simprocs: &LArray<Simprocs>,
    loc: &Location,
) -> TacticResult<Stats> {
    match loc.view() {
        LocationView::Targets { hypotheses, r#type } => {
            let hyps: Vec<Syntax> = hypotheses.iter().cloned().collect();
            let simplify_target = r#type;
            crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
                let fvar_ids = crate::tactic::elab::tactic::elab_term::get_fvar_ids(t, &hyps)?;
                dsimp_location_prime_go(t, ctx, simprocs, &fvar_ids, simplify_target)
            })
        }
        _ => crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
            let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
            let fvar_ids: Vec<FVarId> =
                crate::tactic::meta::tactic::util::exports::get_nondep_prop_hyps(meta(t), g)?
                    .iter()
                    .cloned()
                    .collect();
            dsimp_location_prime_go(t, ctx, simprocs, &fvar_ids, true)
        }),
    }
}

/// `dsimpLocation'.go fvarIdsToSimp simplifyTarget`.
fn dsimp_location_prime_go(
    t: &mut TacticM<'_>,
    ctx: &SimpContext,
    simprocs: &LArray<Simprocs>,
    fvar_ids_to_simp: &[FVarId],
    simplify_target: bool,
) -> TacticResult<Stats> {
    let mvar_id = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    let r = crate::simp::main::exports::dsimp_goal(
        meta(t),
        mvar_id,
        ctx.clone(),
        simprocs.clone(),
        simplify_target,
        LArray::from_vec(fvar_ids_to_simp.to_vec()),
        crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
            .get()
            .clone(),
    )?;
    match r.fst().get() {
        None => crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::nil())?,
        Some(g) => crate::tactic::elab::tactic::basic::replace_main_goal(
            t,
            &List::from_vec(vec![g.clone()]),
        )?,
    }
    Ok(r.snd().clone())
}

lean_obj::import! {
    /// `getSimpTheorems` as a closure (`mkSimpContext`'s default `simpTheorems` argument).
    pub(crate) pap fn get_simp_theorems_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_getSimpTheorems___boxed" / 3;
}

/// An optional piece of a quotation pattern: `none` for an empty node, the node's argument
/// otherwise (`None` outside when the node has another shape, the pattern failing).
fn opt1(stx: &Syntax) -> Option<Option<Syntax>> {
    if syntax::is_none(stx) {
        Some(None)
    } else if slean_init::core_data::init::prelude::syntax_matches_null(stx.clone(), &Nat::small(1))
    {
        Some(Some(syntax::arg(stx, 0)))
    } else {
        None
    }
}

/// `$[[$args,*]]?` of a wrapped argument list (`simpArgs`/`dsimpArgs` node `[`, args, `]`):
/// the arguments with their separators.
fn wrapped_args(
    stx: &Syntax,
    kind: &lean_types::init::prelude::Name,
) -> Option<Option<LArray<Syntax>>> {
    if syntax::is_none(stx) {
        Some(None)
    } else if slean_init::core_data::init::prelude::syntax_matches_null(stx.clone(), &Nat::small(1))
    {
        let a = syntax::arg(stx, 0);
        if !syntax::is_of_kind(&a, kind) {
            return None;
        }
        Some(Some(syntax::args(&syntax::arg(&a, 1))))
    } else {
        None
    }
}

/// `TSepArray.getElems`: the elements without their separators.
fn get_elems(sep_args: &LArray<Syntax>) -> Vec<Syntax> {
    sep_args.iter().step_by(2).cloned().collect()
}

/// The pieces common to `simp?`, `simp_all?` and `dsimp?`.
struct TraceStx {
    tk: Syntax,
    bang: Option<Syntax>,
    cfg: Syntax,
    discharger: Option<Syntax>,
    only: Option<Syntax>,
    args: Option<LArray<Syntax>>,
    loc: Option<Syntax>,
}

/// `$(x)?` in a quotation: an empty or one-element null node.
fn opt_node(i: &lean_types::init::prelude::SourceInfo, x: &Option<Syntax>) -> Syntax {
    crate::tactic_meta::quote::null_node(i, x.iter().cloned().collect())
}

/// `$[only%$o]?`: the `only` atom at the user's token.
fn only_node(i: &lean_types::init::prelude::SourceInfo, only: &Option<Syntax>) -> Syntax {
    use crate::tactic_meta::quote::{atom, info, null_node};
    null_node(i, only.iter().map(|tok| atom(&info(tok), "only")).collect())
}

/// `[$argsArray,*]` inline: `[`, the arguments separated by `mkAtom ","`, `]`.
pub(crate) fn args_node(i: &lean_types::init::prelude::SourceInfo, args: &[Syntax]) -> Syntax {
    use crate::tactic_meta::quote::{atom, null_node};
    let sep = slean_init::core_data::init::meta::defs::mk_sep_array(
        &LArray::from_vec(args.to_vec()),
        lean_types::init::prelude::Syntax::atom(
            lean_types::init::prelude::SourceInfo::none(),
            lean_obj::LString::new(","),
        ),
    );
    null_node(
        i,
        vec![
            atom(i, "["),
            null_node(i, sep.iter().cloned().collect()),
            atom(i, "]"),
        ],
    )
}

/// The arguments with the library suggestions, under `+suggestions`: each suggested name's
/// global interpretations as `simpLemma`s.
pub(crate) fn args_with_suggestions(
    t: &mut TacticM<'_>,
    config: &lean_types::lean::elab::tactic::simp::SimpConfigWithOptions,
    caller: &str,
    args: &Option<LArray<Syntax>>,
) -> TacticResult<Vec<Syntax>> {
    use crate::core::rt::core_m::CoreOps;
    use crate::tactic_meta::quote::{info, node, null_node};
    use lean_types::init::meta_types::SimpConfigApi;
    use lean_types::lean::elab::tactic::simp::SimpConfigWithOptionsApi;
    use lean_types::lean::library_suggestions::basic::{
        Config as LsConfig, ConfigApi as _, SuggestionApi as _,
    };
    let mut args_array: Vec<Syntax> = match args {
        Some(a) => get_elems(a),
        None => Vec::new(),
    };
    if config.config().suggestions() {
        let max = match config.config().max_suggestions().get() {
            Some(n) => n.clone(),
            None => Nat::small(100),
        };
        let filter = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(
            1,
            |_, _| Ok(lean_obj::Obj::boxed(1)),
        );
        let ls_config = LsConfig::mk(
            max,
            lean_types::Option::some(lean_obj::LString::new(caller)),
            lean_obj::Value::into_obj(filter),
            lean_types::Option::none(),
        );
        let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
        let suggestions = crate::server::library_suggestions::basic::select(meta(t), g, ls_config)?;
        for sugg in suggestions.iter() {
            let ident = slean_init::core_data::init::meta::defs::mk_ident(sugg.name().clone());
            let candidates = crate::env::resolve_name::direct::resolve_global_const(
                meta(t),
                ident.raw(),
                &mut crate::core::rt::monad_env::default_add,
            )?;
            for candidate in candidates.iter() {
                let i = info(&meta(t).inner().ref_());
                let id = slean_init::core_data::init::meta::defs::mk_c_ident_from(
                    ident.raw(),
                    candidate.clone(),
                    true,
                );
                args_array.push(node(
                    &i,
                    SIMP_LEMMA.get(),
                    vec![
                        null_node(&i, vec![]),
                        null_node(&i, vec![]),
                        id.raw().clone(),
                    ],
                ));
            }
        }
    }
    Ok(args_array)
}

/// `evalSimpTrace stx`: `simp?`.
pub fn eval_simp_trace(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let stx = stx.clone();
    crate::tactic::elab::tactic::basic::with_main_context(t, move |t| {
        with_simp_diagnostics(t, move |t| eval_simp_trace_body(t, &stx))
    })
}

fn match_simp_trace(stx: &Syntax) -> Option<TraceStx> {
    if !syntax::is_of_kind(stx, SIMP_TRACE.get()) {
        return None;
    }
    let tk = syntax::arg(stx, 0);
    let bang = opt1(&syntax::arg(stx, 1))?;
    let rest = syntax::arg(stx, 2);
    if !syntax::is_of_kind(&rest, SIMP_TRACE_ARGS_REST.get()) {
        return None;
    }
    let cfg = syntax::arg(&rest, 0);
    if !syntax::is_of_kind(&cfg, OPT_CONFIG.get()) {
        return None;
    }
    let discharger = opt1(&syntax::arg(&rest, 1))?;
    let only = opt1(&syntax::arg(&rest, 2))?;
    let args = wrapped_args(&syntax::arg(&rest, 3), SIMP_ARGS.get())?;
    let loc = opt1(&syntax::arg(&rest, 4))?;
    Some(TraceStx {
        tk,
        bang,
        cfg,
        discharger,
        only,
        args,
        loc,
    })
}

fn eval_simp_trace_body(
    t: &mut TacticM<'_>,
    stx: &Syntax,
) -> TacticResult<lean_types::lean::meta::tactic::simp::types::Diagnostics> {
    use crate::core::rt::core_m::CoreOps;
    use crate::tactic_meta::quote::{atom, info, node};
    use lean_types::lean::elab::tactic::simp::MkSimpContextResultApi;
    use lean_types::lean::meta::tactic::simp::types::StatsApi;
    let Some(s) = match_simp_trace(stx) else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let config = crate::tactic::elab::tactic::simp::exports::elab_simp_config(
        t,
        s.cfg.clone(),
        lean_types::lean::elab::tactic::simp::SimpKind::from_repr(0),
    )?;
    let args_array = args_with_suggestions(t, &config, "simp", &s.args)?;
    let mk = |t: &mut TacticM<'_>, cfg: &Syntax| {
        let i = info(&meta(t).inner().ref_());
        let (kind, tok) = if s.bang.is_some() {
            (SIMP_AUTO_UNFOLD.get(), "simp!")
        } else {
            (SIMP.get(), "simp")
        };
        node(
            &i,
            kind,
            vec![
                atom(&info(&s.tk), tok),
                cfg.clone(),
                opt_node(&i, &s.discharger),
                only_node(&i, &s.only),
                args_node(&i, &args_array),
                opt_node(&i, &s.loc),
            ],
        )
    };
    let stx_for_execution = mk(t, &s.cfg);
    let filtered_cfg = filter_suggestions_and_locals_from_simp_config(&TSyntax::from_obj(
        lean_obj::Value::into_obj(s.cfg.clone()),
    ));
    let stx_for_suggestion = mk(t, filtered_cfg.raw());
    let r = crate::tactic::elab::tactic::simp::exports::mk_simp_context(
        t,
        &stx_for_execution,
        false,
        lean_types::lean::elab::tactic::simp::SimpKind::from_repr(0),
        false,
        lean_obj::Value::into_obj(get_simp_theorems_pap()),
    )?;
    let ctx = if s.bang.is_some() {
        crate::simp::types::exports::context_set_auto_unfold(r.ctx().clone())
    } else {
        r.ctx().clone()
    };
    let simprocs = r.simprocs().clone();
    let loc = match &s.loc {
        Some(l) => crate::tactic::elab::tactic::location::exports::expand_location(l),
        None => Location::targets(LArray::new(), true),
    };
    let stats = discharge_wrapper_with(t, r.discharge_wrapper(), move |t, discharge| {
        crate::tactic::elab::tactic::simp::exports::simp_location(t, ctx, simprocs, discharge, loc)
    })?;
    let stx = mk_simp_call_stx(meta(t), &stx_for_suggestion, stats.used_theorems())?;
    add_suggestion_at(t, &s.tk, &stx)?;
    Ok(stats.diag().clone())
}

/// `addSuggestion tk stx (origSpan? := ← getRef)`.
fn add_suggestion_at(t: &mut TacticM<'_>, tk: &Syntax, stx: &TSyntax) -> TacticResult<()> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    let orig_span = lean_types::Option::some(meta(t).inner().ref_());
    let s = Suggestion::mk(
        SuggestionText::tsyntax(TACTIC.get().clone(), stx.clone()),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    );
    crate::tactic_meta::meta::tactic::try_this::add_suggestion(
        meta(t).inner_mut(),
        tk,
        s,
        orig_span,
        &lean_obj::LString::new("Try this:"),
        lean_types::Option::none(),
        lean_types::lean::meta::hint::DiffGranularity::None,
        crate::lean_globals::lean::message::NIL.get().clone(),
    )
}

/// `evalSimpAllTrace stx`: `simp_all?`.
pub fn eval_simp_all_trace(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let stx = stx.clone();
    crate::tactic::elab::tactic::basic::with_main_context(t, move |t| {
        with_simp_diagnostics(t, move |t| eval_simp_all_trace_body(t, &stx))
    })
}

fn eval_simp_all_trace_body(
    t: &mut TacticM<'_>,
    stx: &Syntax,
) -> TacticResult<lean_types::lean::meta::tactic::simp::types::Diagnostics> {
    use crate::core::rt::core_m::CoreOps;
    use crate::tactic_meta::quote::{atom, info, node};
    use lean_types::lean::elab::tactic::simp::MkSimpContextResultApi;
    use lean_types::lean::meta::tactic::simp::types::StatsApi;
    // `(tactic| simp_all?%$tk $[!%$bang]? $cfg:optConfig $(discharger)? $[only%$o]? $[[$args,*]]?)`
    let matched = (|| {
        if !syntax::is_of_kind(stx, SIMP_ALL_TRACE.get()) {
            return None;
        }
        let tk = syntax::arg(stx, 0);
        let bang = opt1(&syntax::arg(stx, 1))?;
        let rest = syntax::arg(stx, 2);
        if !syntax::is_of_kind(&rest, SIMP_ALL_TRACE_ARGS_REST.get()) {
            return None;
        }
        let cfg = syntax::arg(&rest, 0);
        if !syntax::is_of_kind(&cfg, OPT_CONFIG.get()) {
            return None;
        }
        let discharger = opt1(&syntax::arg(&rest, 1))?;
        let only = opt1(&syntax::arg(&rest, 2))?;
        let args = wrapped_args(&syntax::arg(&rest, 3), DSIMP_ARGS.get())?;
        Some(TraceStx {
            tk,
            bang,
            cfg,
            discharger,
            only,
            args,
            loc: None,
        })
    })();
    let Some(s) = matched else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    // `SimpKind.simpAll` = 1.
    let config = crate::tactic::elab::tactic::simp::exports::elab_simp_config(
        t,
        s.cfg.clone(),
        lean_types::lean::elab::tactic::simp::SimpKind::from_repr(1),
    )?;
    let args_array = args_with_suggestions(t, &config, "simp_all", &s.args)?;
    let mk = |t: &mut TacticM<'_>, cfg: &Syntax| {
        let i = info(&meta(t).inner().ref_());
        let (kind, tok) = if s.bang.is_some() {
            (SIMP_ALL_AUTO_UNFOLD.get(), "simp_all!")
        } else {
            (SIMP_ALL.get(), "simp_all")
        };
        let args = if args_array.is_empty() {
            crate::tactic_meta::quote::null_node(&i, vec![])
        } else {
            args_node(&i, &args_array)
        };
        node(
            &i,
            kind,
            vec![
                atom(&info(&s.tk), tok),
                cfg.clone(),
                opt_node(&i, &s.discharger),
                only_node(&i, &s.only),
                args,
            ],
        )
    };
    let stx_for_execution = mk(t, &s.cfg);
    let filtered_cfg = filter_suggestions_and_locals_from_simp_config(&TSyntax::from_obj(
        lean_obj::Value::into_obj(s.cfg.clone()),
    ));
    let stx_for_suggestion = mk(t, filtered_cfg.raw());
    let r = crate::tactic::elab::tactic::simp::exports::mk_simp_context(
        t,
        &stx_for_execution,
        true,
        lean_types::lean::elab::tactic::simp::SimpKind::from_repr(1),
        true,
        lean_obj::Value::into_obj(get_simp_theorems_pap()),
    )?;
    let ctx = if s.bang.is_some() {
        crate::simp::types::exports::context_set_auto_unfold(r.ctx().clone())
    } else {
        r.ctx().clone()
    };
    let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    let empty = crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
        .get()
        .clone();
    let (result, stats) =
        crate::simp::simp_all::simp_all(meta(t), g, ctx, r.simprocs().clone(), &empty)?;
    match result {
        None => crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::nil())?,
        Some(g) => {
            crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::from_vec(vec![g]))?
        }
    }
    let stx = mk_simp_call_stx(meta(t), &stx_for_suggestion, stats.used_theorems())?;
    add_suggestion_at(t, &s.tk, &stx)?;
    Ok(stats.diag().clone())
}

/// `evalDSimpTrace stx`: `dsimp?`.
pub fn eval_dsimp_trace(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let stx = stx.clone();
    crate::tactic::elab::tactic::basic::with_main_context(t, move |t| {
        with_simp_diagnostics(t, move |t| eval_dsimp_trace_body(t, &stx))
    })
}

fn eval_dsimp_trace_body(
    t: &mut TacticM<'_>,
    stx: &Syntax,
) -> TacticResult<lean_types::lean::meta::tactic::simp::types::Diagnostics> {
    use crate::core::rt::core_m::CoreOps;
    use crate::tactic_meta::quote::{atom, info, node};
    use lean_types::lean::elab::tactic::simp::MkSimpContextResultApi;
    use lean_types::lean::meta::tactic::simp::types::StatsApi;
    // `(tactic| dsimp?%$tk $[!%$bang]? $cfg:optConfig $[only%$o]? $[[$args,*]]? $(loc)?)`
    let matched = (|| {
        if !syntax::is_of_kind(stx, DSIMP_TRACE.get()) {
            return None;
        }
        let tk = syntax::arg(stx, 0);
        let bang = opt1(&syntax::arg(stx, 1))?;
        let rest = syntax::arg(stx, 2);
        if !syntax::is_of_kind(&rest, DSIMP_TRACE_ARGS_REST.get()) {
            return None;
        }
        let cfg = syntax::arg(&rest, 0);
        if !syntax::is_of_kind(&cfg, OPT_CONFIG.get()) {
            return None;
        }
        let only = opt1(&syntax::arg(&rest, 1))?;
        let args = wrapped_args(&syntax::arg(&rest, 2), DSIMP_ARGS.get())?;
        let loc = opt1(&syntax::arg(&rest, 3))?;
        Some(TraceStx {
            tk,
            bang,
            cfg,
            discharger: None,
            only,
            args,
            loc,
        })
    })();
    let Some(s) = matched else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let i = info(&meta(t).inner().ref_());
    let (kind, tok) = if s.bang.is_some() {
        (DSIMP_AUTO_UNFOLD.get(), "dsimp!")
    } else {
        (DSIMP.get(), "dsimp")
    };
    let args = match &s.args {
        Some(a) => crate::tactic_meta::quote::null_node(
            &i,
            vec![
                atom(&i, "["),
                crate::tactic_meta::quote::null_node(&i, a.iter().cloned().collect()),
                atom(&i, "]"),
            ],
        ),
        None => crate::tactic_meta::quote::null_node(&i, vec![]),
    };
    let stx = node(
        &i,
        kind,
        vec![
            atom(&info(&s.tk), tok),
            s.cfg.clone(),
            crate::tactic_meta::quote::null_node(&i, vec![]),
            only_node(&i, &s.only),
            args,
            opt_node(&i, &s.loc),
        ],
    );
    let r = crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
        crate::tactic::elab::tactic::simp::exports::mk_simp_context(
            t,
            &stx,
            false,
            lean_types::lean::elab::tactic::simp::SimpKind::from_repr(2),
            false,
            lean_obj::Value::into_obj(get_simp_theorems_pap()),
        )
    })?;
    let ctx = if s.bang.is_some() {
        crate::simp::types::exports::context_set_auto_unfold(r.ctx().clone())
    } else {
        r.ctx().clone()
    };
    let loc = match &s.loc {
        Some(l) => crate::tactic::elab::tactic::location::exports::expand_location(l),
        None => Location::targets(LArray::new(), true),
    };
    let stats = dsimp_location_prime(t, &ctx, r.simprocs(), &loc)?;
    let stx = mk_simp_call_stx(meta(t), &stx, stats.used_theorems())?;
    add_suggestion_at(t, &s.tk, &stx)?;
    Ok(stats.diag().clone())
}

/// `Simp.DischargeWrapper.with w x` with a Rust `x`.
pub(crate) fn discharge_wrapper_with(
    t: &mut TacticM<'_>,
    w: &lean_types::lean::elab::tactic::simp::DischargeWrapper,
    x: impl FnOnce(&mut TacticM<'_>, lean_types::Option<lean_obj::Obj>) -> TacticResult<Stats> + 'static,
) -> TacticResult<Stats> {
    use lean_obj::Value;
    let x = std::cell::RefCell::new(Some(x));
    let k = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::TacticFamily>(
        1,
        move |t, args| {
            let x = x.borrow_mut().take().expect("run once");
            let d = lean_types::Option::<lean_obj::Obj>::from_obj(args[0].clone());
            x(t, d).map(|s| s.into_obj()).map_err(|e| e.into_obj())
        },
    );
    ::lean_obj::retype_result(
        crate::tactic::elab::tactic::simp::exports::discharge_wrapper_with(t, w, k.into_obj()),
    )
}

/// `withSimpDiagnostics x` with a Rust `x`.
fn with_simp_diagnostics(
    t: &mut TacticM<'_>,
    x: impl FnOnce(
        &mut TacticM<'_>,
    ) -> TacticResult<lean_types::lean::meta::tactic::simp::types::Diagnostics>
    + 'static,
) -> TacticResult<()> {
    use lean_obj::Value;
    let x = std::cell::RefCell::new(Some(x));
    let k = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::TacticFamily>(
        0,
        move |t, _| {
            let x = x.borrow_mut().take().expect("run once");
            x(t).map(|d| d.into_obj()).map_err(|e| e.into_obj())
        },
    );
    crate::tactic::elab::tactic::simp::exports::with_simp_diagnostics(t, k.into_obj()).map(drop)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.simpTrace",
        decl = "Lean.Elab.Tactic.evalSimpTrace",
        lean_src = "Lean/Elab/Tactic/SimpTrace.lean:25",
        range = "25:28-40:31",
        selection = "25:32-25:45"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalSimpTrace", boxed, types(ret = "()"))]
    pub fn eval_simp_trace(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<lean_obj::Obj> {
        crate::tactic_meta::init_ports();
        super::eval_simp_trace(t, &stx).map(|()| lean_obj::Obj::boxed(0))
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.simpAllTrace",
        decl = "Lean.Elab.Tactic.evalSimpAllTrace",
        lean_src = "Lean/Elab/Tactic/SimpTrace.lean:42",
        range = "42:31-58:31",
        selection = "42:35-42:51"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalSimpAllTrace", boxed, types(ret = "()"))]
    pub fn eval_simp_all_trace(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<lean_obj::Obj> {
        crate::tactic_meta::init_ports();
        super::eval_simp_all_trace(t, &stx).map(|()| lean_obj::Obj::boxed(0))
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.dsimpTrace",
        decl = "Lean.Elab.Tactic.evalDSimpTrace",
        lean_src = "Lean/Elab/Tactic/SimpTrace.lean:82",
        range = "82:29-95:31",
        selection = "82:33-82:47"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalDSimpTrace", boxed, types(ret = "()"))]
    pub fn eval_dsimp_trace(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<lean_obj::Obj> {
        crate::tactic_meta::init_ports();
        super::eval_dsimp_trace(t, &stx).map(|()| lean_obj::Obj::boxed(0))
    }

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.filterSuggestionsAndLocalsFromSimpConfig",
        boxed,
        red_arg(x0, void),
        red_arg_boxed
    )]
    pub fn filter_suggestions_and_locals_from_simp_config(
        _m: &mut MetaM<'_>,
        cfg: TSyntax,
    ) -> MetaResult<TSyntax> {
        crate::tactic_meta::init_ports();
        Ok(super::filter_suggestions_and_locals_from_simp_config(&cfg))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.mkSimpCallStx", boxed)]
    pub fn mk_simp_call_stx(
        m: &mut MetaM<'_>,
        stx: Syntax,
        used_simps: &UsedSimps,
    ) -> MetaResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::mk_simp_call_stx(m, &stx, used_simps)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.dsimpLocation'", boxed)]
    pub fn dsimp_location_prime(
        t: &mut TacticM<'_>,
        ctx: SimpContext,
        simprocs: LArray<Simprocs>,
        loc: Location,
    ) -> TacticResult<Stats> {
        crate::tactic_meta::init_ports();
        super::dsimp_location_prime(t, &ctx, &simprocs, &loc)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.SimpTrace.0.Lean.Elab.Tactic.dsimpLocation'.go", boxed, red_arg(x0, x1, x2, x3, x5 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    pub fn dsimp_location_prime_go(
        t: &mut TacticM<'_>,
        ctx: SimpContext,
        simprocs: LArray<Simprocs>,
        fvar_ids_to_simp: LArray<FVarId>,
        simplify_target: bool,
    ) -> TacticResult<Stats> {
        crate::tactic_meta::init_ports();
        let v: Vec<FVarId> = fvar_ids_to_simp.iter().cloned().collect();
        super::dsimp_location_prime_go(t, &ctx, &simprocs, &v, simplify_target)
    }
}
