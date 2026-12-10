//! `Lean.Elab.Tactic.SimpTrace` (`Lean/Elab/Tactic/SimpTrace.lean`): `simp?`, `simp_all?` and
//! `dsimp?`, which run the simp call and suggest the equivalent `simp only [...]`.
//!
//! Ported: `filterSuggestionsAndLocalsFromSimpConfig`, `mkSimpCallStx` and `dsimpLocation'`.
//! The three tactic elaborators build their syntax with quotations and stay compiled.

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
use slean_meta::imports::MetaResult;
use slean_tactic::runtime::TacticResult;
use slean_tactic::syntax;

slean_sym::name! {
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
                            let id = lean_calls::init::prelude::erase_macro_scopes(
                                &syntax::get_id(&ident),
                            );
                            !slean_tactic::calls::name_beq(&id, SUGGESTIONS.get())
                                && !slean_tactic::calls::name_beq(&id, LOCALS.get())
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
    let new_null_node = lean_calls::init::syntax::set_args(null_node, LArray::from_vec(filtered));
    let raw = lean_calls::init::syntax::set_arg(cfg.raw().clone(), &Nat::small(0), new_null_node);
    TSyntax::from_obj(lean_obj::Value::into_obj(raw))
}

/// `mkSimpCallStx stx usedSimps`: the `simp only [...]` call for `simp?`'s suggestion.
pub fn mk_simp_call_stx(
    m: &mut MetaM<'_>,
    stx: &Syntax,
    used_simps: &UsedSimps,
) -> MetaResult<TSyntax> {
    let stx = lean_calls::init::meta::defs::unset_trailing(stx.clone());
    lean_calls::lean::elab::tactic::simp::mk_simp_only(m, stx, used_simps)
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
            slean_tactic::elab::tactic::basic::with_main_context(t, |t| {
                let fvar_ids = slean_tactic::elab::tactic::elab_term::get_fvar_ids(t, &hyps)?;
                dsimp_location_prime_go(t, ctx, simprocs, &fvar_ids, simplify_target)
            })
        }
        _ => slean_tactic::elab::tactic::basic::with_main_context(t, |t| {
            let g = slean_tactic::elab::tactic::basic::get_main_goal(t)?;
            let fvar_ids: Vec<FVarId> =
                lean_calls::lean::meta::tactic::util::get_nondep_prop_hyps(meta(t), g)?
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
    let mvar_id = slean_tactic::elab::tactic::basic::get_main_goal(t)?;
    let r = lean_calls::lean::meta::tactic::simp::main::dsimp_goal(
        meta(t),
        mvar_id,
        ctx.clone(),
        simprocs.clone(),
        simplify_target,
        LArray::from_vec(fvar_ids_to_simp.to_vec()),
        lean_calls::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
            .get()
            .clone(),
    )?;
    match r.fst().get() {
        None => slean_tactic::elab::tactic::basic::replace_main_goal(t, &List::nil())?,
        Some(g) => slean_tactic::elab::tactic::basic::replace_main_goal(
            t,
            &List::from_vec(vec![g.clone()]),
        )?,
    }
    Ok(r.snd().clone())
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn filter_suggestions_and_locals_from_simp_config(
        _m: &mut MetaM<'_>,
        cfg: TSyntax,
    ) -> MetaResult<TSyntax> {
        crate::init_ports();
        Ok(super::filter_suggestions_and_locals_from_simp_config(&cfg))
    }

    pub fn mk_simp_call_stx(
        m: &mut MetaM<'_>,
        stx: Syntax,
        used_simps: &UsedSimps,
    ) -> MetaResult<TSyntax> {
        crate::init_ports();
        super::mk_simp_call_stx(m, &stx, used_simps)
    }

    pub fn dsimp_location_prime(
        t: &mut TacticM<'_>,
        ctx: SimpContext,
        simprocs: LArray<Simprocs>,
        loc: Location,
    ) -> TacticResult<Stats> {
        crate::init_ports();
        super::dsimp_location_prime(t, &ctx, &simprocs, &loc)
    }

    pub fn dsimp_location_prime_go(
        t: &mut TacticM<'_>,
        ctx: SimpContext,
        simprocs: LArray<Simprocs>,
        fvar_ids_to_simp: LArray<FVarId>,
        simplify_target: bool,
    ) -> TacticResult<Stats> {
        crate::init_ports();
        let v: Vec<FVarId> = fvar_ids_to_simp.iter().cloned().collect();
        super::dsimp_location_prime_go(t, &ctx, &simprocs, &v, simplify_target)
    }
}
