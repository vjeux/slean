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
