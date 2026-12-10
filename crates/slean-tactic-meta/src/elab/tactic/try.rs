//! `Lean.Elab.Tactic.Try` (`Lean/Elab/Tactic/Try.lean`): the `try?` tactic, which runs a script of
//! candidate tactics and suggests those that work.
//!
//! Ported: the accessibility checks, `checkTactic`, the suggestion-list helpers (flattening,
//! filtering, deduplication, the subgoal analysis behind `<;>` chains, merging `simp`/`grind`
//! parameter lists), the handler lookup and the `evalAndSuggest` frontend's reporting. Stay
//! compiled: everything built from syntax quotations (the generated scripts and suggestion
//! syntax, `mkTrySuggestions`, `mkSeq`, the `evalSuggest*` handlers and their dispatcher), the
//! `TryTacticM` helpers generic in their result, and the initializers (the `try_tactic` attribute,
//! the suggestion-generator extension and attribute, the option).

use lean_obj::LArray;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax, TSyntax, TSyntaxApi};
use lean_types::init::r#try::{Config, ConfigApi};
use lean_types::lean::elab::term::term_elab_m::TacticSavedState;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::keyed_decls_attribute::AttributeEntry;
use lean_types::lean::meta::try_this::{
    Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
};
use lean_types::monad::{CoreM, MetaM, TacticM};
use lean_types::prelude::*;
use slean_core::rt::core_m::{CoreOps, CoreResult};
use slean_meta::basic::{LocalDeclExt, MetaOps};
use slean_meta::imports::MetaResult;
use slean_tactic::runtime::{TacticOps, TacticResult};
use slean_tactic::syntax;

use lean_calls::lean::elab::tactic::r#try as orig;

slean_sym::name! {
    TRY_RESULT = "Lean.Parser.Tactic.tryResult",
    TACTIC_SORRY = "Lean.Parser.Tactic.tacticSorry",
    TACTIC_DONE = "Lean.Parser.Tactic.done",
    TACTIC_SKIP = "Lean.Parser.Tactic.skip",
    POS_CONFIG_ITEM = "Lean.Parser.Tactic.posConfigItem",
    SUGGESTIONS = "suggestions",
    LOCALS = "locals",
    SIMP = "Lean.Parser.Tactic.simp",
    GRIND = "Lean.Parser.Tactic.grind",
    TACTIC = "tactic",
    TRY_Q = "try?",
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

fn tsyntax(stx: Syntax) -> TSyntax {
    TSyntax::from_obj(stx.into_obj())
}

fn raw(t: &TSyntax) -> &Syntax {
    t.raw()
}

/// `a == b` on `TSyntax`: `Syntax.structEq` of the raw syntax.
fn tsyntax_beq(a: &TSyntax, b: &TSyntax) -> bool {
    lean_calls::init::meta::defs::struct_eq(raw(a), raw(b))
}

fn contains(tacs: &[TSyntax], t: &TSyntax) -> bool {
    tacs.iter().any(|x| tsyntax_beq(x, t))
}

/// `isAccessible fvarId`: whether `fvarId`'s user name is accessible (no macro scopes, not
/// shadowed).
fn is_accessible(m: &mut MetaM<'_>, fvar_id: &FVarId) -> MetaResult<bool> {
    let local_decl = m.get_fvar_decl(fvar_id)?;
    let user_name = lean_calls::lean::local_context::user_name(&local_decl);
    if slean_tactic::calls::has_macro_scopes(&user_name) {
        return Ok(false);
    }
    // Shadowed?
    let lctx = m.lctx();
    let Some(local_decl2) =
        lean_calls::lean::local_context::find_from_user_name_q(&lctx, &user_name)
            .get()
            .cloned()
    else {
        return Ok(false);
    };
    Ok(local_decl2.fvar_id() == local_decl.fvar_id())
}

/// `isExprAccessible e`: whether every free variable of `e` is accessible (an
/// over-approximation: the variable may be implicit).
fn is_expr_accessible(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    use lean_types::lean::util::collect_f_vars::StateApi;
    let e = m.instantiate_mvars(e.clone());
    let s0 = lean_types::lean::util::collect_f_vars::State::from_obj(
        lean_calls::lean::util::collect_f_vars::INST_INHABITED_STATE
            .get()
            .clone()
            .into_obj(),
    );
    let s = lean_calls::lean::util::collect_f_vars::collect_f_vars(s0, e);
    for fvar_id in s.fvar_ids().iter() {
        if !is_accessible(m, fvar_id)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `checkTactic savedState tac`: `tac` run in `savedState`, to validate it before suggesting it;
/// the current state is restored after, in every case.
pub fn check_tactic(
    t: &mut TacticM<'_>,
    saved_state: &TacticSavedState,
    tac: &TSyntax,
) -> TacticResult<()> {
    let curr_state = t.save_state()?;
    t.restore(saved_state, false)?;
    let r = slean_tactic::elab::tactic::basic::eval_tactic(t, raw(tac).clone());
    t.restore(&curr_state, false)?;
    r
}

/// `getSuggestionOfTactic tac`: the suggestions `tac` represents (`try_suggestions` lists them).
fn get_suggestion_of_tactic(tac: &TSyntax) -> Vec<TSyntax> {
    if syntax::is_of_kind(raw(tac), TRY_RESULT.get()) {
        syntax::args(&syntax::arg(raw(tac), 1))
            .iter()
            .map(|s| tsyntax(s.clone()))
            .collect()
    } else {
        vec![tac.clone()]
    }
}

/// `appendSuggestion suggestions tac`.
fn append_suggestion(suggestions: &[TSyntax], tac: &TSyntax) -> Vec<TSyntax> {
    let mut r = suggestions.to_vec();
    r.extend(get_suggestion_of_tactic(tac));
    r
}

/// `filterSkipDone tacs`: without `skip` and `done`.
fn filter_skip_done(tacs: &[TSyntax]) -> Vec<TSyntax> {
    tacs.iter()
        .filter(|t| {
            !syntax::is_of_kind(raw(t), TACTIC_DONE.get())
                && !syntax::is_of_kind(raw(t), TACTIC_SKIP.get())
        })
        .cloned()
        .collect()
}

/// `isSorry tac`.
fn is_sorry(tac: &TSyntax) -> bool {
    syntax::is_of_kind(raw(tac), TACTIC_SORRY.get())
}

/// `filterSorry s`: without `sorry`.
fn filter_sorry(s: &[TSyntax]) -> Vec<TSyntax> {
    s.iter().filter(|t| !is_sorry(t)).cloned().collect()
}

/// `removeDuplicates s`, keeping the first occurrence of each.
fn remove_duplicates(s: &[TSyntax]) -> Vec<TSyntax> {
    let mut r: Vec<TSyntax> = Vec::new();
    for t in s {
        if !contains(&r, t) {
            r.push(t.clone());
        }
    }
    r
}

/// `getSuggestionsCore tac`.
fn get_suggestions_core(tac: &TSyntax) -> Vec<TSyntax> {
    let tacs = get_suggestion_of_tactic(tac);
    let tacs = filter_sorry(&tacs);
    remove_duplicates(&tacs)
}

/// `getTacsSolvedAll tacs2`: the tactics that solved every subgoal.
fn get_tacs_solved_all(tacs2: &[Vec<TSyntax>]) -> Vec<TSyntax> {
    let Some(first) = tacs2.first() else {
        return Vec::new();
    };
    let mut r = Vec::new();
    for tac2 in first {
        if tacs2[1..].iter().all(|ts| contains(ts, tac2)) {
            r.push(tac2.clone());
        }
    }
    r
}

/// `eraseTacs tacss tacs`: `tacss` without the tactics of `tacs`.
fn erase_tacs(tacss: &[Vec<TSyntax>], tacs: &[TSyntax]) -> Vec<Vec<TSyntax>> {
    tacss
        .iter()
        .map(|ts| ts.iter().filter(|t| !contains(tacs, t)).cloned().collect())
        .collect()
}

/// `getKindsSolvedAll tacss`: the tactic kinds that solved every subgoal.
fn get_kinds_solved_all(tacss: &[Vec<TSyntax>]) -> Vec<Name> {
    let Some(first) = tacss.first() else {
        return Vec::new();
    };
    let mut r = Vec::new();
    for tacs0 in first {
        let k = syntax::kind(raw(tacs0));
        if tacss[1..].iter().all(|tacs| {
            tacs.iter()
                .any(|tac| slean_tactic::calls::name_beq(&syntax::kind(raw(tac)), &k))
        }) {
            r.push(k);
        }
    }
    r
}

/// `stx[i]?`.
fn arg_q(stx: &Syntax, i: usize) -> Option<Syntax> {
    if i < syntax::num_args(stx) {
        Some(syntax::arg(stx, i))
    } else {
        None
    }
}

/// `configHasSuggestionsOrLocals config`: whether the configuration has `+suggestions` or
/// `+locals`.
fn config_has_suggestions_or_locals(config: &TSyntax) -> bool {
    // `optConfig`: (Tactic.optConfig [configItem1, configItem2, ...]); its argument is the null
    // node of the items.
    let Some(node) = arg_q(raw(config), 0) else {
        return false;
    };
    syntax::args(&node).iter().any(|config_item| {
        let Some(pos_config_item) = arg_q(config_item, 0) else {
            return false;
        };
        let Some(ident) = arg_q(&pos_config_item, 1) else {
            return false;
        };
        let id = lean_calls::init::prelude::erase_macro_scopes(&syntax::get_id(&ident));
        syntax::is_of_kind(&pos_config_item, POS_CONFIG_ITEM.get())
            && (slean_tactic::calls::name_beq(&id, SUGGESTIONS.get())
                || slean_tactic::calls::name_beq(&id, LOCALS.get()))
    })
}

/// `getEvalFns kind`: the `try?` handlers registered for `kind`.
fn get_eval_fns(c: &mut CoreM<'_>, kind: &Name) -> List<AttributeEntry<lean_obj::Obj>> {
    lean_calls::lean::keyed_decls_attribute::get_entries(
        orig::TRY_TACTIC_ELAB_ATTRIBUTE.get(),
        c.env(),
        kind,
    )
}

/// `mergeParams ps1 ps2`: `ps1`, then the elements of `ps2` not in it.
fn merge_params(ps1: &[Syntax], ps2: &[Syntax]) -> Vec<Syntax> {
    let mut r = ps1.to_vec();
    for p in ps2 {
        if !r
            .iter()
            .any(|x| lean_calls::init::meta::defs::struct_eq(x, p))
        {
            r.push(p.clone());
        }
    }
    r
}

/// `mergeSimp? tac1 tac2`: one `simp` with both parameter lists, when the calls differ only there.
fn merge_simp_q(tac1: &TSyntax, tac2: &TSyntax) -> Option<TSyntax> {
    use lean_calls::lean::elab::tactic::simp as s;
    let empty = LArray::new();
    if !tsyntax_beq(
        &s::set_simp_params(tac1.clone(), &empty),
        &s::set_simp_params(tac2.clone(), &empty),
    ) {
        return None;
    }
    let ps1: Vec<Syntax> = s::get_simp_params(tac1).iter().cloned().collect();
    let ps2: Vec<Syntax> = s::get_simp_params(tac2).iter().cloned().collect();
    Some(s::set_simp_params(
        tac1.clone(),
        &LArray::from_vec(merge_params(&ps1, &ps2)),
    ))
}

/// `mergeGrind? tac1 tac2`.
fn merge_grind_q(tac1: &TSyntax, tac2: &TSyntax) -> Option<TSyntax> {
    use lean_calls::lean::elab::tactic::grind::main as g;
    let empty = LArray::new();
    if !tsyntax_beq(
        &g::set_grind_params(tac1.clone(), &empty),
        &g::set_grind_params(tac2.clone(), &empty),
    ) {
        return None;
    }
    let ps1: Vec<Syntax> = g::get_grind_params(tac1).iter().cloned().collect();
    let ps2: Vec<Syntax> = g::get_grind_params(tac2).iter().cloned().collect();
    Some(g::set_grind_params(
        tac1.clone(),
        &LArray::from_vec(merge_params(&ps1, &ps2)),
    ))
}

/// `merge? tac1 tac2`.
fn merge_q(tac1: &TSyntax, tac2: &TSyntax) -> Option<TSyntax> {
    let k = syntax::kind(raw(tac1));
    if slean_tactic::calls::name_beq(&k, SIMP.get()) {
        merge_simp_q(tac1, tac2)
    } else if slean_tactic::calls::name_beq(&k, GRIND.get()) {
        merge_grind_q(tac1, tac2)
    } else {
        None
    }
}

/// `isOnlyAndNonOnly tacs2`: whether `tacs2`, all of one kind, mixes `simp only` with `simp`
/// (or `grind only` with `grind`), a suboptimal combination.
fn is_only_and_non_only(tacs2: &[TSyntax]) -> bool {
    use lean_calls::lean::elab::tactic::grind::main::is_grind_only;
    use lean_calls::lean::elab::tactic::simp::is_simp_only;
    let Some(first) = tacs2.first() else {
        return false;
    };
    let k = syntax::kind(raw(first));
    if !tacs2
        .iter()
        .all(|t| slean_tactic::calls::name_beq(&syntax::kind(raw(t)), &k))
    {
        return false;
    }
    if slean_tactic::calls::name_beq(&k, SIMP.get()) {
        tacs2.iter().any(|t| is_simp_only(t.clone()))
            && tacs2.iter().any(|t| !is_simp_only(t.clone()))
    } else if slean_tactic::calls::name_beq(&k, GRIND.get()) {
        tacs2.iter().any(|t| is_grind_only(t.clone()))
            && tacs2.iter().any(|t| !is_grind_only(t.clone()))
    } else {
        false
    }
}

/// `toSuggestion t`: the tactic as a suggestion (the `TSyntax` coercion).
fn to_suggestion(t: &TSyntax) -> Suggestion {
    Suggestion::mk(
        SuggestionText::tsyntax(TACTIC.get().clone(), t.clone()),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    )
}

/// `getSuggestions tac`.
fn get_suggestions(tac: &TSyntax) -> Vec<Suggestion> {
    get_suggestions_core(tac)
        .iter()
        .map(to_suggestion)
        .collect()
}

/// `throwEvalAndSuggestFailed config`.
fn throw_eval_and_suggest_failed<T>(t: &mut TacticM<'_>, config: &Config) -> TacticResult<T> {
    let goal = slean_tactic::elab::tactic::basic::get_main_goal(t)?;
    let msg = if config.missing() {
        "consider using `grind` manually"
    } else {
        "consider using `grind` manually, or `try? +missing` for partial proofs containing `sorry`"
    };
    slean_tactic::meta::tactic::util::throw_tactic_ex(
        meta(t),
        TRY_Q.get(),
        &goal,
        Some(&slean_core::rt::message::of_str(msg)),
    )
}

/// `addSuggestions tk s`: one suggestion, or a list, replacing the current reference.
fn add_suggestions(t: &mut TacticM<'_>, tk: &Syntax, s: &[Suggestion]) -> TacticResult<()> {
    use slean_core::rt::core_m::CoreOps as _;
    let orig_span = lean_types::Option::some(meta(t).inner().ref_());
    let none = lean_calls::lean::message::NIL.get().clone();
    let c = meta(t).inner_mut();
    if s.len() == 1 {
        crate::meta::tactic::try_this::add_suggestion(
            c,
            tk,
            s[0].clone(),
            orig_span,
            &lean_obj::LString::new("Try this:"),
            lean_types::Option::none(),
            lean_types::lean::meta::hint::DiffGranularity::None,
            none,
        )
    } else {
        crate::meta::tactic::try_this::add_suggestions(
            c,
            tk,
            &LArray::from_vec(s.to_vec()),
            orig_span,
            &lean_obj::LString::new("Try these:"),
            lean_types::Option::none(),
            lean_types::lean::meta::hint::DiffGranularity::None,
            none,
        )
    }
}

/// `evalAndSuggest tk tac originalMaxHeartbeats config`.
pub fn eval_and_suggest(
    t: &mut TacticM<'_>,
    tk: &Syntax,
    tac: &TSyntax,
    original_max_heartbeats: &lean_obj::Nat,
    config: &Config,
) -> TacticResult<()> {
    let s = orig::eval_and_collect_suggestions(
        t,
        tac.clone(),
        original_max_heartbeats.clone(),
        config.clone(),
    )?;
    let s: Vec<Suggestion> = s.iter().cloned().collect();
    add_suggestions(t, tk, &s)
}

/// `withUnlimitedHeartbeats x` at `TacticM`: `x` with `maxHeartbeats := 0`, counted from now
/// (`withCurrHeartbeats`).
fn with_unlimited_heartbeats<R>(
    t: &mut TacticM<'_>,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    use slean_tactic::runtime::TacticCtxOps;
    let ctx = meta(t).inner().ctx().clone();
    let cold = ctx
        .to_cold()
        .clone()
        .with_max_heartbeats(lean_obj::Nat::small(0));
    let ctx = slean_core::rt::core_m::copy_of(&ctx).with_to_cold(cold);
    t.with_core_ctx_tactic(&ctx, |t| {
        let hb = slean_core::rt::imports::get_num_heartbeats();
        let ctx = meta(t).inner().ctx().clone();
        let cold = ctx.to_cold().clone().with_init_heartbeats(hb);
        let ctx = slean_core::rt::core_m::copy_of(&ctx).with_to_cold(cold);
        t.with_core_ctx_tactic(&ctx, x)
    })
}

/// `getMaxHeartbeats`.
fn get_max_heartbeats(t: &mut TacticM<'_>) -> lean_obj::Nat {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    meta(t).inner().ctx().to_cold().max_heartbeats().clone()
}

/// `evalAndSuggestWithBy tk tac originalMaxHeartbeats config footer`: `evalAndSuggest` with each
/// tactic suggestion wrapped as `by tac`, for term mode.
fn eval_and_suggest_with_by(
    t: &mut TacticM<'_>,
    tk: &Syntax,
    tac: &TSyntax,
    original_max_heartbeats: &lean_obj::Nat,
    config: &Config,
    footer: lean_types::lean::message::MessageData,
) -> TacticResult<()> {
    let suggestions = orig::eval_and_collect_suggestions(
        t,
        tac.clone(),
        original_max_heartbeats.clone(),
        config.clone(),
    )?;
    let mut term_suggestions = Vec::new();
    for s in suggestions.iter() {
        term_suggestions.push(orig::wrap_suggestion_with_by(t, s.clone())?);
    }
    let orig_span = lean_types::Option::some(meta(t).inner().ref_());
    let c = meta(t).inner_mut();
    if term_suggestions.len() == 1 {
        crate::meta::tactic::try_this::add_suggestion(
            c,
            tk,
            term_suggestions[0].clone(),
            orig_span,
            &lean_obj::LString::new("Try this:"),
            lean_types::Option::none(),
            lean_types::lean::meta::hint::DiffGranularity::None,
            footer,
        )
    } else {
        crate::meta::tactic::try_this::add_suggestions(
            c,
            tk,
            &LArray::from_vec(term_suggestions),
            orig_span,
            &lean_obj::LString::new("Try these:"),
            lean_types::Option::none(),
            lean_types::lean::meta::hint::DiffGranularity::None,
            footer,
        )
    }
}

/// `elabTryCore tk config footer`: `try?` itself: collect what the goal mentions, build the
/// candidate script, run it and suggest what worked.
pub fn elab_try_core(
    t: &mut TacticM<'_>,
    tk: &Syntax,
    config: &Config,
    footer: lean_types::lean::message::MessageData,
) -> TacticResult<()> {
    slean_tactic::elab::tactic::basic::focus(t, |t| {
        slean_tactic::elab::tactic::basic::with_main_context(t, |t| {
            let original_max_heartbeats = get_max_heartbeats(t);
            with_unlimited_heartbeats(t, |t| {
                let goal = slean_tactic::elab::tactic::basic::get_main_goal(t)?;
                let info = crate::meta::tactic::r#try::collect::collect(meta(t), &goal, config)?;
                let stx = orig::mk_try_eval_suggest_stx_unsafe(meta(t), goal, info)?;
                if config.wrap_with_by() {
                    eval_and_suggest_with_by(t, tk, &stx, &original_max_heartbeats, config, footer)
                } else {
                    eval_and_suggest(t, tk, &stx, &original_max_heartbeats, config)
                }
            })
        })
    })
}

/// `collectTryCoreSuggestions config`: `elabTryCore`'s suggestions as tactic syntax, not reported.
pub fn collect_try_core_suggestions(
    t: &mut TacticM<'_>,
    config: &Config,
) -> TacticResult<Vec<TSyntax>> {
    slean_tactic::elab::tactic::basic::focus(t, |t| {
        slean_tactic::elab::tactic::basic::with_main_context(t, |t| {
            let original_max_heartbeats = get_max_heartbeats(t);
            with_unlimited_heartbeats(t, |t| {
                let goal = slean_tactic::elab::tactic::basic::get_main_goal(t)?;
                let info = crate::meta::tactic::r#try::collect::collect(meta(t), &goal, config)?;
                let stx = orig::mk_try_eval_suggest_stx_unsafe(meta(t), goal, info)?;
                let suggs = orig::eval_and_collect_suggestions(
                    t,
                    stx,
                    original_max_heartbeats,
                    config.clone(),
                )?;
                Ok(suggs
                    .iter()
                    .filter_map(|s| match s.suggestion().view() {
                        lean_types::lean::meta::try_this::SuggestionTextView::Tsyntax {
                            kind,
                            a1,
                        } if slean_tactic::calls::name_beq(kind, TACTIC.get()) => Some(a1.clone()),
                        _ => None,
                    })
                    .collect())
            })
        })
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;
    use lean_obj::Obj;

    fn vec(a: &LArray<TSyntax>) -> Vec<TSyntax> {
        a.iter().cloned().collect()
    }

    pub fn is_accessible(m: &mut MetaM<'_>, fvar_id: FVarId) -> MetaResult<bool> {
        crate::init_ports();
        super::is_accessible(m, &fvar_id)
    }

    pub fn is_expr_accessible(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        crate::init_ports();
        super::is_expr_accessible(m, &e)
    }

    pub fn check_tactic(
        t: &mut TacticM<'_>,
        saved_state: TacticSavedState,
        tac: TSyntax,
    ) -> TacticResult<Obj> {
        crate::init_ports();
        super::check_tactic(t, &saved_state, &tac).map(|()| Obj::boxed(0))
    }

    pub fn get_suggestion_of_tactic(tac: TSyntax) -> LArray<TSyntax> {
        crate::init_ports();
        LArray::from_vec(super::get_suggestion_of_tactic(&tac))
    }

    pub fn append_suggestion(suggestions: LArray<TSyntax>, tac: TSyntax) -> LArray<TSyntax> {
        crate::init_ports();
        LArray::from_vec(super::append_suggestion(&vec(&suggestions), &tac))
    }

    pub fn filter_skip_done(tacs: &LArray<TSyntax>) -> LArray<TSyntax> {
        crate::init_ports();
        LArray::from_vec(super::filter_skip_done(&vec(tacs)))
    }

    pub fn is_sorry(tac: TSyntax) -> bool {
        crate::init_ports();
        super::is_sorry(&tac)
    }

    pub fn filter_sorry(s: &LArray<TSyntax>) -> LArray<TSyntax> {
        crate::init_ports();
        LArray::from_vec(super::filter_sorry(&vec(s)))
    }

    pub fn remove_duplicates(s: LArray<TSyntax>) -> LArray<TSyntax> {
        crate::init_ports();
        LArray::from_vec(super::remove_duplicates(&vec(&s)))
    }

    pub fn get_suggestions_core(tac: TSyntax) -> LArray<TSyntax> {
        crate::init_ports();
        LArray::from_vec(super::get_suggestions_core(&tac))
    }

    pub fn get_tacs_solved_all(tacs2: LArray<LArray<TSyntax>>) -> LArray<TSyntax> {
        crate::init_ports();
        let v: Vec<Vec<TSyntax>> = tacs2.iter().map(vec).collect();
        LArray::from_vec(super::get_tacs_solved_all(&v))
    }

    pub fn erase_tacs(
        tacss: LArray<LArray<TSyntax>>,
        tacs: LArray<TSyntax>,
    ) -> LArray<LArray<TSyntax>> {
        crate::init_ports();
        let v: Vec<Vec<TSyntax>> = tacss.iter().map(vec).collect();
        LArray::from_vec(
            super::erase_tacs(&v, &vec(&tacs))
                .into_iter()
                .map(LArray::from_vec)
                .collect(),
        )
    }

    pub fn get_kinds_solved_all(tacss: LArray<LArray<TSyntax>>) -> LArray<Name> {
        crate::init_ports();
        let v: Vec<Vec<TSyntax>> = tacss.iter().map(vec).collect();
        LArray::from_vec(super::get_kinds_solved_all(&v))
    }

    pub fn config_has_suggestions_or_locals(config: TSyntax) -> bool {
        crate::init_ports();
        super::config_has_suggestions_or_locals(&config)
    }

    pub fn get_eval_fns(c: &mut CoreM<'_>, kind: &Name) -> CoreResult<List<AttributeEntry<Obj>>> {
        crate::init_ports();
        Ok(super::get_eval_fns(c, kind))
    }

    pub fn merge_params(ps1: LArray<Syntax>, ps2: &LArray<Syntax>) -> LArray<Syntax> {
        crate::init_ports();
        let a: Vec<Syntax> = ps1.iter().cloned().collect();
        let b: Vec<Syntax> = ps2.iter().cloned().collect();
        LArray::from_vec(super::merge_params(&a, &b))
    }

    pub fn merge_q(tac1: TSyntax, tac2: TSyntax) -> lean_types::Option<TSyntax> {
        crate::init_ports();
        lean_types::Option::from_option(super::merge_q(&tac1, &tac2))
    }

    pub fn is_only_and_non_only(tacs2: &LArray<TSyntax>) -> bool {
        crate::init_ports();
        super::is_only_and_non_only(&vec(tacs2))
    }

    pub fn get_suggestions(tac: TSyntax) -> LArray<Suggestion> {
        crate::init_ports();
        LArray::from_vec(super::get_suggestions(&tac))
    }

    pub fn throw_eval_and_suggest_failed(
        t: &mut TacticM<'_>,
        config: &Config,
    ) -> TacticResult<Obj> {
        crate::init_ports();
        super::throw_eval_and_suggest_failed(t, config)
    }

    pub fn add_suggestions(
        t: &mut TacticM<'_>,
        tk: Syntax,
        s: LArray<Suggestion>,
    ) -> TacticResult<Obj> {
        crate::init_ports();
        let v: Vec<Suggestion> = s.iter().cloned().collect();
        super::add_suggestions(t, &tk, &v).map(|()| Obj::boxed(0))
    }

    pub fn elab_try_core(
        t: &mut TacticM<'_>,
        tk: Syntax,
        config: Config,
        footer: lean_types::lean::message::MessageData,
    ) -> TacticResult<Obj> {
        crate::init_ports();
        super::elab_try_core(t, &tk, &config, footer).map(|()| Obj::boxed(0))
    }

    pub fn collect_try_core_suggestions(
        t: &mut TacticM<'_>,
        config: Config,
    ) -> TacticResult<LArray<TSyntax>> {
        crate::init_ports();
        super::collect_try_core_suggestions(t, &config).map(LArray::from_vec)
    }

    pub fn eval_and_suggest_with_by(
        t: &mut TacticM<'_>,
        tk: Syntax,
        tac: TSyntax,
        original_max_heartbeats: lean_obj::Nat,
        config: Config,
        footer: lean_types::lean::message::MessageData,
    ) -> TacticResult<Obj> {
        crate::init_ports();
        super::eval_and_suggest_with_by(t, &tk, &tac, &original_max_heartbeats, &config, footer)
            .map(|()| Obj::boxed(0))
    }

    pub fn eval_and_suggest(
        t: &mut TacticM<'_>,
        tk: Syntax,
        tac: TSyntax,
        original_max_heartbeats: lean_obj::Nat,
        config: Config,
    ) -> TacticResult<Obj> {
        crate::init_ports();
        super::eval_and_suggest(t, &tk, &tac, &original_max_heartbeats, &config)
            .map(|()| Obj::boxed(0))
    }
}
