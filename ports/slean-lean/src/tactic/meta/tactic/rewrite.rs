//! `Lean.Meta.Tactic.Rewrite` (`Lean/Meta/Tactic/Rewrite.lean`): `MVarId.rewrite`, the core of
//! `rw`, which abstracts the occurrences of an equation's left-hand side and builds the `congrArg`
//! proof of the rewritten expression. The native engine answers it in one question
//! (`slean_meta_arena::rewrite`, spec 027 FR21); the goal's own steps and Meta's errors are here.

use crate::core::rt::message::{indent_d, indent_expr};
use crate::m;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::apply::{append_parent_tag, postprocess_app_mvars};
use crate::tactic::meta::tactic::util::{check_not_assigned, throw_error, throw_tactic_ex};
use crate::tactic::names;
use lean_obj::LeanStatic;
use lean_types::List;
use lean_types::init::meta::defs::{Config as RewriteConfig, ConfigApi as RewriteConfigApi};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, MVarId};
use lean_types::lean::meta::tactic::rewrite::{RewriteResult, RewriteResultApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static NAME_REWRITE: LeanStatic<Name> = LeanStatic::new();
static NAME_CONGR_ARG: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ_MPR: LeanStatic<Name> = LeanStatic::new();
static NAME_DECIDABLE: LeanStatic<Name> = LeanStatic::new();
static OPT_SKIP_ASSIGNED_INSTANCES: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_REWRITE.set(names::simple("rewrite"));
    NAME_CONGR_ARG.set(names::simple("congrArg"));
    NAME_EQ_MPR.set(dotted(&["Eq", "mpr"]));
    NAME_DECIDABLE.set(names::simple("Decidable"));
    OPT_SKIP_ASSIGNED_INSTANCES.set(dotted(&["tactic", "skipAssignedInstances"]));
}

/// The `MetaM` context with the rewrite configuration's `transparency` and `offsetCnstrs`
/// (`withConfig (fun oldConfig => { config, oldConfig with })`).
fn rewrite_ctx(m: &MetaM<'_>, config: &RewriteConfig) -> lean_types::lean::meta::basic::Context {
    use lean_types::lean::meta::basic::{ConfigApi, ConfigWithKeyApi, ContextApi};
    let ctx = m.ctx();
    let cfg = ctx
        .keyed_config()
        .config()
        .clone()
        .with_transparency(config.transparency())
        .with_offset_cnstrs(config.offset_cnstrs());
    ctx.clone()
        .with_keyed_config(crate::meta::basic_state::exports::config_to_config_with_key(cfg))
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a metavariable"),
    }
}

/// `mvarId.rewrite e heq symm config`: `e` rewritten by the equation (or `↔`) `heq`, right to
/// left when `symm`; the goal itself is not assigned. The native engine answers it in one question
/// (spec 027 FR21); a question it declines is `rewrite`'s failure, naming why.
pub fn rewrite(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    e: Expr,
    heq: Expr,
    symm: bool,
    config: &RewriteConfig,
) -> MetaResult<RewriteResult> {
    // spec 036 FR4: v4.37's `MVarId.rewrite` checks its motive with `checkMotive?` first; it is held
    // there, so Rust callers reach its compiled original.
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_REWRITE.get())?;
        match crate::meta::arena::rewrite(m, &heq, &e, symm, config)? {
            Ok(r) => finish_native(m, mvar_id, config, heq, r),
            Err(why) => throw_declined(m, mvar_id, why),
        }
    })
}

/// A rewrite the native engine declines (none is known: spec 027 FR21, DIFFERENCES.md):
/// `rewrite`'s failure, naming why.
fn throw_declined<T>(m: &mut MetaM<'_>, mvar_id: &MVarId, why: String) -> MetaResult<T> {
    let msg = m!("the native rewrite declined: ", why);
    throw_tactic_ex(m, NAME_REWRITE.get(), mvar_id, Some(&msg))
}

/// `MVarId.rewrite`'s end after a native rewrite ([`crate::meta::arena::Rewritten`]) by
/// the rule `heq` in the goal `mvar_id`'s context: Meta's error for a rewrite it fails, else the
/// binder name hints resolved, the instance arguments resolved (`postprocessAppMVars`) and the
/// new goals.
pub(crate) fn finish_native(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    config: &RewriteConfig,
    heq: Expr,
    r: crate::meta::arena::Rewritten,
) -> MetaResult<RewriteResult> {
    use crate::meta::arena::RewriteOutcome as O;
    let (e_new, eq_prf, hint) = match r.result {
        O::Done(e_new, eq_prf, hint) => (e_new, eq_prf, hint),
        O::NoInstance(lhs, e) => return throw_no_instance(m, mvar_id, config, &e, &lhs),
        O::NotEq(heq, ty) => return throw_not_eq(m, &heq, &ty),
        O::PatternMVar(lhs, ty) => return throw_pattern_mvar(m, &lhs, &ty),
        O::MotiveNotTypeCorrect(motive, why) => {
            return match motive_check_error(m, &motive, why)? {
                Some(msg) => throw_tactic_ex(m, NAME_REWRITE.get(), mvar_id, Some(&msg)),
                None => throw_declined(
                    m,
                    mvar_id,
                    "Meta's `check` accepts the motive the engine found not type correct".into(),
                ),
            };
        }
        O::MotiveDependent(motive, e, lhs) => {
            return throw_motive_dependent(m, mvar_id, &motive, &e, &lhs);
        }
    };
    let e_new = if hint {
        crate::meta::binder_name_hint::exports::resolve_binder_name_hint(m.inner_mut(), e_new)?
    } else {
        e_new
    };
    let skip = calls::options_get_bool(&calls::options(m), OPT_SKIP_ASSIGNED_INSTANCES.get(), true);
    postprocess_app_mvars(
        m,
        NAME_REWRITE.get(),
        mvar_id,
        &r.mvars,
        &r.binder_infos,
        !skip,
        false,
    )?;
    rewrite_result(m, mvar_id, &r.mvars, &r.binder_infos, heq, e_new, eq_prf)
}

/// `MVarId.rewrite`'s error for a rule `heq` whose type `heq_type` is not an equality.
fn throw_not_eq<T>(m: &mut MetaM<'_>, heq: &Expr, heq_type: &Expr) -> MetaResult<T> {
    let value_descr = if calls::is_prop(m, heq_type.clone())? {
        "a proof of"
    } else {
        "a value of type"
    };
    let msg = m!(
        "Invalid rewrite argument: Expected an equality or iff proof or definition name, but",
        crate::data::vocab::message_inline::inline_expr(heq.clone()),
        "is ",
        value_descr,
        indent_expr(heq_type)
    );
    throw_error(m, msg)
}

/// `MVarId.rewrite`'s error for a pattern `lhs` headed by a metavariable, in the equality
/// `heq_type`.
fn throw_pattern_mvar<T>(m: &mut MetaM<'_>, lhs: &Expr, heq_type: &Expr) -> MetaResult<T> {
    let msg = m!(
        "Invalid rewrite argument: The pattern to be substituted is a metavariable (`",
        lhs.clone(),
        "`) in this equality",
        indent_expr(heq_type)
    );
    throw_error(m, msg)
}

/// `MVarId.rewrite`'s `try check motive catch ex => ..`: the message of its error when Meta's
/// `check` rejects `motive`, for the reason `why` where the engine has said it.
fn motive_check_error(
    m: &mut MetaM<'_>,
    motive: &Expr,
    why: Option<crate::meta::arena::InferFailed>,
) -> MetaResult<Option<lean_types::lean::message::MessageData>> {
    lean_obj::except::try_catch(
        m,
        |m| match why {
            Some(f) => crate::meta::arena::throw_infer_failed(m, f),
            None => crate::meta::check::exports::check(m, motive.clone(), TransparencyMode::All)
                .map(|_| None),
        },
        |_, ex| {
            Ok(Some(m!(
                "motive is not type correct:",
                indent_d(crate::core::rt::message::of_expr(motive)),
                "\nError: ",
                calls::exception_to_message_data(&ex),
                "\n\nExplanation: The rewrite tactic rewrites an expression 'e' using an equality 'a = b' by the following process. First, it looks for all 'a' in 'e'. Second, it tries to abstract these occurrences of 'a' to create a function 'm := fun _a => ...', called the *motive*, with the property that 'm a' is definitionally equal to 'e'. Third, we observe that '",
                calls::of_const_name(NAME_CONGR_ARG.get()),
                "' implies that 'm a = m b', which can be used with lemmas such as '",
                calls::of_const_name(NAME_EQ_MPR.get()),
                "' to change the goal. However, if 'e' depends on specific properties of 'a', then the motive 'm' might not typecheck.\n\nPossible solutions: use rewrite's 'occs' configuration option to limit which occurrences are rewritten, or use 'simp' or 'conv' mode, which have strategies for certain kinds of dependencies (these tactics can handle proofs and '",
                calls::of_const_name(NAME_DECIDABLE.get()),
                "' instances whose types depend on the rewritten term, and 'simp' can apply user-defined '@[congr]' theorems as well)."
            )))
        },
    )
}

/// `MVarId.rewrite`'s error for a dependent `motive`: the type of the target `e` depends on the
/// pattern `lhs`.
fn throw_motive_dependent<T>(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    motive: &Expr,
    e: &Expr,
    lhs: &Expr,
) -> MetaResult<T> {
    let note = crate::data::vocab::message::message_note(m!(
        "The rewrite tactic cannot substitute terms on which the type of the target expression depends. The type of the expression",
        indent_expr(e),
        "\ndepends on the value",
        indent_expr(lhs)
    ));
    let msg = calls::message_append(
        m!(
            "Motive is dependent:",
            indent_d(crate::core::rt::message::of_expr(motive))
        ),
        note,
    );
    throw_tactic_ex(m, NAME_REWRITE.get(), mvar_id, Some(&msg))
}

fn throw_no_instance<T>(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    config: &RewriteConfig,
    e: &Expr,
    lhs: &Expr,
) -> MetaResult<T> {
    // v4.33-v4.35 expose the difference under the ambient configuration (spec 036).
    let p = {
        let ctx = rewrite_ctx(m, config);
        m.with_ctx(&ctx, |m| {
            crate::meta::check::exports::add_pp_explicit_to_expose_diff(m, e.clone(), lhs.clone())
        })
    }?;
    let (tgt, pat) = (p.fst().clone(), p.snd().clone());
    let msg = m!(
        "Did not find an occurrence of the pattern",
        indent_expr(&pat),
        "\nin the target expression",
        indent_expr(&tgt)
    );
    throw_tactic_ex(m, NAME_REWRITE.get(), mvar_id, Some(&msg))
}

/// `MVarId.rewrite`'s result: the rule's metavariables left unassigned (tagged after the goal),
/// then the other metavariables of the rule's proof `heq`.
fn rewrite_result(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    new_mvars: &[Expr],
    binder_infos: &[BinderInfo],
    heq: Expr,
    e_new: Expr,
    eq_prf: Expr,
) -> MetaResult<RewriteResult> {
    let mut new_mvar_ids = Vec::new();
    for x in new_mvars {
        let g = mvar_id_of(x);
        if m.get_expr_mvar_assignment(&g).is_none() {
            new_mvar_ids.push(g);
        }
    }
    append_parent_tag(m, mvar_id, new_mvars, binder_infos)?;
    let other = calls::get_mvars_no_delayed(m, heq)?;
    let other: Vec<MVarId> = other
        .into_iter()
        .filter(|g| !new_mvar_ids.contains(g))
        .collect();
    new_mvar_ids.extend(other);
    Ok(RewriteResult::mk(
        e_new,
        eq_prf,
        List::from_vec(new_mvar_ids),
    ))
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.MVarId.rewrite", boxed)]
    pub fn rewrite(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        e: Expr,
        heq: Expr,
        symm: bool,
        config: RewriteConfig,
    ) -> MetaResult<RewriteResult> {
        crate::tactic::init_ports();
        super::rewrite(m, &mvar_id, e, heq, symm, &config)
    }
}
