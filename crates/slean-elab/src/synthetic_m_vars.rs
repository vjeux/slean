//! Port of Lean v4.36.0's `src/Lean/Elab/SyntheticMVars.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the drivers around `synthesizeSyntheticMVars` (which, with the synthesis loop's
//! mutual block, stays compiled for now).

use lean_calls::lean::elab::synthetic_m_vars::{
    run_tactic, synthesize_synthetic_m_vars, term_synthesize_using_default,
};
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::term::term_elab_m::SyntheticMVarKindView;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{List, ListApi, OptionApi};

type TermResult<T> = Result<T, Exception>;

use lean_types::lean::elab::synthetic_m_vars::PostponeBehavior;

const YES: u8 = PostponeBehavior::Yes as u8;
const NO: u8 = PostponeBehavior::No as u8;

/// `PostponeBehavior.ofBool b`.
pub fn postpone_behavior_of_bool(b: bool) -> PostponeBehavior {
    if b {
        PostponeBehavior::Yes
    } else {
        PostponeBehavior::No
    }
}

/// `synthesizeSyntheticMVarsNoPostponing ignoreStuckTC`.
pub fn synthesize_synthetic_mvars_no_postponing(
    m: &mut TermM<'_>,
    ignore_stuck_tc: bool,
) -> TermResult<()> {
    synthesize_synthetic_m_vars(m, NO, ignore_stuck_tc)?;
    Ok(())
}

/// `synthesizeUsingDefaultLoop`: `synthesizeUsingDefault` and a postponing synthesis pass until
/// the former makes no progress.
pub fn synthesize_using_default_loop(m: &mut TermM<'_>) -> TermResult<()> {
    while term_synthesize_using_default(m)? {
        synthesize_synthetic_m_vars(m, YES, false)?;
    }
    Ok(())
}

/// `synthesizeSyntheticMVarsUsingDefault`.
pub fn synthesize_synthetic_mvars_using_default(m: &mut TermM<'_>) -> TermResult<()> {
    synthesize_synthetic_m_vars(m, YES, false)?;
    synthesize_using_default_loop(m)
}

/// The shared part of `withSynthesizeImp` and `withSynthesizeLightImp`: `k` with no pending
/// metavariables, then `after`; the saved pending metavariables are appended back after (also on
/// error).
fn with_pending_saved<T>(
    m: &mut TermM<'_>,
    k: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
    after: impl FnOnce(&mut TermM<'_>) -> TermResult<()>,
) -> TermResult<T> {
    let saved = m.with_state(|s| s.pending_m_vars().clone());
    m.state().update(|s| s.with_pending_m_vars(List::nil()));
    let r = k(m).and_then(|a| after(m).map(|()| a));
    m.state().update(|s| {
        let mut v: Vec<MVarId> = s.pending_m_vars().iter().cloned().collect();
        v.extend(saved.iter().cloned());
        s.with_pending_m_vars(List::from_vec(v))
    });
    r
}

fn synthesize_after(postpone: u8) -> impl FnOnce(&mut TermM<'_>) -> TermResult<()> {
    move |m| {
        synthesize_synthetic_m_vars(m, postpone, false)?;
        if postpone == YES {
            synthesize_using_default_loop(m)?;
        }
        Ok(())
    }
}

fn run(m: &mut TermM<'_>, k: &Obj) -> TermResult<Obj> {
    Closure::cast_ref(k)
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
}

/// `withSynthesizeImp k postpone`: `k`, then the synthesis of the pending synthetic
/// metavariables it created.
pub fn with_synthesize_imp(
    m: &mut TermM<'_>,
    k: Obj,
    postpone: PostponeBehavior,
) -> TermResult<Obj> {
    with_pending_saved(m, |m| run(m, &k), synthesize_after(postpone as u8))
}

/// `withSynthesizeLightImp k`: as `withSynthesizeImp k .yes`, without `synthesizeUsingDefault`.
pub fn with_synthesize_light_imp(m: &mut TermM<'_>, k: Obj) -> TermResult<Obj> {
    with_pending_saved(
        m,
        |m| run(m, &k),
        |m| synthesize_synthetic_m_vars(m, YES, false).map(|_| ()),
    )
}

/// `elabTermAndSynthesize stx expectedType?`: `stx` elaborated, with every pending synthetic
/// metavariable it created synthesized.
pub fn elab_term_and_synthesize(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: lean_types::Option<Expr>,
) -> TermResult<Expr> {
    crate::term::term_elab_m::with_ref(m, &stx.clone(), |m| {
        let e = with_pending_saved(
            m,
            |m| {
                lean_calls::lean::elab::term::term_elab_m::elab_term(
                    m,
                    stx,
                    expected_type_q,
                    true,
                    true,
                )
            },
            synthesize_after(NO),
        )?;
        lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars(m, e)
    })
}

/// `getSomeSyntheticMVarsRef`: the syntax of the first pending synthetic metavariable that has a
/// position, or `missing`.
pub fn get_some_synthetic_mvars_ref(m: &mut TermM<'_>) -> TermResult<Syntax> {
    let pending = m.with_state(|s| s.pending_m_vars().clone());
    for mvar_id in pending.iter() {
        let decl = crate::term::term_elab_m::get_synthetic_mvar_decl_q(m, mvar_id)?;
        if let Some(d) = decl.get() {
            if lean_calls::init::prelude::syntax_get_pos_q(d.stx(), false)
                .get()
                .is_some()
            {
                return Ok(d.stx().clone());
            }
        }
    }
    Ok(lean_types::init::prelude::Syntax::missing())
}

/// `markAsResolved mvarId`: `mvarId` removed from the synthetic metavariables.
pub fn mark_as_resolved(m: &mut TermM<'_>, mvar_id: &MVarId) -> TermResult<()> {
    m.state().update(|s| {
        let map = lean_calls::lean::elab::synthetic_m_vars::mvar_id_map_erase(
            mvar_id,
            s.synthetic_m_vars().clone(),
        );
        s.with_synthetic_m_vars(map)
    });
    Ok(())
}

/// `runPendingTacticsAt e`: the tactic blocks of the unassigned metavariables in `e`, run now.
pub fn run_pending_tactics_at(m: &mut TermM<'_>, e: Expr) -> TermResult<()> {
    let mvars = lean_calls::lean::meta::collect_m_vars::get_m_vars(m.inner_mut(), e)?;
    for mvar_id in mvars.iter() {
        let mvar_id = lean_calls::lean::elab::synthetic_m_vars::get_delayed_mvar_root_at_run_pending_tactics_at(m, mvar_id.clone())?;
        let decl = crate::term::term_elab_m::get_synthetic_mvar_decl_q(m, &mvar_id)?;
        let Some(d) = decl.get().cloned() else {
            continue;
        };
        if let SyntheticMVarKindView::Tactic {
            tactic_code,
            ctx,
            kind,
            ..
        } = d.kind().view()
        {
            let (code, kind) = (tactic_code.clone(), kind.clone());
            crate::term::term_elab_m::with_saved_context_r(m, ctx, |m| {
                run_tactic(m, mvar_id.clone(), code, kind, true)?;
                mark_as_resolved(m, &mvar_id)
            })?;
        }
    }
    Ok(())
}

/// The keys of a `Std.TreeMap`/`TreeSet` tree (`inner size k v l r` or `leaf`), in its order.
fn tree_keys(t: &Obj, out: &mut Vec<Obj>) {
    if let Some(c) = t.ctor().filter(|c| c.tag() == 0) {
        tree_keys(c.field(3), out);
        out.push(c.field(1).clone());
        tree_keys(c.field(4), out);
    }
}

/// `getDefaultInstancesPriorities`, highest first.
fn default_instances_priorities(m: &mut TermM<'_>) -> TermResult<Vec<lean_obj::Nat>> {
    let set = lean_calls::lean::elab::synthetic_m_vars::get_default_instances_priorities_at_synthesize_using_default(m)?;
    let mut keys = Vec::new();
    tree_keys(&set, &mut keys);
    Ok(keys.into_iter().map(lean_obj::Nat::from_obj).collect())
}

/// `synthesizeUsingDefaultPrio.synthesizeUsingDefault mvarId`: `mvarId` synthesized with a
/// default instance, trying the priorities from the highest.
pub fn synthesize_using_default_prio_synthesize_using_default(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
) -> TermResult<bool> {
    for prio in default_instances_priorities(m)? {
        if lean_calls::lean::elab::synthetic_m_vars::synthesize_using_default_prio(
            m,
            mvar_id.clone(),
            prio,
        )? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `synthesizeSomeUsingDefaultPrio prio`: the first pending type class problem (in creation
/// order) a default instance of priority `prio` solves, removed from the pending list.
pub fn synthesize_some_using_default_prio(
    m: &mut TermM<'_>,
    prio: lean_obj::Nat,
) -> TermResult<bool> {
    let mut pending: Vec<MVarId> = m.with_state(|s| s.pending_m_vars().iter().cloned().collect());
    pending.reverse();
    let mut new: List<MVarId> = List::nil();
    for (i, mvar_id) in pending.iter().enumerate() {
        let decl = crate::term::term_elab_m::get_synthetic_mvar_decl_q(m, mvar_id)?;
        if let Some(d) = decl.get().cloned() {
            if matches!(d.kind().view(), SyntheticMVarKindView::TypeClass { .. }) {
                let solved = crate::term::term_elab_m::with_ref(m, d.stx(), |m| {
                    lean_calls::lean::elab::synthetic_m_vars::synthesize_using_default_prio(
                        m,
                        mvar_id.clone(),
                        prio.clone(),
                    )
                })?;
                if solved {
                    // `pendingMVars.reverse ++ pendingMVarsNew`, `pendingMVars` the rest.
                    let mut v: Vec<MVarId> = pending[i + 1..].iter().rev().cloned().collect();
                    v.extend(new.iter().cloned());
                    m.state()
                        .update(|s| s.with_pending_m_vars(List::from_vec(v)));
                    return Ok(true);
                }
            }
        }
        new = List::cons(mvar_id.clone(), new);
    }
    Ok(false)
}

/// `synthesizeUsingDefault`: some pending type class problem solved with a default instance,
/// trying the priorities from the highest.
pub fn synthesize_using_default(m: &mut TermM<'_>) -> TermResult<bool> {
    for prio in default_instances_priorities(m)? {
        if synthesize_some_using_default_prio(m, prio)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `resumeElabTerm stx expectedType? errToSorry`: `stx` elaborated again (without catching
/// postponement), turning errors into `sorry` only if both the context and `errToSorry` allow it.
pub fn resume_elab_term(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: lean_types::Option<Expr>,
    err_to_sorry: bool,
) -> TermResult<Expr> {
    let ctx = m.ctx().clone();
    let e2s = ctx.err_to_sorry() && err_to_sorry;
    let ctx = ctx.with_err_to_sorry(e2s);
    m.with_ctx(&ctx, |m| {
        lean_calls::lean::elab::term::term_elab_m::elab_term(m, stx, expected_type_q, false, true)
    })
}

/// `synthesizeUsingDefaultPrio.synthesizePendingInstMVar' mvarId`: whether type class resolution
/// solves `mvarId` (in its context; the state is kept only when it does).
pub fn synthesize_pending_inst_mvar_prime(m: &mut TermM<'_>, mvar_id: MVarId) -> TermResult<bool> {
    use crate::term::term_elab_m::{commit_when, try_catch, with_mvar_context};
    commit_when(m, |m| {
        with_mvar_context(m, &mvar_id, |m| {
            try_catch(
                m,
                |m| {
                    lean_calls::lean::elab::term::term_elab_m::synthesize_inst_m_var_core(
                        m,
                        mvar_id.clone(),
                        lean_types::Option::none(),
                        &lean_types::Option::none(),
                    )
                },
                |_, _| Ok(false),
            )
        })
    })
}

/// `synthesizeUsingDefaultPrio.synthesizeUsingInstancesStep mvarIds`: the metavariables type
/// class resolution does not solve.
pub fn synthesize_using_instances_step(
    m: &mut TermM<'_>,
    mvar_ids: List<MVarId>,
) -> TermResult<List<MVarId>> {
    let mut kept = Vec::new();
    for mvar_id in mvar_ids.iter() {
        if !synthesize_pending_inst_mvar_prime(m, mvar_id.clone())? {
            kept.push(mvar_id.clone());
        }
    }
    Ok(List::from_vec(kept))
}

/// `synthesizeUsingDefaultPrio.synthesizeUsingInstances mvarIds`: steps while they make progress.
pub fn synthesize_using_instances(
    m: &mut TermM<'_>,
    mvar_ids: List<MVarId>,
) -> TermResult<List<MVarId>> {
    let mut mvar_ids = mvar_ids;
    loop {
        let before = mvar_ids.iter().count();
        let next = synthesize_using_instances_step(m, mvar_ids)?;
        if next.iter().count() < before {
            mvar_ids = next;
        } else {
            return Ok(next);
        }
    }
}

/// `synthesizeUsingDefaultPrio.synthesizeSomeUsingDefault? mvarIds`: the list without the first
/// metavariable a default instance solves, or `none`.
pub fn synthesize_some_using_default_q(
    m: &mut TermM<'_>,
    mvar_ids: List<MVarId>,
) -> TermResult<lean_types::Option<List<MVarId>>> {
    let ids: Vec<MVarId> = mvar_ids.iter().cloned().collect();
    for (i, mvar_id) in ids.iter().enumerate() {
        if synthesize_using_default_prio_synthesize_using_default(m, mvar_id.clone())? {
            // The ones before it, then the ones after it.
            let mut v: Vec<MVarId> = ids[..i].to_vec();
            v.extend(ids[i + 1..].iter().cloned());
            return Ok(lean_types::Option::some(List::from_vec(v)));
        }
    }
    Ok(lean_types::Option::none())
}

/// `synthesizeUsingDefaultPrio.synthesizePending mvarIds`: whether instances and default
/// instances solve them all.
pub fn synthesize_pending(m: &mut TermM<'_>, mvar_ids: List<MVarId>) -> TermResult<bool> {
    let mut mvar_ids = mvar_ids;
    loop {
        let rest = synthesize_using_instances(m, mvar_ids)?;
        if rest.is_nil() {
            return Ok(true);
        }
        match synthesize_some_using_default_q(m, rest)?.get().cloned() {
            Some(ids) => mvar_ids = ids,
            None => return Ok(false),
        }
    }
}

/// `synthesizeUsingDefaultPrio mvarId prio`: whether one of the default instances of priority
/// `prio` for `mvarId`'s class fully synthesizes it.
pub fn synthesize_using_default_prio(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
    prio: lean_obj::Nat,
) -> TermResult<bool> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    crate::term::term_elab_m::with_mvar_context(m, &mvar_id.clone(), |m| {
        let decl =
            lean_calls::lean::meta::basic::m_var_id_get_decl(m.inner_mut(), mvar_id.clone())?;
        let class =
            lean_calls::lean::meta::basic::is_class_q(m.inner_mut(), decl.r#type().clone())?;
        let Some(class_name) = class.get().cloned() else {
            return Ok(false);
        };
        let instances = lean_calls::lean::elab::synthetic_m_vars::get_default_instances_at_synthesize_using_default_prio(m, &class_name)?;
        for p in instances.iter() {
            if p.snd() == &prio
                && lean_calls::lean::elab::synthetic_m_vars::synthesize_using_default_instance(
                    m,
                    mvar_id.clone(),
                    p.fst().clone(),
                )?
            {
                return Ok(true);
            }
        }
        Ok(false)
    })
}

/// `TacticMVarKind.logError tacticCode kind`: the error for an auto-param tactic block that did
/// not synthesize its value.
pub fn tactic_mvar_kind_log_error(
    m: &mut TermM<'_>,
    tactic_code: &Syntax,
    kind: lean_types::lean::elab::term::term_elab_m::TacticMVarKind,
) -> TermResult<()> {
    use lean_calls::lean::message::{of_name, string_to_message_data};
    use lean_types::lean::elab::term::term_elab_m::TacticMVarKindView;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let text = |s: &str| string_to_message_data(lean_obj::LString::new(s));
    let msg = match kind.view() {
        TacticMVarKindView::AutoParam { arg_name } => MessageData::compose(
            MessageData::compose(
                text("could not synthesize default value for parameter '"),
                of_name(arg_name.clone()),
            ),
            text("' using tactics"),
        ),
        TacticMVarKindView::FieldAutoParam {
            field_name,
            struct_name,
        } => MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        text("could not synthesize default value for field '"),
                        of_name(field_name.clone()),
                    ),
                    text("' of '"),
                ),
                of_name(struct_name.clone()),
            ),
            text("' using tactics"),
        ),
        _ => return Ok(()),
    };
    lean_calls::lean::elab::synthetic_m_vars::term_log_error_at(m, tactic_code, msg)?;
    Ok(())
}

/// `synthesizePendingInstMVar instMVar extraErrorMsg?`: type class resolution for `instMVar` in
/// its own context; an error is logged (and counts as done).
pub fn synthesize_pending_inst_mvar(
    m: &mut TermM<'_>,
    inst_mvar: MVarId,
    extra_error_msg_q: lean_types::Option<lean_types::lean::message::MessageData>,
) -> TermResult<bool> {
    use lean_types::lean::exception::ExceptionView;
    crate::term::term_elab_m::with_mvar_context(m, &inst_mvar.clone(), |m| {
        let r = lean_calls::lean::elab::term::term_elab_m::synthesize_inst_m_var_core(
            m,
            inst_mvar,
            lean_types::Option::none(),
            &extra_error_msg_q,
        );
        let ex = match r {
            Ok(b) => return Ok(b),
            Err(ex) => ex,
        };
        if lean_calls::lean::exception::is_interrupt(&ex)
            || lean_calls::lean::core_m::is_runtime(ex.clone())
        {
            return Err(ex);
        }
        if matches!(ex.view(), ExceptionView::Error { .. }) {
            lean_calls::lean::elab::synthetic_m_vars::term_log_exception(m, ex)?;
            return Ok(true);
        }
        // `unreachable!`, as Lean reports it.
        let msg = lean_calls::init::util::mk_panic_message_with_decl(
            &lean_obj::LString::new("Lean.Elab.SyntheticMVars"),
            &lean_obj::LString::new(
                "_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.synthesizePendingInstMVar",
            ),
            lean_obj::Nat::from_u64(85),
            lean_obj::Nat::from_u64(26),
            &lean_obj::LString::new("unreachable code has been reached"),
        );
        lean_calls::lean::elab::synthetic_m_vars::term_panic_at_synthesize_pending_inst_mvar(m, msg)
    })
}

/// `List.toOxford` on strings (`HasOxfordStrings String`).
fn oxford(xs: &[String]) -> String {
    match xs {
        [] => String::new(),
        [a] => a.clone(),
        [a, b] => format!("{a} and {b}"),
        [a, b, c] => format!("{a}, {b}, and {c}"),
        [a, rest @ ..] => format!("{a}, {}", oxford(rest)),
    }
}

/// `explainStuckTypeclassProblem typeclassProblem`: a note on the class's input arguments that
/// still hold metavariables, when that is why resolution is stuck.
pub fn explain_stuck_typeclass_problem(
    m: &mut TermM<'_>,
    typeclass_problem: Expr,
) -> TermResult<lean_types::Option<lean_types::lean::message::MessageData>> {
    use lean_calls::lean::message::{hint_prime, note, of_const_name, string_to_message_data};
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let none = || Ok(lean_types::Option::none());
    let mut args: Vec<Expr> = Vec::new();
    let mut ty = typeclass_problem;
    while let ExprView::App { r#fn: f, arg: a } = ty.view() {
        let (f, a) = (f.clone(), a.clone());
        args.insert(0, a);
        ty = f;
    }
    let ExprView::Const { decl_name, .. } = ty.view() else {
        return none();
    };
    let name = decl_name.clone();
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let Some(defn) = lean_calls::lean::environment::find_const_val_q(env, name.clone(), false)
        .get()
        .cloned()
    else {
        return none();
    };
    let mut kind = defn.r#type().clone();
    let mut stuck: Vec<u64> = Vec::new();
    let mut simple_mvars = true;
    for (ord, arg) in args.iter().enumerate() {
        let ExprView::ForallE {
            binder_type, body, ..
        } = kind.view()
        else {
            return none();
        };
        let (arg_type, rest) = (binder_type.clone(), body.clone());
        kind = rest;
        if !(lean_calls::lean::expr::is_out_param(&arg_type)
            || lean_calls::lean::expr::is_semi_out_param(&arg_type))
        {
            let arg = lean_calls::lean::elab::synthetic_m_vars::instantiate_expr_mvars_at_explain_stuck_typeclass_problem(m, arg.clone())?;
            if matches!(arg.view(), ExprView::Mvar { .. }) {
                stuck.push(ord as u64);
            } else if arg.has_expr_mvar() {
                // `(arg.collectMVars {}).result.size > 0`.
                stuck.push(ord as u64);
                simple_mvars = false;
            }
        }
    }
    if !matches!(kind.view(), ExprView::Sort { .. }) {
        return none();
    }
    let n = stuck.len();
    if n == 0 {
        return none();
    }
    let plural = |s: &'static str, p: &'static str| if n == 1 { s } else { p };
    let contain_mvars = if simple_mvars {
        plural("is a metavariable", "are metavariables")
    } else {
        plural("contains metavariables", "contain metavariables")
    };
    let the_type_arguments = if args.len() == 1 {
        "the type argument".to_string()
    } else {
        let ords: Vec<String> = stuck
            .iter()
            .map(|i| {
                crate::error_utils::to_ordinal(lean_obj::Nat::from_u64(i + 1))
                    .as_str()
                    .to_string()
            })
            .collect();
        format!(
            "the {} type {}",
            oxford(&ords),
            plural("argument", "arguments")
        )
    };
    let text = |s: &str| string_to_message_data(lean_obj::LString::new(s));
    let c = MessageData::compose;
    let body = c(
        c(
            c(
                c(
                    c(
                        c(
                            c(
                                c(
                                    text(
                                        "Lean will not try to resolve this typeclass instance problem because ",
                                    ),
                                    text(&the_type_arguments),
                                ),
                                text(" to `"),
                            ),
                            of_const_name(name, false),
                        ),
                        text("` "),
                    ),
                    text(contain_mvars),
                ),
                text(". "),
            ),
            text(plural("This argument", "These arguments")),
        ),
        text(" must be fully determined before Lean will try to resolve the typeclass."),
    );
    let nat = lean_types::init::prelude::Name::str(
        lean_types::init::prelude::Name::anonymous(),
        lean_obj::LString::new("Nat"),
    );
    let hint = c(
        c(
            text(
                "Adding type annotations and supplying implicit arguments to functions can give Lean more information for typeclass resolution. For example, if you have a variable `x` that you intend to be a `",
            ),
            of_const_name(nat, false),
        ),
        text(
            "`, but Lean reports it as having an unresolved type like `?m`, replacing `x` with `(x : Nat)` can get typeclass resolution un-stuck.",
        ),
    );
    Ok(lean_types::Option::some(c(note(body), hint_prime(hint))))
}

/// `withoutPostponing x` for a Rust action `x`.
fn without_postponing_r<T>(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
) -> TermResult<T> {
    let ctx = m.ctx().clone().with_may_postpone(false);
    m.with_ctx(&ctx, x)
}

/// `processPostponedUniverseConstraints`: the postponed universe constraints solved, or Lean's
/// "stuck" errors.
pub fn process_postponed_universe_constraints(m: &mut TermM<'_>) -> TermResult<()> {
    if !lean_calls::lean::meta::basic::process_postponed(m.inner_mut(), false, true)? {
        lean_calls::lean::elab::synthetic_m_vars::throw_stuck_at_universe_cnstr(m)?;
    }
    Ok(())
}

/// `synthesizeSyntheticMVars.loop`: synthesis steps while they make progress, then (unless
/// `postpone` is `.yes`) the fallbacks: no postponing, default instances, errors, tactic blocks,
/// and finally the stuck errors when `postpone` is `.no`. Each round is one recursion level.
pub fn synthesize_synthetic_mvars_loop(
    m: &mut TermM<'_>,
    postpone: PostponeBehavior,
    ignore_stuck_tc: bool,
) -> TermResult<()> {
    use lean_calls::lean::elab::synthetic_m_vars::{
        report_stuck_synthetic_m_vars, synthesize_synthetic_m_vars_step as step,
    };
    let r = get_some_synthetic_mvars_ref(m)?;
    crate::term::term_elab_m::with_ref(m, &r, |m| {
        crate::term::term_elab_m::with_inc_rec_depth(m, |m| {
            if m.with_state(|s| s.pending_m_vars().is_nil()) {
                return Ok(());
            }
            let again =
                |m: &mut TermM<'_>| synthesize_synthetic_mvars_loop(m, postpone, ignore_stuck_tc);
            if step(m, false, false)? {
                return again(m);
            }
            if postpone != PostponeBehavior::Yes {
                if without_postponing_r(m, |m| step(m, true, false))? {
                    return again(m);
                }
                if synthesize_using_default(m)? {
                    return again(m);
                }
                if without_postponing_r(m, |m| step(m, false, false))? {
                    return again(m);
                }
                if step(m, false, true)? {
                    return again(m);
                }
                if postpone == PostponeBehavior::No {
                    report_stuck_synthetic_m_vars(m, ignore_stuck_tc)?;
                }
            }
            Ok(())
        })
    })
}

/// `synthesizeSyntheticMVars.loop ()` as compiled code calls it.
pub fn synthesize_synthetic_mvars_loop_entry(
    m: &mut TermM<'_>,
    postpone: PostponeBehavior,
    ignore_stuck_tc: bool,
    _unit: Obj,
) -> TermResult<()> {
    synthesize_synthetic_mvars_loop(m, postpone, ignore_stuck_tc)
}

/// `synthesizeSyntheticMVars postpone ignoreStuckTC`: the pending synthetic metavariables
/// synthesized as far as `postpone` allows; with `.no`, the postponed universe constraints too.
pub fn synthesize_synthetic_mvars(
    m: &mut TermM<'_>,
    postpone: PostponeBehavior,
    ignore_stuck_tc: bool,
) -> TermResult<()> {
    synthesize_synthetic_mvars_loop(m, postpone, ignore_stuck_tc)?;
    if postpone == PostponeBehavior::No {
        process_postponed_universe_constraints(m)?;
    }
    Ok(())
}

/// `List.mergeSort xs le`: Lean's definition (stable; its tail-recursive implementation is proved
/// equal for every `le`), including the split `splitAt ((n+1)/2)`.
fn merge_sort<T: Clone>(xs: Vec<T>, le: &impl Fn(&T, &T) -> bool) -> Vec<T> {
    if xs.len() <= 1 {
        return xs;
    }
    let k = xs.len().div_ceil(2);
    let r = merge_sort(xs[k..].to_vec(), le);
    let l = merge_sort(xs[..k].to_vec(), le);
    let mut out = Vec::with_capacity(l.len() + r.len());
    let (mut i, mut j) = (0, 0);
    while i < l.len() && j < r.len() {
        if le(&l[i], &r[j]) {
            out.push(l[i].clone());
            i += 1;
        } else {
            out.push(r[j].clone());
            j += 1;
        }
    }
    out.extend_from_slice(&l[i..]);
    out.extend_from_slice(&r[j..]);
    out
}

/// `reportStuckSyntheticMVars ignoreStuckTC`: the stuck errors of the pending synthetic
/// metavariables (which are cleared), non-instance problems first, then instance problems by
/// increasing syntactic range.
pub fn report_stuck_synthetic_mvars(m: &mut TermM<'_>, ignore_stuck_tc: bool) -> TermResult<()> {
    use lean_types::lean::elab::term::term_elab_m::SyntheticMVarDecl;
    let pending = m.with_state(|s| s.pending_m_vars().clone());
    m.state().update(|s| s.with_pending_m_vars(List::nil()));
    let mut with_decls: Vec<(MVarId, SyntheticMVarDecl)> = Vec::new();
    for mvar_id in pending.iter() {
        if let Some(d) = crate::term::term_elab_m::get_synthetic_mvar_decl_q(m, mvar_id)?
            .get()
            .cloned()
        {
            with_decls.push((mvar_id.clone(), d));
        }
    }
    let range = |d: &SyntheticMVarDecl| {
        lean_calls::lean::syntax::syntax_get_range_q(d.stx(), false)
            .get()
            .map(|r| (r.start().view().clone(), r.stop().view().clone()))
    };
    let is_tc =
        |d: &SyntheticMVarDecl| matches!(d.kind().view(), SyntheticMVarKindView::TypeClass { .. });
    let le = |a: &(MVarId, SyntheticMVarDecl), b: &(MVarId, SyntheticMVarDecl)| -> bool {
        match (is_tc(&a.1), is_tc(&b.1)) {
            (true, true) => match (range(&a.1), range(&b.1)) {
                (Some((s1, e1)), Some((s2, e2))) => {
                    let (b1, b2) = (e1.sub(&s1), e2.sub(&s2));
                    if b1 != b2 { b1 <= b2 } else { s1 <= s2 }
                }
                (None, _) => false,
                _ => true,
            },
            (true, false) => false,
            _ => true,
        }
    };
    for (mvar_id, decl) in merge_sort(with_decls, &le) {
        lean_calls::lean::elab::synthetic_m_vars::report_stuck_synthetic_m_var(
            m,
            mvar_id,
            decl,
            ignore_stuck_tc,
        )?;
    }
    Ok(())
}

static ELAB_RESUME: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| crate::options::name_of(&["Elab", "resume"]));
static ELAB_POSTPONE: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| crate::options::name_of(&["Elab", "postpone"]));

fn fmt_msg(s: &str) -> lean_types::lean::message::MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    lean_calls::lean::message::of_format(Format::text(lean_obj::LString::new(s)))
}

/// `synthesizeSyntheticMVarsStep postponeOnError runTactics`: one pass over the pending synthetic
/// metavariables, oldest first; whether at least one was synthesized.
pub fn synthesize_synthetic_mvars_step(
    m: &mut TermM<'_>,
    postpone_on_error: bool,
    run_tactics: bool,
) -> TermResult<bool> {
    use lean_types::lean::elab::term::term_elab_m::{ContextApi as _, TermStateApi as _};
    use lean_types::lean::expr::ExprApi as _;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let may_postpone = m.ctx().may_postpone();
    let msg = Closure::from_fn(1, move |_args| {
        let text =
            |s: &str| lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(s));
        let b = |v: bool| fmt_msg(if v { "true" } else { "false" });
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    text("resuming synthetic metavariables, mayPostpone: "),
                    b(may_postpone),
                ),
                text(", postponeOnError: "),
            ),
            b(postpone_on_error),
        )
        .into_obj()
    });
    lean_calls::lean::elab::term::term_elab_m::trace_at_cmd_pos(
        m,
        ELAB_RESUME.get().clone(),
        msg.into_obj(),
    )?;
    let pending = m.with_state(|s| s.pending_m_vars().clone());
    let items: Vec<MVarId> = pending.iter().cloned().collect();
    m.state().update(|s| s.with_pending_m_vars(List::nil()));
    // `filterRevM`: oldest first; the kept ones keep the list's order.
    let mut kept: Vec<MVarId> = Vec::new();
    for mvar_id in items.iter().rev() {
        lean_calls::lean::core_m::check_system(
            m.inner_mut().inner_mut(),
            lean_obj::LString::new("synthesize pending MVars"),
        )?;
        if slean_core::rt::trace::is_tracing_enabled_for(m.inner().inner(), ELAB_POSTPONE.get()) {
            let id = mvar_id.clone();
            let msg = crate::term::term_elab_m::with_mvar_context(m, mvar_id, move |m| {
                use slean_core::rt::trace::TraceM as _;
                let text = lean_calls::lean::message::string_to_message_data(
                    lean_obj::LString::new("resuming "),
                );
                m.add_message_context(MessageData::compose(
                    text,
                    lean_calls::lean::message::of_expr(Expr::mvar(id)),
                ))
            })?;
            slean_core::rt::trace::add_trace(m, ELAB_POSTPONE.get(), msg)?;
        }
        let succeeded = lean_calls::lean::elab::synthetic_m_vars::synthesize_synthetic_m_var(
            m,
            mvar_id.clone(),
            postpone_on_error,
            run_tactics,
        )?;
        if succeeded {
            mark_as_resolved(m, mvar_id)?;
        }
        slean_core::rt::trace::trace(m, ELAB_POSTPONE.get(), move || {
            fmt_msg(if succeeded {
                "succeeded"
            } else {
                "not ready yet"
            })
        })?;
        if !succeeded {
            kept.push(mvar_id.clone());
        }
    }
    kept.reverse();
    let remaining_len = kept.len();
    m.state().update(|s| {
        let mut all: Vec<MVarId> = s.pending_m_vars().iter().cloned().collect();
        all.extend(kept);
        s.with_pending_m_vars(List::from_vec(all))
    });
    Ok(items.len() != remaining_len)
}

/// `withSynthesize (postpone := postpone) k` for a Rust `k`.
pub(crate) fn with_synthesize<T>(
    m: &mut TermM<'_>,
    k: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
    postpone: u8,
) -> TermResult<T> {
    with_pending_saved(m, k, synthesize_after(postpone))
}

static COE_EXPANSION_TRACE: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| {
        crate::options::name_of(&["Lean", "Elab", "Term", "CoeExpansionTrace"])
    });

/// `synthesizeSyntheticMVar mvarId postponeOnError runTactics`: one attempt at a pending
/// synthetic metavariable (instance, coercion, postponed term or tactic block); `true` when it is
/// now solved.
pub fn synthesize_synthetic_mvar(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
    postpone_on_error: bool,
    run_tactics: bool,
) -> TermResult<bool> {
    use lean_types::lean::elab::term::term_elab_m::SyntheticMVarDeclApi;
    let Some(decl) = crate::term::term_elab_m::get_synthetic_mvar_decl_q(m, &mvar_id)?
        .get()
        .cloned()
    else {
        return Ok(true);
    };
    let stx = decl.stx().clone();
    let kind = decl.kind().clone();
    crate::term::term_elab_m::with_ref(m, &stx.clone(), move |m| match kind.view() {
        SyntheticMVarKindView::TypeClass { extra_error_msg_q } => {
            synthesize_pending_inst_mvar(m, mvar_id, extra_error_msg_q.clone())
        }
        SyntheticMVarKindView::Coe {
            expected_type, e, ..
        } => {
            let (expected_type, e) = (expected_type.clone(), e.clone());
            crate::term::term_elab_m::with_mvar_context(m, &mvar_id.clone(), move |m| {
                let (e2, et2) = (e.clone(), expected_type.clone());
                let defeq = crate::app::with_transparency_m(
                    m.inner_mut(),
                    lean_types::init::meta_types::TransparencyMode::Default,
                    |m| {
                        let ty = lean_calls::lean::meta::basic::infer_type(m, e2)?;
                        lean_calls::lean::meta::basic::is_expr_def_eq(m, ty, et2)
                    },
                )?;
                if defeq
                    && lean_calls::lean::elab::synthetic_m_vars::occurs_check_at_resume_postponed(
                        m,
                        &mvar_id,
                        e.clone(),
                    )?
                {
                    lean_calls::lean::elab::builtin_term::assign_at_elab_synthetic_hole(
                        m,
                        mvar_id.clone(),
                        e,
                    )?;
                    return Ok(true);
                }
                let r = lean_calls::lean::meta::coe::coerce_collecting_names_q(
                    m.inner_mut(),
                    e,
                    expected_type,
                )?;
                if let lean_types::lean::data::l_option::LOptionView::Some { a0: p } = r.view() {
                    use lean_types::lean::elab::info_tree::types::{
                        CustomInfo, CustomInfoApi, Info, InfoApi,
                    };
                    use lean_types::{Prod, ProdApi};
                    let p = Prod::<Expr, List<lean_types::init::prelude::Name>>::from_obj(
                        p.as_obj().clone(),
                    );
                    let (coerced, names) = (p.fst().clone(), p.snd().clone());
                    // `Dynamic.mk (CoeExpansionTrace.mk names)`: the type name paired with the value.
                    let value = Prod::<
                        lean_types::init::prelude::Name,
                        List<lean_types::init::prelude::Name>,
                    >::new(COE_EXPANSION_TRACE.get().clone(), names);
                    let info = Info::of_custom_info(CustomInfo::mk(stx.clone(), value.into_obj()));
                    lean_calls::lean::elab::synthetic_m_vars::push_info_leaf_at_synthesize_synthetic_mvar(m, info)?;
                    if lean_calls::lean::elab::synthetic_m_vars::occurs_check_at_resume_postponed(
                        m,
                        &mvar_id,
                        coerced.clone(),
                    )? {
                        lean_calls::lean::elab::builtin_term::assign_at_elab_synthetic_hole(
                            m,
                            mvar_id.clone(),
                            coerced,
                        )?;
                        return Ok(true);
                    }
                }
                Ok(false)
            })
        }
        SyntheticMVarKindView::Postponed { ctx } => {
            lean_calls::lean::elab::synthetic_m_vars::resume_postponed(
                m,
                ctx.clone(),
                stx.clone(),
                mvar_id,
                postpone_on_error,
            )
        }
        SyntheticMVarKindView::Tactic {
            tactic_code,
            ctx,
            kind,
            delay_on_m_vars,
        } => {
            let (tactic_code, kind, delay) = (tactic_code.clone(), kind.clone(), delay_on_m_vars);
            let k =
                Closure::from_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _args| {
                    (|| -> TermResult<bool> {
                        if !run_tactics {
                            return Ok(false);
                        }
                        if delay {
                            let ty = lean_calls::lean::meta::tactic::util::get_type(
                                m.inner_mut(),
                                mvar_id.clone(),
                            )?;
                            let ty =
                                lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars(
                                    m, ty,
                                )?;
                            if lean_calls::lean::expr::has_expr_m_var_ex(ty) {
                                return Ok(false);
                            }
                        }
                        lean_calls::lean::elab::synthetic_m_vars::run_tactic(
                            m,
                            mvar_id.clone(),
                            tactic_code.clone(),
                            kind.clone(),
                            true,
                        )?;
                        Ok(true)
                    })()
                    .map(|b| lean_obj::Obj::boxed(b as usize))
                    .map_err(|e| e.into_obj())
                });
            let r = crate::term::term_elab_m::with_saved_context(m, ctx.clone(), k.into_obj())?;
            Ok(r.unbox().unwrap_or(0) != 0)
        }
        _ => unreachable!("SyntheticMVarKind has four constructors"),
    })
}

/// `reportStuckSyntheticMVar mvarId mvarDecl ignoreStuckTC`: the error for a synthetic
/// metavariable that could not be solved (stuck instance, coercion or tactic block).
pub fn report_stuck_synthetic_mvar(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
    mvar_decl: lean_types::lean::elab::term::term_elab_m::SyntheticMVarDecl,
    ignore_stuck_tc: bool,
) -> TermResult<()> {
    use lean_calls::lean::message::{indent_expr, string_to_message_data};
    use lean_obj::LString;
    use lean_types::lean::elab::term::term_elab_m::SyntheticMVarDeclApi;
    use lean_types::lean::message::MessageData;
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    let text = |s: &str| string_to_message_data(LString::new(s));
    let stx = mvar_decl.stx().clone();
    let kind = mvar_decl.kind().clone();
    crate::term::term_elab_m::with_ref(m, &stx, move |m| match kind.view() {
        SyntheticMVarKindView::TypeClass { extra_error_msg_q } => {
            let extra =
                lean_calls::lean::elab::term::term_elab_m::extra_msg_to_msg(extra_error_msg_q);
            if ignore_stuck_tc {
                return Ok(());
            }
            crate::term::term_elab_m::with_mvar_context(m, &mvar_id.clone(), move |m| {
                use lean_types::lean::core_m::StateApi as _;
                let decl = crate::term::term_elab_m::get_mvar_decl(m, mvar_id.clone())?;
                if m.inner()
                    .inner()
                    .with_state(|s| lean_calls::lean::message::has_errors(s.messages()))
                {
                    return Ok(());
                }
                let ty = decl.r#type().clone();
                let msg = match lean_calls::lean::elab::synthetic_m_vars::explain_stuck_typeclass_problem(m, ty.clone())?.get().cloned() {
                    None => [text("typeclass instance problem is stuck, it is often due to metavariables"), indent_expr(ty), extra]
                        .into_iter()
                        .reduce(MessageData::compose),
                    Some(note) => [text("typeclass instance problem is stuck"), indent_expr(ty), note, extra]
                        .into_iter()
                        .reduce(MessageData::compose),
                }
                .expect("nonempty");
                lean_calls::lean::elab::synthetic_m_vars::throw_error_at_report_stuck_synthetic_mvar(m, msg)?;
                unreachable!("throwError returns no value")
            })
        }
        SyntheticMVarKindView::Coe {
            header_q,
            expected_type,
            e,
            f_q,
            mk_error_msg_q,
        } => {
            let (header_q, expected_type, e, f_q, mk) = (
                header_q.clone(),
                expected_type.clone(),
                e.clone(),
                f_q.clone(),
                mk_error_msg_q.clone(),
            );
            crate::term::term_elab_m::with_mvar_context(m, &mvar_id.clone(), move |m| {
                if let Some(mk) = mk.get().cloned() {
                    let msg = Closure::cast_ref(&mk)
                        .call(
                            m.inner_mut(),
                            vec![
                                mvar_id.clone().into_obj(),
                                expected_type.into_obj(),
                                e.into_obj(),
                            ],
                        )
                        .map_err(Exception::from_obj)?;
                    lean_calls::lean::elab::synthetic_m_vars::throw_error_at_report_stuck_synthetic_mvar(m, MessageData::from_obj(msg))?;
                    unreachable!("throwError returns no value");
                }
                use lean_types::init::data::format::basic::{Format, FormatApi};
                let header = match header_q.get() {
                    Some(h) => lean_types::Option::some(lean_calls::lean::message::of_format(
                        Format::text(h.clone()),
                    )),
                    None => lean_types::Option::none(),
                };
                let ety = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), e.clone())?;
                lean_calls::lean::elab::term::term_elab_m::throw_type_mismatch_error::<Obj>(
                    m.inner_mut(),
                    &header,
                    expected_type,
                    ety,
                    e,
                    f_q,
                    &lean_types::Option::none(),
                )?;
                unreachable!("throwTypeMismatchError returns no value")
            })
        }
        SyntheticMVarKindView::Tactic {
            ctx,
            delay_on_m_vars: true,
            ..
        } => {
            let mv = mvar_id.clone();
            let k = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
                0,
                move |m, _args| {
                    crate::term::term_elab_m::with_mvar_context(m, &mv.clone(), |m| {
                    let decl = crate::term::term_elab_m::get_mvar_decl(m, mv.clone())?;
                    let msg = MessageData::compose(
                        text("tactic execution is stuck, goal contains metavariables"),
                        indent_expr(decl.r#type().clone()),
                    );
                    lean_calls::lean::elab::synthetic_m_vars::throw_error_at_report_stuck_synthetic_mvar(m, msg)
                })
                .map_err(|e| e.into_obj())
                },
            );
            crate::term::term_elab_m::with_saved_context(m, ctx.clone(), k.into_obj())?;
            Ok(())
        }
        _ => {
            let msg = lean_calls::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Elab.SyntheticMVars"),
                &LString::new("Lean.Elab.Term.reportStuckSyntheticMVar"),
                lean_obj::Nat::from_u64(316),
                lean_obj::Nat::from_u64(11),
                &LString::new("unreachable code has been reached"),
            );
            lean_calls::lean::elab::synthetic_m_vars::panic_at_report_stuck_synthetic_mvar(m, msg)?;
            Ok(())
        }
    })
}

/// `throwStuckAtUniverseCnstr`: errors for the stuck universe constraints (one per constraint up
/// to orientation; the first one thrown).
pub fn throw_stuck_at_universe_cnstr(m: &mut TermM<'_>) -> TermResult<()> {
    use lean_types::lean::meta::basic::{PostponedEntry, PostponedEntryApi, StateApi as _};
    let entries = m.inner().with_state(|s| s.postponed().clone());
    let entries = lean_calls::lean::data::persistent_array::to_array(&entries);
    let mut found: std::collections::HashSet<(
        lean_types::lean::level::Level,
        lean_types::lean::level::Level,
    )> = std::collections::HashSet::new();
    let mut unique: Vec<PostponedEntry> = Vec::new();
    for entry in entries.iter() {
        let (mut lhs, mut rhs) = (entry.lhs().clone(), entry.rhs().clone());
        if lean_calls::lean::level::norm_lt(&rhs, &lhs) {
            std::mem::swap(&mut lhs, &mut rhs);
        }
        if found.insert((lhs, rhs)) {
            unique.push(entry.clone());
        }
    }
    for entry in unique.iter().skip(1) {
        let msg = lean_calls::lean::meta::basic::mk_level_stuck_error_message(
            m.inner_mut(),
            entry.clone(),
        )?;
        lean_calls::lean::elab::synthetic_m_vars::term_log_error_at(m, entry.r#ref(), msg)?;
    }
    let first = unique.first().cloned().unwrap_or_else(|| {
        lean_calls::lean::meta::basic::INST_INHABITED_POSTPONED_ENTRY_DEFAULT
            .get()
            .clone()
    });
    let msg =
        lean_calls::lean::meta::basic::mk_level_stuck_error_message(m.inner_mut(), first.clone())?;
    lean_calls::lean::elab::struct_inst::throw_error_at_is_modify_op_q(m, first.r#ref(), msg)?;
    unreachable!("throwErrorAt returns no value")
}

/// `withInfoHole mvarId x` in `TermElabM`: the info trees `x` pushes are kept aside, its last one
/// recorded as the hole's assignment.
fn with_info_hole_term<A>(
    m: &mut TermM<'_>,
    mvar_id: &MVarId,
    x: impl FnOnce(&mut TermM<'_>) -> TermResult<A>,
) -> TermResult<A> {
    use crate::info_tree::main::InfoTreeM;
    use lean_types::lean::elab::info_tree::types::InfoStateApi;
    if !m.get_info_state().enabled() {
        return x(m);
    }
    let saved = crate::info_tree::main::get_reset_info_trees(m);
    let r = x(m);
    let mvar_id = mvar_id.clone();
    m.modify_info_state(move |s| {
        // The trees `x` pushed (usually one or two).
        let trees = lean_calls::lean::data::persistent_array::to_array(s.trees());
        if let Some(last) = trees.iter().last().cloned() {
            let assignment = lean_calls::lean::elab::synthetic_m_vars::persistent_hash_map_insert_at_resume_postponed(
                s.assignment().clone(),
                mvar_id,
                last,
            );
            s.with_trees(saved).with_assignment(assignment)
        } else {
            s.with_trees(saved)
        }
    });
    r
}

/// `resumePostponed savedContext stx mvarId postponeOnError`: the postponed term elaborated again
/// in its saved context; `false` when it is postponed again (or fails with `postponeOnError`).
pub fn resume_postponed(
    m: &mut TermM<'_>,
    saved_context: lean_types::lean::elab::term::term_elab_m::SavedContext,
    stx: Syntax,
    mvar_id: MVarId,
    postpone_on_error: bool,
) -> TermResult<bool> {
    use lean_types::lean::exception::ExceptionView;
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    let stx2 = stx.clone();
    crate::term::term_elab_m::with_ref(m, &stx2, move |m| {
        crate::term::term_elab_m::with_mvar_context(m, &mvar_id.clone(), move |m| {
            let s = crate::term::term_elab_m::save_state(m)?;
            let (stx3, mv) = (stx.clone(), mvar_id.clone());
            let body = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
                0,
                move |m, _args| {
                    (|| -> TermResult<bool> {
                    let decl = crate::term::term_elab_m::get_mvar_decl(m, mv.clone())?;
                    let expected_type = lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars(m, decl.r#type().clone())?;
                    let (stx4, mv2) = (stx3.clone(), mv.clone());
                    with_info_hole_term(m, &mv.clone(), move |m| {
                        let (stx5, et) = (stx4.clone(), expected_type.clone());
                        let x = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _args| {
                            (|| -> TermResult<Expr> {
                                let result = lean_calls::lean::elab::synthetic_m_vars::resume_elab_term(
                                    m,
                                    stx5.clone(),
                                    lean_types::Option::some(et.clone()),
                                    !postpone_on_error,
                                )?;
                                crate::term::term_elab_m::with_ref(m, &stx5.clone(), |m| {
                                    crate::term::term_elab_m::ensure_has_type(m, lean_types::Option::some(et.clone()), result, lean_types::Option::none(), lean_types::Option::none())
                                })
                            })()
                            .map(Value::into_obj)
                            .map_err(|e| e.into_obj())
                        });
                        let result = crate::term::term_elab_m::with_term_info_context_prime(
                            m,
                            <lean_types::init::prelude::Name as lean_types::init::prelude::NameApi>::anonymous(),
                            stx4.clone(),
                            x.into_obj(),
                            lean_types::Option::none(),
                            lean_types::Option::none(),
                            false,
                            false,
                        )?;
                        if lean_calls::lean::elab::synthetic_m_vars::occurs_check_at_resume_postponed(m, &mv2, result.clone())? {
                            lean_calls::lean::elab::builtin_term::assign_at_elab_synthetic_hole(m, mv2.clone(), result)?;
                            Ok(true)
                        } else {
                            Ok(false)
                        }
                    })
                })()
                .map(|b| lean_obj::Obj::boxed(b as usize))
                .map_err(|e| e.into_obj())
                },
            );
            match crate::term::term_elab_m::with_saved_context(
                m,
                saved_context.clone(),
                body.into_obj(),
            ) {
                Ok(r) => Ok(r.unbox().unwrap_or(0) != 0),
                Err(ex)
                    if lean_calls::lean::exception::is_interrupt(&ex)
                        || lean_calls::lean::core_m::is_runtime(ex.clone()) =>
                {
                    Err(ex)
                }
                Err(ex) => match ex.view() {
                    ExceptionView::Internal { id, .. } => {
                        if id.as_obj().unbox()
                            == lean_calls::lean::elab::exception::POSTPONE_EXCEPTION_ID
                                .get()
                                .as_obj()
                                .unbox()
                        {
                            crate::term::term_elab_m::saved_state_restore(m, s, true)?;
                            Ok(false)
                        } else {
                            Err(ex)
                        }
                    }
                    _ => {
                        if postpone_on_error {
                            crate::term::term_elab_m::saved_state_restore(m, s, true)?;
                            Ok(false)
                        } else {
                            lean_calls::lean::elab::synthetic_m_vars::log_exception_at_resume_postponed(m, ex)?;
                            Ok(true)
                        }
                    }
                },
            }
        })
    })
}

/// `synthesizeSomeUsingDefaultPrio.visit prio pendingMVars pendingMVarsNew`: the first pending
/// instance problem (oldest first) solved by a default instance of priority `prio`.
pub fn synthesize_some_using_default_prio_visit(
    m: &mut TermM<'_>,
    prio: lean_obj::Nat,
    pending_mvars: lean_types::List<MVarId>,
    pending_mvars_new: lean_types::List<MVarId>,
) -> TermResult<bool> {
    use lean_types::ListApi as _;
    use lean_types::lean::elab::term::term_elab_m::{SyntheticMVarDeclApi as _, TermStateApi as _};
    let mut pending: Vec<MVarId> = pending_mvars.iter().cloned().collect();
    pending.reverse();
    let mut new = pending_mvars_new;
    while let Some(mvar_id) = pending.pop() {
        let Some(decl) = crate::term::term_elab_m::get_synthetic_mvar_decl_q(m, &mvar_id)?
            .get()
            .cloned()
        else {
            new = lean_types::List::cons(mvar_id, new);
            continue;
        };
        if matches!(decl.kind().view(), SyntheticMVarKindView::TypeClass { .. }) {
            let (mv, p) = (mvar_id.clone(), prio.clone());
            let ok = crate::term::term_elab_m::with_ref(m, &decl.stx().clone(), move |m| {
                synthesize_using_default_prio(m, mv, p)
            })?;
            if ok {
                // `pendingMVars.reverse ++ pendingMVarsNew`: the rest, newest first, then the visited.
                let mut rest = new;
                for mv in pending.iter().rev() {
                    rest = lean_types::List::cons(mv.clone(), rest);
                }
                m.state().update(|s| s.with_pending_m_vars(rest));
                return Ok(true);
            }
        }
        new = lean_types::List::cons(mvar_id, new);
    }
    Ok(false)
}

/// `synthesizeUsingDefaultPrio.synthesizeUsingDefaultInstance mvarId defaultInstance` (private in
/// Lean): `mvarId` assigned the default instance (its instance-implicit arguments then
/// synthesized), committed only on success.
pub fn synthesize_using_default_prio_synthesize_using_default_instance(
    m: &mut TermM<'_>,
    mvar_id: MVarId,
    default_instance: lean_types::init::prelude::Name,
) -> TermResult<bool> {
    use lean_calls::lean::message::{of_expr, string_to_message_data};
    use lean_types::ProdApi as _;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let cls = crate::options::name_of(&["Elab", "defaultInstance"]);
    crate::term::term_elab_m::commit_when(m, |m| {
        let candidate = lean_calls::lean::meta::basic::mk_const_with_fresh_m_var_levels(
            m.inner_mut(),
            default_instance.clone(),
        )?;
        let cty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), candidate.clone())?;
        // `MetavarKind.natural` = 0.
        let tele = lean_calls::lean::meta::basic::forall_meta_telescope_reducing(
            m.inner_mut(),
            cty,
            lean_types::Option::none(),
            0,
        )?;
        let mvars = tele.fst().clone();
        let bis = tele.snd().fst().clone();
        let candidate = lean_calls::lean::expr::mk_app_n(candidate, &mvars);
        let mv = lean_calls::lean::expr::mk_m_var(mvar_id.clone());
        let trace_eq = |m: &mut TermM<'_>, head: Vec<MessageData>| -> TermResult<()> {
            if !slean_core::rt::trace::is_tracing_enabled_for(m.inner().inner(), &cls) {
                return Ok(());
            }
            let mv_ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), mv.clone())?;
            let c_ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), candidate.clone())?;
            let text = |s: &str| string_to_message_data(lean_obj::LString::new(s));
            let mut parts = head;
            parts.extend([
                of_expr(mv.clone()),
                text(" : "),
                of_expr(mv_ty),
                text(" =?= "),
                of_expr(candidate.clone()),
                text(" : "),
                of_expr(c_ty),
            ]);
            let msg = parts
                .into_iter()
                .reduce(MessageData::compose)
                .expect("nonempty");
            slean_core::rt::trace::add_trace(m, &cls, msg)
        };
        let dbg = lean_calls::lean::expr::dbg_to_string(&mv);
        trace_eq(
            m,
            vec![
                string_to_message_data(dbg),
                string_to_message_data(lean_obj::LString::new(", ")),
            ],
        )?;
        let ctx = m.inner().ctx().clone();
        let cfg = {
            use lean_types::lean::meta::basic::{
                ConfigApi as _, ConfigWithKeyApi as _, ContextApi as _,
            };
            let cfg = ctx
                .keyed_config()
                .config()
                .clone()
                .with_assign_synthetic_opaque(true);
            ctx.clone()
                .with_keyed_config(lean_calls::lean::meta::basic::to_config_with_key(cfg))
        };
        let (mv2, c2) = (mv.clone(), candidate.clone());
        let ok = m.inner_mut().with_ctx(&cfg, |m| {
            lean_calls::lean::meta::basic::is_expr_def_eq_guarded(m, mv2, c2)
        })?;
        if !ok {
            return Ok(false);
        }
        trace_eq(
            m,
            vec![string_to_message_data(lean_obj::LString::new(
                "isDefEq worked ",
            ))],
        )?;
        let mut pending = Vec::new();
        for (i, bi) in bis.iter().enumerate() {
            // `BinderInfo.instImplicit` = 3.
            if lean_types::BoxedApi::get(bi) as u8 == 3 {
                if let Some(x) = mvars.iter().nth(i) {
                    pending.push(lean_calls::lean::expr::mvar_id_bang(x));
                }
            }
        }
        pending.reverse();
        lean_calls::lean::elab::synthetic_m_vars::synthesize_pending(m, List::from_vec(pending))
    })
}
