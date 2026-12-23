//! Port of Lean v4.37.0's `Lean.Linter.TacticTypeCheck` (src/Lean/Linter/TacticTypeCheck.lean,
//! Copyright Lean FRO, LLC, Apache 2.0): the off-by-default `linter.tacticCheckInstances`, which
//! type-checks every tactic goal at `.implicit` transparency (after `.default`) and names the
//! semireducible non-instance definitions unfolded only at `.default` as candidates for
//! `@[implicit_reducible]`.

use crate::core::rt::names::name;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::meta_types::TransparencyMode;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::elab::command::Linter;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::lean::message::{MessageData, MessageDataApi as _};
use lean_types::monad::{CommandM, MetaM};
use lean_types::prelude::*;
use slean_rt::containers::persistent_array::PersistentArrayExt as _;

type R<T> = Result<T, Exception>;

/// `_private.Lean.Linter.TacticTypeCheck.0.<parts>` (the module's declarations are private).
fn private_name(parts: &[&str]) -> Name {
    let m = name(&["_private", "Lean", "Linter", "TacticTypeCheck"]);
    parts.iter().fold(Name::num(m, Nat::small(0)), |p, s| {
        Name::str(p, LString::new(s))
    })
}

fn s(t: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(t))
}

lean_obj::global! {
    /// `linter.tacticCheckInstances : Lean.Option Bool` (private).
    pub static LINTER_TACTIC_CHECK_INSTANCES: Obj =
        "l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_linter_tacticCheckInstances";
}

/// `register_builtin_option linter.tacticCheckInstances : Bool`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.TacticTypeCheck.0.Lean.Linter.initFn._@.Lean.Linter.TacticTypeCheck.2385551297._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_linter_tactic_check_instances()
-> Result<lean_types::lean::data::options::Option<Obj>, IoError> {
    crate::data::data::options::register_builtin_bool_option(
        name(&["linter", "tacticCheckInstances"]),
        false,
        "enable the linter that type-checks every tactic goal at `.implicit` transparency",
        private_name(&["Lean", "Linter", "linter", "tacticCheckInstances"]),
    )
}

/// `tacticCheckInstances : Linter` (private): `run` is [`run`].
pub fn tactic_check_instances() -> Linter {
    use lean_types::lean::elab::command::LinterApi as _;
    let run = Closure::from_monadic_fn::<lean_types::monad::CommandFamily>(1, |m, mut args| {
        let stx = Syntax::from_obj(args.pop().expect("one argument"));
        run(m, &stx)
            .map(|()| Obj::boxed(0))
            .map_err(Value::into_obj)
    });
    Linter::mk(
        run.into_obj(),
        private_name(&["Lean", "Linter", "tacticCheckInstances"]),
    )
}

/// `builtin_initialize addLinter tacticCheckInstances`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.TacticTypeCheck.0.Lean.Linter.initFn._@.Lean.Linter.TacticTypeCheck.490307252._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_add_linter() -> Result<(), IoError> {
    crate::elab::command::add_linter(tactic_check_instances()).map(drop)
}

/// `liftIO`: an I/O error becomes an error at the command's reference.
fn lift_io<T>(m: &CommandM<'_>, r: Result<T, IoError>) -> R<T> {
    use lean_types::lean::elab::command::ContextApi as _;
    use lean_types::lean::exception::ExceptionApi as _;
    r.map_err(|e| {
        let msg = {
            use lean_types::init::data::format::basic::{Format, FormatApi};
            crate::data::vocab::message::message_of_format(Format::text(
                slean_init::system::init::system::io_error::to_string(e),
            ))
        };
        Exception::error(m.ctx().r#ref().clone(), msg)
    })
}

/// `withOptions f x` at `MetaM` (`CoreM`'s instance lifted: inside a computation recording its
/// dependencies `f` is the instance's `reportViolation`).
fn with_options_meta<T>(
    m: &mut MetaM<'_>,
    f: impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options,
    k: &dyn Fn(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    if lean_types::lean::core_m::ContextApi::is_recording_deps(m.inner().ctx()) {
        return crate::meta::synth_instance::with_options_unrestricted_meta(
            m,
            crate::env::globals::core_report_violation,
            k,
        );
    }
    crate::meta::synth_instance::with_options_unrestricted_meta(m, f, k)
}

/// `try x catch _ => …` at `MetaM` (`Core.tryCatch`: interrupts and runtime exceptions
/// propagate): `Ok(Err(e))` when `x` threw `e`.
fn try_meta<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<Result<T, Exception>> {
    match x(m) {
        Ok(v) => Ok(Ok(v)),
        Err(e)
            if lean_obj::except::LeanException::is_interrupt(&e)
                || lean_obj::except::LeanException::is_runtime(&e) =>
        {
            Err(e)
        }
        Err(e) => Ok(Err(e)),
    }
}

/// The unfold counters of the `MetaM` state's diagnostics.
fn unfold_counter(m: &mut MetaM<'_>) -> Obj {
    use lean_types::lean::meta::basic::{DiagnosticsApi as _, StateApi as _};
    m.with_state(|s: &lean_types::lean::meta::basic::State| s.diag().unfold_counter().clone())
}

/// `checkGoal kind g`.
fn check_goal(m: &mut MetaM<'_>, kind: &str, g: &MVarId) -> R<Option<MessageData>> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::meta::basic::StateApi as _;
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    let mctx = m.mctx();
    let Some(mdecl) = crate::data::vocab::metavar_context::find_decl_q(&mctx, g)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let target = m.instantiate_mvars(mdecl.r#type().clone());
    let orig_diag = m.with_state(|s: &lean_types::lean::meta::basic::State| s.diag().clone());
    let diag_name = name(&["diagnostics"]);
    let kind = kind.to_string();
    let result = m.with_local_context(mdecl.lctx().clone(), LArray::new(), |m| {
        with_options_meta(
            m,
            |o| crate::core::rt::imports::options_set_bool(o, diag_name.clone(), true),
            &|m| -> R<Option<MessageData>> {
                // Not even type-correct at `.default`: a different problem.
                if try_meta(m, |m| crate::meta::check::check(m, &target, TransparencyMode::Default))?
                    .is_err()
                {
                    return Ok(None);
                }
                let counter_default = unfold_counter(m);
                let d = orig_diag.clone();
                m.state()
                    .update(|s: lean_types::lean::meta::basic::State| s.with_diag(d));
                let e = match try_meta(m, |m| {
                    crate::meta::check::check(m, &target, TransparencyMode::Implicit)
                })? {
                    Ok(()) => return Ok(None),
                    Err(e) => e,
                };
                let counter_inst = unfold_counter(m);
                // `Meta.subCounters counterDefault counterInst`
                type Counters =
                    lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, Nat>;
                let new: Counters = Value::from_obj(counter_default);
                let old: Counters = Value::from_obj(counter_inst);
                let mut diff: Counters = Counters::empty();
                let entries: Vec<(Name, Nat)> =
                    slean_rt::containers::phash_map::raw::foldl(new.obj(), Vec::new(), |mut acc, k, v| {
                        acc.push((Name::from_obj(k.clone()), Nat::from_obj(v.clone())));
                        acc
                    });
                for (k, v) in entries {
                    let v = match old.find(&k) {
                        Some(o) => v.sub(o),
                        None => v,
                    };
                    diff = diff.insert(k, v);
                }
                let env = m.inner().env().clone();
                // `diff.toList` conses each entry in fold order: the list runs backwards.
                let listed: Vec<(Name, Nat)> =
                    slean_rt::containers::phash_map::raw::foldl(diff.obj(), Vec::new(), |mut acc, k, v| {
                        acc.push((Name::from_obj(k.clone()), Nat::from_obj(v.clone())));
                        acc
                    });
                let mut candidates: Vec<MessageData> = Vec::new();
                for (n, count) in listed.into_iter().rev() {
                    if count > Nat::small(0)
                        && matches!(
                            crate::env::reducibility_attrs::get_reducibility_status_core(&env, &n),
                            lean_types::lean::reducibility_attrs::ReducibilityStatus::Semireducible
                        )
                        && !crate::meta::instances::is_instance_core(&env, &n)
                    {
                        candidates.push(crate::data::vocab::message_format::of_const_name_port(n, false));
                    }
                }
                if candidates.is_empty() {
                    return Ok(None);
                }
                let remedy = match kind.as_str() {
                    "initial" => s("consider rephrasing the goal or marking"),
                    _ => s("consider using propositional rewriting or marking"),
                };
                let line = crate::data::vocab::message::message_of_format(
                    <lean_types::init::data::format::basic::Format as lean_types::init::data::format::basic::FormatApi>::line(),
                );
                let joined = crate::data::vocab::message::message_join_sep(List::from_vec(candidates), line);
                let parts = vec![
                    s(&kind),
                    s(" tactic goal is not type-correct at `.implicit` transparency; "),
                    remedy,
                    s(" some of the following as `@[implicit_reducible]`:"),
                    crate::data::vocab::message::indent_d(joined),
                    s("\nFull error:"),
                    crate::data::vocab::message::indent_d(crate::env::exception::to_message_data(e)),
                ];
                Ok(parts.into_iter().reduce(MessageData::compose))
            },
        )
    });
    // Always restore the original diagnostics snapshot.
    m.state()
        .update(|s: lean_types::lean::meta::basic::State| s.with_diag(orig_diag));
    result
}

/// `check kind goals`: the first goal's failure.
fn check_goals(m: &mut MetaM<'_>, kind: &str, goals: &List<MVarId>) -> R<Option<MessageData>> {
    for g in goals.iter() {
        if let Some(msg) = check_goal(m, kind, g)? {
            return Ok(Some(msg));
        }
    }
    Ok(None)
}

/// `ctx.runMetaM {} (check kind goals)`.
fn run_check(
    m: &CommandM<'_>,
    ctx: lean_types::lean::elab::info_tree::types::ContextInfo,
    kind: &'static str,
    goals: List<MVarId>,
) -> R<Option<MessageData>> {
    let x = Closure::from_monadic_fn_local::<lean_types::monad::MetaFamily>(0, move |m, _| {
        check_goals(m, kind, &goals)
            .map(|r| lean_types::Option::from_option(r).into_obj())
            .map_err(Value::into_obj)
    });
    let r = crate::elab::info_tree::main::context_info_run_meta_m(
        ctx,
        crate::core::rt::imports::local_context_empty(),
        x.into_obj(),
    );
    let r = lift_io(m, r)?;
    Ok(lean_types::Option::<MessageData>::from_obj(r)
        .get()
        .cloned())
}

/// `tacticCheckInstances.run cmdStx`: with the option set, every tactic node of the command's
/// info trees (children first) has its goals before, then after, checked; the first failure is
/// reported and the rest of the command left alone.
pub fn run(m: &mut CommandM<'_>, _cmd_stx: &Syntax) -> R<()> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfoApi as _, ContextInfoApi as _, ElabInfoApi as _, InfoStateApi as _,
        InfoView, TacticInfoApi as _,
    };
    let opts = m
        .with_state(|st| st.scopes().iter().next().cloned())
        .expect("scopes")
        .opts()
        .clone();
    // `linter.tacticCheckInstances.getM` (not `linter.all`: a debugging linter).
    if !crate::data::data::options::get(
        &opts,
        crate::lean_globals::lean::linter::tactic_type_check::LINTER_TACTIC_CHECK_INSTANCES.get(),
    ) {
        return Ok(());
    }
    let trees: Vec<lean_types::lean::elab::info_tree::types::InfoTree> = m.with_state(|st| {
        st.info_state().trees().foldl(Vec::new(), |mut v, t| {
            v.push(t.clone());
            v
        })
    });
    let mut warned = false;
    for tree in &trees {
        crate::elab::linter::info_util::visit_m_post(tree, None, &mut |ci, info, _| -> R<()> {
            if warned {
                return Ok(());
            }
            let InfoView::OfTacticInfo { i: ti } = info.view() else {
                return Ok(());
            };
            let with_mctx = |mctx: lean_types::lean::metavar_context::MetavarContext| {
                let cci = ci.to_command_context_info().clone().with_mctx(mctx);
                ci.clone().with_to_command_context_info(cci)
            };
            let ctx_before = with_mctx(ti.mctx_before().clone());
            let ctx_after = with_mctx(ti.mctx_after().clone());
            let failure = match run_check(m, ctx_before, "initial", ti.goals_before().clone())? {
                Some(msg) => Some(msg),
                None => run_check(m, ctx_after, "produced", ti.goals_after().clone())?,
            };
            if let Some(msg) = failure {
                warned = true;
                let opt =
                    lean_types::lean::data::options::Option::<lean_types::Boxed<bool>>::cast_ref(
                        LINTER_TACTIC_CHECK_INSTANCES.get(),
                    );
                log_lint(m, opt, ti.to_elab_info().stx().clone(), msg)?;
            }
            Ok(())
        })?;
    }
    Ok(())
}

/// `logLint linterOption stx msg` at `CommandElabM` (the generic function over CommandElabM's
/// instances).
fn log_lint(
    m: &mut CommandM<'_>,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    stx: Syntax,
    msg: MessageData,
) -> R<()> {
    let act = crate::elab::linter::init::log_lint_generic(
        crate::lean_globals::lean::elab::command::INST_MONAD_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_LOG_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_ADD_MESSAGE_CONTEXT_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_OPTIONS_COMMAND_ELAB_M
            .get()
            .clone(),
        opt,
        stx,
        msg,
    );
    <Closure as Value>::from_obj(act)
        .into_call(m, Vec::new())
        .map(drop)
        .map_err(Value::from_obj)
}

/// Port entries of `Lean.Linter.TacticTypeCheck`.
pub mod entries {
    /// `tacticCheckInstances` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.TacticTypeCheck.0.Lean.Linter.tacticCheckInstances",
        module = "Lean.Linter.TacticTypeCheck"
    )]
    pub fn tactic_check_instances() -> lean_types::lean::elab::command::Linter {
        super::tactic_check_instances()
    }
}
