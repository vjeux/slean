//! Port of the `CoreM` bridges of Lean v4.36.0's `src/Lean/Elab/Command.lean` (Copyright
//! Microsoft Corporation, Apache 2.0): `runCore`, which runs a `CoreM` action on a context and
//! state made from the command's, and `liftCommandElabM`, which runs a `CommandElabM` action from
//! `CoreM`, each folding the other monad's results back as Lean does. Module handed to meta-match
//! by frontend (Dec 11).

use lean_obj::closure::Closure;
use lean_obj::monad::{Layer, LeanRef, MonadHandle as _};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::core_m::{Cold, ColdApi, ContextApi as _, StateApi as _};
use lean_types::lean::elab::command::scope::{Scope, ScopeApi};
use lean_types::lean::elab::command::{ContextApi, StateApi};
use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::util::trace::{TraceElemApi, TraceStateApi};
use lean_types::monad::{CommandM, CoreM};
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

/// `Option.get opts maxRecDepth`.
fn max_rec_depth_of(opts: &lean_types::lean::data::options::Options) -> Nat {
    use lean_types::lean::data::options::OptionApi as _;
    let o = crate::lean_globals::lean::util::rec_depth::MAX_REC_DEPTH.get();
    let default = o.def_value().to_small().unwrap_or(usize::MAX);
    Nat::from_u64(crate::core::rt::options::get_nat(opts, o.name(), default) as u64)
}

/// `{}` of `PersistentHashMap`.
fn phm_empty<K: Value + lean_containers::Key, V: Value>()
-> lean_types::lean::data::persistent_hash_map::PersistentHashMap<K, V> {
    use lean_containers::PersistentHashMapExt as _;
    lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty()
}

/// `runCore x`: `x` run on a `CoreM` context and state made from the command's: its file,
/// reference, recursion depth, macro scope, cancellation token and scope (options, namespace,
/// open declarations), the environment with its kernel diagnostics reset, its generators and
/// traces, the info state's lazy assignments (empty info trees and assignment), and fresh caches
/// and messages. `CoreM.run` (`withConsistentCtx`) adds the inherited trace options, the option
/// flags, `maxRecDepth.get options` and the environment's diagnostics setting. On success, the
/// command state takes back the environment, generators, macro scope, traces (their references
/// replaced by the command's), snapshot tasks and lazy assignments, and appends the info trees and
/// messages; an exception leaves the command state as it was.
pub fn run_core(m: &mut CommandM<'_>, x: Obj) -> R<Obj> {
    // version-diff 4.36..4.37 (V4_37): the Core context gets v4.37 `checkDeprecated` where it is built
    // (`if_else_ge_4_37!`).
    run_core_with(m, |core| {
        Closure::cast_ref(&x)
            .call(core, Vec::new())
            .map_err(Exception::from_obj)
    })
}

/// [`run_core`] of a Rust `CoreM` action: the same contexts, states and merge, without making the
/// action a Lean closure (Rust callers such as `liftTermElabM` call this directly).
pub fn run_core_with<A>(m: &mut CommandM<'_>, x: impl FnOnce(&mut CoreM<'_>) -> R<A>) -> R<A> {
    let s = m.get_state();
    let ctx = m.ctx().clone();
    let heartbeats = lean_calls::init::system::io::get_num_heartbeats();
    let env = crate::env::environment::kernel_reset_diag_env(s.env().clone());
    let scope: Scope = s.scopes().iter().next().cloned().unwrap_or_else(|| {
        Scope::from_obj(
            crate::lean_globals::lean::elab::command::scope::INST_INHABITED_SCOPE
                .get()
                .clone()
                .into_obj(),
        )
    });
    // `MonadQuotation.getMainModule`: the context's quotation context, else the main module.
    let quot = match ctx.quot_context_q().get() {
        Some(n) => n.clone(),
        None => crate::elab::command::get_main_module(m)?,
    };
    let opts = scope.opts().clone();
    let inherited = LeanRef::<Obj>::new(
        crate::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS
            .get()
            .clone(),
    )
    .expect("inheritedTraceOptions is a reference")
    .get();
    let flags = crate::env::core_m::option_flags_of_options(&opts);
    // `CoreM.run`'s `withOptions id`: the options and flags as they are, `maxRecDepth` from them.
    let cold = lean_types::compat::core_cold_mk(
        ctx.file_name().clone(),
        ctx.file_map().clone(),
        opts.clone(),
        max_rec_depth_of(&opts),
        scope.curr_namespace().clone(),
        scope.open_decls().clone(),
        heartbeats,
        crate::env::core_m::get_max_heartbeats(&opts),
        quot,
        ctx.curr_macro_scope().clone(),
        ctx.cancel_tk_q().clone(),
        Value::from_obj(inherited),
    );
    let core_ctx = lean_types::compat::core_ctx_mk(
        cold,
        ctx.curr_rec_depth().clone(),
        ctx.r#ref().clone(),
        flags,
        ctx.suppress_elab_errors(),
        false,
    );
    // v4.37's `checkDeprecated := ctx.checkDeprecated`: the command's (`Command.withoutCheckDeprecated`
    // turns it off for generated code such as `declare_config_elab`'s, tests/elab/deprecated_config).
    let core_ctx = slean_version::if_else_ge_4_37!({{
        use lean_types::lean::elab::command::ContextApi as _;
        lean_types::compat::core_ctx_with_check_deprecated(core_ctx, ctx.check_deprecated())
    }} else {
        core_ctx
    });
    let info: InfoState = s.info_state().clone();
    let core_info = InfoState::mk(
        info.enabled(),
        phm_empty(),
        info.lazy_assignment().clone(),
        ::lean_obj::retype(crate::data::data::persistent_array::empty()),
    );
    let recorded_deps: Obj = slean_version::if_else_ge_4_36!({
        lean_types::compat::recorded_deps_mk(
            LArray::new(),
            crate::lean_globals::lean::data::options::EMPTY.get().clone(),
            LArray::new(),
            Nat::small(0),
            Nat::small(0),
            Nat::small(0),
        )
        .into_obj()
    } else {
        Obj::boxed(0)
    });
    let core_state = lean_types::compat::core_state_mk(
        env,
        s.next_macro_scope().clone(),
        s.ngen().clone(),
        s.aux_decl_n_gen().clone(),
        s.trace_state().clone(),
        lean_types::lean::core_m::Cache::mk(phm_empty(), phm_empty()),
        recorded_deps,
        crate::lean_globals::lean::message::EMPTY.get().clone(),
        core_info,
        s.snapshot_tasks().clone(),
    );
    let cmd_ref = ctx.r#ref().clone();
    let (r, core_s) = Layer::run(&core_ctx, core_state, m.inner_mut().reborrow(), |c2| {
        let mut c3 = c2.reborrow();
        let core: &mut CoreM<'_> = &mut c3;
        // `withOptionsUnrestricted`: the environment's diagnostics set to the option's.
        let diag = flags & 512 != 0;
        if core.with_state(|cs| crate::env::environment::kernel_is_diagnostics_enabled(cs.env()))
            != diag
        {
            core.state().update(|cs| {
                let env = crate::env::environment::kernel_enable_diag(cs.env().clone(), diag);
                cs.with_env(env)
            });
        }
        x(core)
    });
    let a = r?;
    let core_s: lean_types::lean::core_m::State = core_s;
    m.state().update(|s| {
        let info = s.info_state().clone();
        let trees = crate::data::data::persistent_array::append(
            info.trees().clone(),
            core_s.info_state().trees(),
        );
        let info = info
            .with_trees(trees)
            .with_lazy_assignment(core_s.info_state().lazy_assignment().clone());
        let traces = crate::data::data::persistent_array::to_array(core_s.trace_state().traces());
        let mut mapped = ::lean_obj::retype(crate::data::data::persistent_array::empty());
        for t in traces.iter() {
            let r = slean_init::core_data::init::prelude::replace_ref(t.r#ref(), &cmd_ref);
            mapped = crate::data::data::persistent_array::push(mapped, t.clone().with_ref(r));
        }
        let trace_state = s.trace_state().clone().with_traces(mapped);
        let messages = crate::data::vocab::message::message_log_append(
            s.messages().clone(),
            core_s.messages().clone(),
        );
        s.with_env(core_s.env().clone())
            .with_next_macro_scope(core_s.next_macro_scope().clone())
            .with_ngen(core_s.ngen().clone())
            .with_aux_decl_n_gen(core_s.aux_decl_n_gen().clone())
            .with_info_state(info)
            .with_trace_state(trace_state)
            .with_snapshot_tasks(core_s.snapshot_tasks().clone())
            .with_messages(messages)
    });
    Ok(a)
}

/// `liftCommandElabMCore cmd throwOnError`: `cmd` run from `CoreM` on a command context and state
/// made from Core's (one scope with Core's options, no snapshot, empty messages, traces and info
/// trees). Core's state takes back the environment, generators and macro scope and appends the
/// traces; with `throwOnError`, the first error message is thrown (the info trees and messages not
/// carried over); otherwise the info trees and messages are appended.
pub fn lift_command_elab_m_core(core: &mut CoreM<'_>, cmd: Obj, throw_on_error: bool) -> R<Obj> {
    use lean_types::lean::core_m::ColdApi as _;
    let s = core.get_state();
    let ctx = core.ctx().clone();
    let cold = ctx.to_cold().clone();
    let cmd_ctx = lean_types::compat::command_context_mk(
        cold.file_name().clone(),
        cold.file_map().clone(),
        ctx.curr_rec_depth().clone(),
        Value::from_obj(Nat::small(0).into_obj()),
        lean_types::List::nil(),
        lean_types::Option::none(),
        cold.curr_macro_scope().clone(),
        ctx.r#ref().clone(),
        lean_types::Option::none(),
        cold.cancel_tk_q().clone(),
        ctx.suppress_elab_errors(),
    );
    // v4.37 forwards Core's `checkDeprecated` (Lean/Elab/Command.lean's `liftCommandElabMCore`).
    let cmd_ctx = slean_version::if_else_ge_4_37!({{
        use lean_types::lean::elab::command::ContextApi as _;
        cmd_ctx.with_check_deprecated(ctx.check_deprecated())
    }} else {
        cmd_ctx
    });
    let scope = Scope::mk(
        LString::new(""),
        cold.options().clone(),
        Name::anonymous(),
        lean_types::List::nil(),
        lean_types::List::nil(),
        LArray::new(),
        LArray::new(),
        lean_types::List::nil(),
        lean_types::List::nil(),
        false,
        false,
        false,
        lean_types::List::nil(),
    );
    let info = InfoState::mk(
        s.info_state().enabled(),
        phm_empty(),
        phm_empty(),
        ::lean_obj::retype(crate::data::data::persistent_array::empty()),
    );
    let empty_msg = crate::lean_globals::lean::message::EMPTY.get().clone();
    let empty_name_set = Value::from_obj(
        crate::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
            .get()
            .clone()
            .into_obj(),
    );
    let trace_state = lean_types::lean::util::trace::TraceState::mk(
        0,
        ::lean_obj::retype(crate::data::data::persistent_array::empty()),
    );
    let cmd_state = slean_version::if_else_ge_4_35!({
        lean_types::lean::elab::command::State::mk(
            s.env().clone(),
            empty_msg,
            lean_types::List::from_vec(vec![scope]),
            empty_name_set,
            s.next_macro_scope().clone(),
            cold.max_rec_depth().clone(),
            s.ngen().clone(),
            s.aux_decl_n_gen().clone(),
            info,
            trace_state,
            LArray::new(),
            lean_types::Option::none(),
            LArray::new(),
        )
    } else {
        slean_version::if_else_ge_4_34!({
            lean_types::lean::elab::command::State::mk(
                s.env().clone(),
                empty_msg,
                lean_types::List::from_vec(vec![scope]),
                empty_name_set,
                s.next_macro_scope().clone(),
                cold.max_rec_depth().clone(),
                s.ngen().clone(),
                s.aux_decl_n_gen().clone(),
                info,
                trace_state,
                LArray::new(),
                lean_types::Option::none(),
            )
        } else {
            lean_types::lean::elab::command::State::mk(
                s.env().clone(),
                empty_msg,
                lean_types::List::from_vec(vec![scope]),
                empty_name_set,
                s.next_macro_scope().clone(),
                cold.max_rec_depth().clone(),
                s.ngen().clone(),
                s.aux_decl_n_gen().clone(),
                info,
                trace_state,
                LArray::new(),
            )
        })
    });
    let (r, cs) = Layer::run(&cmd_ctx, cmd_state, core.inner_mut().reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        let m: &mut CommandM<'_> = &mut m3;
        Closure::cast_ref(&cmd)
            .call(m, Vec::new())
            .map_err(Exception::from_obj)
    });
    let a = r?;
    let cs: lean_types::lean::elab::command::State = cs;
    core.state().update(|s| {
        let traces = crate::data::data::persistent_array::append(
            s.trace_state().traces().clone(),
            cs.trace_state().traces(),
        );
        let trace_state = s.trace_state().clone().with_traces(traces);
        s.with_env(cs.env().clone())
            .with_next_macro_scope(cs.next_macro_scope().clone())
            .with_ngen(cs.ngen().clone())
            .with_aux_decl_n_gen(cs.aux_decl_n_gen().clone())
            .with_trace_state(trace_state)
    });
    if throw_on_error {
        use lean_types::lean::message::BaseMessageApi as _;
        let msgs = crate::data::vocab::message::to_array(cs.messages());
        if let Some(err) = msgs
            .iter()
            .find(|msg| msg.severity() == lean_types::lean::message::MessageSeverity::Error)
        {
            return crate::elab::throw::throw_error(core, err.data().clone());
        }
    }
    core.state().update(|s| {
        let info = s.info_state().clone();
        let trees = crate::data::data::persistent_array::append(
            info.trees().clone(),
            cs.info_state().trees(),
        );
        let messages = crate::data::vocab::message::message_log_append(
            s.messages().clone(),
            cs.messages().clone(),
        );
        s.with_info_state(info.with_trees(trees))
            .with_messages(messages)
    });
    Ok(a)
}

/// `liftCommandElabM cmd throwOnError`: `cmd` under `observing` (so its state is threaded back to
/// `CoreM` even when it throws; `Command.tryCatch` lets an interrupt through), its exception
/// rethrown after.
pub fn lift_command_elab_m(core: &mut CoreM<'_>, cmd: Obj, throw_on_error: bool) -> R<Obj> {
    use lean_types::init::prelude::{Except, ExceptApi as _, ExceptView};
    let obs = Closure::from_monadic_fn_with::<lean_types::monad::CommandFamily>(
        vec![cmd],
        0,
        |m, caps, _| match Closure::cast_ref(&caps[0]).call(m, Vec::new()) {
            Ok(a) => Ok(Except::<Exception, Obj>::ok(a).into_obj()),
            Err(e) => {
                let ex = Exception::from_obj(e.clone());
                if crate::env::exception::is_interrupt(&ex) {
                    Err(e)
                } else {
                    Ok(Except::<Exception, Obj>::error(ex).into_obj())
                }
            }
        },
    );
    let r = lift_command_elab_m_core(core, obs.into_obj(), throw_on_error)?;
    match Except::<Exception, Obj>::from_obj(r).view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.clone()),
        _ => unreachable!("Except has two constructors"),
    }
}

/// The entries at their compiled signatures.
pub mod entries {
    use super::*;

    pub fn run_core(m: &mut CommandM<'_>, x: Obj) -> R<Obj> {
        super::run_core(m, x)
    }
    pub fn lift_command_elab_m_core(
        core: &mut CoreM<'_>,
        cmd: Obj,
        throw_on_error: bool,
    ) -> R<Obj> {
        super::lift_command_elab_m_core(core, cmd, throw_on_error)
    }
    pub fn lift_command_elab_m(core: &mut CoreM<'_>, cmd: Obj, throw_on_error: bool) -> R<Obj> {
        super::lift_command_elab_m(core, cmd, throw_on_error)
    }
}
