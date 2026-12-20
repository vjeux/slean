//! Port of Lean v4.37.0's `src/Lean/Meta/Basic.lean` (Copyright Microsoft Corporation, Apache 2.0)
//! on SAFETY.md's safe API: the realization helpers. `setAllDiagRanges` moves a realization's
//! diagnostics to the caller's range, recursively through the snapshot tree's tasks.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps as _};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::lean::data::position::Position;
use lean_types::lean::language::basic::{Diagnostics, Snapshot, SnapshotTask, SnapshotTree};

type Message = lean_types::lean::message::BaseMessage<lean_types::lean::message::MessageData>;

/// The private declaration name `_private.Lean.Meta.Basic.0.Lean.Meta.setAllDiagRanges`
/// (`Snapshot.desc`'s default there, `decl_name%.toString`).
fn set_all_diag_ranges_decl_name() -> lean_types::init::prelude::Name {
    let n = Name::str(Name::anonymous(), lean_obj::LString::new("_private"));
    let n = Name::str(n, lean_obj::LString::new("Lean"));
    let n = Name::str(n, lean_obj::LString::new("Meta"));
    let n = Name::str(n, lean_obj::LString::new("Basic"));
    let n = Name::num(n, Nat::small(0));
    let n = Name::str(n, lean_obj::LString::new("Lean"));
    let n = Name::str(n, lean_obj::LString::new("Meta"));
    Name::str(n, lean_obj::LString::new("setAllDiagRanges"))
}

/// `setAllDiagRanges snap pos endPos` (private): every unreported message of the node moved to
/// `pos`–`endPos` in fresh diagnostics (`Diagnostics.ofMessageLog`, a new interactive slot); the
/// node's other fields take `Snapshot`'s defaults; each child loses its syntax and maps its task
/// through this function (`BaseIO.mapTask`, default priority, not sync).
pub fn set_all_diag_ranges(
    snap: &SnapshotTree,
    pos: &Position,
    end_pos: &Position,
) -> SnapshotTree {
    let msg_log = snap.element().diagnostics().msg_log().clone();
    let set_range = Closure::from_fn_with(
        vec![pos.clone().into_obj(), end_pos.clone().into_obj()],
        1,
        |caps, args| {
            let pos = Position::cast_ref(&caps[0]).clone();
            let end_pos = Position::cast_ref(&caps[1]).clone();
            let diag = Message::from_obj(args.into_iter().next().expect("one argument"));
            diag.with_pos(pos)
                .with_end_pos(lean_types::Option::some(end_pos))
                .into_obj()
        },
    );
    let unreported = lean_obj::retype(crate::data::data::persistent_array::map(
        set_range.into_obj(),
        lean_obj::retype(msg_log.unreported().clone()),
    ));
    let msg_log = msg_log.with_unreported(unreported);
    // `Diagnostics.ofMessageLog msgLog`: `{ msgLog, interactiveDiagsRef? := some (← IO.mkRef none) }`.
    let slot: lean_types::init::system::st::Ref<Obj, lean_types::Option<Obj>> =
        lean_types::externs::init::system::st::prim_mk_ref(lean_types::Option::none());
    let diagnostics = Diagnostics::mk(msg_log, lean_types::Option::some(slot.into_obj()));
    let element = Snapshot::mk(
        slean_init::core_data::init::data::to_string::name::name_to_string(
            set_all_diag_ranges_decl_name(),
            true,
        ),
        diagnostics,
        lean_types::Option::none(),
        {
            use lean_types::lean::util::trace::TraceStateApi as _;
            use slean_rt::containers::PersistentArrayExt as _;
            lean_types::lean::util::trace::TraceState::mk(
                0,
                lean_types::lean::data::persistent_array::PersistentArray::empty(),
            )
        },
        false,
    );
    let children = snap
        .children()
        .iter()
        .map(|task: &SnapshotTask<SnapshotTree>| {
            let f = Closure::from_fn_with(
                vec![pos.clone().into_obj(), end_pos.clone().into_obj()],
                2,
                |caps, args| {
                    let pos = Position::cast_ref(&caps[0]);
                    let end_pos = Position::cast_ref(&caps[1]);
                    let child = SnapshotTree::cast_ref(&args[0]);
                    set_all_diag_ranges(child, pos, end_pos).into_obj()
                },
            );
            let t: lean_types::Task<SnapshotTree> =
                lean_types::externs::init::system::io::base_io_map_task(
                    f.into_obj(),
                    task.task().clone(),
                    Nat::small(0),
                    false,
                );
            task.clone()
                .with_stx_q(lean_types::Option::none())
                .with_task(t)
        })
        .collect();
    SnapshotTree::mk(element, children)
}

lean_obj::import! {
    /// `realizeValue.realizeAndReport realize coreCtx` (private, compiled), applied to its two
    /// leading arguments: the closure `Environment.realizeValue` runs as `env opts`.
    pap fn realize_value_realize_and_report(
        realize: Obj,
        core_ctx: lean_types::lean::core_m::Context,
    ) -> Closure = "l___private_Lean_Meta_Basic_0__Lean_Meta_realizeValue_realizeAndReport___boxed" / 5;
    /// `realizeConst.realizeAndReport constName realize coreCtx` (private, compiled), applied to
    /// its three leading arguments: the closure `Environment.realizeConst` runs as `env opts`.
    pap fn realize_const_realize_and_report(
        const_name: lean_types::init::prelude::Name,
        realize: Obj,
        core_ctx: lean_types::lean::core_m::Context,
    ) -> Closure = "l___private_Lean_Meta_Basic_0__Lean_Meta_realizeConst_realizeAndReport___boxed" / 6;
}

crate::static_name! {
    C_REALIZE_CONST = "Meta.realizeConst";
}

/// An I/O error lifted into `MetaM` (`liftIOCore`): an error at the current reference with the
/// error's text.
fn io_error_exception(
    m: &MetaM<'_>,
    err: lean_types::init::system::io_error::Error,
) -> lean_types::lean::exception::Exception {
    use lean_types::lean::core_m::ContextApi as _;
    use lean_types::lean::exception::ExceptionApi as _;
    let r#ref = m.inner().ctx().r#ref().clone();
    let msg = crate::data::vocab::message_format::string_to_message_data_port(
        slean_init::system::init::system::io_error::to_string(err),
    );
    lean_types::lean::exception::Exception::error(r#ref, msg)
}

/// Runs the Lean action `k : MetaM α`.
fn run_action(m: &mut MetaM<'_>, k: &Obj) -> MetaResult<Obj> {
    Closure::cast_ref(k)
        .call(m, Vec::new())
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// The panic of an `unreachable!` in `realizeValue` at `line:col`, then MetaM's default
/// exception.
fn realize_value_unreachable<T>(line: u32, col: u32) -> MetaResult<T> {
    use lean_types::init::prelude::InhabitedApi as _;
    let _: Nat = lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(Nat::small(0)),
        lean_obj::LString::new(&format!(
            "PANIC at Lean.Meta.realizeValue Lean.Meta.Basic:{line}:{col}: unreachable code has been reached"
        )),
    );
    Err(
        crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
            .get()
            .default()
            .clone(),
    )
}

/// The Core context `realizeValue` and `realizeConst` hand to their realization:
/// `{ fileName, fileMap, initHeartbeats }`, every other field at `Core.Context`'s default.
fn realization_core_context(m: &MetaM<'_>) -> lean_types::lean::core_m::Context {
    use lean_types::init::prelude::InhabitedApi as _;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let cold = m.inner().ctx().to_cold();
    let file_name = cold.file_name().clone();
    let file_map = cold.file_map().clone();
    // `initHeartbeats := (← IO.getNumHeartbeats)`.
    let init_heartbeats = lean_types::externs::init::system::io::get_num_heartbeats();
    let opts = crate::lean_globals::lean::data::options::INST_INHABITED
        .get()
        .default()
        .clone();
    let cold = lean_types::lean::core_m::Cold::mk(
        file_name,
        file_map,
        opts.clone(),
        Nat::small(1000),
        lean_types::init::prelude::Name::anonymous(),
        lean_types::List::nil(),
        init_heartbeats,
        crate::env::core_m::get_max_heartbeats(&opts),
        lean_types::init::prelude::Name::anonymous(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
        lean_types::Option::none(),
        {
            use slean_rt::containers::HashSetExt as _;
            lean_types::lean_std::data::hash_set::basic::HashSet::empty()
        },
    );
    lean_types::lean::core_m::Context::mk(
        cold,
        Nat::small(0),
        lean_types::init::prelude::Syntax::missing(),
        crate::env::core_m::option_flags_of_options(&opts),
        false,
        lean_types::lean::core_m::DeprecationCheck::All,
        false,
    )
}

/// `Core.logSnapshotTask (.finished none snap)` with the snapshot's diagnostics moved to the
/// current reference's range, when it has one.
fn log_realization_snapshot(m: &mut MetaM<'_>, snap: SnapshotTree) -> MetaResult<()> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::syntax::RangeApi as _;
    let mut snap = snap;
    let r#ref = m.inner().ctx().r#ref().clone();
    if let Some(range) = crate::data::vocab::syntax::get_range_q(&r#ref, false).get() {
        let file_map = m.inner().ctx().to_cold().file_map().clone();
        let pos = crate::data::data::position::to_position(file_map.clone(), range.start());
        let end_pos = crate::data::data::position::to_position(file_map, range.stop());
        snap = set_all_diag_ranges(&snap, &pos, &end_pos);
    }
    let task = ::lean_obj::retype(crate::elab::language::basic::finished(
        lean_types::Option::none(),
        ::lean_obj::retype(snap),
    ));
    crate::env::core_m_ops::log_snapshot_task(m.inner_mut(), task)?;
    Ok(())
}

/// `realizeValue forConst key realize` (with its `BEq`, `Hashable` and `TypeName` instances):
/// without realizations enabled for `forConst`, `realize` itself; otherwise the value the
/// environment realizes once per key (`Environment.realizeValue`, running the compiled
/// `realizeAndReport` on `.mk <$> realize` in a fresh Core context), its diagnostics reported here
/// at the current range, its exception rethrown.
#[allow(clippy::too_many_arguments)]
pub fn realize_value(
    m: &mut MetaM<'_>,
    inst_beq: lean_types::init::prelude::BEq<Obj>,
    inst_hashable: lean_types::init::prelude::Hashable<Obj>,
    inst_type_name_key: lean_types::init::dynamic::TypeName<Obj>,
    inst_type_name_val: lean_types::init::dynamic::TypeName<Obj>,
    for_const: lean_types::init::prelude::Name,
    key: Obj,
    realize: Obj,
) -> MetaResult<Obj> {
    use lean_types::lean::meta::basic::RealizeValueResultApi as _;
    let env = m.env();
    if !crate::env::environment::are_realizations_enabled_for_const(&env, &for_const) {
        return run_action(m, &realize);
    }
    let core_ctx = realization_core_context(m);
    // `.mk <$> realize`: the realization's value as a `Dynamic` (run on the realizing thread, so
    // its Lean values are captures, spec 003 FR13).
    let realize_dyn = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![realize, inst_type_name_val.clone().into_obj()],
        0,
        |m, caps, _| {
            let b = Closure::cast_ref(&caps[0]).call(m, Vec::new())?;
            let inst = lean_types::init::dynamic::TypeName::<Obj>::cast_ref(&caps[1]).clone();
            Ok(slean_init::system::init::dynamic::mk_impl(inst, b))
        },
    );
    let report = realize_value_realize_and_report(realize_dyn.into_obj(), core_ctx);
    let res = match crate::env::environment::realize_value(
        inst_beq,
        inst_hashable,
        inst_type_name_key,
        env,
        for_const,
        key,
        report.into_obj(),
    ) {
        Ok(res) => res,
        Err(err) => return Err(io_error_exception(m, err)),
    };
    let Some(res) = slean_init::system::init::dynamic::get_q_impl(
        &res,
        ::lean_obj::retype_ref(
            crate::lean_globals::lean::meta::basic::INST_TYPE_NAME_REALIZE_VALUE_RESULT.get(),
        ),
    )
    .get()
    .cloned()
    .map(::lean_obj::retype::<_, lean_types::lean::meta::basic::RealizeValueResult>) else {
        return realize_value_unreachable(2880, 48);
    };
    if let Some(snap) = res.snap_q().get().cloned() {
        log_realization_snapshot(m, snap)?;
    }
    match res.res_q().view() {
        lean_types::init::prelude::ExceptView::Ok { a0 } => {
            match slean_init::system::init::dynamic::get_q_impl(a0, &inst_type_name_val)
                .get()
                .cloned()
            {
                Some(v) => Ok(v),
                None => realize_value_unreachable(2889, 36),
            }
        }
        lean_types::init::prelude::ExceptView::Error { a0 } => Err(a0.clone()),
        _ => unreachable!("Except: not an Except"),
    }
}

/// `realizeConst forConst constName realize`: nothing when `constName` is already on this
/// environment branch; otherwise, under a `Meta.realizeConst` trace node, the environment realizes
/// the constant once (`Environment.realizeConst`, running the compiled `realizeAndReport` in a
/// fresh Core context). Its kernel exception, when the task yields one, is logged by a snapshot
/// task (`Core.wrapAsyncAsSnapshot`), its diagnostics reported here at the current range, its
/// exception rethrown, and the realized environment set.
pub fn realize_const(
    m: &mut MetaM<'_>,
    for_const: lean_types::init::prelude::Name,
    const_name: lean_types::init::prelude::Name,
    realize: Obj,
) -> MetaResult<()> {
    // Tasks of the environment's own constants and realizations, whose effects a rollback
    // discards with the environment, or which Lean shares across branches anyway: a native
    // `simp` run's journal does not count them (spec 027 FR27).
    slean_rt::refs::spawns_unwatched(move || {
        note_realized(&const_name);
        let _nested = RealizeDepth::enter();
        let env = m.env();
        if crate::env::environment::contains_on_branch(&env, &const_name) {
            return Ok(());
        }
        let cn = const_name.clone();
        crate::core::rt::trace::with_trace_node(
            m,
            C_REALIZE_CONST.get(),
            crate::core::rt::trace::default_trace_result,
            move |_, _| Ok(crate::core::rt::message::of_name(&cn)),
            |m| {
                use lean_types::lean::meta::basic::RealizeConstantResultApi as _;
                let core_ctx = realization_core_context(m);
                let report =
                    realize_const_realize_and_report(const_name.clone(), realize, core_ctx);
                let r = match crate::env::environment::realize_const(
                    env,
                    for_const,
                    const_name,
                    report.into_obj(),
                ) {
                    Ok(r) => r,
                    Err(err) => return Err(io_error_exception(m, err)),
                };
                let env = r.fst().clone();
                let ex_task = r.snd().fst().clone();
                let dyn_ = r.snd().snd().clone();
                // `Core.wrapAsyncAsSnapshot (cancelTk? := none) fun | none => return | some ex =>
                // logError <| ex.toMessageData (← getOptionsUnrestricted)`; the action runs on the
                // task's thread and holds no Lean value.
                let act = Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
                    Vec::new(),
                    1,
                    |m, _caps, args| {
                        use crate::core::rt::core_m::CoreOps as _;
                        let ex: lean_types::Option<lean_types::lean::environment::Exception> =
                            lean_types::Option::from_obj(
                                args.into_iter().next().expect("one argument"),
                            );
                        let Some(ex) = ex.get().cloned() else {
                            return Ok(Obj::boxed(0));
                        };
                        let opts = m.options().clone();
                        let msg =
                            crate::data::vocab::message_format::kernel_exception_to_message_data(
                                ex, opts,
                            );
                        // `logError msg` at CoreM: slean-core's (realizeConst's compiled
                        // specialization is not in the all-Rust binary).
                        crate::core::rt::log::log_error(m, msg)
                            .map(|()| Obj::boxed(0))
                            .map_err(|e| e.into_obj())
                    },
                );
                let ex_act = crate::env::core_m_ops::wrap_async_as_snapshot(
                    m.inner_mut(),
                    act.into_obj(),
                    lean_types::Option::none(),
                    slean_init::core_data::init::data::to_string::name::name_to_string(
                        slean_init::core_data::init::prelude::name_mk_str3(
                            lean_obj::LString::new("Lean"),
                            lean_obj::LString::new("Meta"),
                            lean_obj::LString::new("realizeConst"),
                        ),
                        true,
                    ),
                )?;
                let t: lean_types::Task<SnapshotTree> =
                    lean_types::externs::init::system::io::base_io_map_task(
                        ex_act,
                        ex_task,
                        Nat::small(0),
                        false,
                    );
                // `{ stx? := none, task, cancelTk? := none }`: the default reporting range of no syntax.
                let task = {
                    use lean_types::lean::language::basic::ReportingRangeApi as _;
                    SnapshotTask::mk(
                        lean_types::Option::none(),
                        lean_types::lean::language::basic::ReportingRange::inherit(),
                        lean_types::Option::none(),
                        t,
                    )
                };
                crate::env::core_m_ops::log_snapshot_task(m.inner_mut(), task)?;
                if let Some(res) = slean_init::system::init::dynamic::get_q_impl(
                &dyn_,
                ::lean_obj::retype_ref(
                    crate::lean_globals::lean::meta::basic::INST_TYPE_NAME_REALIZE_CONSTANT_RESULT
                        .get(),
                ),
            )
            .get()
            .cloned()
            .map(::lean_obj::retype::<_, lean_types::lean::meta::basic::RealizeConstantResult>)
            {
                if let Some(snap) = res.snap_q().get().cloned() {
                    log_realization_snapshot(m, snap)?;
                }
                if let Some(e) = res.error_q().get().cloned() {
                    return Err(e);
                }
            }
                crate::meta::imports::meta_modify_env(m, |_| env);
                Ok(())
            },
            true,
            "",
        )
    })
}

/// `{ env }`: the Core state with its declared defaults (as `CoreM.run`'s callers build it).
fn core_state_of(
    env: lean_types::lean::environment::LeanEnvironment,
) -> lean_types::lean::core_m::State {
    use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi as _};
    use lean_types::lean::core_m::{DeclNameGenerator, DeclNameGeneratorApi as _};
    let recorded_deps = crate::lean_globals::lean::core_m::INST_INHABITED_RECORDED_DEPS_DEFAULT
        .get()
        .clone()
        .into_obj();
    lean_types::lean::core_m::State::mk(
        env,
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .add(&Nat::small(1)),
        NameGenerator::mk(
            Name::str(Name::anonymous(), lean_obj::LString::new("_uniq")),
            Nat::small(1),
        ),
        DeclNameGenerator::mk(Name::anonymous(), Nat::small(1), lean_types::List::nil()),
        crate::lean_globals::lean::util::trace::INST_INHABITED_TRACE_STATE_DEFAULT
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_INHABITED_CACHE_DEFAULT
            .get()
            .clone(),
        lean_obj::Value::from_obj(recorded_deps),
        crate::lean_globals::lean::message::EMPTY.get().clone(),
        crate::lean_globals::lean::elab::info_tree::types::INST_INHABITED_INFO_STATE_DEFAULT
            .get()
            .clone(),
        lean_obj::LArray::new(),
    )
}

/// `{ coreCtx with options := opts, optionFlags := .ofOptions opts }` (and, for `realizeConst`,
/// `maxHeartbeats := Core.getMaxHeartbeats opts`).
fn realization_context(
    core_ctx: lean_types::lean::core_m::Context,
    opts: &lean_types::lean::data::options::Options,
    set_max_heartbeats: bool,
) -> lean_types::lean::core_m::Context {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let mut cold = core_ctx.to_cold().clone().with_options(opts.clone());
    if set_max_heartbeats {
        cold = cold.with_max_heartbeats(crate::env::core_m::get_max_heartbeats(opts));
    }
    let ctx = core_ctx.with_to_cold(cold);

    ctx.with_option_flags(crate::env::core_m::option_flags_of_options(opts))
}

/// `IO.FS.withIsolatedStreams x isolateStderr` at MetaM: stdin from a fresh buffer, stdout (and
/// stderr when isolated) into another, restored afterwards (in reverse order) whatever `x` does;
/// the output buffer read as UTF-8.
fn with_isolated_streams<T>(
    m: &mut MetaM<'_>,
    isolate_stderr: bool,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<(lean_obj::LString, T)> {
    let buffer = || {
        lean_obj::Obj::new_ctor(
            0,
            [
                lean_obj::LByteArray::from_slice(&[]).into_obj(),
                Nat::small(0).into_obj(),
            ],
            0,
        )
        .finish()
    };
    let b_in = slean_init::system::init::system::io::mk_ref(buffer());
    let b_out = slean_init::system::init::system::io::mk_ref(buffer());
    let old_in = lean_types::externs::init::system::io::set_stdin(
        slean_init::system::init::system::io::of_buffer(b_in),
    );
    let old_out = lean_types::externs::init::system::io::set_stdout(
        slean_init::system::init::system::io::of_buffer(b_out.clone()),
    );
    let old_err = isolate_stderr.then(|| {
        lean_types::externs::init::system::io::set_stderr(
            slean_init::system::init::system::io::of_buffer(b_out.clone()),
        )
    });
    let r = x(m);
    if let Some(e) = old_err {
        lean_types::externs::init::system::io::set_stderr(e);
    }
    lean_types::externs::init::system::io::set_stdout(old_out);
    lean_types::externs::init::system::io::set_stdin(old_in);
    let r = r?;
    let buf: lean_obj::Obj =
        lean_types::externs::init::system::st::r_ref_get_(lean_types::init::system::st::Ref::<
            lean_obj::Obj,
            lean_obj::Obj,
        >::cast_ref(&b_out));
    let data = buf
        .ctor()
        .map(|c| c.field(0).clone())
        .unwrap_or_else(|| unreachable!());
    let out = slean_init::core_data::init::data::string::basic::string_from_utf8_bang(
        lean_obj::Value::from_obj(data),
    );
    Ok((out, r))
}

/// `addTraceAsMessages` (at CoreM: it only reads and writes the Core state).
fn add_trace_as_messages(m: &mut MetaM<'_>) -> MetaResult<()> {
    let act = crate::data::util::trace::add_trace_as_messages(
        crate::lean_globals::lean::core_m::INST_MONAD_OPTIONS_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_MONAD_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_MONAD_REF_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_MONAD_LOG_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_MONAD_TRACE_CORE_M
            .get()
            .clone(),
    );
    Closure::from_obj(act)
        .call(m.inner_mut(), vec![])
        .map(drop)
        .map_err(Value::from_obj)
}

/// `act |>.run' |>.run ctx { env } |>.toBaseIO`: the MetaM action run with the default Meta
/// context and state under `CoreM.run` (`withConsistentCtx`) on a fresh state reference; the
/// result (or exception) and the final Core state.
fn run_realization(
    act: Obj,
    ctx: &lean_types::lean::core_m::Context,
    env: lean_types::lean::environment::LeanEnvironment,
) -> (Result<Obj, Obj>, lean_types::lean::core_m::State) {
    let core_act = Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
        vec![act],
        0,
        |core, caps, _| {
            let inner = Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
                vec![caps[0].clone()],
                0,
                |core, caps, _| {
                    let mctx =
                        crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
                            .get()
                            .clone();
                    let mst = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
                        .get()
                        .clone();
                    crate::meta::basic_misc::exports::meta_m_run_prime(
                        core,
                        caps[0].clone(),
                        mctx,
                        mst,
                    )
                    .map_err(Value::into_obj)
                },
            );
            crate::env::core_m_ops::with_consistent_ctx(core, inner.into_obj())
                .map_err(Value::into_obj)
        },
    );
    let r = slean_init::system::init::system::io::mk_ref(::lean_obj::retype(core_state_of(env)));
    let out = core_act.apply(vec![ctx.clone().into_obj(), r.clone(), Obj::boxed(0)]);
    let res = lean_obj::closure::decode_est_out(out);
    let st: lean_types::lean::core_m::State =
        lean_types::externs::init::system::st::r_ref_get_(lean_types::init::system::st::Ref::<
            Obj,
            lean_types::lean::core_m::State,
        >::cast_ref(&r));
    (res, st)
}

fn stderr_as_messages(opts: &lean_types::lean::data::options::Options) -> bool {
    use lean_types::lean::data::options::OptionApi as _;
    let o = crate::lean_globals::lean::core_m::STDERR_AS_MESSAGES.get();
    crate::data::data::options::get_bool(opts, o.name(), o.def_value().get())
}

/// The compiled entries.
pub mod exports {

    /// The default exception (`.error .missing default`), the `Inhabited` exception.
    fn default_exception() -> lean_types::lean::exception::Exception {
        use lean_types::lean::exception::ExceptionApi as _;
        lean_types::lean::exception::Exception::error(
            lean_types::init::prelude::Syntax::from_obj(Obj::boxed(0)),
            crate::lean_globals::lean::message::INST_INHABITED_MESSAGE_DATA_DEFAULT
                .get()
                .clone(),
        )
    }

    /// `observing x` at `MonadAlwaysExcept.except`: every exception caught.
    fn observing(r: MetaResult<Obj>) -> Obj {
        type E = lean_types::init::prelude::Except<lean_types::lean::exception::Exception, Obj>;
        match r {
            Ok(v) => E::ok(v).into_obj(),
            Err(e) => E::error(e).into_obj(),
        }
    }

    /// `realizeValue.realizeAndReport`'s MetaM body: `realize` with isolated streams, caught,
    /// outside the exported view, then `addTraceAsMessages`; the output and the caught result.
    fn realize_value_act(m: &mut MetaM<'_>, realize: &Obj, isolate: bool) -> MetaResult<Obj> {
        let (out, r) = super::with_isolated_streams(m, isolate, |m| {
            let r = crate::meta::imports::without_exporting(m, |m| {
                Closure::cast_ref(realize)
                    .call(m, vec![])
                    .map_err(Value::from_obj)
            });
            Ok(observing(r))
        })?;
        super::add_trace_as_messages(m)?;
        Ok(lean_types::Prod::new(out, r).into_obj())
    }

    /// `realizeValue.realizeAndReport realize coreCtx env opts` (private): the body above run in
    /// a fresh Core state over `env` and `opts`; the result as a `RealizeValueResult` with the
    /// run's snapshot, as a `Dynamic`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Basic.0.Lean.Meta.realizeValue.realizeAndReport",
        world,
        boxed
    )]
    pub fn realize_value_realize_and_report(
        realize: Obj,
        core_ctx: lean_types::lean::core_m::Context,
        env: lean_types::lean::environment::LeanEnvironment,
        opts: lean_types::lean::data::options::Options,
    ) -> Obj {
        use lean_types::lean::meta::basic::{RealizeValueResult, RealizeValueResultApi as _};
        let ctx = super::realization_context(core_ctx, &opts, false);
        let isolate = super::stderr_as_messages(&opts);
        let act = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
            vec![realize, Obj::boxed(isolate as usize)],
            0,
            |m, caps, _| {
                realize_value_act(m, &caps[0], caps[1].unbox() == Some(1)).map_err(Value::into_obj)
            },
        );
        let (res, st) = super::run_realization(act.into_obj(), &ctx, env.clone());
        let desc = || lean_obj::LString::new("Lean.Meta.realizeValue.realizeAndReport");
        // `act.run' |>.run coreCtx { env } |>.toBaseIO`: Lean catches every exception here.
        let result: RealizeValueResult = match res {
            Ok(pair) => {
                let pair = lean_types::Prod::<lean_obj::LString, Obj>::from_obj(pair);
                let snap =
                    crate::env::core_m_ops::mk_snapshot_q(pair.fst().clone(), ctx, st, desc());
                RealizeValueResult::mk(Value::from_obj(pair.snd().clone()), snap)
            }
            Err(_) => {
                let snap = crate::env::core_m_ops::mk_snapshot_q(
                    lean_obj::LString::new(""),
                    ctx,
                    super::core_state_of(env),
                    desc(),
                );
                let default = RealizeValueResult::mk(
                    lean_types::init::prelude::Except::error(default_exception()),
                    snap,
                );
                lean_types::externs::init::prelude::panic_core(
                    &lean_types::init::prelude::Inhabited::mk(default),
                    lean_obj::LString::new(
                        "PANIC at _private.Lean.Meta.Basic.0.Lean.Meta.realizeValue.realizeAndReport Lean.Meta.Basic:2922:8: unreachable code has been reached",
                    ),
                )
            }
        };
        slean_init::system::init::dynamic::mk_impl(
            ::lean_obj::retype(
                crate::lean_globals::lean::meta::basic::INST_TYPE_NAME_REALIZE_VALUE_RESULT
                    .get()
                    .clone(),
            ),
            ::lean_obj::retype(result),
        )
    }

    /// `withDeclNameForAuxNaming name x` (at MetaM): the auxiliary-declaration name generator's
    /// prefix set to `name` (counter reset) around `x`, restored afterwards; unchanged when the
    /// prefix already is `name`.
    fn with_decl_name_for_aux_naming<T>(
        m: &mut MetaM<'_>,
        name: &Name,
        x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
    ) -> MetaResult<T> {
        use lean_types::lean::core_m::{
            DeclNameGenerator, DeclNameGeneratorApi as _, StateApi as _,
        };
        let ngen = m.inner_mut().get_state().aux_decl_n_gen().clone();
        if ngen.name_prefix() == name {
            return x(m);
        }
        let fresh = DeclNameGenerator::mk(name.clone(), Nat::small(1), lean_types::List::nil());
        m.inner_mut()
            .state()
            .update(|s| s.with_aux_decl_n_gen(fresh));
        let r = x(m);
        m.inner_mut()
            .state()
            .update(|s| s.with_aux_decl_n_gen(ngen));
        r
    }

    /// `realizeConst.realizeAndReport`'s MetaM body: `realize` under the auxiliary-naming prefix
    /// (the private name re-privatized under this module), outside the exported view for a
    /// private constant, then the check that it added the constant; caught; then
    /// `addTraceAsMessages`.
    fn realize_const_act(
        m: &mut MetaM<'_>,
        const_name: &Name,
        realize: &Obj,
        env0: &lean_types::lean::environment::LeanEnvironment,
        isolate: bool,
    ) -> MetaResult<Obj> {
        let (out, r) = super::with_isolated_streams(m, isolate, |m| {
            let r = (|| -> MetaResult<Obj> {
                let private = crate::core::private_name::is_private_name(const_name);
                let name_prefix = if private {
                    crate::core::modifiers::mk_private_name(env0, const_name.clone())
                } else {
                    const_name.clone()
                };
                with_decl_name_for_aux_naming(m, &name_prefix, |m| {
                    // `withoutExporting (when := isPrivateName constName)`.
                    let exporting = if private { false } else { m_is_exporting(m) };
                    crate::meta::imports::with_exporting(m, exporting, |m| {
                        Closure::cast_ref(realize)
                            .call(m, vec![])
                            .map_err(Value::from_obj)
                    })
                })?;
                let env = crate::env::environment::set_exporting(m.env(), false);
                if !crate::env::environment::contains(env, const_name.clone(), true) {
                    return crate::meta::imports::throw_error_meta(
                        m,
                        crate::m!(
                            "Lean.Meta.realizeConst: ",
                            crate::core::rt::message::of_name(const_name),
                            " was not added to the environment"
                        ),
                    );
                }
                Ok(Obj::boxed(0))
            })();
            Ok(observing(r))
        })?;
        super::add_trace_as_messages(m)?;
        Ok(lean_types::Prod::new(out, r).into_obj())
    }

    /// The environment's current exporting flag (`withoutExporting (when := false)` keeps it).
    fn m_is_exporting(m: &mut MetaM<'_>) -> bool {
        use lean_types::lean::environment::LeanEnvironmentApi as _;
        m.env().is_exporting()
    }

    /// `realizeConst.realizeAndReport constName realize coreCtx env opts` (private): the body above
    /// run in a fresh Core state over `env` and `opts` (and their heartbeat limit); the realized
    /// environment and a `RealizeConstantResult` (snapshot, caught exception) as a `Dynamic`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Basic.0.Lean.Meta.realizeConst.realizeAndReport",
        world,
        boxed
    )]
    pub fn realize_const_realize_and_report(
        const_name: Name,
        realize: Obj,
        core_ctx: lean_types::lean::core_m::Context,
        env: lean_types::lean::environment::LeanEnvironment,
        opts: lean_types::lean::data::options::Options,
    ) -> lean_types::Prod<lean_types::lean::environment::LeanEnvironment, Obj> {
        use lean_types::lean::core_m::StateApi as _;
        use lean_types::lean::meta::basic::{RealizeConstantResult, RealizeConstantResultApi as _};
        let ctx = super::realization_context(core_ctx, &opts, true);
        let isolate = super::stderr_as_messages(&opts);
        let act = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
            vec![
                const_name.into_obj(),
                realize,
                env.clone().into_obj(),
                Obj::boxed(isolate as usize),
            ],
            0,
            |m, caps, _| {
                realize_const_act(
                    m,
                    Name::cast_ref(&caps[0]),
                    &caps[1],
                    lean_types::lean::environment::LeanEnvironment::cast_ref(&caps[2]),
                    caps[3].unbox() == Some(1),
                )
                .map_err(Value::into_obj)
            },
        );
        let (res, st) = super::run_realization(act.into_obj(), &ctx, env.clone());
        let desc = || lean_obj::LString::new("Lean.Meta.realizeConst.realizeAndReport");
        let mk_dyn = |r: RealizeConstantResult| {
            slean_init::system::init::dynamic::mk_impl(
                ::lean_obj::retype(
                    crate::lean_globals::lean::meta::basic::INST_TYPE_NAME_REALIZE_CONSTANT_RESULT
                        .get()
                        .clone(),
                ),
                ::lean_obj::retype(r),
            )
        };
        // `act.run' |>.run coreCtx { env } |>.toBaseIO`: Lean catches every exception here.
        match res {
            Ok(pair) => {
                let pair = lean_types::Prod::<lean_obj::LString, Obj>::from_obj(pair);
                let err = match lean_types::init::prelude::Except::<
                    lean_types::lean::exception::Exception,
                    Obj,
                >::cast_ref(pair.snd())
                .view()
                {
                    lean_types::init::prelude::ExceptView::Error { a0 } => {
                        lean_types::Option::some(a0.clone())
                    }
                    _ => lean_types::Option::none(),
                };
                let new_env = st.env().clone();
                let snap =
                    crate::env::core_m_ops::mk_snapshot_q(pair.fst().clone(), ctx, st, desc());
                lean_types::Prod::new(new_env, mk_dyn(RealizeConstantResult::mk(snap, err)))
            }
            Err(_) => {
                let snap = crate::env::core_m_ops::mk_snapshot_q(
                    lean_obj::LString::new(""),
                    ctx,
                    super::core_state_of(env.clone()),
                    desc(),
                );
                let default = lean_types::Prod::new(
                    env,
                    mk_dyn(RealizeConstantResult::mk(snap, lean_types::Option::none())),
                );
                lean_types::externs::init::prelude::panic_core(
                    &lean_types::init::prelude::Inhabited::mk(default),
                    lean_obj::LString::new(
                        "PANIC at _private.Lean.Meta.Basic.0.Lean.Meta.realizeConst.realizeAndReport Lean.Meta.Basic:3040:6: unreachable code has been reached",
                    ),
                )
            }
        }
    }

    /// `realizeConst forConst constName realize`.
    #[lean_obj::lean_export("Lean.Meta.realizeConst", boxed)]
    pub fn realize_const(
        m: &mut MetaM<'_>,
        for_const: lean_types::init::prelude::Name,
        const_name: lean_types::init::prelude::Name,
        realize: Obj,
    ) -> MetaResult<()> {
        super::realize_const(m, for_const, const_name, realize)
    }

    /// `realizeValue forConst key realize` with its four instances.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.realizeValue", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5, x6, x7, x8, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
    pub fn realize_value(
        m: &mut MetaM<'_>,
        inst_beq: lean_types::init::prelude::BEq<Obj>,
        inst_hashable: lean_types::init::prelude::Hashable<Obj>,
        inst_type_name_key: lean_types::init::dynamic::TypeName<Obj>,
        inst_type_name_val: lean_types::init::dynamic::TypeName<Obj>,
        for_const: lean_types::init::prelude::Name,
        key: Obj,
        realize: Obj,
    ) -> MetaResult<Obj> {
        super::realize_value(
            m,
            inst_beq,
            inst_hashable,
            inst_type_name_key,
            inst_type_name_val,
            for_const,
            key,
            realize,
        )
    }
    use super::*;

    /// `setAllDiagRanges snap pos endPos` (private).
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.setAllDiagRanges", world, boxed)]
    pub fn set_all_diag_ranges(
        snap: SnapshotTree,
        pos: Position,
        end_pos: Position,
    ) -> SnapshotTree {
        super::set_all_diag_ranges(&snap, &pos, &end_pos)
    }
}

thread_local! {
    /// The constants `realize_const` was asked for on this thread while a
    /// [`recording_realized`] call runs (spec 017 FR48: a cached proof replays them).
    static REALIZED: std::cell::RefCell<Option<Vec<lean_types::init::prelude::Name>>> =
        const { std::cell::RefCell::new(None) };
    /// How many `realize_const` calls are running on this thread: only the outermost is
    /// recorded, since replaying it realizes the nested ones as it did (a splitter realized
    /// alone would be compiled, unlike one realized for an equation lemma).
    static DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

struct RealizeDepth;

impl RealizeDepth {
    fn enter() -> RealizeDepth {
        DEPTH.with(|d| d.set(d.get() + 1));
        RealizeDepth
    }
}

impl Drop for RealizeDepth {
    fn drop(&mut self) {
        DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
    }
}

fn note_realized(n: &lean_types::init::prelude::Name) {
    if DEPTH.with(|d| d.get()) > 0 {
        return;
    }
    REALIZED.with(|r| {
        if let Some(v) = r.borrow_mut().as_mut() {
            v.push(n.clone());
        }
    });
}

/// Runs `f`, returning with its result the constants `realize_const` was asked for meanwhile on
/// this thread, in order (spec 017 FR48).
pub fn recording_realized<R>(f: impl FnOnce() -> R) -> (R, Vec<lean_types::init::prelude::Name>) {
    let prev = REALIZED.with(|r| r.replace(Some(Vec::new())));
    let out = f();
    let got = REALIZED.with(|r| r.replace(prev)).unwrap_or_default();
    (out, got)
}
