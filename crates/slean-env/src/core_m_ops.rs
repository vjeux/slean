//! Lean/CoreM.lean (monadic part): fresh user names, arrows, the message log, saved states,
//! the level-instantiation caches, logged message kinds, `Context.setOptions`, and
//! `DeclNameGenerator.mkUniqueName`. The checks run on every step (`checkSystem`,
//! `checkInterrupted`, the option flags) stay compiled: their bodies are a few instructions.

use crate::environment::{contains_on_branch, set_exporting};
use lean_calls::init::meta::defs::append_index_after;
use lean_calls::init::prelude::{
    erase_macro_scopes, has_macro_scopes, lean_add_macro_scope, name_append,
};
use lean_calls::lean::level::level_beq;
use lean_calls::lean::modifiers::mk_private_name;
use lean_calls::lean::private_name::{is_private_name, private_to_user_name};
use lean_calls::lean::util::instantiate_level_params::instantiate_level_params;
use lean_containers::name::quick_cmp;
use lean_containers::{PersistentHashMapExt, TreeSetExt};
use lean_obj::{LArray, Nat, Obj};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::core_m::{
    Cache, CacheApi, Cold, ColdApi, Context, ContextApi, DeclNameGenerator, DeclNameGeneratorApi,
    SavedState, SavedStateApi, State, StateApi,
};
use lean_types::lean::declaration::{ConstantInfo, ConstantVal, ConstantValApi};
use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironment, LeanEnvironmentApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi};
use lean_types::lean::level::Level;
use lean_types::lean::message::{MessageLog, MessageLogApi};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{List, Prod, ProdApi};

type CoreResult<T> = Result<T, Exception>;
type LevelCache =
    lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, Prod<List<Level>, Expr>>;

fn unit() -> Obj {
    Obj::boxed(0)
}

// ----- DeclNameGenerator -----

/// `DeclNameGenerator.mkUniqueName.curr g base`: the indices appended, made private in a module
/// that is not exporting.
fn curr(env: &LeanEnvironment, g: &DeclNameGenerator, base: &Name) -> Name {
    let mut idxs: Vec<Nat> = vec![g.idx().clone()];
    idxs.extend(g.parent_idxs().iter().cloned());
    let mut n = idxs
        .iter()
        .rev()
        .fold(base.clone(), |n, i| append_index_after(n, i.clone()));
    if crate::environment::header_ref(env).is_module()
        && !env.is_exporting()
        && !is_private_name(&n)
    {
        n = mk_private_name(env, n);
    }
    n
}
/// `DeclNameGenerator.mkUniqueName.isConflict n` (privacy ignored).
fn is_conflict(env: &LeanEnvironment, private_env: &LeanEnvironment, n: &Name) -> bool {
    contains_on_branch(private_env, n)
        || (is_private_name(n) && contains_on_branch(private_env, &private_to_user_name(n.clone())))
        || (!is_private_name(n)
            && contains_on_branch(private_env, &mk_private_name(env, n.clone())))
}
/// `DeclNameGenerator.mkUniqueName env g infix`: `<prefix>.<infix>_<indices>`, the first not on
/// the branch.
pub fn mk_unique_name(
    env: LeanEnvironment,
    g: DeclNameGenerator,
    infix: Name,
) -> Prod<Name, DeclNameGenerator> {
    let infix = if has_macro_scopes(g.name_prefix()) && has_macro_scopes(&infix) {
        erase_macro_scopes(&infix)
    } else {
        infix
    };
    let base = name_append(g.name_prefix().clone(), infix);
    let private_env = set_exporting(env.clone(), false);
    let env = &env;
    let mut g = g;
    loop {
        let n = curr(env, &g, &base);
        if !is_conflict(env, &private_env, &n) {
            return Prod::new(n, g);
        }
        let next = g.idx().add(&Nat::small(1));
        g = g.with_idx(next);
    }
}

// ----- Core.Context -----

/// `Core.Context.setOptions ctx options`: the option flags re-read.
pub fn context_set_options(
    ctx: Context,
    options: lean_types::lean::data::options::Options,
) -> Context {
    let flags = crate::core_m::option_flags_of_options(&options);
    let cold: Cold = ctx.to_cold().clone().with_options(options);
    ctx.with_to_cold(cold).with_option_flags(flags)
}

// ----- CoreM -----

/// `Core.mkFreshUserName n` (`mkFreshNameImp`): `withFreshMacroScope (MonadQuotation.addMacroScope n)`,
/// i.e. `n` with the next macro scope in the context's quotation context (`Context.quotContext`,
/// `<main module>.<uniq>._hygCtx` under a command, not the main module).
pub fn mk_fresh_user_name(m: &mut CoreM<'_>, n: Name) -> CoreResult<Name> {
    let mut fresh = Nat::small(0);
    m.state().update(|s| {
        fresh = s.next_macro_scope().clone();
        let next = fresh.add(&Nat::small(1));
        s.with_next_macro_scope(next)
    });
    let ctx = m.ctx().to_cold().quot_context().clone();
    Ok(lean_add_macro_scope(ctx, n, fresh))
}
static X: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| Name::str(Name::anonymous(), lean_obj::LString::new("x")));
/// `mkArrow d b`: `(x : d) → b` with a fresh `x`.
pub fn mk_arrow(m: &mut CoreM<'_>, d: Expr, b: Expr) -> CoreResult<Expr> {
    let x = mk_fresh_user_name(m, X.get().clone())?;
    Ok(Expr::forall_e(x, d, b, BinderInfo::Default))
}
/// `mkArrowN ds e`: the arrows built from the last domain to the first.
pub fn mk_arrow_n(m: &mut CoreM<'_>, ds: &LArray<Expr>, e: Expr) -> CoreResult<Expr> {
    let mut e = e;
    let ds: Vec<Expr> = ds.iter().cloned().collect();
    for d in ds.iter().rev() {
        e = mk_arrow(m, d.clone(), e)?;
    }
    Ok(e)
}
/// `Core.setMessageLog messages`.
pub fn set_message_log(m: &mut CoreM<'_>, messages: MessageLog) -> CoreResult<Obj> {
    m.state().update(|s| s.with_messages(messages));
    Ok(unit())
}
/// `Core.resetMessageLog`.
pub fn reset_message_log(m: &mut CoreM<'_>) -> CoreResult<Obj> {
    set_message_log(m, lean_calls::lean::message::EMPTY.get().clone())
}
/// `Core.getMessageLog`.
pub fn get_message_log(m: &mut CoreM<'_>) -> CoreResult<MessageLog> {
    Ok(m.with_state(|s| s.messages().clone()))
}
/// `Core.getAndEmptyMessageLog`: the log, and in the state the same log marked reported.
pub fn get_and_empty_message_log(m: &mut CoreM<'_>) -> CoreResult<MessageLog> {
    let mut out = None;
    m.state().update(|s| {
        let msgs = s.messages().clone();
        out = Some(msgs.clone());
        s.with_messages(slean_data::vocab::message::mark_all_reported(msgs))
    });
    Ok(out.expect("set by update"))
}
/// `Core.saveState`.
pub fn save_state(m: &mut CoreM<'_>) -> CoreResult<SavedState> {
    Ok(SavedState::mk(m.get_state(), Nat::small(0)))
}
/// `Core.SavedState.restore b`: the environment, messages, info state and snapshot tasks.
pub fn saved_state_restore(m: &mut CoreM<'_>, b: &SavedState) -> CoreResult<Obj> {
    let t = b.to_state();
    m.state().update(|s| {
        s.with_env(t.env().clone())
            .with_messages(t.messages().clone())
            .with_info_state(t.info_state().clone())
            .with_snapshot_tasks(t.snapshot_tasks().clone())
    });
    Ok(unit())
}
fn list_eq(a: &List<Level>, b: &List<Level>) -> bool {
    let (mut a, mut b) = (a.iter(), b.iter());
    loop {
        match (a.next(), b.next()) {
            (None, None) => return true,
            (Some(x), Some(y)) if level_beq(x, y) => {}
            _ => return false,
        }
    }
}
fn cached(cache: &LevelCache, n: &Name, us: &List<Level>) -> Option<Expr> {
    cache
        .find(n)
        .and_then(|p| list_eq(p.fst(), us).then(|| p.snd().clone()))
}
/// `Core.instantiateTypeLevelParams c us`, cached by name.
pub fn instantiate_type_level_params(
    m: &mut CoreM<'_>,
    c: ConstantVal,
    us: List<Level>,
) -> CoreResult<Expr> {
    if let Some(r) = m.with_state(|s| cached(s.cache().inst_level_type(), c.name(), &us)) {
        return Ok(r);
    }
    let r = instantiate_level_params(c.r#type(), c.level_params().clone(), us.clone());
    let entry = Prod::new(us, r.clone());
    m.state().update(|s| {
        let mut o = s.into_obj();
        {
            let mut sm = o.make_mut().expect("Core.State: a constructor");
            let cache = Cache::from_obj(sm.take(CACHE));
            let mut co = cache.into_obj();
            {
                let mut cm = co.make_mut().expect("Core.Cache: a constructor");
                let t = LevelCache::from_obj(cm.take(0)).insert(c.name().clone(), entry);
                cm.set(0, t.into_obj());
            }
            sm.set(CACHE, co);
        }
        State::from_obj(o)
    });
    Ok(r)
}
/// `Core.State.cache`'s field index.
const CACHE: usize = 5;
/// `Core.instantiateValueLevelParams c us allowOpaque`, cached by name; a constant without a value
/// is reported by the original.
pub fn instantiate_value_level_params(
    m: &mut CoreM<'_>,
    c: &ConstantInfo,
    us: List<Level>,
    allow_opaque: bool,
) -> CoreResult<Expr> {
    let name = slean_data::vocab::declaration::ci_name(c);
    if let Some(r) = m.with_state(|s| cached(s.cache().inst_level_value(), &name, &us)) {
        return Ok(r);
    }
    let Some(v) = slean_data::vocab::declaration::value_q(c.clone(), allow_opaque)
        .get()
        .cloned()
    else {
        // The original reports it. While this entry is pending (ports.txt) the compiled declaration is
        // the original; switching the entry on again needs `originals::` here.
        return lean_calls::lean::core_m::instantiate_value_level_params(m, c, us, allow_opaque);
    };
    let lps = slean_data::vocab::declaration::level_params(c);
    let r = instantiate_level_params(&v, lps, us.clone());
    let entry = Prod::new(us, r.clone());
    m.state().update(|s| {
        let mut o = s.into_obj();
        {
            let mut sm = o.make_mut().expect("Core.State: a constructor");
            let mut co = sm.take(CACHE);
            {
                let mut cm = co.make_mut().expect("Core.Cache: a constructor");
                let t = LevelCache::from_obj(cm.take(1)).insert(name.clone(), entry);
                cm.set(1, t.into_obj());
            }
            sm.set(CACHE, co);
        }
        State::from_obj(o)
    });
    Ok(r)
}
/// `logMessageKind kind`: `true` the first time `kind` is logged.
pub fn log_message_kind(m: &mut CoreM<'_>, kind: Name) -> CoreResult<bool> {
    let kind = &kind;
    if m.with_state(|s| s.messages().logged_kinds().contains(quick_cmp, kind)) {
        return Ok(false);
    }
    // `modify fun s => { s with messages.loggedKinds := s.messages.loggedKinds.insert kind }`, the
    // log and its kinds taken out of the state so that the insert updates them in place.
    m.state().update(|s| {
        let mut o = s.into_obj();
        {
            let mut sm = o.make_mut().expect("Core.State: a constructor");
            let mut lo = sm.take(MESSAGES);
            {
                let mut lm = lo.make_mut().expect("MessageLog: a constructor");
                let kinds = TreeSet::<Name>::from_obj(lm.take(LOGGED_KINDS))
                    .insert(quick_cmp, kind.clone());
                lm.set(LOGGED_KINDS, kinds.into_obj());
            }
            sm.set(MESSAGES, lo);
        }
        State::from_obj(o)
    });
    Ok(true)
}
/// `Core.State.messages`' and `MessageLog.loggedKinds`' field indices.
const MESSAGES: usize = 7;
const LOGGED_KINDS: usize = 2;

// ----- Heartbeats, recorded dependencies, compilation and `ImportM` -----

/// `Core.State.recordedDeps`'s field index.
const RECORDED_DEPS: usize = 6;

/// `Core.modifyRecordedDeps f`.
fn modify_recorded_deps(
    m: &mut CoreM<'_>,
    f: impl FnOnce(lean_types::lean::core_m::RecordedDeps) -> lean_types::lean::core_m::RecordedDeps,
) {
    m.state().update(|s| {
        let mut o = s.into_obj();
        {
            let mut sm = o.make_mut().expect("Core.State: a constructor");
            let d = lean_types::lean::core_m::RecordedDeps::from_obj(sm.take(RECORDED_DEPS));
            sm.set(RECORDED_DEPS, f(d).into_obj());
        }
        State::from_obj(o)
    });
}

/// `Core.checkMaxHeartbeatsCore moduleName optionName max`.
pub fn check_max_heartbeats_core(
    m: &mut CoreM<'_>,
    module_name: lean_obj::LString,
    option_name: Name,
    max: &Nat,
) -> CoreResult<Obj> {
    use lean_types::lean::core_m::ColdApi;
    if max.is_zero() {
        return Ok(unit());
    }
    let num = lean_calls::init::system::io::get_num_heartbeats();
    let init = m.ctx().to_cold().init_heartbeats().clone();
    if Nat::sub(&num, &init) > *max {
        let mn = Name::str(Name::anonymous(), module_name);
        return lean_calls::lean::core_m::throw_max_heartbeat(m, mn, option_name, max);
    }
    Ok(unit())
}

/// `recordOptionAccess name value` (private): inside a recording computation, the first lookup of
/// `name` that agrees with the recording's base options.
pub fn record_option_access(
    m: &mut CoreM<'_>,
    name: Name,
    value: &lean_types::Option<lean_types::lean::data::kv_map::DataValue>,
) -> CoreResult<Obj> {
    use lean_types::lean::core_m::RecordedDepsApi;
    if !m.ctx().is_recording_deps() {
        return Ok(unit());
    }
    let (seen, same) = m.with_state(|s| {
        let d = s.recorded_deps();
        let seen = d
            .options()
            .iter()
            .any(|n| lean_calls::init::prelude::name_beq(n, &name));
        let base = slean_data::data::options::find_q(d.base(), &name);
        let same = match (base.get(), value.get()) {
            (None, None) => true,
            (Some(a), Some(b)) => lean_calls::lean::data::kv_map::beq(a, b),
            _ => false,
        };
        (seen, same)
    });
    if !seen && same {
        modify_recorded_deps(m, |d| {
            let opts = d.options().clone().push(name);
            d.with_options(opts)
        });
    }
    Ok(unit())
}

/// `recordExtGenAccess ext`: inside a recording computation, the generation of the
/// generation-tracked extension `ext` the first time it is read (an untracked one panics through
/// the original).
pub fn record_ext_gen_access(
    m: &mut CoreM<'_>,
    ext: lean_types::lean::environment::EnvExtension<Obj>,
) -> CoreResult<Obj> {
    use lean_types::lean::core_m::RecordedDepsApi;
    use lean_types::lean::environment::EnvExtensionApi;
    if !m.ctx().is_recording_deps() {
        return Ok(unit());
    }
    let Some(i) = ext.gen_idx_q().get().cloned() else {
        return crate::exports::lean_corem::originals::record_ext_gen_access(m, ext);
    };
    let known = m.with_state(|s| s.recorded_deps().ext_gens().iter().any(|p| *p.fst() == i));
    if !known {
        let env = m.with_state(|s| s.env().clone());
        let generation = crate::environment::env_ext_get_gen_at(&env, &i);
        modify_recorded_deps(m, |d| {
            let gens = d.ext_gens().clone().push(Prod::new(i, generation));
            d.with_ext_gens(gens)
        });
    }
    Ok(unit())
}

/// `Compiler.getDeclNamesForCodeGen decl` (Lean/Compiler/Old.lean): the names a definition,
/// opaque, axiom or mutual block compiles.
fn decl_names_for_code_gen(decl: &lean_types::lean::declaration::Declaration) -> Vec<Name> {
    use lean_types::lean::declaration::{
        AxiomValApi, DeclarationView, DefinitionValApi, OpaqueValApi,
    };
    match decl.view() {
        DeclarationView::DefnDecl { val } => vec![val.to_constant_val().name().clone()],
        DeclarationView::OpaqueDecl { val } => vec![val.to_constant_val().name().clone()],
        DeclarationView::AxiomDecl { val } => vec![val.to_constant_val().name().clone()],
        DeclarationView::MutualDefnDecl { defns } => defns
            .iter()
            .map(|d| d.to_constant_val().name().clone())
            .collect(),
        _ => Vec::new(),
    }
}

/// `compileDecl decl logErrors`: `compileDecls` of the declaration's names for code generation.
pub fn compile_decl(
    m: &mut CoreM<'_>,
    decl: lean_types::lean::declaration::Declaration,
    log_errors: bool,
) -> CoreResult<Obj> {
    let names = decl_names_for_code_gen(&decl);
    lean_calls::lean::core_m::compile_decls(m, LArray::from_vec(names), log_errors)
}

// ----- Cancellation, the system checks, diagnostics and macro scopes -----

/// `Core.checkInterrupted`: the interrupt exception once the cancellation token is set.
pub fn check_interrupted(m: &mut CoreM<'_>) -> CoreResult<Obj> {
    if let Some(tk) = m.ctx().to_cold().cancel_tk_q().get() {
        if lean_calls::init::system::cancel_token::is_set(tk) {
            use lean_types::lean::data::kv_map::{KVMap, KVMapApi};
            use lean_types::lean::exception::ExceptionApi;
            let id = lean_calls::lean::exception::INTERRUPT_EXCEPTION_ID
                .get()
                .clone();
            return Err(Exception::internal(id, KVMap::mk(List::nil())));
        }
    }
    Ok(unit())
}

/// `Core.checkMaxHeartbeats moduleName`: against the context's `maxHeartbeats`.
pub fn check_max_heartbeats(m: &mut CoreM<'_>, module_name: lean_obj::LString) -> CoreResult<Obj> {
    let max = m.ctx().to_cold().max_heartbeats().clone();
    let opt = Name::str(Name::anonymous(), lean_obj::LString::new("maxHeartbeats"));
    check_max_heartbeats_core(m, module_name, opt, &max)
}

/// `Core.checkSystem moduleName`: cancellation, then heartbeats.
pub fn check_system(m: &mut CoreM<'_>, module_name: lean_obj::LString) -> CoreResult<Obj> {
    check_interrupted(m)?;
    check_max_heartbeats(m, module_name)
}

/// `isDiagnosticsEnabled`: the `diag` bit of the context's option flags.
pub fn is_diagnostics_enabled(m: &mut CoreM<'_>) -> CoreResult<bool> {
    Ok(m.ctx().option_flags() & 0x200 != 0)
}

/// `Core.withFreshMacroScope x`: `x` under the next macro scope.
pub fn with_fresh_macro_scope(m: &mut CoreM<'_>, x: Obj) -> CoreResult<Obj> {
    let mut fresh = None;
    m.state().update(|s| {
        let n = s.next_macro_scope().clone();
        fresh = Some(n.clone());
        s.with_next_macro_scope(Nat::add(&n, &Nat::small(1)))
    });
    let fresh = fresh.expect("set by update");
    let ctx = m.ctx().clone();
    let cold = ctx.to_cold().clone().with_curr_macro_scope(fresh);
    let ctx = ctx.with_to_cold(cold);
    m.with_ctx(&ctx, |m| {
        <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&x)
            .call(m, vec![])
            .map_err(Exception::from_obj)
    })
}

/// `instMonadOptionsCoreM.checkedOptions ctx`: the options (inside a recording computation the
/// panic is the original's).
pub fn checked_options(ctx: &Context) -> lean_types::lean::data::options::Options {
    if ctx.is_recording_deps() {
        return crate::exports::lean_corem::originals::checked_options(ctx);
    }
    ctx.to_cold().options().clone()
}

static EMPTY_CAPTION: lean_obj::LeanLazy<lean_obj::LString> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new(""));

/// `Core.mkSnapshot? output ctx st desc`: the state's messages (with `output` as an information
/// message at the reference's position, when non-empty), traces and snapshot tasks as a snapshot
/// tree, or none when there is nothing to report.
pub fn mk_snapshot_q(
    output: lean_obj::LString,
    ctx: Context,
    st: lean_types::lean::core_m::State,
    desc: lean_obj::LString,
) -> lean_types::Option<lean_types::lean::language::basic::SnapshotTree> {
    use lean_containers::PersistentArrayExt;
    use lean_types::OptionApi;
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::core_m::{ColdApi, StateApi};
    use lean_types::lean::language::basic::{Snapshot, SnapshotApi, SnapshotTree, SnapshotTreeApi};
    use lean_types::lean::message::{BaseMessage, BaseMessageApi, MessageSeverity};
    use lean_types::lean::util::trace::TraceStateApi;
    let mut msgs = st.messages().clone();
    if !output.as_str().is_empty() {
        let cold = ctx.to_cold();
        let p = lean_calls::init::prelude::syntax_get_pos_q(ctx.r#ref(), false)
            .get()
            .cloned()
            .unwrap_or_else(|| lean_types::init::prelude::PosRaw::from_obj(Obj::boxed(0)));
        let pos = lean_calls::lean::data::position::to_position(cold.file_map().clone(), &p);
        let data = lean_calls::lean::message::of_format(Format::text(output));
        let msg = BaseMessage::mk(
            cold.file_name().clone(),
            pos,
            lean_types::Option::none(),
            false,
            MessageSeverity::Information,
            false,
            EMPTY_CAPTION.get().clone(),
            data,
        );
        msgs = lean_calls::lean::message::add(msg, msgs);
    }
    let traces = st.trace_state().traces();
    if !lean_calls::lean::message::has_unreported(&msgs)
        && PersistentArrayExt::size(traces) == 0
        && st.snapshot_tasks().is_empty()
    {
        return lean_types::Option::none();
    }
    let diagnostics = lean_calls::lean::language::basic::of_message_log(msgs);
    let snap = Snapshot::mk(
        desc,
        diagnostics,
        lean_types::Option::none(),
        st.trace_state().clone(),
        false,
    );
    lean_types::Option::some(SnapshotTree::mk(snap, st.snapshot_tasks().clone()))
}

/// `Core.logSnapshotTask task`: the task added to the state's snapshot tasks.
pub fn log_snapshot_task(
    m: &mut CoreM<'_>,
    task: lean_types::lean::language::basic::SnapshotTask<
        lean_types::lean::language::basic::SnapshotTree,
    >,
) -> Result<Obj, Exception> {
    use lean_types::lean::core_m::StateApi;
    m.state().update(|s| {
        let t = s.snapshot_tasks().clone().push(task.clone());
        s.with_snapshot_tasks(t)
    });
    Ok(Obj::boxed(0))
}

/// `enableRealizationsForConst n` in `CoreM`: the environment's realization context for `n`.
pub fn core_enable_realizations_for_const(m: &mut CoreM<'_>, n: Name) -> Result<Obj, Exception> {
    use lean_containers::PersistentHashMapExt;
    use lean_types::lean::core_m::{Cache, CacheApi, StateApi};
    let env = m.with_state(|s| s.env().clone());
    let opts = {
        use lean_types::lean::core_m::{ColdApi, ContextApi};
        m.ctx().to_cold().options().clone()
    };
    let env = crate::environment::enable_realizations_for_const(env, opts, n);
    m.state().update(|s| {
        s.with_env(env.clone()).with_cache(Cache::mk(
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
        ))
    });
    Ok(Obj::boxed(0))
}

/// `Core.withRestoreOrSaveFull reusableResult? act`: the reused result with its state restored
/// (and its heartbeats added), or `act`'s result with the state after it and the heartbeats it
/// took. A reuse while recording dependencies fails the original's assertion, through the
/// original.
pub fn with_restore_or_save_full(
    m: &mut CoreM<'_>,
    reusable: lean_types::Option<lean_types::Prod<Obj, lean_types::lean::core_m::SavedState>>,
    act: Obj,
) -> Result<lean_types::Prod<Obj, lean_types::lean::core_m::SavedState>, Exception> {
    use lean_types::lean::core_m::{ContextApi, SavedState, SavedStateApi};
    use lean_types::{Prod, ProdApi};
    if let Some(p) = reusable.get() {
        if m.ctx().is_recording_deps() {
            return crate::exports::lean_corem::originals::with_restore_or_save_full(
                m,
                reusable.clone(),
                act,
            );
        }
        let state = p.snd().clone();
        let s = state.to_state().clone();
        m.state().update(|_| s.clone());
        let _ = lean_calls::init::system::io::add_heartbeats(state.passed_heartbeats());
        return Ok(p.clone());
    }
    let start = lean_calls::init::system::io::get_num_heartbeats();
    let a = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(act)
        .call(m, vec![])
        .map_err(Exception::from_obj)?;
    let s = m.with_state(|s| s.clone());
    let stop = lean_calls::init::system::io::get_num_heartbeats();
    let passed = lean_obj::Nat::sub(&stop, &start);
    Ok(Prod::<Obj, SavedState>::new(a, SavedState::mk(s, passed)))
}

/// `Core.getAndEmptySnapshotTasks`: the state's snapshot tasks, now emptied.
pub fn get_and_empty_snapshot_tasks(
    m: &mut CoreM<'_>,
) -> Result<
    LArray<
        lean_types::lean::language::basic::SnapshotTask<
            lean_types::lean::language::basic::SnapshotTree,
        >,
    >,
    Exception,
> {
    use lean_types::lean::core_m::StateApi;
    let tasks = m.with_state(|s| s.snapshot_tasks().clone());
    m.state().update(|s| s.with_snapshot_tasks(LArray::new()));
    Ok(tasks)
}

/// `withCurrHeartbeatsImp x` (private): `x` with the context's initial heartbeats the current
/// count.
pub fn with_curr_heartbeats_imp(m: &mut CoreM<'_>, x: Obj) -> Result<Obj, Exception> {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let hb = lean_calls::init::system::io::get_num_heartbeats();
    let ctx = m.ctx().clone();
    let cold = ctx.to_cold().clone().with_init_heartbeats(hb);
    let ctx = ctx.with_to_cold(cold);
    m.with_ctx(&ctx, |m| {
        <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&x)
            .call(m, vec![])
            .map_err(Exception::from_obj)
    })
}

lean_obj::import! {
    /// `IO.getTaskState t` (`.waiting`, `.running`, `.finished` = 2).
    fn io_get_task_state_c(t: &Obj) -> u8 = "lean_io_get_task_state";
}

/// `traceBlock tag t`: a finished task's value; waiting on an unfinished one (under its trace node
/// and profile) is done by the original.
pub fn trace_block(
    m: &mut CoreM<'_>,
    tag: lean_obj::LString,
    t: lean_types::Task<Obj>,
) -> Result<Obj, Exception> {
    if io_get_task_state_c(&lean_obj::Value::into_obj(t.clone())) == 2 {
        return Ok(t.get().clone());
    }
    crate::exports::lean_corem::originals::trace_block(m, tag, t)
}
