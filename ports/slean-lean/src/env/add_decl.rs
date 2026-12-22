//! Lean/AddDecl.lean: the kernel entry points (`Kernel.Environment.addDecl`,
//! `Environment.addDeclAux`), `recordOriginalConstKind`, and the namespace registration of new
//! names (`isNamespaceName`, `registerNamePrefixes`).

use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::cancel_token::CancelToken;
use lean_types::lean::data::options::Options;
use lean_types::lean::declaration::Declaration;
use lean_types::lean::environment::{Exception, LeanEnvironment};

type LOption<T> = lean_types::Option<T>;
type Except<E, A> = lean_types::init::prelude::Except<E, A>;

/// `Nat.toUSize n`: the low bits.
fn to_usize(n: &Nat) -> usize {
    match n.to_u64() {
        Some(v) => v as usize,
        None => n.limbs().and_then(|l| l.first().copied()).unwrap_or(0) as usize,
    }
}
fn opt_name(s: &str) -> Name {
    crate::data::data::options::name(s)
}
/// `debug.skipKernelTC.get opts`.
fn skip_kernel_tc(opts: &Options) -> bool {
    crate::data::data::options::get_bool(opts, &opt_name("debug.skipKernelTC"), false)
}
/// `(Core.getMaxHeartbeats opts).toUSize`: `maxHeartbeats` thousands.
fn max_heartbeats(opts: &Options) -> usize {
    let n = crate::data::data::options::get_nat(opts, &opt_name("maxHeartbeats"), 200000);
    to_usize(&n.mul(&Nat::small(1000)))
}
/// `kernelMaxRecDepth opts` (private, Lean/AddDecl.lean): `maxRecDepth`, or 0 (no limit) when it
/// does not fit a `USize`.
fn kernel_max_rec_depth(opts: &Options) -> usize {
    let n = crate::data::data::options::get_nat(opts, &opt_name("maxRecDepth"), 512);
    n.to_u64().map_or(0, |v| v as usize)
}

<<<<<<< branch
/// The kernel's hook for the checks `addDecl` runs in tasks (spec 014 FR41: slean-kernel-lean's
/// speculative checks), registered by slean-kernel-lean.
pub use slean_kernel_lean::spec::KernelCheckHook;

/// Tells the kernel's hook, if any, that a task now checks `decl` against `env.checked`.
fn kernel_check_started(
    env: &LeanEnvironment,
    decl: &Declaration,
    cancel_tk: &CancelToken,
    opts: &Options,
) {
    use lean_types::lean::environment::LeanEnvironmentApi;
    let Some(hook) = slean_kernel_lean::spec::kernel_check_hook() else {
        return;
    };
    if skip_kernel_tc(opts) {
        return;
    }
    let checked = env.checked();
    let kenv = slean_init::system::init::system::io::has_finished(::lean_obj::retype_ref(checked))
        .then(|| checked.get());
    hook(
        decl.as_obj(),
        kenv.map(|k| k.as_obj()),
        cancel_tk.as_obj(),
        max_heartbeats(opts),
        kernel_max_rec_depth(opts),
    );
}

/// `Kernel.Environment.addDecl env opts decl cancelTk?`: the kernel's check, or no check under
/// `debug.skipKernelTC`.
#[lean_obj::lean_export("Lean.Kernel.Environment.addDecl", boxed)]
pub fn kernel_environment_add_decl(
    env: KernelEnvironment,
    opts: &Options,
    decl: &Declaration,
    cancel_tk_q: &LOption<CancelToken>,
) -> Except<Exception, KernelEnvironment> {
    if skip_kernel_tc(opts) {
        ::lean_obj::retype(slean_kernel_lean::ffi::add_decl_without_checking(
            ::lean_obj::retype(env),
            ::lean_obj::retype_ref(decl),
        ))
    } else {
        ::lean_obj::retype(slean_kernel_lean::ffi::add_decl_checked(
            ::lean_obj::retype(env),
            max_heartbeats(opts),
            kernel_max_rec_depth(opts),
            ::lean_obj::retype_ref(decl),
            ::lean_obj::retype_ref(cancel_tk_q),
        ))
    }
}
||||||| base
/// The kernel's hook for the checks `addDecl` runs in tasks (spec 014 FR41: slean-kernel-lean's
/// speculative checks), registered by slean-kernel-lean.
pub use slean_kernel_lean::spec::KernelCheckHook;

/// Tells the kernel's hook, if any, that a task now checks `decl` against `env.checked`.
fn kernel_check_started(
    env: &LeanEnvironment,
    decl: &Declaration,
    cancel_tk: &CancelToken,
    opts: &Options,
) {
    use lean_types::lean::environment::LeanEnvironmentApi;
    let Some(hook) = slean_kernel_lean::spec::kernel_check_hook() else {
        return;
    };
    if skip_kernel_tc(opts) {
        return;
    }
    let checked = env.checked();
    let kenv = slean_init::system::init::system::io::has_finished(::lean_obj::retype_ref(checked))
        .then(|| checked.get());
    hook(
        decl.as_obj(),
        kenv.map(|k| k.as_obj()),
        cancel_tk.as_obj(),
        max_heartbeats(opts),
        max_rec_depth(opts),
    );
}

/// `Kernel.Environment.addDecl env opts decl cancelTk?`: the kernel's check, or no check under
/// `debug.skipKernelTC`.
#[lean_obj::lean_export("Lean.Kernel.Environment.addDecl", boxed)]
pub fn kernel_environment_add_decl(
    env: KernelEnvironment,
    opts: &Options,
    decl: &Declaration,
    cancel_tk_q: &LOption<CancelToken>,
) -> Except<Exception, KernelEnvironment> {
    if skip_kernel_tc(opts) {
        ::lean_obj::retype(slean_kernel_lean::ffi::add_decl_without_checking(
            ::lean_obj::retype(env),
            ::lean_obj::retype_ref(decl),
        ))
    } else {
        ::lean_obj::retype(slean_kernel_lean::ffi::add_decl_checked(
            ::lean_obj::retype(env),
            max_heartbeats(opts),
            max_rec_depth(opts),
            ::lean_obj::retype_ref(decl),
            ::lean_obj::retype_ref(cancel_tk_q),
        ))
    }
}
=======
>>>>>>> main
/// `Environment.addDeclAux env opts decl cancelTk?`.
pub fn add_decl_aux(
    env: LeanEnvironment,
    opts: &Options,
    decl: &Declaration,
    cancel_tk_q: &LOption<CancelToken>,
) -> Except<Exception, LeanEnvironment> {
    crate::env::environment::add_decl_core(
        env,
        max_heartbeats(opts),
        kernel_max_rec_depth(opts),
        decl,
        cancel_tk_q,
        !skip_kernel_tc(opts),
    )
}
/// `recordOriginalConstKind env declName kind`: `privateConstKindsExt.insert env declName kind`.
pub fn record_original_const_kind(
    env: LeanEnvironment,
    decl_name: Name,
    kind: lean_types::lean::environment::ConstantKind,
) -> LeanEnvironment {
    let ext = crate::lean_globals::lean::original_const_kind::PRIVATE_CONST_KINDS_EXT.get();
    crate::env::env_extension::map_insert(
        lean_types::lean::env_extension::MapDeclarationExtension::<Obj>::cast_ref(ext.as_obj())
            .clone(),
        env,
        decl_name,
        Obj::boxed(kind as usize),
        false,
    )
}

/// `addAndCompile decl logCompileErrors markMeta`: `addDecl decl`, its declarations marked `meta`
/// when asked (each through `modifyEnv`, which empties the cache), then `compileDecl`.
#[lean_obj::lean_export("Lean.addAndCompile", boxed, types(ret = "()"))]
pub fn add_and_compile(
    m: &mut lean_types::monad::CoreM<'_>,
    decl: Declaration,
    log_compile_errors: bool,
    mark_meta: bool,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_types::ListApi;
    use lean_types::lean::core_m::{Cache, CacheApi, StateApi};
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use slean_rt::containers::PersistentHashMapExt;
    crate::env::add_decl::add_decl(m, decl.clone(), false)?;
    if mark_meta {
        for n in crate::data::vocab::declaration::get_names(decl.clone()).iter() {
            let n = n.clone();
            m.state().update(|s| {
                let env = crate::compiler_ir::compiler::meta_attr::mark_meta(s.env().clone(), n);
                s.with_env(env).with_cache(Cache::mk(
                    PersistentHashMap::empty(),
                    PersistentHashMap::empty(),
                ))
            });
        }
    }
    crate::env::core_m_ops::compile_decl(m, decl, log_compile_errors)
}

lean_obj::import! {
    /// `ST.Prim.Ref.get`.
    fn st_ref_get_ad(r: &Obj) -> Obj = "lean_st_ref_get";
}

/// `snapshotEnvLinterOptions declName` (Lean/AddDecl.lean): with environment linter options
/// registered (Mathlib's; core registers none), unless `declName` is an auxiliary or private
/// declaration, each option's value under the current linter options recorded for it in
/// `envLinterSnapshotExt`.
pub fn snapshot_env_linter_options(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::core_m::StateApi;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::linter::init::{LinterOptions, LinterOptionsApi as _};
    use slean_rt::containers::TreeMapExt as _;
    let opts = st_ref_get_ad(crate::lean_globals::lean::linter::init::ENV_LINTER_OPTIONS_REF.get());
    let opts = lean_obj::LArray::<Obj>::from_obj(opts);
    if opts.is_empty() {
        return Ok(Obj::boxed(0));
    }
    // `getLinterOptions`: the options with `linterSetsExt`'s linter sets
    let linter_options = {
        let options = crate::env::core_m_ops::checked_options(m.ctx());
        let env = m.with_state(|s| s.env().clone());
        let ext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
            crate::lean_globals::lean::linter::init::LINTER_SETS_EXT
                .get()
                .as_obj(),
        );
        let mode = ext.to_env_extension().async_mode().clone();
        let inst = lean_types::init::prelude::Inhabited::<Obj>::from_obj(
            crate::lean_globals::lean::linter::init::INST_INHABITED_LINTER_SETS_STATE
                .get()
                .clone()
                .into_obj(),
        );
        let state = crate::env::environment::persistent_get_state(
            inst,
            ext,
            env,
            &mode,
            Name::anonymous(),
            false,
        );
        let sets = state.ctor().expect("a LinterSetsState").field(0).clone();
        LinterOptions::mk(options, sets)
    };
    if crate::env::auto_decl::is_auto_decl_or_private_internal(m, decl_name.clone())? {
        return Ok(Obj::boxed(0));
    }
    let snapshot = opts.iter().fold(
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Obj>::empty(),
        |snap, opt| {
            let opt =
                lean_types::lean::data::options::Option::<lean_types::Boxed<bool>>::cast_ref(opt);
            let v = crate::elab::linter::entries::get_linter_value(opt, &linter_options);
            snap.insert(
                slean_rt::containers::name::quick_cmp,
                opt.name().clone(),
                Obj::boxed(v as usize),
            )
        },
    );
    m.modify_env(|env| {
        crate::env::env_extension::map_insert(
            ENV_LINTER_SNAPSHOT_EXT.get().clone(),
            env,
            decl_name,
            snapshot.into_obj(),
            false,
        )
    });
    Ok(Obj::boxed(0))
}

lean_obj::global! {
    /// `Lean.Linter.envLinterSnapshotExt`.
    pub static ENV_LINTER_SNAPSHOT_EXT: lean_types::lean::env_extension::MapDeclarationExtension<Obj> = "l_Lean_Linter_envLinterSnapshotExt";
}

static N_WARN_SORRY: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::prelude::NameApi;
    Name::str(
        Name::str(Name::anonymous(), lean_obj::LString::new("warn")),
        lean_obj::LString::new("sorry"),
    )
});

/// `warnIfUsesSorry decl` (Lean/AddDecl.lean): with `warn.sorry` on, no error logged yet and a
/// `sorry` in the declaration, a warning naming the `sorry` found (a synthetic one first, else
/// the first), each found in `MetaM` (`{}` context and state) by `Declaration.forEachSorryM`,
/// which enters binders with fresh free variables as the original does.
pub fn warn_if_uses_sorry(
    m: &mut lean_types::monad::CoreM<'_>,
    decl: Declaration,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_types::lean::core_m::StateApi;
    let on = {
        let opts = crate::env::core_m_ops::checked_options(m.ctx());
        crate::data::data::options::get_bool(&opts, N_WARN_SORRY.get(), true)
    };
    if !on {
        return Ok(Obj::boxed(0));
    }
    let has_errors = m.with_state(|s| crate::data::vocab::message::has_errors(s.messages()));
    if has_errors || !crate::data::util::sorry::declaration_has_sorry(&decl) {
        return Ok(Obj::boxed(0));
    }
    let sorries = find_sorries(m, decl)?;
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let pick = sorries
        .iter()
        .find(|(synthetic, _)| *synthetic)
        .or_else(|| sorries.first());
    let msg = match pick {
        Some((_, s)) => MessageData::compose(
            MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(
                    lean_obj::LString::new("declaration uses `"),
                ),
                s.clone(),
            ),
            crate::data::vocab::message_format::string_to_message_data_port(
                lean_obj::LString::new("`"),
            ),
        ),
        None => crate::data::vocab::message_format::string_to_message_data_port(
            lean_obj::LString::new("declaration uses `sorry`"),
        ),
    };
    let tag = Name::str(Name::anonymous(), lean_obj::LString::new("hasSorry"));
    crate::core::rt::log::log_warning(m, MessageData::tagged(tag, msg))?;
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    /// `Declaration.forEachSorryM decl fn` (Lean/Meta/Sorry.lean; slean-meta's port of the
    /// generic declaration): `m`, then its `Monad`, `MonadLiftT MetaM m` and `MonadControlT MetaM m`.
    fn ad_declaration_for_each_sorry_m(m: Obj, monad: Obj, lift: Obj, ctl: Obj, decl: Obj, f: Obj) -> Obj =
        "l_Lean_Declaration_forEachSorryM";
    /// `instMonadLiftT m : MonadLiftT m m`.
    fn ad_inst_monad_lift_t_refl(m: Obj) -> Obj = "l_instMonadLiftT";
    /// `instMonadControlTOfPure : MonadControlT m m` from `Pure m`.
    fn ad_inst_monad_control_t_of_pure(pure: Obj) -> Obj = "l_instMonadControlTOfPure___redArg";
}

/// `warnIfUsesSorry`'s `findSorry |>.run #[] |>.run'`: each `sorry` of the declaration in
/// `forExprM` order, whether it is synthetic and the `sorry` with its message context
/// (`addMessageContext`, at `MetaM`, where binders entered have fresh free variables). The
/// original's `StateRefT` array is a reference the visitor pushes to.
fn find_sorries(
    core: &mut lean_types::monad::CoreM<'_>,
    decl: Declaration,
) -> Result<
    Vec<(bool, lean_types::lean::message::MessageData)>,
    lean_types::lean::exception::Exception,
> {
    use crate::core::rt::trace::TraceM as _;
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::message::MessageData;
    let acc = lean_types::externs::init::system::st::prim_mk_ref::<Obj, Obj>(
        lean_obj::LArray::<Obj>::new().into_obj(),
    );
    let visit = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![acc.clone().into_obj()],
        1,
        |m, caps, args| {
            let s =
                lean_types::lean::expr::Expr::from_obj(args.into_iter().next().expect("the sorry"));
            let synthetic = crate::data::util::sorry::is_synthetic_sorry(&s);
            let md = m
                .add_message_context(crate::data::vocab::message_format::of_expr_port(s))
                .map_err(|e| e.into_obj())?;
            let r = lean_types::init::system::st::Ref::<Obj, Obj>::cast_ref(&caps[0]);
            let arr = lean_obj::LArray::<Obj>::from_obj(
                lean_types::externs::init::system::st::r_ref_take(r),
            );
            let pair = lean_types::Prod::new(Obj::boxed(synthetic as usize), md.into_obj());
            lean_types::externs::init::system::st::r_ref_put_(
                r,
                arr.push(pair.into_obj()).into_obj(),
            );
            Ok(Obj::boxed(0))
        },
    );
    // `m := MetaM`: `findSorry` keeps its array in a reference, not a `StateRefT` layer
    let monad = crate::lean_globals::lean::meta::basic::INST_MONAD_META_M
        .get()
        .clone();
    let pure = monad
        .as_obj()
        .ctor()
        .and_then(|c| c.field(0).ctor().map(|a| a.field(1).clone()))
        .expect("Monad MetaM's Pure");
    let act = ad_declaration_for_each_sorry_m(
        Obj::boxed(0),
        monad.into_obj(),
        ad_inst_monad_lift_t_refl(Obj::boxed(0)),
        ad_inst_monad_control_t_of_pure(pure),
        decl.into_obj(),
        visit.into_obj(),
    );
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        lean_obj::closure::Closure::cast_ref(&act)
            .call(&mut m3, Vec::new())
            .map_err(lean_types::lean::exception::Exception::from_obj)
    });
    r?;
    let arr =
        lean_obj::LArray::<Obj>::from_obj(lean_types::externs::init::system::st::r_ref_get_(&acc));
    Ok(arr
        .iter()
        .map(|p| {
            let p = lean_types::Prod::<Obj, MessageData>::cast_ref(p);
            (p.fst().unbox() == Some(1), p.snd().clone())
        })
        .collect())
}

// ----- `addDecl` and its `addDeclCore` (Lean source: src/Lean/AddDecl.lean) -----

use lean_types::lean::declaration::ConstantVal;
use lean_types::lean::exception::Exception as CoreException;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
type List<T> = lean_types::List<T>;

/// `throwKernelException ex` in `CoreM` (Lean source: src/Lean/Exception.lean): an interrupt as
/// `throwInterruptException`, any other kernel exception as `throwError` of its message under the
/// current options.
fn ad_throw_kex(m: &mut CoreM<'_>, ex: Obj) -> core::result::Result<Obj, CoreException> {
    use lean_types::lean::core_m::ContextApi;
    use lean_types::lean::environment::{Exception as KernelException, ExceptionView};
    use lean_types::lean::exception::ExceptionApi;
    let kex = KernelException::from_obj(ex);
    if matches!(kex.view(), ExceptionView::Interrupted) {
        return Err(CoreException::internal(
            crate::lean_globals::lean::exception::INTERRUPT_EXCEPTION_ID
                .get()
                .clone(),
            // `{}`: no extra data
            lean_types::lean::data::kv_map::KVMap::from_obj(Obj::boxed(0)),
        ));
    }
    let opts = crate::env::core_m_ops::checked_options(m.ctx());
    let msg = crate::data::vocab::message_format::kernel_exception_to_message_data(kex, opts);
    // `throwError`: the reference, and the message's context added
    let r = m.ctx().r#ref().clone();
    let msg = crate::core::rt::trace::TraceM::add_message_context(m, msg)?;
    Err(CoreException::error(r, msg))
}

/// `ofExceptKernelException x` in `CoreM`: the value, or the kernel exception thrown.
fn ad_of_except_kex(m: &mut CoreM<'_>, x: Obj) -> core::result::Result<Obj, CoreException> {
    use lean_types::init::prelude::ExceptView;
    match lean_types::init::prelude::Except::<Obj, Obj>::from_obj(x).view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => ad_throw_kex(m, a0.clone()),
    }
}

use crate::core::rt::names::name as ad_name;
static N_ADD_DECL: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| ad_name(&["addDecl"]));
static N_KERNEL: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| ad_name(&["Kernel"]));
static N_PROFILER: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| ad_name(&["profiler"]));
static N_PRIVATE_IN_PUBLIC: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| ad_name(&["backward", "privateInPublic"]));
static N_SORRY_AX: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| ad_name(&["sorryAx"]));
static N_BOOL_TRUE: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| ad_name(&["Bool", "true"]));
/// `decl_name%` of `addDeclCore`: `_private.Lean.AddDecl.0.Lean.addDeclCore`.
static N_ADD_DECL_CORE: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::prelude::NameApi;
    let p = Name::num(ad_name(&["_private", "Lean", "AddDecl"]), Nat::small(0));
    Name::str(
        Name::str(p, lean_obj::LString::new("Lean")),
        lean_obj::LString::new("addDeclCore"),
    )
});

fn ad_options(m: &CoreM<'_>) -> Options {
    crate::env::core_m_ops::checked_options(m.ctx())
}
fn ad_get_env(m: &CoreM<'_>) -> LeanEnvironment {
    use lean_types::lean::core_m::StateApi;
    m.with_state(|s| s.env().clone())
}
/// `setEnv env` in `CoreM`: the environment replaced, the cache reset.
fn ad_set_env(m: &mut CoreM<'_>, env: LeanEnvironment) {
    crate::core::rt::core_m::CoreOps::modify_env(m, |_| env);
}
/// `isTracingEnabledFor cls` or `trace.profiler` on: `withTraceNode cls` records a node.
fn ad_cancel_tk(m: &CoreM<'_>) -> LOption<CancelToken> {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    m.ctx().to_cold().cancel_tk_q().clone()
}

/// `addDecl decl forceExpose`: `addDeclCore`, then each top-level name's environment linter
/// options snapshot.
#[lean_obj::lean_export("Lean.addDecl", boxed, slot, types(ret = "()"))]
pub fn add_decl(
    m: &mut CoreM<'_>,
    decl: Declaration,
    force_expose: bool,
) -> Result<Obj, CoreException> {
    add_decl_core(m, decl.clone(), force_expose)?;
    for n in crate::data::vocab::declaration::get_top_level_names(decl).iter() {
        snapshot_env_linter_options(m, n.clone())?;
    }
    Ok(Obj::boxed(0))
}

/// `addDeclCore decl forceExpose`: under an `addDecl` trace node, the declaration added
/// asynchronously when it is a theorem, a definition, an opaque or an axiom (its preliminary
/// constant committed at once, the kernel check in a task under `Elab.async`), otherwise
/// synchronously; each exporting decision traced as the original does.
pub fn add_decl_core(
    m: &mut CoreM<'_>,
    decl: Declaration,
    force_expose: bool,
) -> Result<Obj, CoreException> {
    let names = crate::data::vocab::declaration::get_names(decl.clone());
    crate::core::rt::trace::with_trace_node(
        m,
        N_ADD_DECL.get(),
        crate::core::rt::trace::default_trace_result::<Obj>,
        |_, _| Ok(ad_names_msg("adding declarations ", names.clone())),
        |m| add_decl_core_body(m, decl, force_expose),
        true,
        "",
    )
}

/// `m!"{prefix}{names}"`: the prefix, then the names as a list.
fn ad_names_msg(
    prefix: &str,
    names: lean_types::List<Name>,
) -> lean_types::lean::message::MessageData {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let items: Vec<MessageData> = names
        .iter()
        .map(|n| crate::data::vocab::message::message_of_name(n.clone()))
        .collect();
    MessageData::compose(
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
            prefix,
        )),
        crate::data::vocab::message::message_of_list(lean_types::List::from_vec(items)),
    )
}

/// `trace[addDecl] m!"exporting {what} {name} as axiom"`.
fn ad_trace_exporting_as_axiom(
    m: &mut CoreM<'_>,
    what: &str,
    name: &Name,
) -> Result<(), CoreException> {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    crate::core::rt::trace::trace(m, N_ADD_DECL.get(), || {
        MessageData::compose(
            MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(
                    lean_obj::LString::new(&format!("exporting {what} ")),
                ),
                crate::data::vocab::message::message_of_name(name.clone()),
            ),
            crate::data::vocab::message_format::string_to_message_data_port(
                lean_obj::LString::new(" as axiom"),
            ),
        )
    })
}

/// `trace[addDecl] msg` of a plain message.
fn ad_trace_text(m: &mut CoreM<'_>, msg: &str) -> Result<(), CoreException> {
    crate::core::rt::trace::trace(m, N_ADD_DECL.get(), || {
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(msg))
    })
}

fn add_decl_core_body(
    m: &mut CoreM<'_>,
    decl: Declaration,
    force_expose: bool,
) -> Result<Obj, CoreException> {
    // Tasks of the environment's own constants, whose effects a rollback discards with the
    // environment: a native `simp` run's journal does not count them (spec 027 FR27).
    slean_rt::refs::spawns_unwatched(move || {
        use lean_types::lean::declaration::{
            AxiomVal, AxiomValApi, ConstantInfo, ConstantInfoApi, DeclarationView,
            DefinitionSafety, DefinitionValApi, OpaqueValApi, TheoremValApi,
        };
        use lean_types::lean::environment::{
            AddConstAsyncResultApi, ConstantKind, EnvironmentHeaderApi, LeanEnvironmentApi,
        };
        let opts = ad_options(m);
        let names = crate::data::vocab::declaration::get_names(decl.clone());
        crate::core::rt::core_m::CoreOps::modify_env(m, |env| {
            names.iter().fold(env, |e, n| {
                crate::env::auto_decl::register_name_prefixes(e, n.clone())
            })
        });
        let env = ad_get_env(m);
        let is_module = crate::env::environment::header(&env).is_module();
        let exporting = env.is_exporting();
        let axiom = |v: &ConstantVal, is_unsafe: bool| {
            LOption::some(ConstantInfo::axiom_info(AxiomVal::mk(v.clone(), is_unsafe)))
        };
        // the case's constant, and what it is exported as (traced as `exporting <what> … as axiom`)
        let defn_case = |d: &lean_types::lean::declaration::DefinitionVal| {
            let ex = if !force_expose && is_module && !exporting {
                Some(axiom(
                    d.to_constant_val(),
                    d.safety() != DefinitionSafety::Safe,
                ))
            } else {
                None
            };
            (
                d.to_constant_val().name().clone(),
                ConstantInfo::defn_info(d.clone()),
                ConstantKind::Defn,
                ex.map(|e| (e, "definition")),
            )
        };
        let (name, info, kind, ex) = match decl.view() {
            DeclarationView::ThmDecl { val } => {
                let ex = if !force_expose && is_module {
                    Some((axiom(val.to_constant_val(), false), "theorem"))
                } else {
                    None
                };
                (
                    val.to_constant_val().name().clone(),
                    ConstantInfo::thm_info(val.clone()),
                    ConstantKind::Thm,
                    ex,
                )
            }
            DeclarationView::DefnDecl { val } => defn_case(val),
            DeclarationView::MutualDefnDecl { defns } if defns.len() == 1 => {
                defn_case(defns.iter().next().expect("one definition"))
            }
            DeclarationView::OpaqueDecl { val } => {
                let ex = if !force_expose && is_module && !exporting {
                    Some((axiom(val.to_constant_val(), val.is_unsafe()), "opaque"))
                } else {
                    None
                };
                (
                    val.to_constant_val().name().clone(),
                    ConstantInfo::opaque_info(val.clone()),
                    ConstantKind::Opaque,
                    ex,
                )
            }
            DeclarationView::AxiomDecl { val } => (
                val.to_constant_val().name().clone(),
                ConstantInfo::axiom_info(val.clone()),
                ConstantKind::Axiom,
                None,
            ),
            _ => {
                ad_trace_text(m, "no matching async adding rules, adding synchronously")?;
                return add_decl_core_do_add(m, decl);
            }
        };
        let mut exported = match ex {
            Some((e, what)) => {
                ad_trace_exporting_as_axiom(m, what, &name)?;
                e
            }
            None => LOption::none(),
        };
        // Checked early, so that no extension panics before the kernel's own check.
        if crate::env::environment::contains_on_branch(&env, &name) {
            let ex = lean_types::lean::environment::Exception::already_declared(
                env.checked().get().clone(),
                name,
            );
            return ad_throw_kex(m, ex.into_obj());
        }
        let all_private = crate::data::vocab::declaration::get_top_level_names(decl.clone())
            .iter()
            .all(crate::core::private_name::is_private_name);
        if all_private {
            exported =
                if crate::data::data::options::get_bool(&opts, N_PRIVATE_IN_PUBLIC.get(), false) {
                    ad_trace_text(m, "private decl under `privateInPublic`, exporting as is")?;
                    LOption::some(info.clone())
                } else {
                    ad_trace_text(m, "not exporting private declaration at all")?;
                    LOption::none()
                };
        } else if exported.get().is_some() {
            // the original kind, unless `recordOriginalConstKind` kept it already (v4.36; up to v4.35
            // it is inserted again)
            let ext = crate::lean_globals::lean::original_const_kind::PRIVATE_CONST_KINDS_EXT.get();
            let mext = lean_types::lean::env_extension::MapDeclarationExtension::<Obj>::cast_ref(
                ext.as_obj(),
            );
            let found = crate::env::env_extension::map_find(
                lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0)),
                mext,
                ad_get_env(m),
                name.clone(),
                &lean_types::lean::environment::AsyncMode::local(),
                lean_types::lean::environment::OLeanLevel::Exported,
            )
            .get()
            .is_some();
            if !found {
                let mext = mext.clone();
                let (n, k) = (name.clone(), kind);
                crate::core::rt::core_m::CoreOps::modify_env(m, |env| {
                    crate::env::env_extension::map_insert(
                        mext,
                        env,
                        n,
                        Obj::boxed(k as usize),
                        false,
                    )
                });
            }
        } else {
            ad_trace_text(m, "no matching exporting rules, exporting as is")?;
            exported = LOption::some(info.clone());
        }
        let env = ad_get_env(m);
        let exported_kind = match exported.get() {
            Some(e) => LOption::some(lean_types::Boxed::new(
                crate::env::environment::constant_kind_of(e),
            )),
            None => LOption::none(),
        };
        let res = match crate::env::environment::add_const_async(
            env.clone(),
            name,
            kind,
            exported_kind,
            false,
            true,
        ) {
            Ok(r) => r,
            Err(e) => return Err(crate::env::core_m_ops::io_error_to_exception(m, e)),
        };
        // the preliminary constant, reported at once
        let commit_exported = LOption::some(match exported.get() {
            Some(e) => e.clone(),
            None => info.clone(),
        });
        if let Err(e) = crate::env::environment::commit_const(
            res.clone(),
            res.async_env().clone(),
            LOption::some(info),
            commit_exported,
        ) {
            return Err(crate::env::core_m_ops::io_error_to_exception(m, e));
        }
        ad_set_env(m, res.main_env().clone());
        if crate::env::core_m_ops::elab_async(&opts) {
            use lean_types::lean::language::basic::{SnapshotTask, SnapshotTaskApi};
            let tk = slean_init::system::init::system::cancel_token::new();
            let act =
                lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
                    vec![decl.into_obj(), res.clone().into_obj()],
                    1,
                    |m, caps, _args| {
                        let decl = Declaration::cast_ref(&caps[0]).clone();
                        let res =
                            lean_types::lean::environment::AddConstAsyncResult::cast_ref(&caps[1])
                                .clone();
                        add_decl_core_do_add_and_commit(m, decl, res).map_err(Value::into_obj)
                    },
                );
            let desc = slean_init::core_data::init::data::to_string::name::name_to_string(
                N_ADD_DECL_CORE.get().clone(),
                true,
            );
            let check_act = crate::env::core_m_ops::wrap_async_as_snapshot(
                m,
                act.into_obj(),
                LOption::some(tk.clone()),
                desc,
            )?;
            let t = slean_rt::task_reads::by_ports(|| {
                lean_types::externs::init::system::io::base_io_map_task::<Obj, Obj>(
                    check_act,
                    lean_types::Task::from_obj(env.checked().clone().into_obj()),
                    Nat::small(0),
                    false,
                )
            });
            let task = SnapshotTask::mk(
                LOption::none(),
                lean_types::lean::language::basic::ReportingRange::from_obj(Obj::boxed(2)),
                LOption::some(tk),
                lean_types::Task::from_obj(t.into_obj()),
            );
            crate::env::core_m_ops::log_snapshot_task(m, task)
        } else {
            let main = res.main_env().clone();
            lean_obj::except::try_finally(
                m,
                |m| add_decl_core_do_add_and_commit(m, decl, res),
                |m| {
                    ad_set_env(m, main);
                    Ok(())
                },
            )
        }
    })
}

/// `addDeclCore`'s `doAddAndCommit`: `doAdd` on the asynchronous branch, then (whatever it did)
/// `commitCheckEnv` of the environment it left.
fn add_decl_core_do_add_and_commit(
    m: &mut CoreM<'_>,
    decl: Declaration,
    res: lean_types::lean::environment::AddConstAsyncResult,
) -> Result<Obj, CoreException> {
    use lean_types::lean::environment::AddConstAsyncResultApi;
    ad_set_env(m, res.async_env().clone());
    lean_obj::except::try_finally(
        m,
        |m| add_decl_core_do_add(m, decl),
        |m| {
            let env = ad_get_env(m);
            crate::env::environment::commit_check_env(res, env)
                .map_err(|e| crate::env::core_m_ops::io_error_to_exception(m, e))
        },
    )
}

/// `addDeclCore.doAdd`: `warnIfUsesSorry`, then the kernel's check; when it fails, the declaration
/// is added as an axiom (`addAsAxiom`) to avoid follow-up errors and the error rethrown. With the
/// profiler or a `Kernel` trace on, the original (which records them).
pub fn add_decl_core_do_add(m: &mut CoreM<'_>, decl: Declaration) -> Result<Obj, CoreException> {
    // `profileitM Exception "type checking" (← getOptions) do withTraceNode `Kernel …`
    let opts = ad_options(m);
    if !crate::data::data::options::get_bool(&opts, N_PROFILER.get(), false) {
        return add_decl_core_do_add_traced(m, decl);
    }
    let act = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
        vec![decl.into_obj()],
        0,
        |m, caps, _| {
            add_decl_core_do_add_traced(m, Declaration::cast_ref(&caps[0]).clone())
                .map_err(Value::into_obj)
        },
    );
    // the action applied to the handle's arguments: an `EIO Exception Unit`
    let n = <CoreM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let eio =
        lean_obj::closure::Closure::from_fn_with(vec![act.into_obj()], n + 1, |caps, mut args| {
            args.pop();
            lean_obj::closure::est_out(Ok(lean_obj::closure::Closure::cast_ref(&caps[0])
                .clone()
                .apply(args)))
        })
        .call(m, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    ::lean_obj::retype_result(crate::data::util::profile::profileit_io_unsafe(
        &lean_obj::LString::new("type checking"),
        &opts,
        eio,
        Name::anonymous(),
    ))
}

/// `doAdd`'s body under its `Kernel` trace node: `warnIfUsesSorry`, then the kernel's check; when
/// it fails, the declaration added as an axiom (`addAsAxiom`) and the error rethrown.
fn add_decl_core_do_add_traced(m: &mut CoreM<'_>, decl: Declaration) -> Result<Obj, CoreException> {
    let names = crate::data::vocab::declaration::get_top_level_names(decl.clone());
    crate::core::rt::trace::with_trace_node(
        m,
        N_KERNEL.get(),
        crate::core::rt::trace::default_trace_result::<Obj>,
        |_, _| Ok(ad_names_msg("typechecking declarations ", names.clone())),
        |m| add_decl_core_do_add_body(m, decl),
        true,
        "",
    )
}

fn add_decl_core_do_add_body(m: &mut CoreM<'_>, decl: Declaration) -> Result<Obj, CoreException> {
    warn_if_uses_sorry(m, decl.clone())?;
    let d = decl.clone();
    lean_obj::except::try_catch(
        m,
        |m| {
            let env = ad_get_env(m);
            let opts = ad_options(m);
            let r = add_decl_aux(env, &opts, &d, &ad_cancel_tk(m));
            let env = ad_of_except_kex(m, r.into_obj())?;
            ad_set_env(m, LeanEnvironment::from_obj(env));
            Ok(Obj::boxed(0))
        },
        |m, ex| {
            add_decl_core_add_as_axiom(m, decl)?;
            Err(ex)
        },
    )
}

/// `addDeclCore.addAsAxiom`: a definition or theorem as an axiom of its type, else each of the
/// declaration's names as an axiom of type `sorryAx Prop true`, the first the kernel accepts.
pub fn add_decl_core_add_as_axiom(
    m: &mut CoreM<'_>,
    decl: Declaration,
) -> Result<Obj, CoreException> {
    use lean_types::lean::declaration::{
        AxiomVal, AxiomValApi, ConstantValApi, DeclarationApi, DeclarationView, DefinitionValApi,
        TheoremValApi,
    };
    let try_add = |m: &mut CoreM<'_>, fallback: Declaration| -> Result<bool, CoreException> {
        lean_obj::except::try_catch(
            m,
            |m| {
                let env = ad_get_env(m);
                let opts = ad_options(m);
                let r = add_decl_aux(env, &opts, &fallback, &ad_cancel_tk(m));
                let env = ad_of_except_kex(m, r.into_obj())?;
                ad_set_env(m, LeanEnvironment::from_obj(env));
                Ok(true)
            },
            |_, _| Ok(false),
        )
    };
    let sig = match decl.view() {
        DeclarationView::DefnDecl { val } => Some(val.to_constant_val().clone()),
        DeclarationView::ThmDecl { val } => Some(val.to_constant_val().clone()),
        _ => None,
    };
    if let Some(v) = sig {
        let cv = ConstantVal::mk(
            v.name().clone(),
            v.level_params().clone(),
            v.r#type().clone(),
        );
        if try_add(m, Declaration::axiom_decl(AxiomVal::mk(cv, false)))? {
            return Ok(Obj::boxed(0));
        }
    }
    use crate::data::vocab::expr::{mk_app2, mk_const, mk_sort};
    use crate::data::vocab::level::of_nat;
    for n in crate::data::vocab::declaration::get_names(decl).iter() {
        let ty = mk_app2(
            mk_const(
                N_SORRY_AX.get().clone(),
                List::cons(of_nat(&Nat::small(1)), List::nil()),
            ),
            mk_sort(of_nat(&Nat::small(0))),
            mk_const(N_BOOL_TRUE.get().clone(), List::nil()),
        );
        let cv = ConstantVal::mk(n.clone(), List::nil(), ty);
        if try_add(m, Declaration::axiom_decl(AxiomVal::mk(cv, false)))? {
            return Ok(Obj::boxed(0));
        }
    }
    Ok(Obj::boxed(0))
}
