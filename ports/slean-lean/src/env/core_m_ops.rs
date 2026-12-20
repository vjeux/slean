//! Lean/CoreM.lean (monadic part): fresh user names, arrows, the message log, saved states,
//! the level-instantiation caches, logged message kinds, `Context.setOptions`, and
//! `DeclNameGenerator.mkUniqueName`. The checks run on every step (`checkSystem`,
//! `checkInterrupted`, the option flags) stay compiled: their bodies are a few instructions.

use crate::env::environment::instantiate_level_params_call;
use crate::env::environment::{contains_on_branch, set_exporting};
use lean_obj::{LArray, Nat, Obj};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::core_m::{
    CacheApi, Cold, ColdApi, Context, ContextApi, DeclNameGenerator, DeclNameGeneratorApi,
    SavedState, SavedStateApi, StateApi,
};
use lean_types::lean::declaration::{ConstantInfo, ConstantVal, ConstantValApi};
use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironment, LeanEnvironmentApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi};
use lean_types::lean::level::Level;
use lean_types::lean::message::{MessageLog, MessageLogApi};
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{List, Prod, ProdApi};
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{PersistentHashMapExt, TreeSetExt};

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
    let mut n = idxs.iter().rev().fold(base.clone(), |n, i| {
        slean_init::core_data::init::meta::defs::name_append_index_after(n, i.clone())
    });
    if crate::env::environment::header_ref(env).is_module()
        && !env.is_exporting()
        && !crate::core::private_name::is_private_name(&n)
    {
        n = crate::core::modifiers::mk_private_name(env, n);
    }
    n
}
/// `DeclNameGenerator.mkUniqueName.isConflict n` (privacy ignored).
fn is_conflict(env: &LeanEnvironment, private_env: &LeanEnvironment, n: &Name) -> bool {
    contains_on_branch(private_env, n)
        || (crate::core::private_name::is_private_name(n)
            && contains_on_branch(
                private_env,
                &crate::core::private_name::private_to_user_name(n.clone()),
            ))
        || (!crate::core::private_name::is_private_name(n)
            && contains_on_branch(
                private_env,
                &crate::core::modifiers::mk_private_name(env, n.clone()),
            ))
}
/// `DeclNameGenerator.mkUniqueName env g infix`: `<prefix>.<infix>_<indices>`, the first not on
/// the branch.
#[lean_obj::lean_export("Lean.DeclNameGenerator.mkUniqueName")]
pub fn mk_unique_name(
    env: LeanEnvironment,
    g: DeclNameGenerator,
    infix: Name,
) -> Prod<Name, DeclNameGenerator> {
    let infix = if slean_init::core_data::init::prelude::name_has_macro_scopes(g.name_prefix())
        && slean_init::core_data::init::prelude::name_has_macro_scopes(&infix)
    {
        slean_init::core_data::init::prelude::name_erase_macro_scopes(&infix)
    } else {
        infix
    };
    let base = slean_init::core_data::init::prelude::name_append(g.name_prefix().clone(), infix);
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
#[lean_obj::lean_export("Lean.Core.Context.setOptions")]
pub fn context_set_options(
    ctx: Context,
    options: lean_types::lean::data::options::Options,
) -> Context {
    let flags = crate::env::core_m::option_flags_of_options(&options);
    let cold: Cold = ctx.to_cold().clone().with_options(options);
    lean_types::lean::core_m::ContextApi::with_option_flags(ctx.with_to_cold(cold), flags)
}

// ----- CoreM -----

/// `Core.mkFreshUserName n` (`mkFreshNameImp`): `withFreshMacroScope (MonadQuotation.addMacroScope n)`,
/// i.e. `n` with the next macro scope in the context's quotation context (`Context.quotContext`,
/// `<main module>.<uniq>._hygCtx` under a command, not the main module).
#[lean_obj::lean_export("Lean.Core.mkFreshUserName", boxed)]
pub fn mk_fresh_user_name(m: &mut CoreM<'_>, n: Name) -> CoreResult<Name> {
    let mut fresh = Nat::small(0);
    m.state().update(|s| {
        fresh = s.next_macro_scope().clone();
        let next = fresh.add(&Nat::small(1));
        s.with_next_macro_scope(next)
    });
    let ctx = m.ctx().to_cold().quot_context().clone();
    Ok(slean_init::core_data::init::prelude::add_macro_scope(
        ctx, n, fresh,
    ))
}
static X: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| Name::str(Name::anonymous(), lean_obj::LString::new("x")));
/// `mkArrow d b`: `(x : d) → b` with a fresh `x`.
#[lean_obj::lean_export("Lean.mkArrow", boxed)]
pub fn mk_arrow(m: &mut CoreM<'_>, d: Expr, b: Expr) -> CoreResult<Expr> {
    let x = mk_fresh_user_name(m, X.get().clone())?;
    Ok(Expr::forall_e(x, d, b, BinderInfo::Default))
}
/// `mkArrowN ds e`: the arrows built from the last domain to the first.
#[lean_obj::lean_export("Lean.mkArrowN", boxed)]
pub fn mk_arrow_n(m: &mut CoreM<'_>, ds: &LArray<Expr>, e: Expr) -> CoreResult<Expr> {
    let mut e = e;
    let ds: Vec<Expr> = ds.iter().cloned().collect();
    for d in ds.iter().rev() {
        e = mk_arrow(m, d.clone(), e)?;
    }
    Ok(e)
}
/// `Core.setMessageLog messages`.
#[lean_obj::lean_export("Lean.Core.setMessageLog", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn set_message_log(m: &mut CoreM<'_>, messages: MessageLog) -> CoreResult<Obj> {
    m.state().update(|s| s.with_messages(messages));
    Ok(unit())
}
/// `Core.resetMessageLog`.
#[lean_obj::lean_export("Lean.Core.resetMessageLog", boxed, red_arg(x1 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn reset_message_log(m: &mut CoreM<'_>) -> CoreResult<Obj> {
    set_message_log(m, crate::lean_globals::lean::message::EMPTY.get().clone())
}
/// `Core.getMessageLog`.
#[lean_obj::lean_export("Lean.Core.getMessageLog", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_message_log(m: &mut CoreM<'_>) -> CoreResult<MessageLog> {
    Ok(m.with_state(|s| s.messages().clone()))
}
/// `Core.getAndEmptyMessageLog`: the log, and in the state the same log marked reported.
#[lean_obj::lean_export("Lean.Core.getAndEmptyMessageLog", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_and_empty_message_log(m: &mut CoreM<'_>) -> CoreResult<MessageLog> {
    let mut out = None;
    m.state().update(|s| {
        let msgs = s.messages().clone();
        out = Some(msgs.clone());
        s.with_messages(crate::data::vocab::message::mark_all_reported(msgs))
    });
    Ok(out.expect("set by update"))
}
/// `Core.saveState`.
#[lean_obj::lean_export("Lean.Core.saveState", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn save_state(m: &mut CoreM<'_>) -> CoreResult<SavedState> {
    Ok(SavedState::mk(m.get_state(), Nat::small(0)))
}
/// `Core.SavedState.restore b`: the environment, messages, info state and snapshot tasks.
#[lean_obj::lean_export("Lean.Core.SavedState.restore", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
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
/// `us == us'` (`List.beq` with `Level.beq`) for the level-instantiation caches' hit test. The same
/// list object is equal to itself (`Level.beq` is reflexive), and each pair of levels goes to
/// `Level.beq`'s extern, slean-leanobj's `level_eq` (kind, hash, pointer and depth shortcuts),
/// called directly instead of through the exported `lean_level_eq` symbol: every
/// `inferConstType` and `instantiateValueLevelParams` hit runs this test.
fn list_eq(a: &List<Level>, b: &List<Level>) -> bool {
    if a.obj().ptr_eq(b.obj()) {
        return true;
    }
    let (mut a, mut b) = (a.iter(), b.iter());
    loop {
        match (a.next(), b.next()) {
            (None, None) => return true,
            (Some(x), Some(y)) if slean_leanobj::level::level_eq(x, y) => {}
            _ => return false,
        }
    }
}
fn cached(cache: &LevelCache, n: &Name, us: &List<Level>) -> Option<Expr> {
    cache
        .find(n)
        .and_then(|p| list_eq(p.fst(), us).then(|| p.snd().clone()))
}
/// `Core.instantiateTypeLevelParams`'s hit path: the cached instantiation of `n`'s type at `us`,
/// if any (for Rust callers that read the constant lent: slean-meta's `inferConstType`).
pub fn inst_level_type_cached(m: &CoreM<'_>, n: &Name, us: &List<Level>) -> Option<Expr> {
    m.with_state(|s| cached(s.cache().inst_level_type(), n, us))
}
/// `Core.instantiateTypeLevelParams c us`, cached by name.
#[lean_obj::lean_export("Lean.Core.instantiateTypeLevelParams", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed)]
pub fn instantiate_type_level_params(
    m: &mut CoreM<'_>,
    c: ConstantVal,
    us: List<Level>,
) -> CoreResult<Expr> {
    if let Some(r) = m.with_state(|s| cached(s.cache().inst_level_type(), c.name(), &us)) {
        return Ok(r);
    }
    let r = instantiate_level_params_call(c.r#type(), c.level_params(), &us);
    let entry = Prod::new(us, r.clone());
    // spec 016: the cache and its map updated in place
    m.state().update(|s| {
        s.update_cache(|cache| cache.update_inst_level_type(|t| t.insert(c.name().clone(), entry)))
    });
    Ok(r)
}
/// `Core.instantiateValueLevelParams c us allowOpaque`, cached by name; a constant without a value
/// is Lean's error.
#[lean_obj::lean_export("Lean.Core.instantiateValueLevelParams", boxed)]
pub fn instantiate_value_level_params(
    m: &mut CoreM<'_>,
    c: &ConstantInfo,
    us: List<Level>,
    allow_opaque: bool,
) -> CoreResult<Expr> {
    let name = crate::data::vocab::declaration::ci_name(c);
    if let Some(r) = m.with_state(|s| cached(s.cache().inst_level_value(), &name, &us)) {
        return Ok(r);
    }
    let Some(v) = crate::data::vocab::declaration::value_q(c.clone(), allow_opaque)
        .get()
        .cloned()
    else {
        // `throwError "Not a definition or theorem: {.ofConstName c.name}"`
        use lean_types::lean::message::{MessageData, MessageDataApi as _};
        let msg = MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(
                lean_obj::LString::new("Not a definition or theorem: "),
            ),
            crate::data::vocab::message_format::of_const_name_port(name.clone(), false),
        );
        return crate::core::rt::monad_env::throw_error(m, msg);
    };
    let lps = crate::data::vocab::declaration::level_params(c);
    let r = instantiate_level_params_call(&v, &lps, &us);
    let entry = Prod::new(us, r.clone());
    m.state().update(|s| {
        s.update_cache(|cache| cache.update_inst_level_value(|t| t.insert(name.clone(), entry)))
    });
    Ok(r)
}
/// `logMessageKind kind`: `true` the first time `kind` is logged.
#[lean_obj::lean_export("Lean.logMessageKind", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn log_message_kind(m: &mut CoreM<'_>, kind: Name) -> CoreResult<bool> {
    let kind = &kind;
    if m.with_state(|s| s.messages().logged_kinds().contains(quick_cmp, kind)) {
        return Ok(false);
    }
    // `modify fun s => { s with messages.loggedKinds := s.messages.loggedKinds.insert kind }`, in
    // place (spec 016)
    m.state().update(|s| {
        s.update_messages(|log| log.update_logged_kinds(|k| k.insert(quick_cmp, kind.clone())))
    });
    Ok(true)
}

// ----- Heartbeats, recorded dependencies, compilation and `ImportM` -----

/// `Core.modifyRecordedDeps f`, in place (spec 016).
fn modify_recorded_deps(
    m: &mut CoreM<'_>,
    f: impl FnOnce(lean_types::lean::core_m::RecordedDeps) -> lean_types::lean::core_m::RecordedDeps,
) {
    m.state().update(|s| s.update_recorded_deps(f));
}

/// `Core.checkMaxHeartbeatsCore moduleName optionName max`.
#[lean_obj::lean_export("Lean.Core.checkMaxHeartbeatsCore", boxed, red_arg(x0, x1, x2 borrowed, x3 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn check_max_heartbeats_core(
    m: &mut CoreM<'_>,
    module_name: lean_obj::LString,
    option_name: Name,
    max: &Nat,
) -> CoreResult<Obj> {
    crate::core::rt::imports::core_check_max_heartbeats_core(
        m,
        module_name.as_str(),
        &option_name,
        max,
    )
    .map(|()| unit())
}

/// `getRecordedOption opt` (src/Lean/CoreM.lean) for a `Nat` option: its raw value in the
/// context's options (`getOptionsUnrestricted`), the access recorded, read as a `Nat`
/// (`KVMap.Value.ofDataValue?`), else the option's default.
pub fn get_recorded_option_nat(
    m: &mut CoreM<'_>,
    opt: &lean_types::lean::data::options::Option<Nat>,
) -> CoreResult<Nat> {
    use lean_types::lean::data::kv_map::DataValueView;
    use lean_types::lean::data::options::OptionApi as _;
    let raw = crate::data::data::options::find_q(m.ctx().to_cold().options(), opt.name());
    record_option_access(m, opt.name().clone(), &raw)?;
    Ok(match raw.get().map(|v| v.view()) {
        Some(DataValueView::OfNat { v }) => v.clone(),
        _ => opt.def_value().clone(),
    })
}

/// `recordOptionAccess name value` (private): inside a recording computation, the first lookup of
/// `name` that agrees with the recording's base options.
#[lean_obj::lean_export(
    "_private.Lean.CoreM.0.Lean.recordOptionAccess",
    boxed,
    types(ret = "()")
)]
pub fn record_option_access(
    m: &mut CoreM<'_>,
    name: Name,
    value: &lean_types::Option<lean_types::lean::data::kv_map::DataValue>,
) -> CoreResult<Obj> {
    {
        use lean_types::lean::core_m::RecordedDepsApi;
        if !m.ctx().is_recording_deps() {
            return Ok(unit());
        }
        let (seen, same) = m.with_state(|s| {
            let d = s.recorded_deps();
            let seen = d
                .options()
                .iter()
                .any(|n| lean_types::externs::init::prelude::name_beq(n, &name));
            let base = crate::data::data::options::find_q(d.base(), &name);
            let same = match (base.get(), value.get()) {
                (None, None) => true,
                (Some(a), Some(b)) => {
                    ::lean_types::lean::data::kv_map::lean_inst_beq_data_value_beq::<
                        crate::data::derive_rt::Rt,
                    >(a, b)
                }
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
}

/// `recordLocalInstClass className`: inside a recording computation, that the local instances of
/// `className` were consulted (`RecordedDeps.localInstClasses`).
#[lean_obj::lean_export("Lean.recordLocalInstClass", boxed, types(ret = "()"))]
pub fn record_local_inst_class(m: &mut CoreM<'_>, class_name: Name) -> CoreResult<Obj> {
    use lean_types::lean::core_m::RecordedDepsApi;
    if !m.ctx().is_recording_deps() {
        return Ok(unit());
    }
    let known = m.with_state(|s| {
        s.recorded_deps()
            .local_inst_classes()
            .iter()
            .any(|n| lean_types::externs::init::prelude::name_beq(n, &class_name))
    });
    if !known {
        modify_recorded_deps(m, |d| {
            let classes = d.local_inst_classes().clone().push(class_name);
            d.with_local_inst_classes(classes)
        });
    }
    Ok(unit())
}

/// `recordInstClassChanges className changes`: inside a recording computation, the changes of the
/// global instances of `className` the first time they are read (`RecordedDeps.instClassChanges`,
/// keeping the first list as `recordExtGenAccess` keeps the first generation).
#[lean_obj::lean_export("Lean.recordInstClassChanges", boxed, types(ret = "()"))]
pub fn record_inst_class_changes(
    m: &mut CoreM<'_>,
    class_name: Name,
    changes: lean_types::List<lean_types::lean::core_m::InstanceChange>,
) -> CoreResult<Obj> {
    use lean_types::lean::core_m::RecordedDepsApi;
    if !m.ctx().is_recording_deps() {
        return Ok(unit());
    }
    let known = m.with_state(|s| {
        s.recorded_deps()
            .inst_class_changes()
            .iter()
            .any(|p| lean_types::externs::init::prelude::name_beq(p.fst(), &class_name))
    });
    if !known {
        modify_recorded_deps(m, |d| {
            let l = d
                .inst_class_changes()
                .clone()
                .push(Prod::new(class_name, changes));
            d.with_inst_class_changes(l)
        });
    }
    Ok(unit())
}

/// `recordExtGenAccess ext`: inside a recording computation, the generation of the
/// generation-tracked extension `ext` the first time it is read (an untracked one panics through
/// the original).
#[lean_obj::lean_export("Lean.recordExtGenAccess", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn record_ext_gen_access(
    m: &mut CoreM<'_>,
    ext: lean_types::lean::environment::EnvExtension<Obj>,
) -> CoreResult<Obj> {
    let _ = (&m, &ext);

    {
        use lean_types::lean::core_m::RecordedDepsApi;
        use lean_types::lean::environment::EnvExtensionApi;
        if !m.ctx().is_recording_deps() {
            return Ok(unit());
        }
        let Some(i) = ext.gen_idx_q().get().cloned() else {
            // `return panic! s!"environment extension `{ext.name}` (index {ext.idx}) is not
            // generation-tracked"`
            let msg = format!(
                "environment extension `{}` (index {}) is not generation-tracked",
                crate::env::environment::ext_name_string(&ext),
                ext.idx()
            );
            return Ok(core_panic(
                unit(),
                "Lean.recordExtGenAccess",
                1049,
                13,
                &msg,
            ));
        };
        let known = m.with_state(|s| s.recorded_deps().ext_gens().iter().any(|p| *p.fst() == i));
        if !known {
            let env = m.with_state(|s| s.env().clone());
            let generation = crate::env::environment::env_ext_get_gen_at(&env, &i);
            modify_recorded_deps(m, |d| {
                let gens = d.ext_gens().clone().push(Prod::new(i, generation));
                d.with_ext_gens(gens)
            });
        }
        Ok(unit())
    }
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
#[lean_obj::lean_export("Lean.compileDecl", boxed, types(ret = "()"))]
pub fn compile_decl(
    m: &mut CoreM<'_>,
    decl: lean_types::lean::declaration::Declaration,
    log_errors: bool,
) -> CoreResult<Obj> {
    let names = decl_names_for_code_gen(&decl);
    crate::env::core_m_ops::compile_decls(m, LArray::from_vec(names), log_errors)
}

// ----- Cancellation, the system checks, diagnostics and macro scopes -----

/// `Core.checkInterrupted`: the interrupt exception once the cancellation token is set.
#[lean_obj::lean_export("Lean.Core.checkInterrupted", boxed, types(ret = "()"))]
pub fn check_interrupted(m: &mut CoreM<'_>) -> CoreResult<Obj> {
    crate::core::rt::imports::core_check_interrupted(m).map(|()| unit())
}

/// `Core.checkMaxHeartbeats moduleName`: against the context's `maxHeartbeats`.
#[lean_obj::lean_export("Lean.Core.checkMaxHeartbeats", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn check_max_heartbeats(m: &mut CoreM<'_>, module_name: lean_obj::LString) -> CoreResult<Obj> {
    let max = m.ctx().to_cold().max_heartbeats().clone();
    let opt = Name::str(Name::anonymous(), lean_obj::LString::new("maxHeartbeats"));
    check_max_heartbeats_core(m, module_name, opt, &max)
}

/// `Core.checkSystem moduleName`: cancellation, then heartbeats.
#[lean_obj::lean_export("Lean.Core.checkSystem", boxed, types(ret = "()"))]
pub fn check_system(m: &mut CoreM<'_>, module_name: lean_obj::LString) -> CoreResult<Obj> {
    check_interrupted(m)?;
    check_max_heartbeats(m, module_name)
}

/// `isDiagnosticsEnabled`: the `diag` bit of the context's option flags.
#[lean_obj::lean_export("Lean.isDiagnosticsEnabled", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn is_diagnostics_enabled(m: &mut CoreM<'_>) -> CoreResult<bool> {
    Ok(lean_types::lean::core_m::ContextApi::option_flags(m.ctx())
        & crate::core::rt::core_m::OPTION_FLAG_DIAG
        != 0)
}

/// `Core.withFreshMacroScope x`: `x` under the next macro scope.
#[lean_obj::lean_export("Lean.Core.withFreshMacroScope", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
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

/// `instMonadOptionsCoreM.checkedOptions ctx`: the options, after Lean's panic inside a recording
/// computation.
#[lean_obj::lean_export("Lean.Core.instMonadOptionsCoreM.checkedOptions", boxed)]
pub fn checked_options(ctx: &Context) -> lean_types::lean::data::options::Options {
    if lean_types::lean::core_m::ContextApi::is_recording_deps(ctx) {
        return core_panic(
            ctx.to_cold().options().clone(),
            "Lean.Core.instMonadOptionsCoreM.checkedOptions",
            448,
            6,
            "`getOptions` called inside a computation recording its dependencies; use \
             `Lean.getRecordedOption` for reads that can influence the result and \
             `getOptionsUnrestricted` for all others",
        );
    }
    ctx.to_cold().options().clone()
}

/// `panic! msg` in `decl` at `Lean.CoreM:line:col`: Lean's message (`mkPanicMessageWithDecl`),
/// then `default`.
fn core_panic<T: lean_obj::Value>(default: T, decl: &str, line: u32, col: u32, msg: &str) -> T {
    let s = format!("PANIC at {decl} Lean.CoreM:{line}:{col}: {msg}");
    lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::<T>::from_obj(default.into_obj()),
        lean_obj::LString::new(&s),
    )
}

/// A failed `assert!` in a `CoreM` action: Lean's panic, then `instInhabitedCoreM`'s default
/// action, which throws the default exception.
fn core_assert_failed<T>(decl: &str, line: u32, col: u32, msg: &str) -> Result<T, Exception> {
    use lean_types::lean::exception::ExceptionApi as _;
    core_panic(unit(), decl, line, col, msg);
    Err(Exception::error(
        lean_types::init::prelude::Syntax::missing(),
        crate::lean_globals::lean::message::INST_INHABITED_MESSAGE_DATA_DEFAULT
            .get()
            .clone(),
    ))
}

static EMPTY_CAPTION: lean_obj::LeanLazy<lean_obj::LString> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new(""));

/// `Core.mkSnapshot? output ctx st desc`: the state's messages (with `output` as an information
/// message at the reference's position, when non-empty), traces and snapshot tasks as a snapshot
/// tree, or none when there is nothing to report.
#[lean_obj::lean_export("Lean.Core.mkSnapshot?", world, boxed)]
pub fn mk_snapshot_q(
    output: lean_obj::LString,
    ctx: Context,
    st: lean_types::lean::core_m::State,
    desc: lean_obj::LString,
) -> lean_types::Option<lean_types::lean::language::basic::SnapshotTree> {
    use lean_types::OptionApi;
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::core_m::{ColdApi, StateApi};
    use lean_types::lean::language::basic::{Snapshot, SnapshotApi, SnapshotTree, SnapshotTreeApi};
    use lean_types::lean::message::{BaseMessage, BaseMessageApi, MessageSeverity};
    use lean_types::lean::util::trace::TraceStateApi;
    use slean_rt::containers::PersistentArrayExt;
    let mut msgs = st.messages().clone();
    if !output.as_str().is_empty() {
        let cold = ctx.to_cold();
        let p = slean_init::core_data::init::prelude::syntax_get_pos_q(ctx.r#ref(), false)
            .get()
            .cloned()
            .unwrap_or_else(|| lean_types::init::prelude::PosRaw::from_obj(Obj::boxed(0)));
        let pos = crate::data::data::position::to_position(cold.file_map().clone(), &p);
        let data = crate::data::vocab::message::message_of_format(Format::text(output));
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
        msgs = crate::data::vocab::message::add(msg, msgs);
    }
    let traces = st.trace_state().traces();
    if !crate::data::vocab::message::has_unreported(&msgs)
        && PersistentArrayExt::size(traces) == 0
        && st.snapshot_tasks().is_empty()
    {
        return lean_types::Option::none();
    }
    let diagnostics = crate::elab::language::basic::of_message_log(msgs);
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
#[lean_obj::lean_export("Lean.Core.logSnapshotTask", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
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
#[lean_obj::lean_export("Lean.enableRealizationsForConst", boxed, types(ret = "()"))]
pub fn core_enable_realizations_for_const(m: &mut CoreM<'_>, n: Name) -> Result<Obj, Exception> {
    use lean_types::lean::core_m::StateApi;
    let env = m.with_state(|s| s.env().clone());
    let opts = {
        use lean_types::lean::core_m::{ColdApi, ContextApi};
        m.ctx().to_cold().options().clone()
    };
    let env = crate::env::environment::enable_realizations_for_const(env, opts, n);
    m.state().update(|s| {
        s.with_env(env.clone())
            .with_cache(crate::core::rt::imports::core_cache_default())
    });
    Ok(Obj::boxed(0))
}

/// `Core.withRestoreOrSaveFull reusableResult? act`: the reused result with its state restored
/// (and its heartbeats added), or `act`'s result with the state after it and the heartbeats it
/// took. A reuse while recording dependencies fails Lean's assertion.
#[lean_obj::lean_export("Lean.Core.withRestoreOrSaveFull", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn with_restore_or_save_full(
    m: &mut CoreM<'_>,
    reusable: lean_types::Option<lean_types::Prod<Obj, lean_types::lean::core_m::SavedState>>,
    act: Obj,
) -> Result<lean_types::Prod<Obj, lean_types::lean::core_m::SavedState>, Exception> {
    use lean_types::lean::core_m::{SavedState, SavedStateApi};
    use lean_types::{Prod, ProdApi};
    if let Some(p) = reusable.get() {
        if lean_types::lean::core_m::ContextApi::is_recording_deps(m.ctx()) {
            return core_assert_failed(
                "Lean.Core.withRestoreOrSaveFull",
                598,
                4,
                "assertion violation: !( __do_lift._@.Lean.CoreM.805701171._hygCtx._hyg.57.0 \
                 ).isRecordingDeps\n    ",
            );
        }
        let state = p.snd().clone();
        let s = state.to_state().clone();
        m.state().update(|_| s.clone());
        let _ = slean_init::system::init::system::io::add_heartbeats(state.passed_heartbeats());
        return Ok(p.clone());
    }
    let start = lean_types::externs::init::system::io::get_num_heartbeats();
    let a = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(act)
        .call(m, vec![])
        .map_err(Exception::from_obj)?;
    let s = m.with_state(|s| s.clone());
    let stop = lean_types::externs::init::system::io::get_num_heartbeats();
    let passed = lean_obj::Nat::sub(&stop, &start);
    Ok(Prod::<Obj, SavedState>::new(a, SavedState::mk(s, passed)))
}

/// `Core.getAndEmptySnapshotTasks`: the state's snapshot tasks, now emptied.
#[lean_obj::lean_export("Lean.Core.getAndEmptySnapshotTasks", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("_private.Lean.CoreM.0.Lean.Core.withCurrHeartbeatsImp", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn with_curr_heartbeats_imp(m: &mut CoreM<'_>, x: Obj) -> Result<Obj, Exception> {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let hb = lean_types::externs::init::system::io::get_num_heartbeats();
    let ctx = m.ctx().clone();
    let cold = ctx.to_cold().clone().with_init_heartbeats(hb);
    let ctx = ctx.with_to_cold(cold);
    m.with_ctx(&ctx, |m| {
        <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&x)
            .call(m, vec![])
            .map_err(Exception::from_obj)
    })
}

/// `withCurrHeartbeats x` (`controlAt CoreM fun runInBase => withCurrHeartbeatsImp (runInBase x)`),
/// its `_redArg`: `liftWith` over [`with_curr_heartbeats_lam_0`] bound to `restoreM`, with the
/// monad's `bind` and the `MonadControlT CoreM m` instance's functions.
#[lean_obj::lean_export("Lean.Core.withCurrHeartbeats._redArg")]
pub fn with_curr_heartbeats_red_arg(inst_monad: Obj, inst_control: Obj, x: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    lean_obj::import! {
        pap fn lam_0(x: Obj) -> Closure = "l_Lean_Core_withCurrHeartbeats___redArg___lam__0___boxed" / 5;
    }
    let field = |o: &Obj, i: usize| o.ctor().expect("an instance").field(i).clone();
    let to_bind = field(&inst_monad, 1);
    let (lift_with, restore_m) = (field(&inst_control, 0), field(&inst_control, 1));
    let lifted = Closure::cast_ref(&lift_with).apply2(Obj::boxed(0), lam_0(x).into_obj());
    let restore = Closure::cast_ref(&restore_m).apply1(Obj::boxed(0));
    Closure::cast_ref(&to_bind).apply4(Obj::boxed(0), Obj::boxed(0), lifted, restore)
}

/// `withCurrHeartbeats x` (its erased arguments dropped): [`with_curr_heartbeats_red_arg`].
#[lean_obj::lean_export("Lean.Core.withCurrHeartbeats", erased = [0, 1])]
pub fn with_curr_heartbeats(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_control: lean_types::init::control::basic::MonadControlT<Obj, Obj>,
    x: Obj,
) -> Obj {
    with_curr_heartbeats_red_arg(inst_monad.into_obj(), inst_control.into_obj(), x)
}

/// `withCurrHeartbeats`' `fun runInBase => withCurrHeartbeatsImp (runInBase x)` (its `_lam_0`).
#[lean_obj::lean_export(
    "Lean.Core.withCurrHeartbeats._redArg._lam_0",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn with_curr_heartbeats_lam_0(
    m: &mut CoreM<'_>,
    x: Obj,
    run_in_base: Obj,
) -> Result<Obj, Exception> {
    use lean_obj::Value as _;
    let act = lean_obj::closure::Closure::cast_ref(&run_in_base).apply2(Obj::boxed(0), x);
    with_curr_heartbeats_imp(m, act)
}

lean_obj::import! {
    /// `IO.getTaskState t` (`.waiting`, `.running`, `.finished` = 2).
    fn io_get_task_state_c(t: &Obj) -> u8 = "lean_io_get_task_state";
}

/// `traceBlock tag t`: a finished task's value; an unfinished one waited for under an
/// `Elab.block` trace node tagged `tag` (its message `tag`), the wait profiled as `blocked`.
#[lean_obj::lean_export("Lean.traceBlock", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn trace_block(
    m: &mut CoreM<'_>,
    tag: lean_obj::LString,
    t: lean_types::Task<Obj>,
) -> Result<Obj, Exception> {
    if io_get_task_state_c(&lean_obj::Value::into_obj(t.clone())) == 2 {
        return Ok(t.get().clone());
    }
    let tag_str = tag.as_str().to_owned();
    crate::core::rt::trace::with_trace_node(
        m,
        TRACE_BLOCK_ELAB_BLOCK.get(),
        crate::core::rt::trace::default_trace_result::<Obj>,
        |_, _| Ok(crate::data::vocab::message_format::string_to_message_data_port(tag.clone())),
        |m| {
            let opts = checked_options(m.ctx());
            if !crate::data::data::options::get_bool(&opts, TRACE_BLOCK_PROFILER.get(), false) {
                return Ok(t.get().clone());
            }
            // `profileitM Exception "blocked" opts (IO.wait t)`
            let wait = lean_obj::closure::Closure::from_fn_with(
                vec![lean_obj::Value::into_obj(t.clone())],
                1,
                |caps, _| {
                    lean_obj::closure::est_out(Ok(lean_types::Task::<Obj>::cast_ref(&caps[0])
                        .get()
                        .clone()))
                },
            );
            ::lean_obj::retype_result(crate::data::util::profile::profileit_io_unsafe(
                &lean_obj::LString::new("blocked"),
                &opts,
                lean_obj::Value::into_obj(wait),
                Name::anonymous(),
            ))
        },
        true,
        &tag_str,
    )
}

crate::static_name! {
    TRACE_BLOCK_ELAB_BLOCK = "Elab.block";
    TRACE_BLOCK_PROFILER = "profiler";
}

// ----- `Core.wrapAsync` (its returned closure a pap of its exported lambda) -----

use lean_obj::Value as _;

/// `wrapAsync`'s action (`_lam_0`, given the heartbeats and `act`): `IO.addHeartbeats heartbeats;
/// act a`.
#[lean_obj::lean_export("Lean.Core.wrapAsync._redArg._lam_0", via = "Lean.Core.CoreM", owned_slots = [0, 1], boxed)]
pub fn wa_lam_0(m: &mut CoreM<'_>, heartbeats: &Obj, act: Obj, a: Obj) -> Result<Obj, Exception> {
    let _ =
        slean_init::system::init::system::io::add_heartbeats(lean_obj::Nat::cast_ref(heartbeats));
    <lean_obj::closure::Closure as lean_obj::Value>::from_obj(act)
        .call(m, vec![a])
        .map_err(Exception::from_obj)
}

lean_obj::import! {
    pap fn wa_lam_1_pap(
        heartbeats: Obj, act: Obj, st: Obj, opts: Obj, file_name: Obj, file_map: Obj, ns: Obj,
        open_decls: Obj, init_heartbeats: Obj, max_heartbeats: Obj, quot_context: Obj,
        macro_scope: Obj, cancel_tk: Obj, rec_depth: Obj, r#ref: Obj, suppress: Obj,
        check_deprecated: Obj, recording: Obj, t: Obj
    ) -> lean_obj::closure::Closure = "l_Lean_Core_wrapAsync___redArg___lam__1___boxed" / 21;
}

lean_obj::import! {
    pap fn wa_lam_0_pap(heartbeats: Obj, act: Obj, a: Obj) -> lean_obj::closure::Closure =
        "l_Lean_Core_wrapAsync___redArg___lam__0___boxed" / 6;
    /// `ST.Prim.Ref.get`.
    fn st_ref_get_c(r: &Obj) -> Obj = "lean_st_ref_get";
    /// `ST.Prim.mkRef`.
    fn st_mk_ref_c(v: Obj) -> Obj = "lean_st_mk_ref";
}

/// `wrapAsync`'s closure (`_lam_1`, given the forked context's fields and state; an `EIO` action
/// returning its `EST.Out` cell): `act a` run over that context (its option-derived fields
/// recomputed, as `CoreM.run` does) and state, with the heartbeats since the start of elaboration
/// added; the final state discarded.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Core.wrapAsync._redArg._lam_1", world, boxed)]
pub fn wa_lam_1(
    heartbeats: Obj,
    act: Obj,
    st: Obj,
    opts: Obj,
    file_name: Obj,
    file_map: Obj,
    ns: Obj,
    open_decls: Obj,
    init_heartbeats: Obj,
    max_heartbeats: Obj,
    quot_context: Obj,
    macro_scope: Obj,
    cancel_tk: Obj,
    rec_depth: Obj,
    r#ref: Obj,
    suppress: u8,
    check_deprecated: u8,
    recording: u8,
    _t: u8,
    a: Obj,
) -> Obj {
    wa_lam_1_core(
        heartbeats,
        act,
        st,
        opts,
        file_name,
        file_map,
        ns,
        open_decls,
        init_heartbeats,
        max_heartbeats,
        quot_context,
        macro_scope,
        cancel_tk,
        rec_depth,
        r#ref,
        suppress,
        check_deprecated,
        recording,
        a,
    )
}

#[allow(clippy::too_many_arguments)]
fn wa_lam_1_core(
    heartbeats: Obj,
    act: Obj,
    st: Obj,
    opts: Obj,
    file_name: Obj,
    file_map: Obj,
    ns: Obj,
    open_decls: Obj,
    init_heartbeats: Obj,
    max_heartbeats: Obj,
    quot_context: Obj,
    macro_scope: Obj,
    cancel_tk: Obj,
    rec_depth: Obj,
    r#ref: Obj,
    suppress: u8,
    check_deprecated: u8,
    recording: u8,
    a: Obj,
) -> Obj {
    use lean_types::lean::core_m::{State, StateApi};
    use lean_types::lean::data::options::{OptionApi, Options};
    let opts = Options::from_obj(opts);
    let decl = crate::lean_globals::lean::util::rec_depth::MAX_REC_DEPTH.get();
    let max_rec = crate::data::data::options::get_nat(
        &opts,
        decl.name(),
        decl.def_value().to_u64().unwrap_or(512),
    );
    let inherited =
        st_ref_get_c(crate::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS.get());
    let flags = crate::env::core_m::option_flags_of_options(&opts);
    let cold = lean_types::lean::core_m::Cold::mk(
        lean_obj::LString::from_obj(file_name),
        lean_types::lean::data::position::FileMap::from_obj(file_map),
        opts,
        max_rec,
        Name::from_obj(ns),
        lean_types::List::from_obj(open_decls),
        Nat::from_obj(init_heartbeats),
        Nat::from_obj(max_heartbeats),
        Name::from_obj(quot_context),
        Nat::from_obj(macro_scope),
        lean_types::Option::from_obj(cancel_tk),
        lean_types::lean_std::data::hash_set::basic::HashSet::from_obj(inherited),
    );
    let ctx = lean_types::lean::core_m::Context::mk(
        cold,
        Nat::from_obj(rec_depth),
        lean_types::init::prelude::Syntax::from_obj(r#ref),
        flags,
        suppress != 0,
        lean_types::lean::core_m::DeprecationCheck::All,
        recording != 0,
    );
    let ctx = lean_types::lean::core_m::ContextApi::with_check_deprecated(
        ctx,
        lean_types::lean::core_m::DeprecationCheck::from_repr(check_deprecated),
    );
    let action = wa_lam_0_pap(heartbeats, act, a).into_obj();
    let (r, _st) = {
        lean_obj::monad::Layer::run_io(&ctx, State::from_obj(st), |m| {
            // `CoreM.run`: the kernel's diagnostics as the options ask
            let diag = flags & 512 != 0;
            let enabled =
                m.with_state(|s| crate::env::environment::kernel_is_diagnostics_enabled(s.env()));
            if enabled != diag {
                m.state().update(|s| {
                    let env = crate::env::environment::kernel_enable_diag(s.env().clone(), diag);
                    s.with_env(env)
                        .with_cache(crate::core::rt::imports::core_cache_default())
                });
            }
            with_curr_heartbeats_imp(m, action)
        })
    };
    lean_obj::closure::est_out(r.map_err(lean_obj::Value::into_obj))
}

/// `Core.wrapAsync act cancelTk?`: the name generators split between this branch and the forked
/// one, then a closure running `act` on the fork's state with the context's cancellation token
/// `cancelTk?` (a fork while recording dependencies fails Lean's assertion after the split).
#[lean_obj::lean_export("Lean.Core.wrapAsync", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn wrap_async(
    m: &mut CoreM<'_>,
    act: Obj,
    cancel_tk: lean_types::Option<lean_types::init::system::cancel_token::CancelToken>,
) -> Result<Obj, Exception> {
    use lean_types::ProdApi;
    use lean_types::init::meta_types::NameGeneratorApi;
    use lean_types::init::prelude::NameApi;
    use lean_types::lean::core_m::{ColdApi, ContextApi, StateApi};
    // `(childNGen, parentNGen) := (← getNGen).mkChild`
    let ngen = m.with_state(|s| s.ngen().clone());
    let child_ngen = lean_types::init::meta_types::NameGenerator::mk(
        Name::num(ngen.name_prefix().clone(), ngen.idx().clone()),
        Nat::small(1),
    );
    let parent_ngen = ngen.clone().with_idx(Nat::add(ngen.idx(), &Nat::small(1)));
    m.state().update(|s| s.with_ngen(parent_ngen.clone()));
    // `(childDeclNGen, parentDeclNGen) := (← getDeclNGen).mkChild`
    let dngen = m.with_state(|s| s.aux_decl_n_gen().clone());
    let p = crate::env::core_m::decl_name_gen_mk_child(dngen);
    let (child_dngen, parent_dngen) = (p.fst().clone(), p.snd().clone());
    m.state()
        .update(|s| s.with_aux_decl_n_gen(parent_dngen.clone()));
    if lean_types::lean::core_m::ContextApi::is_recording_deps(m.ctx()) {
        // the forked action's final state, and with it its recorded dependencies, is discarded
        return core_assert_failed(
            "Lean.Core.wrapAsync",
            797,
            2,
            "assertion violation: !( __do_lift._@.Lean.CoreM.467288738._hygCtx._hyg.112.0 \
             ).isRecordingDeps\n  ",
        );
    }
    let st = m.with_state(|s| {
        s.clone()
            .with_aux_decl_n_gen(child_dngen.clone())
            .with_ngen(child_ngen.clone())
    });
    let ctx = m.ctx().clone();
    let cold = ctx.to_cold();
    let heartbeats = Nat::sub(
        &lean_types::externs::init::system::io::get_num_heartbeats(),
        cold.init_heartbeats(),
    );
    let f = wa_lam_1_pap(
        heartbeats.into_obj(),
        act,
        st.into_obj(),
        cold.options().clone().into_obj(),
        cold.file_name().clone().into_obj(),
        cold.file_map().clone().into_obj(),
        cold.curr_namespace().clone().into_obj(),
        cold.open_decls().clone().into_obj(),
        cold.init_heartbeats().clone().into_obj(),
        cold.max_heartbeats().clone().into_obj(),
        cold.quot_context().clone().into_obj(),
        cold.curr_macro_scope().clone().into_obj(),
        cancel_tk.into_obj(),
        ctx.curr_rec_depth().clone().into_obj(),
        ctx.r#ref().clone().into_obj(),
        Obj::boxed(ctx.suppress_elab_errors() as usize),
        Obj::boxed(ctx.check_deprecated() as usize),
        Obj::boxed(0),
        Obj::boxed(1),
    );
    Ok(f.into_obj())
}

// ----- `Core.wrapAsyncAsSnapshot` (its closures paps of its exported lambdas) -----

/// `wrapAsyncAsSnapshot`'s trace message (`_lam_0`, given `desc`): `fun _ => return desc`.
#[lean_obj::lean_export(
    "Lean.Core.wrapAsyncAsSnapshot._redArg._lam_0",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn wans_lam_0(_m: &mut CoreM<'_>, desc: Obj, _r: &Obj) -> Result<Obj, Exception> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    Ok(
        crate::data::vocab::message::message_of_format(Format::text(lean_obj::LString::from_obj(
            desc,
        )))
        .into_obj(),
    )
}

/// `wrapAsyncAsSnapshot`'s isolated action (`_lam_2`, given `act` and the trace message, on `a`):
/// `IO.FS.withIsolatedStreams (isolateStderr := stderrAsMessages.get opts)` of `_lam_1`, the
/// output and the final state.
#[lean_obj::lean_export(
    "Lean.Core.wrapAsyncAsSnapshot._redArg._lam_2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn wans_lam_2(m: &mut CoreM<'_>, act: Obj, msg: Obj, a: Obj) -> Result<Obj, Exception> {
    use lean_types::prelude::*;
    let opts = checked_options(m.ctx());
    let o = crate::lean_globals::lean::core_m::STDERR_AS_MESSAGES.get();
    let isolate = crate::core::rt::options::get_bool(&opts, o.name(), o.def_value().get());
    let (out, st) = crate::env::isolated_streams::with_isolated_streams_with(m, isolate, |m| {
        wans_lam_1(m, &act, a, &msg)
    })?;
    Ok(lean_types::Prod::new(out.into_obj(), st).into_obj())
}

crate::static_name! {
    WANS_ELAB_ASYNC = "Elab.async";
}

/// `wrapAsyncAsSnapshot`'s action (`_lam_1`): the message log marked reported, the trace state
/// reset to this thread's, no snapshot tasks and an empty info state, then `act a` under an
/// `Elab.async` trace node, its exception logged as an error (an interrupt only dropped), then
/// `addTraceAsMessages` (`finally`, whose error wins); the final state.
fn wans_lam_1(m: &mut CoreM<'_>, act: &Obj, a: Obj, msg: &Obj) -> Result<Obj, Exception> {
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    use lean_types::lean::util::trace::TraceState;
    use lean_types::prelude::*;
    let tid = slean_rt::io::lean_io_get_tid();
    m.state().update(|s| {
        let msgs = crate::data::vocab::message::mark_all_reported(s.messages().clone());
        s.with_messages(msgs)
            .with_trace_state(TraceState::mk(
                tid,
                ::lean_obj::retype(crate::data::data::persistent_array::empty()),
            ))
            .with_snapshot_tasks(LArray::new())
            .with_info_state(InfoState::mk(
                true,
                lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
                lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
                ::lean_obj::retype(crate::data::data::persistent_array::empty()),
            ))
    });
    let r = crate::core::rt::trace::with_trace_node(
        m,
        WANS_ELAB_ASYNC.get(),
        crate::core::rt::trace::default_trace_result::<Obj>,
        |m, res| {
            use lean_types::init::prelude::{Except, ExceptApi as _};
            let ex: Except<Exception, Obj> = match res {
                Ok(v) => Except::ok(v.clone()),
                Err(e) => Except::error(e.clone()),
            };
            lean_obj::closure::Closure::cast_ref(msg)
                .call(m, vec![ex.into_obj()])
                .map(lean_obj::Value::from_obj)
                .map_err(Exception::from_obj)
        },
        |m| {
            lean_obj::closure::Closure::cast_ref(act)
                .call(m, vec![a])
                .map_err(Exception::from_obj)
        },
        true,
        "",
    );
    // `catch e => unless e.isInterrupt do logError e.toMessageData`
    let r = match r {
        Ok(_) => Ok(()),
        Err(e) if crate::env::exception::is_interrupt(&e) => Ok(()),
        Err(e) => {
            let md = crate::env::exception::to_message_data(e);
            crate::core::rt::log::log_error(m, md)
        }
    };
    // `finally addTraceAsMessages`, at CoreM's instances (no traces: nothing to log, and the
    // reset leaves them empty)
    let no_traces = m.with_state(|s| {
        use lean_types::lean::data::persistent_array::PersistentArrayApi as _;
        use lean_types::lean::util::trace::TraceStateApi as _;
        s.trace_state().traces().size().to_small() == Some(0)
    });
    if no_traces {
        r?;
        return Ok(m.get_state().into_obj());
    }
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
    lean_obj::closure::Closure::from_obj(act)
        .call(m, vec![])
        .map_err(Exception::from_obj)?;
    r?;
    Ok(m.get_state().into_obj())
}

/// `toSnapshotTree (default : SnapshotLeaf)`: the tree of a forked action that reports nothing.
static WANS_EMPTY_TREE: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    let leaf = lean_types::lean::language::basic::SnapshotLeaf::from_obj(
        crate::lean_globals::lean::language::basic::INST_INHABITED_SNAPSHOT_LEAF
            .get()
            .clone()
            .into_obj(),
    );
    crate::elab::language::basic::to_snapshot_tree(
        ::lean_obj::retype(
            crate::lean_globals::lean::language::basic::INST_TO_SNAPSHOT_TREE_SNAPSHOT_LEAF
                .get()
                .clone(),
        ),
        ::lean_obj::retype(leaf),
    )
    .into_obj()
});

/// `wrapAsyncAsSnapshot`'s closure (`_lam_3`, given the forked function, the context and `desc`;
/// a `BaseIO` action): the fork's output, messages, traces and snapshot tasks as a snapshot tree
/// (an empty one when there is nothing to report, the default one on an interrupt or abort).
#[lean_obj::lean_export("Lean.Core.wrapAsyncAsSnapshot._redArg._lam_3", world, boxed)]
pub fn wans_lam_3(f: Obj, ctx: &Obj, desc: Obj, a: Obj) -> Obj {
    use lean_types::{Prod, ProdApi};
    // `(f a).toBaseIO`: the `EIO` action applied to its argument and the (erased) world
    let r = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(f).apply2(a, Obj::boxed(0));
    match lean_obj::closure::decode_est_out(r) {
        Ok(p) => {
            let p = Prod::<lean_obj::LString, lean_types::lean::core_m::State>::from_obj(p);
            match mk_snapshot_q(
                p.fst().clone(),
                Context::cast_ref(ctx).clone(),
                p.snd().clone(),
                lean_obj::LString::from_obj(desc),
            )
            .get()
            {
                Some(t) => t.clone().into_obj(),
                None => WANS_EMPTY_TREE.get().clone(),
            }
        }
        // `(f a).toBaseIO`'s `.error _ => default`: Lean catches every exception here.
        Err(_) => crate::lean_globals::lean::language::basic::INST_INHABITED_SNAPSHOT_TREE_DEFAULT
            .get()
            .clone()
            .into_obj(),
    }
}

lean_obj::import! {
    pap fn wans_lam_0_pap(desc: Obj) -> lean_obj::closure::Closure =
        "l_Lean_Core_wrapAsyncAsSnapshot___redArg___lam__0___boxed" / 5;
    pap fn wans_lam_2_pap(act: Obj, msg: Obj) -> lean_obj::closure::Closure =
        "l_Lean_Core_wrapAsyncAsSnapshot___redArg___lam__2___boxed" / 6;
    pap fn wans_lam_3_pap(f: Obj, ctx: Obj, desc: Obj) -> lean_obj::closure::Closure =
        "l_Lean_Core_wrapAsyncAsSnapshot___redArg___lam__3___boxed" / 5;
}

/// `Core.wrapAsyncAsSnapshot act cancelTk? desc`: `wrapAsync` of the isolated action, its result
/// reported as a snapshot tree.
#[lean_obj::lean_export("Lean.Core.wrapAsyncAsSnapshot", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn wrap_async_as_snapshot(
    m: &mut CoreM<'_>,
    act: Obj,
    cancel_tk: lean_types::Option<lean_types::init::system::cancel_token::CancelToken>,
    desc: lean_obj::LString,
) -> Result<Obj, Exception> {
    let msg = wans_lam_0_pap(desc.clone().into_obj()).into_obj();
    let iso = wans_lam_2_pap(act, msg).into_obj();
    let f = wrap_async(m, iso, cancel_tk)?;
    let ctx = m.ctx().clone();
    Ok(wans_lam_3_pap(f, ctx.into_obj(), desc.into_obj()).into_obj())
}

// ----- `compileDecls` (its closures paps of its exported lambdas) -----

/// `modifyEnv f` in `CoreM`: the environment updated, the cache reset.
pub(crate) fn core_modify_env(
    m: &mut CoreM<'_>,
    f: impl FnOnce(LeanEnvironment) -> LeanEnvironment,
) {
    use lean_types::lean::core_m::StateApi;
    m.state().update(|s| {
        let env = f(s.env().clone());
        s.with_env(env)
            .with_cache(crate::core::rt::imports::core_cache_default())
    });
}

/// `withExporting (isExporting := false) x` in `CoreM` (`withoutExporting`): outside the module
/// system, or when not exporting, just `x`; otherwise `x` with exporting off, restored after.
fn core_without_exporting(
    m: &mut CoreM<'_>,
    x: impl FnOnce(&mut CoreM<'_>) -> Result<Obj, Exception>,
) -> Result<Obj, Exception> {
    use lean_types::lean::core_m::StateApi;
    use lean_types::lean::environment::EnvironmentHeaderApi;
    let (is_module, old) = m.with_state(|s| {
        (
            crate::env::environment::header(s.env()).is_module(),
            s.env().is_exporting(),
        )
    });
    if !is_module || !old {
        return x(m);
    }
    core_modify_env(m, |env| set_exporting(env, false));
    let r = x(m);
    core_modify_env(m, |env| set_exporting(env, old));
    r
}

/// `compileDeclsImpl decls` (private): the compiler `compileDeclsRef` holds, on `decls`.
fn compile_decls_impl(m: &mut CoreM<'_>, decls: Obj) -> Result<Obj, Exception> {
    let f = st_ref_get_c(crate::lean_globals::lean::core_m::COMPILE_DECLS_REF.get());
    <lean_obj::closure::Closure as lean_obj::Value>::from_obj(f)
        .call(
            m,
            vec![
                decls,
                crate::lean_globals::lean::data::options::EMPTY
                    .get()
                    .clone()
                    .into_obj(),
            ],
        )
        .map_err(Exception::from_obj)
}

/// `compileDecls.doCompile`'s body (`_lam_0`, given the declarations and `logErrors`): the
/// compiler, its failure rolling the state back and marking the declarations `noncomputable`
/// (rethrown when `logErrors`).
#[lean_obj::lean_export(
    "_private.Lean.CoreM.0.Lean.compileDecls.doCompile._lam_0",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn do_compile_lam_0(m: &mut CoreM<'_>, decls: Obj, log_errors: u8) -> Result<Obj, Exception> {
    let state = save_state(m)?;
    lean_obj::except::try_catch(
        m,
        |m| compile_decls_impl(m, decls.clone()),
        |m, e| {
            saved_state_restore(m, &state)?;
            for d in LArray::<Name>::cast_ref(&decls).iter() {
                let d = d.clone();
                core_modify_env(m, move |env| {
                    crate::compiler_ir::compiler::noncomputable_attr::add_noncomputable(env, d)
                });
            }
            if log_errors != 0 { Err(e) } else { Ok(unit()) }
        },
    )
}

/// `compileDecls.doCompile decls logErrors` (private): nothing when the kernel rejected one of the
/// declarations; otherwise the compiler, not exporting.
#[lean_obj::lean_export(
    "_private.Lean.CoreM.0.Lean.compileDecls.doCompile",
    boxed,
    types(ret = "()")
)]
pub fn do_compile(
    m: &mut CoreM<'_>,
    decls: LArray<Name>,
    log_errors: bool,
) -> Result<Obj, Exception> {
    use lean_types::lean::core_m::StateApi;
    use slean_rt::containers::const_map::ConstMapExt as _;
    let env = m.with_state(|s| s.env().clone());
    if !decls.is_empty() {
        let cs = crate::env::environment::constants(env);
        if decls.iter().any(|d| !cs.contains(d)) {
            return Ok(unit());
        }
    }
    let decls = decls.into_obj();
    core_without_exporting(m, |m| do_compile_lam_0(m, decls, log_errors as u8))
}

/// `compileDecls`' commit (`_lam_0`, the `finally` of the checking task): the kernel environment
/// the compiler leaves, committed.
#[lean_obj::lean_export("Lean.compileDecls._lam_0", via = "Lean.Core.CoreM", boxed)]
pub fn cd_lam_0(m: &mut CoreM<'_>, res: &Obj) -> Result<Obj, Exception> {
    use lean_types::lean::core_m::StateApi;
    let env = m.with_state(|s| s.env().clone());
    crate::env::environment::promise_checked_result_commit_checked(
        lean_types::lean::environment::PromiseCheckedResult::cast_ref(res),
        &env,
    );
    Ok(unit())
}

/// `compileDecls`' checking task (`_lam_1`, given the promise, its async environment, the
/// declarations and `logErrors`): `doCompile` on the async branch, the result committed after.
#[lean_obj::lean_export("Lean.compileDecls._lam_1", via = "Lean.Core.CoreM", boxed)]
pub fn cd_lam_1(
    m: &mut CoreM<'_>,
    res: &Obj,
    async_env: Obj,
    decls: Obj,
    log_errors: u8,
    _a: &Obj,
) -> Result<Obj, Exception> {
    core_modify_env(m, |_| LeanEnvironment::from_obj(async_env));
    let r = do_compile(m, LArray::from_obj(decls), log_errors != 0);
    cd_lam_0(m, res)?;
    r
}

lean_obj::import! {
    pap fn cd_lam_1_pap(res: Obj, async_env: Obj, decls: Obj, log_errors: Obj) -> lean_obj::closure::Closure =
        "l_Lean_compileDecls___lam__1___boxed" / 8;
}

static N_COMPILE_DECLS: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::prelude::NameApi;
    Name::str(
        Name::str(Name::anonymous(), lean_obj::LString::new("Lean")),
        lean_obj::LString::new("compileDecls"),
    )
});
static S_COMPILER_ENV: lean_obj::LeanLazy<lean_obj::LString> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("compiler env"));

/// `compileDecls decls logErrors`: the compiler on the declarations; with `Elab.async`, on a task
/// over the checked environment, reported as a snapshot.
#[lean_obj::lean_export("Lean.compileDecls", boxed, types(ret = "()"))]
pub fn compile_decls(
    m: &mut CoreM<'_>,
    decls: LArray<Name>,
    log_errors: bool,
) -> Result<Obj, Exception> {
    use lean_types::lean::core_m::StateApi;
    use lean_types::lean::environment::PromiseCheckedResultApi;
    use lean_types::lean::language::basic::{SnapshotTask, SnapshotTaskApi};
    let opts = checked_options(m.ctx());
    let is_async = elab_async(&opts);
    let env = m.with_state(|s| s.env().clone());
    if !is_async {
        trace_block(
            m,
            S_COMPILER_ENV.get().clone(),
            lean_types::Task::from_obj(env.checked().clone().into_obj()),
        )?;
        do_compile(m, decls, log_errors)?;
        return Ok(unit());
    }
    let res = crate::env::environment::promise_checked(env.clone());
    let act = cd_lam_1_pap(
        res.clone().into_obj(),
        res.async_env().clone().into_obj(),
        decls.into_obj(),
        Obj::boxed(log_errors as usize),
    );
    let main_env = res.main_env().clone();
    core_modify_env(m, |_| main_env);
    let tk = slean_init::system::init::system::cancel_token::new();
    let desc = slean_init::core_data::init::data::to_string::name::name_to_string(
        N_COMPILE_DECLS.get().clone(),
        true,
    );
    let check_act = wrap_async_as_snapshot(
        m,
        act.into_obj(),
        lean_types::Option::some(tk.clone()),
        desc,
    )?;
    let t = lean_types::externs::init::system::io::base_io_map_task::<Obj, Obj>(
        check_act,
        lean_types::Task::from_obj(env.checked().clone().into_obj()),
        Nat::small(0),
        false,
    );
    let task = SnapshotTask::mk(
        lean_types::Option::none(),
        lean_types::lean::language::basic::ReportingRange::from_obj(Obj::boxed(2)),
        lean_types::Option::some(tk),
        lean_types::Task::from_obj(t.into_obj()),
    );
    log_snapshot_task(m, task)
}

/// `Elab.async.get opts`.
pub(crate) fn elab_async(opts: &lean_types::lean::data::options::Options) -> bool {
    use lean_types::lean::data::options::OptionApi;
    let decl = crate::lean_globals::lean::core_m::R_ASYNC.get();
    let def = lean_obj::Value::as_obj(decl.def_value()).unbox() == Some(1);
    crate::data::data::options::get_bool(opts, decl.name(), def)
}

/// An `IO` error lifted into `CoreM` (`liftIOCore`): `Exception.error ref (toString err)`.
pub(crate) fn io_error_to_exception(
    m: &CoreM<'_>,
    e: lean_types::init::system::io_error::Error,
) -> Exception {
    use lean_types::lean::core_m::ContextApi;
    use lean_types::lean::exception::ExceptionApi;
    let msg = crate::data::vocab::message_format::string_to_message_data_port(
        slean_init::system::init::system::io_error::to_string(e),
    );
    Exception::error(m.ctx().r#ref().clone(), msg)
}

// ----- `Core.throwMaxHeartbeat` (Lean source: src/Lean/CoreM.lean) -----

use crate::core::rt::names::name as tmh_name;
static N_RUNTIME_MAX_HEARTBEATS: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| tmh_name(&["runtime", "maxHeartbeats"]));
static N_DEBUG_MODULE_NAME_AT_TIMEOUT: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| tmh_name(&["debug", "moduleNameAtTimeout"]));

/// `Core.throwMaxHeartbeat moduleName optionName max`: the `runtime.maxHeartbeats` error, its
/// message built as the original's `m!` interpolation composes it.
#[lean_obj::lean_export("Lean.Core.throwMaxHeartbeat", boxed, red_arg(x0, x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn throw_max_heartbeat(
    m: &mut CoreM<'_>,
    module_name: Name,
    option_name: Name,
    max: &Nat,
) -> Result<(), Exception> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    use lean_types::lean::exception::ExceptionApi;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let s = |t: &str| {
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(t))
    };
    // unrestricted: message rendering only
    let include = crate::data::data::options::get_bool(
        m.ctx().to_cold().options(),
        N_DEBUG_MODULE_NAME_AT_TIMEOUT.get(),
        true,
    );
    let at_module = if include {
        format!(
            " at `{}`",
            slean_init::core_data::init::data::to_string::name::name_to_string(module_name, true)
                .as_str()
        )
    } else {
        String::new()
    };
    let c = MessageData::compose;
    let limit = crate::data::vocab::message::message_of_format(Format::text(
        lean_obj::LString::new(&max.div(&Nat::small(1000)).to_string()),
    ));
    let set_option = c(
        c(
            s("Use `set_option "),
            crate::data::vocab::message::message_of_name(option_name),
        ),
        s(" <num>` to set the limit."),
    );
    let msg = c(
        c(
            c(
                c(
                    c(
                        c(s("(deterministic) timeout"), s(&at_module)),
                        s(", maximum number of heartbeats ("),
                    ),
                    limit,
                ),
                s(") has been reached"),
            ),
            crate::data::vocab::message::message_note(set_option),
        ),
        crate::lean_globals::lean::core_m::USE_DIAGNOSTIC_MSG
            .get()
            .clone(),
    );
    let msg = MessageData::tagged(N_RUNTIME_MAX_HEARTBEATS.get().clone(), msg);
    Err(Exception::error(m.ctx().r#ref().clone(), msg))
}

// ----- `ImportM.runCoreM` (Lean source: src/Lean/CoreM.lean) -----

static S_IMPORT_M: lean_obj::LeanLazy<lean_obj::LString> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("<ImportM>"));
static N_UNIQ: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::prelude::NameApi;
    Name::str(Name::anonymous(), lean_obj::LString::new("_uniq"))
});

/// `CoreM.run`'s prologue on the state ref: the kernel's diagnostics switched to what the
/// context's `diagnostics` flag asks (the cache reset with the environment).
fn core_sync_diag(st: &lean_obj::monad::LeanRef<Obj>, flags: u16) {
    use lean_types::lean::core_m::{State, StateApi};
    let diag = flags & 512 != 0;
    let s = State::from_obj(st.get());
    if crate::env::environment::kernel_is_diagnostics_enabled(s.env()) != diag {
        let env = crate::env::environment::kernel_enable_diag(s.env().clone(), diag);
        st.set(
            s.with_env(env)
                .with_cache(
                    crate::lean_globals::lean::core_m::INST_INHABITED_CACHE_DEFAULT
                        .get()
                        .clone(),
                )
                .into_obj(),
        );
    }
}

/// `ImportM.runCoreM x`: `x` run in `CoreM` (`CoreM.toIO`) over the importing environment and
/// options, a fresh state and a `<ImportM>` context; its exception an `IO.userError`.
#[lean_obj::lean_export("Lean.ImportM.runCoreM", erased = [0], io, boxed, red_arg(x1, x2 borrowed, void), red_arg_boxed)]
pub fn import_m_run_core_m(
    x: Obj,
    ictx: &lean_types::lean::environment::Context,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi};
    use lean_types::lean::core_m::{DeclNameGenerator, DeclNameGeneratorApi};
    use lean_types::lean::data::options::{OptionApi, Options};
    use lean_types::lean::environment::ContextApi as _;
    use lean_types::lean::exception::ExceptionView;
    let recorded_deps = crate::lean_globals::lean::core_m::INST_INHABITED_RECORDED_DEPS_DEFAULT
        .get()
        .clone()
        .into_obj();
    let state = lean_types::lean::core_m::State::mk(
        ictx.env().clone(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .add(&Nat::small(1)),
        NameGenerator::mk(N_UNIQ.get().clone(), Nat::small(1)),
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
        LArray::new(),
    );
    let init_heartbeats = lean_types::externs::init::system::io::get_num_heartbeats();
    let st =
        lean_obj::monad::LeanRef::<Obj>::new(st_mk_ref_c(state.into_obj())).expect("the state ref");
    let inherited =
        st_ref_get_c(crate::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS.get());
    let rec_decl = crate::lean_globals::lean::util::rec_depth::MAX_REC_DEPTH.get();
    let max_rec = |opts: &Options| {
        crate::data::data::options::get_nat(
            opts,
            rec_decl.name(),
            rec_decl.def_value().to_u64().unwrap_or(512),
        )
    };
    let empty = crate::lean_globals::lean::data::options::EMPTY
        .get()
        .clone();
    // `{ fileName := "<ImportM>", fileMap := default }` with every other field its default
    let flags = crate::env::core_m::option_flags_of_options(&empty);
    core_sync_diag(&st, flags);
    // `withOptions (fun _ => ctx.opts)`
    let opts = ictx.opts().clone();
    let cold = lean_types::lean::core_m::Cold::mk(
        S_IMPORT_M.get().clone(),
        crate::lean_globals::lean::data::position::INST_INHABITED_FILE_MAP_DEFAULT
            .get()
            .clone(),
        opts.clone(),
        max_rec(&opts),
        Name::anonymous(),
        lean_types::List::nil(),
        init_heartbeats,
        crate::env::core_m::get_max_heartbeats(&empty),
        Name::anonymous(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
        lean_types::Option::none(),
        lean_types::lean_std::data::hash_set::basic::HashSet::from_obj(inherited),
    );
    let flags = crate::env::core_m::option_flags_of_options(&opts);
    let ctx = lean_types::lean::core_m::Context::mk(
        cold,
        Nat::small(0),
        lean_types::init::prelude::Syntax::missing(),
        flags,
        false,
        lean_types::lean::core_m::DeprecationCheck::All,
        false,
    );
    core_sync_diag(&st, flags);
    let r = lean_obj::closure::Closure::cast_ref(&x).apply3(
        ctx.into_obj(),
        st.as_obj().clone(),
        Obj::boxed(0),
    );
    // `CoreM.toIO`, the exception an `IO` error: Lean catches every exception here.
    match lean_obj::closure::decode_est_out(r) {
        Ok(a) => Ok(a),
        Err(e) => {
            let msg = match Exception::from_obj(e).view() {
                ExceptionView::Error { msg, .. } => {
                    crate::data::vocab::message_format::message_to_string(msg.clone())
                        .as_str()
                        .to_string()
                }
                ExceptionView::Internal { id, .. } => {
                    match crate::env::internal_exception_id::get_name(id) {
                        Ok(n) => format!(
                            "internal exception {}",
                            slean_init::core_data::init::data::to_string::name::name_to_string(
                                n, true
                            )
                            .as_str()
                        ),
                        Err(_) => format!("internal exception #{} (unknown)", id.idx()),
                    }
                }
            };
            Err(slean_init::system::init::system::io_error::user_error(
                lean_obj::LString::new(&msg),
            ))
        }
    }
}

// ----- `mkAuxDeclName` (Lean source: src/Lean/CoreM.lean), its binds paps of its lambdas -----

lean_obj::import! {
    pap fn madn_lam_0_pap(pure: Obj, n: Obj) -> lean_obj::closure::Closure =
        "l_Lean_mkAuxDeclName___redArg___lam__0" / 3;
    pap fn madn_lam_1_pap(ngen: Obj, kind: Obj, pure: Obj, set: Obj, bind: Obj) -> lean_obj::closure::Closure =
        "l_Lean_mkAuxDeclName___redArg___lam__1" / 6;
    pap fn madn_lam_2_pap(menv: Obj, kind: Obj, pure: Obj, set: Obj, bind: Obj) -> lean_obj::closure::Closure =
        "l_Lean_mkAuxDeclName___redArg___lam__2" / 6;
}
fn madn_bind(bind: &Obj, x: Obj, f: Obj) -> Obj {
    let c = lean_obj::closure::Closure::cast_ref(bind);
    lean_obj::closure::Closure::from_obj(c.apply2(Obj::boxed(0), Obj::boxed(0))).apply2(x, f)
}
/// `mkAuxDeclName`'s `_lam_0`: `pure n`.
#[lean_obj::lean_export("Lean.mkAuxDeclName._redArg._lam_0")]
pub fn madn_lam_0(pure: Obj, n: Obj, _u: Obj) -> Obj {
    lean_obj::closure::Closure::from_obj(pure).apply2(Obj::boxed(0), n)
}
/// `_lam_1` (the generator and the environment): the unique name, the generator set, then the
/// name.
#[lean_obj::lean_export("Lean.mkAuxDeclName._redArg._lam_1")]
pub fn madn_lam_1(ngen: Obj, kind: Obj, pure: Obj, set: Obj, bind: Obj, env: Obj) -> Obj {
    use lean_types::{Prod, ProdApi};
    let r = mk_unique_name(
        LeanEnvironment::from_obj(env),
        lean_types::lean::core_m::DeclNameGenerator::from_obj(ngen),
        Name::from_obj(kind),
    );
    let r = Prod::<Name, lean_types::lean::core_m::DeclNameGenerator>::from_obj(r.into_obj());
    let k = madn_lam_0_pap(pure, r.fst().clone().into_obj());
    let x = lean_obj::closure::Closure::from_obj(set).apply1(r.snd().clone().into_obj());
    madn_bind(&bind, x, k.into_obj())
}
/// `_lam_2` (the generator): `getEnv`, then `_lam_1`.
#[lean_obj::lean_export("Lean.mkAuxDeclName._redArg._lam_2")]
pub fn madn_lam_2(menv: Obj, kind: Obj, pure: Obj, set: Obj, bind: Obj, ngen: Obj) -> Obj {
    let get_env = {
        use lean_types::lean::environment::{MonadEnv, MonadEnvApi};
        MonadEnv::<Obj>::cast_ref(&menv).get_env().clone()
    };
    let k = madn_lam_1_pap(ngen, kind, pure, set, bind.clone());
    madn_bind(&bind, get_env, k.into_obj())
}
/// `mkAuxDeclName kind` in any `Monad` with `MonadEnv` and `MonadDeclNameGenerator`: the
/// generator's unique name for `kind`, the generator advanced.
#[lean_obj::lean_export("Lean.mkAuxDeclName", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mk_aux_decl_name(
    monad: lean_types::init::prelude::Monad<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
    mngen: lean_types::lean::core_m::MonadDeclNameGenerator<Obj>,
    kind: Name,
) -> Obj {
    use lean_types::init::prelude::{ApplicativeApi, MonadApi};
    use lean_types::lean::core_m::MonadDeclNameGeneratorApi;
    // single-field classes (`Pure`, `Bind`) are their field
    let bind = monad.to_bind().clone().into_obj();
    let pure = monad.to_applicative().to_pure().clone().into_obj();
    let get_ngen = mngen.get_decl_n_gen().clone();
    let set_ngen = mngen.set_decl_n_gen().clone();
    let k = madn_lam_2_pap(
        menv.into_obj(),
        kind.into_obj(),
        pure,
        set_ngen,
        bind.clone(),
    );
    madn_bind(&bind, get_ngen, k.into_obj())
}

// ----- `withDeclNameForAuxNaming` (Lean source: src/Lean/CoreM.lean) -----

/// `withDeclNameForAuxNaming name x` in any `Monad` with `MonadFinally` and
/// `MonadDeclNameGenerator`: `x` with the generator's prefix set to `name` and its counter reset,
/// the generator restored after `x` (`try … finally`); `x` itself when the prefix already is
/// `name`.
#[lean_obj::lean_export(
    "Lean.withDeclNameForAuxNaming",
    erased = [0, 1],
    red_arg(x2, x3, x4, x5, x6)
)]
pub fn with_decl_name_for_aux_naming(
    monad: lean_types::init::prelude::Monad<Obj>,
    finally: lean_types::init::control::except::MonadFinally<Obj>,
    mngen: lean_types::lean::core_m::MonadDeclNameGenerator<Obj>,
    name: Name,
    x: Obj,
) -> Obj {
    use lean_types::init::prelude::MonadApi;
    use lean_types::lean::core_m::MonadDeclNameGeneratorApi;
    let bind = monad.to_bind().clone().into_obj();
    let get_ngen = mngen.get_decl_n_gen().clone();
    // its Lean values are the continuation's captures (spec 003 FR13)
    let caps = vec![
        monad.into_obj(),
        finally.into_obj(),
        mngen.into_obj(),
        name.into_obj(),
        x,
    ];
    let k = lean_obj::closure::Closure::from_fn_with(caps, 1, |c, mut args| {
        with_decl_name_for_aux_naming_k(c, args.remove(0))
    });
    madn_bind(&bind, get_ngen, k.into_obj())
}

/// `withDeclNameForAuxNaming`'s continuation on the current generator `ngen`, its captures
/// `[Monad, MonadFinally, MonadDeclNameGenerator, name, x]`: `Prod.fst <$> tryFinally'
/// (setDeclNGen { namePrefix := name } *> x) (fun _ => setDeclNGen ngen)`, as `try … finally`
/// compiles.
fn with_decl_name_for_aux_naming_k(c: &[Obj], ngen: Obj) -> Obj {
    use lean_obj::closure::Closure;
    use lean_types::init::control::except::{MonadFinally, MonadFinallyApi};
    use lean_types::init::prelude::{ApplicativeApi, FunctorApi, Monad, MonadApi};
    use lean_types::lean::core_m::{
        DeclNameGenerator, DeclNameGeneratorApi, MonadDeclNameGenerator, MonadDeclNameGeneratorApi,
    };
    let name = Name::cast_ref(&c[3]);
    let ngen = DeclNameGenerator::from_obj(ngen);
    if slean_rt::containers::Key::key_eq(ngen.name_prefix(), name) {
        return c[4].clone();
    }
    let monad = Monad::<Obj>::cast_ref(&c[0]);
    let set = lean_obj::closure::Closure::cast_ref(
        MonadDeclNameGenerator::<Obj>::cast_ref(&c[2]).set_decl_n_gen(),
    );
    let fresh = DeclNameGenerator::mk(name.clone(), Nat::small(1), List::nil());
    let then_x = Closure::from_fn_with(vec![c[4].clone()], 1, |c, _| c[0].clone());
    let body = madn_bind(
        &monad.to_bind().clone().into_obj(),
        set.apply1(fresh.into_obj()),
        then_x.into_obj(),
    );
    let finalizer =
        Closure::from_fn_with(vec![set.apply1(ngen.into_obj())], 1, |c, _| c[0].clone());
    let tried = Closure::cast_ref(MonadFinally::<Obj>::cast_ref(&c[1]).try_finally_prime()).apply4(
        Obj::boxed(0),
        Obj::boxed(0),
        body,
        finalizer.into_obj(),
    );
    let fst = Closure::from_fn(1, |mut args| {
        Prod::<Obj, Obj>::from_obj(args.remove(0)).fst().clone()
    });
    Closure::cast_ref(monad.to_applicative().to_functor().map()).apply4(
        Obj::boxed(0),
        Obj::boxed(0),
        fst.into_obj(),
        tried,
    )
}

// ----- `CoreM.toIO` (Lean source: src/Lean/CoreM.lean) -----

/// `IO.userError` of a `CoreM` exception as `CoreM.toIO` reports it.
fn core_exception_to_io_error(e: Obj) -> lean_types::init::system::io_error::Error {
    use lean_types::lean::exception::ExceptionView;
    let msg = match Exception::from_obj(e).view() {
        ExceptionView::Error { msg, .. } => {
            crate::data::vocab::message_format::message_to_string(msg.clone())
                .as_str()
                .to_string()
        }
        ExceptionView::Internal { id, .. } => match crate::env::internal_exception_id::get_name(id)
        {
            Ok(n) => format!(
                "internal exception {}",
                slean_init::core_data::init::data::to_string::name::name_to_string(n, true)
                    .as_str()
            ),
            Err(_) => format!("internal exception #{} (unknown)", id.idx()),
        },
    };
    slean_init::system::init::system::io_error::user_error(lean_obj::LString::new(&msg))
}

/// `CoreM.toIO x ctx s`: `x` run (`CoreM.run`: the context made consistent, its inherited trace
/// options read, `withOptions id`'s derived fields and the kernel's diagnostics) with fresh
/// heartbeats; the result and final state, or the exception as an `IO.userError`.
#[lean_obj::lean_export("Lean.Core.CoreM.toIO", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed)]
pub fn core_m_to_io(
    x: Obj,
    ctx: Context,
    s: lean_types::lean::core_m::State,
) -> Result<
    lean_types::Prod<Obj, lean_types::lean::core_m::State>,
    lean_types::init::system::io_error::Error,
> {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let hb = lean_types::externs::init::system::io::get_num_heartbeats();
    let cold = ctx.to_cold().clone().with_init_heartbeats(hb);
    core_m_run(x, ctx.with_to_cold(cold), s).map_err(|e| core_exception_to_io_error(e.into_obj()))
}

/// `CoreM.toIO' x ctx s`: [`core_m_to_io`]'s value.
#[lean_obj::lean_export("Lean.Core.CoreM.toIO'", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed)]
pub fn core_m_to_io_prime(
    x: Obj,
    ctx: Context,
    s: lean_types::lean::core_m::State,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    core_m_to_io(x, ctx, s).map(|p| p.fst().clone())
}

/// `id` as a closure (a closed term): what `withConsistentCtx` passes to `withOptions`, and
/// `reportViolation`'s `Inhabited` default.
pub(crate) fn id_fn() -> &'static Obj {
    ID_FN.get()
}
static ID_FN: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    lean_obj::closure::Closure::from_fn_with(vec![], 1, |_c, mut args| args.remove(0)).into_obj()
});

/// `withConsistentCtx x` (private) on `CoreM`'s context and state reference: the inherited trace
/// options read afresh, then `withOptions id x` (the options' derived fields and the kernel's
/// diagnostics made consistent with them).
pub(crate) fn with_consistent_ctx_raw(x: &Obj, ctx: Context, st: &Obj) -> Obj {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let inherited =
        st_ref_get_c(crate::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS.get());
    let cold = ctx.to_cold().clone().with_inherited_trace_options(
        lean_types::lean_std::data::hash_set::basic::HashSet::from_obj(inherited),
    );
    let ctx = ctx.with_to_cold(cold);
    crate::env::globals::core_with_options_l(ID_FN.get().clone(), x.clone(), ctx.as_obj(), st)
}

/// `withConsistentCtx x`.
#[lean_obj::lean_export("_private.Lean.CoreM.0.Lean.Core.withConsistentCtx", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn with_consistent_ctx(m: &mut CoreM<'_>, x: Obj) -> CoreResult<Obj> {
    let st = m.state_ref().as_obj().clone();
    let ctx = m.ctx().clone();
    lean_obj::closure::decode_est_out(with_consistent_ctx_raw(&x, ctx, &st))
        .map_err(Exception::from_obj)
}

/// `CoreM.run x ctx s`: `withConsistentCtx x` under `ctx` on a fresh reference to `s`, its value
/// and final state.
#[lean_obj::lean_export("Lean.Core.CoreM.run", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed)]
pub fn core_m_run(
    x: Obj,
    ctx: Context,
    s: lean_types::lean::core_m::State,
) -> CoreResult<lean_types::Prod<Obj, lean_types::lean::core_m::State>> {
    let st =
        lean_obj::monad::LeanRef::<Obj>::new(st_mk_ref_c(s.into_obj())).expect("the state ref");
    let r = with_consistent_ctx_raw(&x, ctx, st.as_obj());
    lean_obj::closure::decode_est_out(r)
        .map(|a| lean_types::Prod::new(a, lean_types::lean::core_m::State::from_obj(st.get())))
        .map_err(Exception::from_obj)
}

/// `CoreM.run' x ctx s`: [`core_m_run`]'s value.
#[lean_obj::lean_export("Lean.Core.CoreM.run'", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed)]
pub fn core_m_run_prime(
    x: Obj,
    ctx: Context,
    s: lean_types::lean::core_m::State,
) -> CoreResult<Obj> {
    core_m_run(x, ctx, s).map(|p| p.fst().clone())
}

// ----- `liftIOCore`, `Core.tryCatch`, `Core.tryCatchRuntimeEx` (Lean source: src/Lean/CoreM.lean) -----

/// Runs the `CoreM` action `x` on `m`.
fn run_core_action(m: &mut CoreM<'_>, x: &Obj, args: Vec<Obj>) -> CoreResult<Obj> {
    <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(x)
        .call(m, args)
        .map_err(Exception::from_obj)
}

/// `liftIOCore x`: `x`, an `IO.Error` becoming `Exception.error ref (toString err)` at the current
/// reference.
#[lean_obj::lean_export("Lean.Core.liftIOCore", erased = [0], boxed, red_arg(x1, x2 borrowed, void), red_arg_boxed)]
pub fn lift_io_core(m: &mut CoreM<'_>, x: Obj) -> CoreResult<Obj> {
    let r = lean_obj::closure::decode_est_out(
        <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&x).apply1(Obj::boxed(0)),
    );
    r.map_err(|e| io_error_to_exception(m, lean_types::init::system::io_error::Error::from_obj(e)))
}

/// `Core.tryCatch x h`: `x`, its exceptions handled by `h`, interrupts and runtime exceptions
/// (heartbeats, recursion depth) rethrown.
#[lean_obj::lean_export("Lean.Core.tryCatch", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn core_try_catch(m: &mut CoreM<'_>, x: Obj, h: Obj) -> CoreResult<Obj> {
    lean_obj::except::try_catch(
        m,
        |m| run_core_action(m, &x, vec![]),
        |m, ex| run_core_action(m, &h, vec![ex.into_obj()]),
    )
}

/// `Core.tryCatchRuntimeEx x h`: `x`, every exception but an interrupt handled by `h`.
#[lean_obj::lean_export("Lean.Core.tryCatchRuntimeEx", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn core_try_catch_runtime_ex(m: &mut CoreM<'_>, x: Obj, h: Obj) -> CoreResult<Obj> {
    lean_obj::except::try_catch_runtime(
        m,
        |m| run_core_action(m, &x, vec![]),
        |m, ex| run_core_action(m, &h, vec![ex.into_obj()]),
    )
}

/// `Core.withOptionsUnrestricted f x` (Lean source: src/Lean/CoreM.lean).
#[lean_obj::lean_export("Lean.Core.withOptionsUnrestricted", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn with_options_unrestricted(m: &mut CoreM<'_>, f: Obj, x: Obj) -> CoreResult<Obj> {
    let st = m.state_ref().as_obj().clone();
    let ctx = m.ctx().clone().into_obj();
    lean_obj::closure::decode_est_out(crate::env::globals::with_options_unrestricted_raw(
        &f, &x, &ctx, &st,
    ))
    .map_err(Exception::from_obj)
}

// ----- `mapErrorImp` and the cache updates (Lean source: src/Lean/CoreM.lean) -----

/// `mapErrorImp x f` (private): `x`, an error's message replaced by `f` of it (its context added);
/// other exceptions, and interrupts and runtime exceptions, rethrown as they are.
#[lean_obj::lean_export("_private.Lean.CoreM.0.Lean.mapErrorImp", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn map_error_imp(m: &mut CoreM<'_>, x: Obj, f: Obj) -> CoreResult<Obj> {
    use lean_types::lean::exception::{ExceptionApi, ExceptionView};
    lean_obj::except::try_catch(
        m,
        |m| run_core_action(m, &x, vec![]),
        |m, ex| match ex.view() {
            ExceptionView::Error { r#ref, msg } => {
                let r = r#ref.clone();
                let msg = lean_types::lean::message::MessageData::from_obj(
                    lean_obj::closure::Closure::cast_ref(&f).apply1(msg.clone().into_obj()),
                );
                let msg = crate::core::rt::trace::TraceM::add_message_context(m, msg)?;
                Err(Exception::error(r, msg))
            }
            _ => Err(ex),
        },
    )
}

/// `{ s with cache := f s.cache }`, in place (spec 016).
fn update_cache(
    m: &mut CoreM<'_>,
    f: impl FnOnce(lean_types::lean::core_m::Cache) -> lean_types::lean::core_m::Cache,
) {
    m.state().update(|s| s.update_cache(f));
}

/// `modifyCache f`.
#[lean_obj::lean_export("Lean.Core.modifyCache", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn modify_cache(m: &mut CoreM<'_>, f: Obj) -> CoreResult<()> {
    update_cache(m, |c| {
        lean_types::lean::core_m::Cache::from_obj(
            lean_obj::closure::Closure::cast_ref(&f).apply1(c.into_obj()),
        )
    });
    Ok(())
}

/// `modifyRecordedDeps f`: `{ s with recordedDeps := f s.recordedDeps }`, in place.
#[lean_obj::lean_export("Lean.Core.modifyRecordedDeps", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn core_modify_recorded_deps(m: &mut CoreM<'_>, f: Obj) -> CoreResult<()> {
    let _ = (&m, &f);

    modify_recorded_deps(m, |d| {
        lean_obj::Lean::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(d.into_obj()))
    });

    Ok(())
}

/// `modifyInstLevelTypeCache f`: `modifyCache fun ⟨c₁, c₂⟩ => ⟨f c₁, c₂⟩`, in place.
#[lean_obj::lean_export("Lean.Core.modifyInstLevelTypeCache", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn modify_inst_level_type_cache(m: &mut CoreM<'_>, f: Obj) -> CoreResult<()> {
    update_cache(m, |c| {
        c.update_inst_level_type(|c1| {
            lean_obj::Lean::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(c1.into_obj()))
        })
    });
    Ok(())
}

/// `modifyInstLevelValueCache f`: `modifyCache fun ⟨c₁, c₂⟩ => ⟨c₁, f c₂⟩`, in place.
#[lean_obj::lean_export("Lean.Core.modifyInstLevelValueCache", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn modify_inst_level_value_cache(m: &mut CoreM<'_>, f: Obj) -> CoreResult<()> {
    update_cache(m, |c| {
        c.update_inst_level_value(|c2| {
            lean_obj::Lean::from_obj(lean_obj::closure::Closure::cast_ref(&f).apply1(c2.into_obj()))
        })
    });
    Ok(())
}

/// `Core.shouldCheckDeprecated ref`: whether deprecated constants and syntax are reported at `ref`
/// (`Context.checkDeprecated`: always, only at syntax written by the user, or never).
pub fn should_check_deprecated(m: &CoreM<'_>, r: &lean_types::init::prelude::Syntax) -> bool {
    use lean_types::init::prelude::SourceInfoView;
    use lean_types::lean::core_m::DeprecationCheck;
    match m.ctx().check_deprecated() {
        DeprecationCheck::All => true,
        DeprecationCheck::UserWritten => matches!(
            slean_init::core_data::init::prelude::syntax_get_head_info(r).view(),
            SourceInfoView::Original { .. }
        ),
        DeprecationCheck::None => false,
    }
}

/// The export of `Core.shouldCheckDeprecated`.
#[lean_obj::lean_export("Lean.Core.shouldCheckDeprecated", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn entry_should_check_deprecated(
    m: &mut CoreM<'_>,
    r: &lean_types::init::prelude::Syntax,
) -> CoreResult<bool> {
    Ok(should_check_deprecated(m, r))
}

/// `Core.checkDeprecatedAt ref declName`: `checkDeprecatedAtRef`'s function (`Linter.Deprecated`'s
/// `checkDeprecatedAt`, once it is initialized) on `ref` and `declName`.
pub fn check_deprecated_at(
    m: &mut CoreM<'_>,
    r: &lean_types::init::prelude::Syntax,
    decl_name: &Name,
) -> CoreResult<()> {
    use lean_obj::Value as _;
    let f = lean_obj::monad::LeanRef::<Obj>::new(
        crate::env::core_m_startup::CHECK_DEPRECATED_AT_REF
            .get()
            .clone(),
    )
    .expect("checkDeprecatedAtRef: an IO.Ref")
    .get();
    lean_obj::closure::Closure::from_obj(f)
        .call(m, vec![r.clone().into_obj(), decl_name.clone().into_obj()])
        .map(drop)
        .map_err(Exception::from_obj)
}

/// The export of `Core.checkDeprecatedAt`.
#[lean_obj::lean_export("Lean.Core.checkDeprecatedAt", boxed)]
pub fn entry_check_deprecated_at(
    m: &mut CoreM<'_>,
    r: lean_types::init::prelude::Syntax,
    decl_name: Name,
) -> CoreResult<()> {
    check_deprecated_at(m, &r, &decl_name)
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "core_m_ops/derived.rs"]
pub mod derived;
