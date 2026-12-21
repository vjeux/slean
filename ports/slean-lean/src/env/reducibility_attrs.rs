//! Lean/ReducibilityAttrs.lean: a declaration's reducibility status, read from the scoped
//! `reducibilityExtraExt` (attributes set on imported declarations, local and scoped ones), the
//! imported entries of `reducibilityCoreExt` (sorted by `Name.quickLt`, binary-searched) or its
//! local state, the status writes, and the attribute handler's checks (`validate`, `addAttr`).

use crate::data::monad::Dict;
use crate::env::environment::{add_entry, get_module_entries, get_module_idx_for_q};
use crate::env::scoped_env_extension as scoped;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanLazy, Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Monad, Name};
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, MonadEnv, MonadEnvApi, OLeanLevel, PersistentEnvExtension,
    PersistentEnvExtensionApi,
};
use lean_types::lean::reducibility_attrs::ReducibilityStatus;
use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, Prod, ProdApi};
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{SMapExt, TreeMapExt};
use std::cmp::Ordering;

type Status = Boxed<ReducibilityStatus>;
type CoreExt = PersistentEnvExtension<Obj, Obj, Obj>;

/// The extensions' `Inhabited` states, built once (spec 002 FR16: closed terms stay shared).
static EXTRA_DEFAULT: LeanLazy<Obj> = LeanLazy::new(|| SMap::<Name, Obj>::empty().into_obj());
static CORE_DEFAULT: LeanLazy<Obj> = LeanLazy::new(|| TreeMap::<Name, Obj>::empty().into_obj());

macro_rules! strings {
    ($($id:ident = $s:literal;)*) => {$(
        static $id: LeanLazy<LString> = LeanLazy::new(|| LString::new($s));
    )*};
}
strings! {
    S_REDUCIBLE = "[reducible]";
    S_IRREDUCIBLE = "[irreducible]";
    S_SEMIREDUCIBLE = "[semireducible]";
    S_IMPLICIT_REDUCIBLE = "[implicit_reducible]";
    S_INSTANCE_REDUCIBLE = "[instance_reducible]";
}

/// `ReducibilityStatus.toAttrString s`.
#[lean_obj::lean_export("Lean.ReducibilityStatus.toAttrString", boxed, repr(x0 = u8))]
pub fn to_attr_string(s: ReducibilityStatus) -> LString {
    match s {
        ReducibilityStatus::Reducible => &S_REDUCIBLE,
        ReducibilityStatus::Irreducible => &S_IRREDUCIBLE,
        ReducibilityStatus::Semireducible => &S_SEMIREDUCIBLE,
        ReducibilityStatus::ImplicitReducible => &S_IMPLICIT_REDUCIBLE,
        ReducibilityStatus::InstanceReducible => &S_INSTANCE_REDUCIBLE,
    }
    .get()
    .clone()
}

fn core_ext() -> &'static CoreExt {
    CoreExt::cast_ref(
        crate::lean_globals::lean::reducibility_attrs::REDUCIBILITY_CORE_EXT
            .get()
            .as_obj(),
    )
}
fn extra_ext() -> &'static ScopedEnvExtension<Obj, Obj, Obj> {
    ScopedEnvExtension::<Obj, Obj, Obj>::cast_ref(
        crate::lean_globals::lean::reducibility_attrs::REDUCIBILITY_EXTRA_EXT.get(),
    )
}
fn status_of(o: &Obj) -> ReducibilityStatus {
    Status::cast_ref(o).get()
}
/// `Array.binSearch` of `(declName, _)` by `Name.quickLt` on the first components: Lean's index
/// sequence.
fn bin_search<'a>(es: &'a LArray<Obj>, k: &Name) -> Option<&'a Obj> {
    let n = es.len();
    if n == 0 {
        return None;
    }
    let (mut lo, mut hi) = (0usize, n - 1);
    loop {
        let m = (lo + hi) / 2;
        let a = es.get(m)?;
        match quick_cmp(Prod::<Name, Obj>::cast_ref(a).fst(), k) {
            Ordering::Less => {
                if m < hi {
                    lo = m + 1;
                } else {
                    return None;
                }
            }
            Ordering::Greater => {
                if m == 0 || m - 1 < lo {
                    return None;
                }
                hi = m - 1;
            }
            Ordering::Equal => return Some(a),
        }
    }
}

/// Whether every reducibility status `env` gives comes from its imports: no `reducibilityExtraExt`
/// entry was added since the import (a local or scoped attribute, or an opened namespace's scoped
/// ones), its current state still the imported one (stage 2 with an empty local map). A library
/// search index saved for the import assumes it (slean-meta's `exact_index`, a small interface
/// for the perf-db track).
pub fn statuses_from_imports_only(env: &LeanEnvironment) -> bool {
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::data::s_map::SMapApi;
    use slean_rt::containers::PersistentHashMapExt;
    let extra = extra_ext();
    let mode = extra.ext().to_env_extension().async_mode().clone();
    let inst = Inhabited::mk(EXTRA_DEFAULT.get().clone());
    let m = scoped::state_ref(&inst, extra, env, &mode, false);
    let s = SMap::<Name, Obj>::cast_ref(&m);
    !SMapExt::stage1(s) && PersistentHashMap::<Name, Obj>::cast_ref(s.map2()).is_empty()
}

/// The statuses the imported `reducibilityExtraExt` entries give (an importer's global attribute
/// on a declaration of another module), as (declaration, status) pairs: a library-search slice
/// of a module depends on those of its import closure's constants (slean-meta's `exact_index`,
/// spec 027 FR9).
pub fn imported_extra_statuses(env: &LeanEnvironment) -> Vec<(Name, ReducibilityStatus)> {
    use lean_types::lean::data::s_map::SMapApi;
    use slean_rt::containers::HashMapExt;
    let extra = extra_ext();
    let mode = extra.ext().to_env_extension().async_mode().clone();
    let inst = Inhabited::mk(EXTRA_DEFAULT.get().clone());
    let m = scoped::state_ref(&inst, extra, env, &mode, false);
    let s = SMap::<Name, Obj>::cast_ref(&m);
    s.map1().fold(Vec::new(), |mut v, k, st| {
        v.push((k.clone(), status_of(st)));
        v
    })
}

/// `getReducibilityStatusCore env declName`: a pure function of the environment object and the
/// name, memoized per thread by their identities (slean-env's `IdMemo`, which holds both; the
/// environment is never updated in place while held). Every unfolding attempt
/// (`getUnfoldableConst?`'s `canUnfold`) and discrimination-tree key under `isDefEqStuckEx` reads
/// it: an extension-state lookup, the module index, then a binary search of the module's entries.
pub fn get_reducibility_status_core(env: &LeanEnvironment, n: &Name) -> ReducibilityStatus {
    thread_local! {
        static STATUS_MEMO: std::cell::RefCell<crate::env::environment::IdMemo<ReducibilityStatus>> =
            const { std::cell::RefCell::new(crate::env::environment::IdMemo::new()) };
    }
    crate::env::environment::id_memoized(&STATUS_MEMO, env.obj(), n.obj(), || {
        get_reducibility_status_core_uncached(env, n)
    })
}
fn get_reducibility_status_core_uncached(env: &LeanEnvironment, n: &Name) -> ReducibilityStatus {
    let extra = extra_ext();
    let mode = extra.ext().to_env_extension().async_mode().clone();
    let inst = Inhabited::mk(EXTRA_DEFAULT.get().clone());
    let m = scoped::state_ref(&inst, extra, env, &mode, false);
    if let Some(s) = SMap::<Name, Obj>::cast_ref(&m).find(n) {
        return status_of(s);
    }
    let core = core_ext();
    let state_inst = || Inhabited::mk(CORE_DEFAULT.get().clone());
    match get_module_idx_for_q(env, n).get() {
        Some(idx) => {
            let es = get_module_entries(state_inst(), core, env, idx, OLeanLevel::Exported);
            bin_search(&es, n)
                .map(|p| status_of(Prod::<Name, Obj>::cast_ref(p).snd()))
                .unwrap_or(ReducibilityStatus::Semireducible)
        }
        None => {
            let cmode = core.to_env_extension().async_mode().clone();
            // spec 031 FR99: a read of the key `n` only (the local state is a map by name).
            if slean_record::active() {
                let name =
                    lean_types::lean::environment::EnvExtensionApi::name(core.to_env_extension())
                        .clone();
                slean_record::keyed::read(slean_record::keyed::ext_fp(&name), n);
            }
            let s = slean_record::unrecorded(|| {
                crate::env::environment::persistent_state_ref(
                    || CORE_DEFAULT.get().clone(),
                    core,
                    env,
                    &cmode,
                    n,
                    false,
                )
            });
            TreeMap::<Name, Obj>::cast_ref(&s)
                .get(quick_cmp, n)
                .map(status_of)
                .unwrap_or(ReducibilityStatus::Semireducible)
        }
    }
}
/// `getReducibilityStatusCore env declName` (`@[export]`ed for its compiled callers).
#[lean_obj::lean_export("Lean.getReducibilityStatusCore", boxed, ret_repr = u8)]
pub fn get_reducibility_status_core_ex(env: LeanEnvironment, n: Name) -> ReducibilityStatus {
    get_reducibility_status_core(&env, &n)
}
/// `isImplicitReducibleCore env declName`.
#[lean_obj::lean_export("Lean.isImplicitReducibleCore", boxed)]
pub fn is_implicit_reducible_core(env: LeanEnvironment, n: Name) -> bool {
    get_reducibility_status_core(&env, &n) == ReducibilityStatus::ImplicitReducible
}
/// `isInstanceReducibleCore env declName`.
#[lean_obj::lean_export("Lean.isInstanceReducibleCore", boxed)]
pub fn is_instance_reducible_core(env: LeanEnvironment, n: Name) -> bool {
    get_reducibility_status_core(&env, &n) == ReducibilityStatus::InstanceReducible
}
/// `setReducibilityStatusCore env declName status .global .anonymous`: on an imported declaration
/// an entry of the extra extension, else the core extension's, logged by the declaration.
fn set_status_global(env: LeanEnvironment, n: Name, s: ReducibilityStatus) -> LeanEnvironment {
    let entry = Prod::<Name, Status>::new(n.clone(), Status::new(s)).into_obj();
    if get_module_idx_for_q(&env, &n).get().is_some() {
        scoped::add_entry(extra_ext().clone(), env, entry)
    } else {
        let core = core_ext();
        let mode = core.to_env_extension().async_mode().clone();
        add_entry(
            core.clone(),
            env,
            entry,
            &mode,
            n.clone(),
            lean_types::lean::environment::WriteLog::decl(n),
        )
    }
}

// ----- Monad-generic forms -----

fn status_obj(s: ReducibilityStatus) -> Obj {
    Status::new(s).into_obj()
}
/// `return f (← getEnv)`: `f` gets `n` (the continuation's Lean value, spec 003 FR13).
fn with_env(
    monad: &Monad<Obj>,
    menv: &MonadEnv<Obj>,
    n: Name,
    f: impl Fn(&Name, &LeanEnvironment) -> Obj + Send + Sync + 'static,
) -> Obj {
    let d = Dict::new(monad);
    d.bind_with(
        menv.get_env().clone(),
        vec![d.inst(), n.into_obj()],
        move |c, e| Dict::of(&c[0]).pure(f(Name::cast_ref(&c[1]), &LeanEnvironment::from_obj(e))),
    )
}
/// `getReducibilityStatus declName`.
#[lean_obj::lean_export("Lean.getReducibilityStatus", erased = [0], red_arg(x1, x2, x3))]
pub fn get_reducibility_status(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    with_env(&monad, &menv, n, |n, env| {
        status_obj(get_reducibility_status_core(env, n))
    })
}
fn status_is(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name, s: ReducibilityStatus) -> Obj {
    with_env(&monad, &menv, n, move |n, env| {
        Obj::boxed((get_reducibility_status_core(env, n) == s) as usize)
    })
}
/// `isReducible declName`.
#[lean_obj::lean_export("Lean.isReducible", erased = [0], red_arg(x1, x2, x3))]
pub fn is_reducible(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    status_is(monad, menv, n, ReducibilityStatus::Reducible)
}
/// `isIrreducible declName`.
#[lean_obj::lean_export("Lean.isIrreducible", erased = [0], red_arg(x1, x2, x3))]
pub fn is_irreducible(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    status_is(monad, menv, n, ReducibilityStatus::Irreducible)
}
/// `isImplicitReducible declName`.
#[lean_obj::lean_export("Lean.isImplicitReducible", erased = [0], red_arg(x1, x2, x3))]
pub fn is_implicit_reducible(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    status_is(monad, menv, n, ReducibilityStatus::ImplicitReducible)
}
/// `isInstanceReducible declName`.
#[lean_obj::lean_export("Lean.isInstanceReducible", erased = [0], red_arg(x1, x2, x3))]
pub fn is_instance_reducible(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    status_is(monad, menv, n, ReducibilityStatus::InstanceReducible)
}
fn set_status(menv: &MonadEnv<Obj>, n: Name, s: ReducibilityStatus) -> Obj {
    // The name is the closure's capture (spec 003 FR13).
    let f = Closure::from_fn_with(vec![n.into_obj()], 1, move |caps, mut args| {
        let env = LeanEnvironment::from_obj(args.remove(0));
        set_status_global(env, Name::cast_ref(&caps[0]).clone(), s).into_obj()
    });
    Closure::cast_ref(menv.modify_env()).apply1(f.into_obj())
}
/// `setReducibilityStatus declName s`.
#[lean_obj::lean_export("Lean.setReducibilityStatus", erased = [0], boxed, red_arg(x1, x2, x3), red_arg_boxed, repr(x3 = u8))]
pub fn set_reducibility_status(menv: MonadEnv<Obj>, n: Name, s: ReducibilityStatus) -> Obj {
    set_status(&menv, n, s)
}
/// `setReducibleAttribute declName`.
#[lean_obj::lean_export("Lean.setReducibleAttribute", erased = [0], red_arg(x1, x2))]
pub fn set_reducible_attribute(menv: MonadEnv<Obj>, n: Name) -> Obj {
    set_status(&menv, n, ReducibilityStatus::Reducible)
}
/// `setIrreducibleAttribute declName`.
#[lean_obj::lean_export("Lean.setIrreducibleAttribute", erased = [0], red_arg(x1, x2))]
pub fn set_irreducible_attribute(menv: MonadEnv<Obj>, n: Name) -> Obj {
    set_status(&menv, n, ReducibilityStatus::Irreducible)
}

/// `setReducibilityStatusCore env declName status attrKind currNamespace` (private): a global
/// status as [`set_status_global`]; a scoped or local one through `reducibilityExtraExt`.
#[lean_obj::lean_export("_private.Lean.ReducibilityAttrs.0.Lean.setReducibilityStatusCore", boxed, repr(x2 = u8, x3 = u8))]
pub fn set_reducibility_status_core(
    env: LeanEnvironment,
    decl_name: Name,
    status: ReducibilityStatus,
    attr_kind: lean_types::lean::attributes::AttributeKind,
    curr_namespace: Name,
) -> LeanEnvironment {
    use lean_types::lean::attributes::AttributeKind;
    match attr_kind {
        AttributeKind::Global => set_status_global(env, decl_name, status),
        _ => {
            let entry = Prod::<Name, Status>::new(decl_name, Status::new(status)).into_obj();
            scoped::add_core(env, extra_ext().clone(), entry, attr_kind, curr_namespace)
        }
    }
}

/// The attribute handler's checks and its `add` (Lean/ReducibilityAttrs.lean, `validate` and
/// `addAttr`, private): ported at `CoreM`.
pub mod handler {
    use super::*;
    use lean_types::lean::attributes::AttributeKind;
    use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView};
    use lean_types::lean::exception::Exception;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    use lean_types::monad::CoreM;

    fn env_of(m: &CoreM<'_>) -> LeanEnvironment {
        m.with_state(|s| s.env().clone())
    }
    fn modify_env(m: &mut CoreM<'_>, f: impl FnOnce(LeanEnvironment) -> LeanEnvironment) {
        m.state().update(|s| {
            let env = f(s.env().clone());
            s.with_env(env)
        });
    }

    type CoreResult<T> = core::result::Result<T, Exception>;

    /// `getConstInfo n` at `CoreM` (Lean.MonadEnv): `(← getEnv).find? n`, or
    /// `throwUnknownConstant n`.
    fn get_const_info_core(m: &mut CoreM<'_>, n: Name) -> CoreResult<ConstantInfo> {
        let env = env_of(m);
        match crate::env::environment::find_q(env, n.clone(), false)
            .get()
            .cloned()
        {
            Some(c) => Ok(c),
            None => throw_unknown_constant_core(m, n),
        }
    }

    fn const_name_msg(n: &Name) -> MessageData {
        crate::data::vocab::message_format::of_const_name_port(n.clone(), false)
    }
    fn text(s: &str) -> MessageData {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
    }
    /// `m!` interpolation: the pieces composed left to right.
    fn cat(parts: Vec<MessageData>) -> MessageData {
        let mut it = parts.into_iter();
        let first = it.next().unwrap_or_else(|| text(""));
        it.fold(first, MessageData::compose)
    }

    /// `throwUnknownConstant constName` at `CoreM` (Lean.Exception): `Unknown constant` at the
    /// current reference, `mkUnknownIdentifierMessageCore`'s note added when the name is a
    /// private or privately imported declaration, tagged `unknownIdentifierMessageTag`.
    fn throw_unknown_constant_core<T>(m: &mut CoreM<'_>, n: Name) -> CoreResult<T> {
        use lean_types::lean::environment::LeanEnvironmentApi;
        use lean_types::lean::message::MessageDataContextApi;
        let c = const_name_msg(&n);
        let mut msg = MessageData::compose(
            MessageData::compose(text("Unknown constant `"), c),
            text("`"),
        );
        let env = env_of(m);
        let anonymous = matches!(n.view(), lean_types::init::prelude::NameView::Anonymous);
        if !anonymous && env.is_exporting() {
            let env_priv = crate::env::environment::set_exporting(env.clone(), false);
            if crate::env::environment::contains(env_priv.clone(), n.clone(), true) {
                let c = MessageData::with_context(
                    lean_types::lean::message::MessageDataContext::mk(
                        env_priv,
                        lean_types::lean::metavar_context::MetavarContext::cast_ref(
                            crate::lean_globals::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
                                .get()
                                .as_obj(),
                        )
                        .clone(),
                        crate::data::vocab::local_context::lctx_empty(),
                        crate::data::data::options::consts::options_empty(),
                    ),
                    const_name_msg(&n),
                );
                let note = match crate::env::environment::get_module_idx_for_q(&env, &n).get() {
                    None => cat(vec![
                        text("A private declaration `"),
                        c,
                        text(
                            "` (from the current module) exists but would need to be public to access here.",
                        ),
                    ]),
                    Some(idx) => {
                        let i = idx.to_small().unwrap_or(usize::MAX);
                        let header = crate::env::environment::header(&env);
                        let md = lean_types::lean::environment::EnvironmentHeaderApi::module_names(
                            &header,
                        )
                        .get(i)
                        .cloned()
                        .unwrap_or_else(lean_types::init::prelude::Name::anonymous);
                        let mod_exported =
                            lean_types::lean::environment::EnvironmentHeaderApi::modules(&header)
                                .get(i)
                                .is_some_and(|im| {
                                    use lean_types::lean::environment::EffectiveImportApi as _;
                                    use lean_types::lean::setup::ImportApi as _;
                                    im.to_import().is_exported()
                                });
                        let md = crate::data::vocab::message::message_of_name(md);
                        if crate::core::private_name::is_private_name(&n) {
                            cat(vec![
                                text("A private declaration `"),
                                c,
                                text("` (from `"),
                                md,
                                text("`) exists but would need to be public to access here."),
                            ])
                        } else if mod_exported {
                            cat(vec![
                                text("A declaration `"),
                                c,
                                text("` exists in the private scope of `"),
                                md.clone(),
                                text("`, which is accessible here through `import all`, but `"),
                                md,
                                text(
                                    "` does not export it, so it cannot be accessed in a public scope.",
                                ),
                            ])
                        } else {
                            cat(vec![
                                text("A public declaration `"),
                                c,
                                text(
                                    "` exists but is imported privately; consider adding `public import ",
                                ),
                                md,
                                text("`."),
                            ])
                        }
                    }
                };
                msg = MessageData::compose(msg, crate::data::vocab::message::message_note(note));
            }
        }
        let msg = MessageData::tagged(
            crate::lean_globals::lean::exception::UNKNOWN_IDENTIFIER_MESSAGE_TAG
                .get()
                .clone(),
            msg,
        );
        // `throwErrorAt (← getRef) msg`: the reference stays the context's.
        let r = {
            use lean_types::lean::core_m::ContextApi;
            m.ctx().r#ref().clone()
        };
        let act = lean_obj::closure::Closure::cast_ref(
            crate::lean_globals::lean::core_m::INST_ADD_MESSAGE_CONTEXT_CORE_M
                .get()
                .as_obj(),
        )
        .apply1(msg.into_obj());
        let msg = lean_obj::closure::Closure::from_obj(act)
            .call(m, vec![])
            .map_err(Exception::from_obj)?;
        Err(Exception::error(r, MessageData::from_obj(msg)))
    }

    macro_rules! msgs {
        ($($id:ident = $s:literal;)*) => {$(
            static $id: LeanLazy<MessageData> = LeanLazy::new(|| {
                crate::data::vocab::message_format::string_to_message_data_port(LString::new($s))
            });
        )*};
    }
    msgs! {
        M_NOT_DEF_0 = "failed to set reducibility status, `";
        M_NOT_DEF_1 = "` is not a definition";
        M_SCOPED_0 = "failed to set reducibility status for `";
        M_SCOPED_1 = "`, the `scoped` modifier is not recommended for this kind of attribute";
        M_NOT_HERE_1 = "` has not been defined in this file, consider using the `local` modifier";
        M_RED_0 = "failed to set `[reducible]`, `";
        M_RED_1 = "` is not currently `[semireducible]`, but `";
        M_TICK = "`";
        M_IRRED_0 = "failed to set `[irreducible]`, `";
        M_IRRED_1 = "` is not currently `[semireducible]`, `[implicit_reducible]` nor `[instance_reducible]`, but `";
        M_IMPL_0 = "failed to set `[implicit_reducible]`, `";
        M_IMPL_1 = "` is not currently `[semireducible]` nor `[instance_reducible]`, but `";
        M_INST_0 = "failed to set `[instance_reducible]`, `";
        M_SEMI_0 = "failed to set `[semireducible]` for `";
        M_SEMI_ALREADY = "` because it already is `[semireducible]`";
        M_LRED_0 = "failed to set `[local reducible]` for `";
        M_LIRRED_0 = "failed to set `[local irreducible]`, `";
        M_IS_CURRENTLY = "` is currently `";
        M_LIRRED_1 = "`, `[semireducible]`, `[implicit_reducible]` nor `[instance_reducible]` expected";
        M_LIMPL_0 = "failed to set `[local implicit_reducible]`, `";
        M_LIMPL_1 = "`, `[semireducible]` or `[instance_reducible]` expected";
        M_LINST_0 = "failed to set `[local instance_reducible]`, `";
        M_LINST_1 = "`, `[semireducible]` expected";
        M_LSEMI_0 = "failed to set `[local semireducible]`, `";
        M_LSEMI_1 = "`, `[irreducible]` expected";
    }

    msgs! {
        M_LRED_1 = "`, recall that `[reducible]` affects the term indexing data structures used by `simp` and type class resolution";
    }

    /// `.note "Use `set_option allowUnsafeReducibility true` to override …"`.
    static SUFFIX: LeanLazy<MessageData> = LeanLazy::new(|| {
        crate::data::vocab::message::message_note(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "Use `set_option allowUnsafeReducibility true` to override reducibility status validation",
            )),
        )
    });

    fn c(a: MessageData, b: MessageData) -> MessageData {
        MessageData::compose(a, b)
    }
    fn s(m: &'static LeanLazy<MessageData>) -> MessageData {
        m.get().clone()
    }
    fn const_name(n: &Name) -> MessageData {
        crate::data::vocab::message_format::of_const_name_port(n.clone(), false)
    }
    fn attr_string(st: ReducibilityStatus) -> MessageData {
        crate::data::vocab::message_format::string_to_message_data_port(to_attr_string(st))
    }
    /// `m!"{pre}{.ofConstName n}{post}{suffix}"`.
    fn msg2(
        pre: &'static LeanLazy<MessageData>,
        n: &Name,
        post: &'static LeanLazy<MessageData>,
    ) -> MessageData {
        c(c(c(s(pre), const_name(n)), s(post)), s(&SUFFIX))
    }
    /// `m!"{pre}{.ofConstName n}{mid}{statusOld.toAttrString}{post}{suffix}"`.
    fn msg3(
        pre: &'static LeanLazy<MessageData>,
        n: &Name,
        mid: &'static LeanLazy<MessageData>,
        st: ReducibilityStatus,
        post: &'static LeanLazy<MessageData>,
    ) -> MessageData {
        let m = c(c(c(s(pre), const_name(n)), s(mid)), attr_string(st));
        c(c(m, s(post)), s(&SUFFIX))
    }
    fn throw(m: &mut CoreM<'_>, msg: MessageData) -> CoreResult<()> {
        crate::env::attributes::core_throw_error(m, msg)
    }

    fn check(
        m: &mut CoreM<'_>,
        n: &Name,
        status: ReducibilityStatus,
        kind: AttributeKind,
    ) -> CoreResult<()> {
        use ReducibilityStatus::*;
        let opts = m.ctx().to_cold().options().clone();
        let allow = {
            let o = crate::lean_globals::lean::reducibility_attrs::ALLOW_UNSAFE_REDUCIBILITY.get();
            let def = Value::as_obj(o.def_value()).unbox() == Some(1);
            crate::data::data::options::get_bool(&opts, o.name(), def)
        };
        if allow {
            return Ok(());
        }
        let info = get_const_info_core(m, n.clone())?;
        if !matches!(info.view(), ConstantInfoView::DefnInfo { .. }) {
            return throw(m, msg2(&M_NOT_DEF_0, n, &M_NOT_DEF_1));
        }
        let env = env_of(m);
        let old = get_reducibility_status_core(&env, n);
        match kind {
            AttributeKind::Scoped => throw(m, msg2(&M_SCOPED_0, n, &M_SCOPED_1)),
            AttributeKind::Global => {
                if get_module_idx_for_q(&env, n).get().is_some() {
                    return throw(m, msg2(&M_NOT_DEF_0, n, &M_NOT_HERE_1));
                }
                match status {
                    Reducible if !matches!(old, Semireducible) => {
                        throw(m, msg3(&M_RED_0, n, &M_RED_1, old, &M_TICK))
                    }
                    Irreducible
                        if !matches!(
                            old,
                            Semireducible | ImplicitReducible | InstanceReducible
                        ) =>
                    {
                        throw(m, msg3(&M_IRRED_0, n, &M_IRRED_1, old, &M_TICK))
                    }
                    ImplicitReducible if !matches!(old, Semireducible | InstanceReducible) => {
                        throw(m, msg3(&M_IMPL_0, n, &M_IMPL_1, old, &M_TICK))
                    }
                    InstanceReducible if !matches!(old, Semireducible) => {
                        throw(m, msg3(&M_INST_0, n, &M_RED_1, old, &M_TICK))
                    }
                    Semireducible => {
                        if matches!(old, Semireducible) {
                            throw(m, msg2(&M_SEMI_0, n, &M_SEMI_ALREADY))
                        } else {
                            throw(m, msg2(&M_SEMI_0, n, &M_TICK))
                        }
                    }
                    _ => Ok(()),
                }
            }
            AttributeKind::Local => match status {
                Reducible => throw(m, msg2(&M_LRED_0, n, &M_LRED_1)),
                Irreducible
                    if !matches!(old, Semireducible | ImplicitReducible | InstanceReducible) =>
                {
                    throw(m, msg3(&M_LIRRED_0, n, &M_IS_CURRENTLY, old, &M_LIRRED_1))
                }
                ImplicitReducible if !matches!(old, Semireducible | InstanceReducible) => {
                    throw(m, msg3(&M_LIMPL_0, n, &M_IS_CURRENTLY, old, &M_LIMPL_1))
                }
                InstanceReducible if !matches!(old, Semireducible) => {
                    throw(m, msg3(&M_LINST_0, n, &M_IS_CURRENTLY, old, &M_LINST_1))
                }
                Semireducible if !matches!(old, Irreducible) => {
                    throw(m, msg3(&M_LSEMI_0, n, &M_IS_CURRENTLY, old, &M_LSEMI_1))
                }
                _ => Ok(()),
            },
        }
    }

    /// `validate declName status attrKind`: under `withoutExporting`, unless
    /// `allowUnsafeReducibility` is set.
    #[lean_obj::lean_export("_private.Lean.ReducibilityAttrs.0.Lean.validate", boxed, repr(x1 = u8, x2 = u8))]
    pub fn validate(
        m: &mut CoreM<'_>,
        decl_name: Name,
        status: ReducibilityStatus,
        attr_kind: AttributeKind,
    ) -> CoreResult<()> {
        use lean_types::lean::environment::LeanEnvironmentApi as _;
        let old = env_of(m).is_exporting();
        modify_env(m, |env| crate::env::environment::set_exporting(env, false));
        let r = check(m, &decl_name, status, attr_kind);
        modify_env(m, |env| crate::env::environment::set_exporting(env, old));
        r
    }

    /// `addAttr status declName stx attrKind`.
    #[lean_obj::lean_export("_private.Lean.ReducibilityAttrs.0.Lean.addAttr", boxed, repr(x0 = u8, x3 = u8))]
    pub fn add_attr(
        m: &mut CoreM<'_>,
        status: ReducibilityStatus,
        decl_name: Name,
        stx: lean_types::init::prelude::Syntax,
        attr_kind: AttributeKind,
    ) -> CoreResult<()> {
        crate::env::attributes::ensure_no_args(m, stx)?;
        validate(m, decl_name.clone(), status, attr_kind)?;
        let ns = m.ctx().to_cold().curr_namespace().clone();
        modify_env(m, |env| {
            set_reducibility_status_core(env, decl_name, status, attr_kind, ns)
        });
        Ok(())
    }
}
