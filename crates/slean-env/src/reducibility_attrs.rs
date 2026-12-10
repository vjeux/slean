//! Lean/ReducibilityAttrs.lean: a declaration's reducibility status, read from the scoped
//! `reducibilityExtraExt` (attributes set on imported declarations, local and scoped ones), the
//! imported entries of `reducibilityCoreExt` (sorted by `Name.quickLt`, binary-searched) or its
//! local state, and the status writes. The attribute handlers (`validate`, their errors) stay
//! Lean's.

use crate::environment::{add_entry, get_module_entries, get_module_idx_for_q};
use crate::scoped_env_extension as scoped;
use lean_calls::lean::reducibility_attrs::{REDUCIBILITY_CORE_EXT, REDUCIBILITY_EXTRA_EXT};
use lean_containers::name::quick_cmp;
use lean_containers::{SMapExt, TreeMapExt};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanLazy, Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Monad, Name};
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, MonadEnv, MonadEnvApi, OLeanLevel, PersistentEnvExtension,
    PersistentEnvExtensionApi, WriteLog, WriteLogApi,
};
use lean_types::lean::reducibility_attrs::ReducibilityStatus;
use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, Prod, ProdApi};
use slean_data::monad::Dict;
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
    CoreExt::cast_ref(REDUCIBILITY_CORE_EXT.get().as_obj())
}
fn extra_ext() -> &'static ScopedEnvExtension<Obj, Obj, Obj> {
    ScopedEnvExtension::<Obj, Obj, Obj>::cast_ref(REDUCIBILITY_EXTRA_EXT.get())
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

/// `getReducibilityStatusCore env declName`.
pub fn get_reducibility_status_core(env: &LeanEnvironment, n: &Name) -> ReducibilityStatus {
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
            let s = crate::environment::persistent_state_ref(
                || CORE_DEFAULT.get().clone(),
                core,
                env,
                &cmode,
                n,
                false,
            );
            TreeMap::<Name, Obj>::cast_ref(&s)
                .get(quick_cmp, n)
                .map(status_of)
                .unwrap_or(ReducibilityStatus::Semireducible)
        }
    }
}
/// `getReducibilityStatusCore env declName` (`@[export]`ed for its compiled callers).
pub fn get_reducibility_status_core_ex(env: LeanEnvironment, n: Name) -> ReducibilityStatus {
    get_reducibility_status_core(&env, &n)
}
/// `isImplicitReducibleCore env declName`.
pub fn is_implicit_reducible_core(env: LeanEnvironment, n: Name) -> bool {
    get_reducibility_status_core(&env, &n) == ReducibilityStatus::ImplicitReducible
}
/// `isInstanceReducibleCore env declName`.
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
            WriteLog::decl(n),
        )
    }
}

// ----- Monad-generic forms -----

fn status_obj(s: ReducibilityStatus) -> Obj {
    Status::new(s).into_obj()
}
fn with_env(
    monad: &Monad<Obj>,
    menv: &MonadEnv<Obj>,
    f: impl Fn(LeanEnvironment) -> Obj + 'static,
) -> Obj {
    let d = Dict::new(monad);
    let k = d.clone();
    d.bind(menv.get_env().clone(), move |e| {
        k.pure(f(LeanEnvironment::from_obj(e)))
    })
}
/// `getReducibilityStatus declName`.
pub fn get_reducibility_status(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    with_env(&monad, &menv, move |env| {
        status_obj(get_reducibility_status_core(&env, &n))
    })
}
fn status_is(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name, s: ReducibilityStatus) -> Obj {
    with_env(&monad, &menv, move |env| {
        Obj::boxed((get_reducibility_status_core(&env, &n) == s) as usize)
    })
}
/// `isReducible declName`.
pub fn is_reducible(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    status_is(monad, menv, n, ReducibilityStatus::Reducible)
}
/// `isIrreducible declName`.
pub fn is_irreducible(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    status_is(monad, menv, n, ReducibilityStatus::Irreducible)
}
/// `isImplicitReducible declName`.
pub fn is_implicit_reducible(monad: Monad<Obj>, menv: MonadEnv<Obj>, n: Name) -> Obj {
    status_is(monad, menv, n, ReducibilityStatus::ImplicitReducible)
}
/// `isInstanceReducible declName`.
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
pub fn set_reducibility_status(menv: MonadEnv<Obj>, n: Name, s: ReducibilityStatus) -> Obj {
    set_status(&menv, n, s)
}
/// `setReducibleAttribute declName`.
pub fn set_reducible_attribute(menv: MonadEnv<Obj>, n: Name) -> Obj {
    set_status(&menv, n, ReducibilityStatus::Reducible)
}
/// `setIrreducibleAttribute declName`.
pub fn set_irreducible_attribute(menv: MonadEnv<Obj>, n: Name) -> Obj {
    set_status(&menv, n, ReducibilityStatus::Irreducible)
}

/// `setReducibilityStatusCore env declName status attrKind currNamespace` (private): a global
/// status as [`set_status_global`]; a scoped or local one through `reducibilityExtraExt`.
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
