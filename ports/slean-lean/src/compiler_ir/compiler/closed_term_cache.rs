//! Port of `Lean.Compiler.ClosedTermCache` (`src/Lean/Compiler/ClosedTermCache.lean`): the
//! closed terms extracted to auxiliary definitions, and the extension's registration (its `initFn`,
//! its `replay?` included).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name, NameApi};
use lean_types::lean::compiler::closed_term_cache::{ClosedTermCache, ClosedTermCacheApi};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::environment::{EnvExtension, EnvExtensionApi, LeanEnvironment};
use lean_types::lean::expr::Expr;
use lean_types::{List, ListApi, Option as LOption, OptionApi};
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{PersistentHashMapExt, TreeSetExt};

fn ext() -> &'static EnvExtension<Obj> {
    EnvExtension::<Obj>::cast_ref(
        crate::lean_globals::lean::compiler::closed_term_cache::CLOSED_TERM_CACHE_EXT
            .get()
            .as_obj(),
    )
}

/// `closedTermCacheExt.getState env`.
fn state(env: LeanEnvironment) -> ClosedTermCache {
    let e = ext();
    let s = crate::env::environment::get_state_unsafe(
        &Inhabited::mk(
            crate::lean_globals::lean::compiler::closed_term_cache::DEFAULT
                .get()
                .clone()
                .into_obj(),
        ),
        e,
        env,
        &e.async_mode().clone(),
        Name::anonymous(),
        false,
    );
    ClosedTermCache::from_obj(s)
}

/// `Lean.cacheClosedTermName`: records that the closed term `e` is the constant `n`.
#[lean_obj::lean_export("Lean.cacheClosedTermName")]
pub fn cache_closed_term_name(env: LeanEnvironment, e: Expr, n: Name) -> LeanEnvironment {
    let x = ext();
    let env = if x.log_writes() {
        crate::env::environment::panic_unlogged_write(x.clone(), &env)
    } else {
        env
    };
    let f = cache_closed_term_name_modify(e.into_obj(), n.into_obj());
    crate::env::environment::modify_state_core(
        x.clone(),
        env,
        f.into_obj(),
        &x.async_mode().clone(),
        Name::anonymous(),
        true,
    )
}

/// `closedTermCacheExt.getState env` for a lookup of `key` only (a closed term, or a constant's
/// name): spec 031 FR99, recorded as a read of that key when it can be fingerprinted (slean-record's
/// `keyed::read_obj`), else of the whole state.
fn state_at(env: LeanEnvironment, key: &Obj) -> ClosedTermCache {
    let ext_fp = slean_record::keyed::ext_fp(
        &lean_types::lean::environment::EnvExtensionApi::name(ext()).clone(),
    );
    if slean_record::keyed::read_obj(ext_fp, key) {
        slean_record::unrecorded(|| state(env))
    } else {
        state(env)
    }
}

/// `Lean.getClosedTermName?`: the constant the closed term `e` was extracted to.
#[lean_obj::lean_export("Lean.getClosedTermName?", boxed)]
pub fn get_closed_term_name_q(env: LeanEnvironment, e: &Expr) -> LOption<Name> {
    let s = state_at(env, e.as_obj());
    let map = PersistentHashMap::<Expr, Name>::cast_ref(s.map());
    LOption::from_option(map.find(e).cloned())
}

/// `Lean.isClosedTermName`.
#[lean_obj::lean_export("Lean.isClosedTermName", boxed)]
pub fn is_closed_term_name(env: LeanEnvironment, n: &Name) -> bool {
    state_at(env, n.as_obj())
        .const_names()
        .contains(quick_cmp, n)
}

crate::static_name! {
    LEAN_CLOSED_TERM_CACHE_EXT = "Lean.closedTermCacheExt";
}

/// `builtin_initialize closedTermCacheExt : EnvExtension ClosedTermCache ←
/// registerEnvExtension (pure {}) (asyncMode := .sync) (replay? := some …)`: its `initFn`, the
/// defaults spelled out (`name := decl_name%`, `trackGen := false`, `logWrites := false`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ClosedTermCache.0.Lean.initFn._@.Lean.Compiler.ClosedTermCache.3797750415._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn() -> Result<EnvExtension<ClosedTermCache>, lean_types::init::system::io_error::Error>
{
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let empty = ClosedTermCache::mk(
        PersistentHashMap::<Expr, Name>::empty().into_obj(),
        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
        List::nil(),
    );
    crate::env::environment::register_env_extension(
        crate::compiler_ir::shared(init_fn_mk_initial(empty.into_obj()).into_obj()),
        crate::compiler_ir::shared(LOption::some(init_fn_replay().into_obj())),
        AsyncMode::sync(),
        LEAN_CLOSED_TERM_CACHE_EXT.get().clone(),
        false,
        false,
    )
    .map(|e| EnvExtension::from_obj(e.into_obj()))
}

/// `initFn`'s `pure {}`, the initial state passed in (an `IO` action's result).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ClosedTermCache.0.Lean.initFn._lam_1._@.Lean.Compiler.ClosedTermCache.3797750415._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_lam_1(initial: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(initial))
}

/// `initFn`'s `replay?`: the closed terms `newState` added after `oldState`, added to `s`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ClosedTermCache.0.Lean.initFn._lam_0._@.Lean.Compiler.ClosedTermCache.3797750415._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_0(old_state: &Obj, new_state: Obj, _new_entries: &Obj, s: Obj) -> Obj {
    let old_state = ClosedTermCache::cast_ref(old_state);
    let new_state = ClosedTermCache::from_obj(new_state);
    let new_exprs = List::<Expr>::from_obj(
        crate::env::environment::take_new_entries(
            List::from_obj(new_state.rev_exprs().clone().into_obj()),
            List::cast_ref(old_state.rev_exprs().as_obj()),
        )
        .into_obj(),
    );
    let new_map = PersistentHashMap::<Expr, Name>::cast_ref(new_state.map());
    let mut s = ClosedTermCache::from_obj(s);
    for e in new_exprs.iter() {
        let c = match new_map.find(e) {
            Some(c) => c.clone(),
            None => crate::compiler_ir::panic_at(
                Name::anonymous(),
                "Lean.PersistentHashMap.find!",
                "Lean.Data.PersistentHashMap",
                178,
                14,
                "key is not in the map",
            ),
        };
        let map =
            PersistentHashMap::<Expr, Name>::from_obj(s.map().clone()).insert(e.clone(), c.clone());
        let const_names = s.const_names().clone().insert(quick_cmp, c);
        let rev_exprs = List::cons(e.clone(), s.rev_exprs().clone());
        s = ClosedTermCache::mk(map.into_obj(), const_names, rev_exprs);
    }
    s.into_obj()
}

lean_obj::import! {
    pap fn init_fn_mk_initial(initial: Obj) -> Closure = "l___private_Lean_Compiler_ClosedTermCache_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_ClosedTermCache_3797750415____hygCtx___hyg_2____boxed" / 2;
    pap fn init_fn_replay() -> Closure = "l___private_Lean_Compiler_ClosedTermCache_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ClosedTermCache_3797750415____hygCtx___hyg_2____boxed" / 4;
}

/// `cacheClosedTermName`'s `modifyState` function: `fun s => { s with map := s.map.insert e n,
/// constNames := s.constNames.insert n, revExprs := e :: s.revExprs }`.
#[lean_obj::lean_export("Lean.cacheClosedTermName._lam_0")]
pub fn cache_closed_term_name_lam_0(e: Obj, n: Obj, s: Obj) -> Obj {
    let (e, n) = (Expr::from_obj(e), Name::from_obj(n));
    let s = ClosedTermCache::from_obj(s);
    let map =
        PersistentHashMap::<Expr, Name>::from_obj(s.map().clone()).insert(e.clone(), n.clone());
    let const_names = s.const_names().clone().insert(quick_cmp, n);
    let rev_exprs = List::cons(e, s.rev_exprs().clone());
    drop(s);
    ClosedTermCache::mk(map.into_obj(), const_names, rev_exprs).into_obj()
}

lean_obj::import! {
    pap fn cache_closed_term_name_modify(e: Obj, n: Obj) -> Closure = "l_Lean_cacheClosedTermName___lam__0" / 3;
}
