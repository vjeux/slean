//! Port of `Lean.Compiler.ClosedTermCache` (`src/Lean/Compiler/ClosedTermCache.lean`): the
//! closed terms extracted to auxiliary definitions. The extension's registration (and its
//! `replay?`) stays Lean's.

use lean_calls::lean::compiler::closed_term_cache::{CLOSED_TERM_CACHE_EXT, DEFAULT};
use lean_containers::name::quick_cmp;
use lean_containers::{PersistentHashMapExt, TreeSetExt};
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name, NameApi};
use lean_types::lean::compiler::closed_term_cache::{ClosedTermCache, ClosedTermCacheApi};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::environment::{EnvExtension, EnvExtensionApi, LeanEnvironment};
use lean_types::lean::expr::Expr;
use lean_types::{List, ListApi, Option as LOption, OptionApi};

fn ext() -> &'static EnvExtension<Obj> {
    EnvExtension::<Obj>::cast_ref(CLOSED_TERM_CACHE_EXT.get().as_obj())
}

/// `closedTermCacheExt.getState env`.
fn state(env: LeanEnvironment) -> ClosedTermCache {
    let e = ext();
    let s = slean_env::environment::get_state_unsafe(
        &Inhabited::mk(DEFAULT.get().clone().into_obj()),
        e,
        env,
        &e.async_mode().clone(),
        Name::anonymous(),
        false,
    );
    ClosedTermCache::from_obj(s)
}

/// `Lean.cacheClosedTermName`: records that the closed term `e` is the constant `n`.
pub fn cache_closed_term_name(env: LeanEnvironment, e: Expr, n: Name) -> LeanEnvironment {
    let x = ext();
    let env = if x.log_writes() {
        lean_calls::lean::environment::panic_unlogged_write(x.clone(), &env)
    } else {
        env
    };
    let f = Closure::from_fn(1, move |mut args| {
        let s = ClosedTermCache::from_obj(args.pop().expect("one argument"));
        let map =
            PersistentHashMap::<Expr, Name>::from_obj(s.map().clone()).insert(e.clone(), n.clone());
        let const_names = s.const_names().clone().insert(quick_cmp, n.clone());
        let rev_exprs = List::cons(e.clone(), s.rev_exprs().clone());
        drop(s);
        ClosedTermCache::mk(map.into_obj(), const_names, rev_exprs).into_obj()
    });
    slean_env::environment::modify_state_core(
        x.clone(),
        env,
        f.into_obj(),
        &x.async_mode().clone(),
        Name::anonymous(),
        true,
    )
}

/// `Lean.getClosedTermName?`: the constant the closed term `e` was extracted to.
pub fn get_closed_term_name_q(env: LeanEnvironment, e: &Expr) -> LOption<Name> {
    let s = state(env);
    let map = PersistentHashMap::<Expr, Name>::cast_ref(s.map());
    LOption::from_option(map.find(e).cloned())
}

/// `Lean.isClosedTermName`.
pub fn is_closed_term_name(env: LeanEnvironment, n: &Name) -> bool {
    state(env).const_names().contains(quick_cmp, n)
}
