//! Port of `Lean.Compiler.CSimpAttr` (`src/Lean/Compiler/CSimpAttr.lean`): the `@[csimp]`
//! queries. The extension's and attribute's registrations, `add` and the `CoreM` replacements
//! (`replaceConstant?`, which records the theorem's module through the monad-generic
//! `recordExtraModUseFromDecl` under `withoutExporting`) stay Lean's.

use lean_calls::lean::compiler::c_simp_attr::{EXT, INST_INHABITED_STATE_DEFAULT};
use lean_containers::SMapExt;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name};
use lean_types::lean::compiler::c_simp_attr::{Entry, State, StateApi};
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::{EnvExtensionApi, LeanEnvironment, PersistentEnvExtensionApi};
use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi};

/// `Lean.Compiler.CSimp.State.switch`: both maps to their second stage.
pub fn state_switch(s: State) -> State {
    let map = s.map().clone().switch();
    let thm_names = SMap::<Name, Obj>::from_obj(s.thm_names().clone()).switch();
    State::mk(map, thm_names.into_obj())
}

/// `CSimp.ext.getState env`.
fn state(env: LeanEnvironment) -> State {
    let ext = ScopedEnvExtension::<Obj, Obj, Obj>::cast_ref(EXT.get());
    let mode = ext.ext().to_env_extension().async_mode().clone();
    let s = slean_env::scoped_env_extension::get_state(
        &Inhabited::mk(INST_INHABITED_STATE_DEFAULT.get().clone().into_obj()),
        ext,
        env,
        &mode,
        false,
    );
    State::from_obj(s)
}

/// `Lean.Compiler.hasCSimpAttribute`: `declName` is a `@[csimp]` theorem.
pub fn has_c_simp_attribute(env: LeanEnvironment, decl_name: &Name) -> bool {
    let s = state(env);
    SMap::<Name, Obj>::cast_ref(s.thm_names()).contains(decl_name)
}

#[allow(dead_code)]
fn _entry(e: &Entry) -> &Entry {
    e
}
