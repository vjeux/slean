//! Lean/Class.lean: the type class extension's queries (`isClass`, the output parameter
//! positions) and its state's operations. `addClass` and its parameter checks stay Lean's.

use crate::env_extension::simple_get_state;
use lean_calls::lean::class::CLASS_EXTENSION;
use lean_containers::SMapExt;
use lean_containers::name::quick_cmp;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name};
use lean_types::lean::class::{ClassEntry, ClassEntryApi, ClassState, ClassStateApi};
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, PersistentEnvExtension, PersistentEnvExtensionApi,
};
use lean_types::prelude::*;
use std::cmp::Ordering;

type LOption<T> = lean_types::Option<T>;
type PosMap = SMap<Name, LArray<Nat>>;
/// `classExtension`'s `Inhabited` state, built once (spec 002 FR16).
static CLASS_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| ClassState::mk(PosMap::empty(), PosMap::empty()).into_obj());

/// `ClassEntry.lt a b`: by `Name.quickLt` on the class names.
pub fn class_entry_lt(a: &ClassEntry, b: &ClassEntry) -> bool {
    quick_cmp(a.name(), b.name()) == Ordering::Less
}
/// `ClassState.addEntry s entry`.
pub fn class_state_add_entry(s: ClassState, entry: ClassEntry) -> ClassState {
    let out = s
        .out_param_map()
        .clone()
        .insert(entry.name().clone(), entry.out_params().clone());
    let lvl = s
        .out_level_param_map()
        .clone()
        .insert(entry.name().clone(), entry.out_level_params().clone());
    s.with_out_param_map(out).with_out_level_param_map(lvl)
}
/// `ClassState.switch s`: both maps into their persistent stage.
pub fn class_state_switch(s: ClassState) -> ClassState {
    let out = s.out_param_map().clone().switch();
    let lvl = s.out_level_param_map().clone().switch();
    s.with_out_param_map(out).with_out_level_param_map(lvl)
}
/// `classExtension.getState env`.
fn class_state(env: &LeanEnvironment) -> ClassState {
    let ext = CLASS_EXTENSION.get();
    let mode = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
        .to_env_extension()
        .async_mode()
        .clone();
    let inst = Inhabited::mk(CLASS_DEFAULT.get().clone());
    ClassState::from_obj(simple_get_state(
        inst,
        ext,
        env.clone(),
        &mode,
        Name::anonymous(),
    ))
}
/// `isClass env n`.
pub fn is_class(env: LeanEnvironment, n: &Name) -> bool {
    class_state(&env).out_param_map().contains(n)
}
fn out_params(env: &LeanEnvironment, n: &Name) -> Option<LArray<Nat>> {
    class_state(env).out_param_map().find(n).cloned()
}
/// `getOutParamPositions? env declName`.
pub fn get_out_param_positions_q(env: LeanEnvironment, n: &Name) -> LOption<LArray<Nat>> {
    LOption::from_option(out_params(&env, n))
}
/// `hasOutParams env declName`.
pub fn has_out_params(env: LeanEnvironment, n: &Name) -> bool {
    out_params(&env, n).is_some_and(|ps| !ps.is_empty())
}
/// `getOutLevelParamPositions? env declName`.
pub fn get_out_level_param_positions_q(env: LeanEnvironment, n: &Name) -> LOption<LArray<Nat>> {
    LOption::from_option(class_state(&env).out_level_param_map().find(n).cloned())
}
