//! Lean/ExtraModUses.lean: the per-module entries of the extra-dependency extensions
//! (`getIndirectModUses`, `getExtraModUses`, `isExtraRevModUse`).

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi};
use lean_types::lean::environment::{LeanEnvironment, OLeanLevel, PersistentEnvExtension};

fn module_entries(ext: &Obj, env: &LeanEnvironment, idx: &Nat) -> LArray<Obj> {
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext);
    crate::environment::get_module_entries(
        Inhabited::mk(Obj::boxed(0)),
        ext,
        env,
        idx,
        OLeanLevel::Exported,
    )
}
/// `getIndirectModUses env modIdx`.
pub fn get_indirect_mod_uses(
    env: &LeanEnvironment,
    mod_idx: &Nat,
) -> LArray<lean_types::lean::extra_mod_uses::IndirectModUse> {
    LArray::from_obj(
        module_entries(
            lean_calls::lean::extra_mod_uses::INDIRECT_MOD_USE_EXT.get(),
            env,
            mod_idx,
        )
        .into_obj(),
    )
}
/// `getExtraModUses env modIdx`.
pub fn get_extra_mod_uses(
    env: &LeanEnvironment,
    mod_idx: &Nat,
) -> LArray<lean_types::lean::extra_mod_uses::ExtraModUse> {
    LArray::from_obj(
        module_entries(
            lean_calls::lean::extra_mod_uses::EXTRA_MOD_USES.get(),
            env,
            mod_idx,
        )
        .into_obj(),
    )
}
/// `isExtraRevModUse env modIdx`: the module recorded a reverse use of itself.
pub fn is_extra_rev_mod_use(env: &LeanEnvironment, mod_idx: &Nat) -> bool {
    !module_entries(
        lean_calls::lean::extra_mod_uses::IS_EXTRA_REV_MOD_USE_EXT.get(),
        env,
        mod_idx,
    )
    .is_empty()
}
