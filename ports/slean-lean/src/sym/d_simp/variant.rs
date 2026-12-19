//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/DSimp/Variant.lean` (Copyright (c) 2026 Lean FRO, LLC,
//! Apache 2.0): named `Sym.dsimp` variants, read from `symDSimpVariantExtension` (registered by Lean's
//! `builtin_initialize`).

use lean_obj::Obj;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::{
    EnvExtensionApi as _, LeanEnvironment, PersistentEnvExtensionApi as _,
};
use lean_types::lean::meta::sym::d_simp::variant::SymDSimpVariant;
use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi as _};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use slean_rt::containers::HashMapExt;

type VariantMap = HashMap<Name, SymDSimpVariant>;

/// `getSymDSimpVariant? env name`: `(symDSimpVariantExtension.getState env)[name]?`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.getSymDSimpVariant?", boxed)]
pub fn get_sym_d_simp_variant_q(
    env: LeanEnvironment,
    name: &Name,
) -> lean_types::Option<SymDSimpVariant> {
    let ext: ScopedEnvExtension<Obj, Obj, VariantMap> = ScopedEnvExtension::from_obj(
        crate::lean_globals::lean::meta::sym::d_simp::variant::SYM_D_SIMP_VARIANT_EXTENSION
            .get()
            .clone(),
    );
    let inh = lean_types::init::prelude::Inhabited::mk(VariantMap::empty());
    let mode = ext.ext().to_env_extension().async_mode().clone();
    let map = crate::core::rt::compat::scoped_ext_get_state(&inh, &ext, env, &mode, false);
    lean_types::Option::from_option(map.get(name).cloned())
}
