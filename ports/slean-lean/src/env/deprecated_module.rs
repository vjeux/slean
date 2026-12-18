//! Lean/DeprecatedModule.lean: `formatDeprecatedModuleWarning`.

use lean_obj::{LString, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::deprecated_module::{DeprecatedModuleEntry, DeprecatedModuleEntryApi};
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironment, ModuleDataApi};
use lean_types::lean::setup::ImportApi;
use lean_types::prelude::*;

/// `formatDeprecatedModuleWarning env idx modName entry`: the entry's message, then the module's
/// imports other than `Init` as the replacement.
#[lean_obj::lean_export("Lean.formatDeprecatedModuleWarning", boxed)]
pub fn format_deprecated_module_warning(
    env: &LeanEnvironment,
    idx: &Nat,
    mod_name: Name,
    entry: DeprecatedModuleEntry,
) -> LString {
    let header = crate::env::environment::header_ref(env);
    let md = idx
        .to_u64()
        .and_then(|i| header.module_data().get(i as usize));
    if md.is_none() {
        // `moduleData[idx]!` out of range: `lean_array_get_panic`'s message, then the default
        // module data, which imports nothing
        lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::<lean_obj::Obj>::from_obj(lean_obj::Obj::boxed(
                0,
            )),
            LString::new("Error: index out of bounds"),
        );
    }
    let init = crate::data::vocab::closed::mk_name("Init");
    let mut lines = String::new();
    for imp in md.iter().flat_map(|md| md.imports().iter()) {
        if imp.module() != &init {
            lines.push_str("import ");
            lines.push_str(
                slean_init::core_data::init::data::to_string::name::name_to_string(
                    imp.module().clone(),
                    true,
                )
                .as_str(),
            );
            lines.push('\n');
        }
    }
    let msg = entry.message_q().get().map_or("", |s| s.as_str());
    let m = slean_init::core_data::init::data::to_string::name::name_to_string(mod_name, true);
    LString::new(&format!(
        "{msg}\n'{}' has been deprecated: please replace this import by\n\n{lines}",
        m.as_str()
    ))
}

/// `Environment.getDeprecatedModuleByIdx? env idx`: the deprecation entry module `idx` exported
/// (`deprecatedModuleExt.getStateByIdx? env idx |>.join`).
#[lean_obj::lean_export("Lean.Environment.getDeprecatedModuleByIdx?", boxed)]
pub fn get_deprecated_module_by_idx_q(
    env: &LeanEnvironment,
    idx: &Nat,
) -> lean_types::Option<DeprecatedModuleEntry> {
    use lean_obj::{Obj, Value};
    use lean_types::OptionApi;
    use lean_types::lean::environment::{OLeanLevel, PersistentEnvExtension};
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
        crate::lean_globals::lean::deprecated_module::DEPRECATED_MODULE_EXT.get(),
    );
    let inst = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
    let es = crate::env::environment::get_module_entries(inst, ext, env, idx, OLeanLevel::Exported);
    match es.iter().next() {
        Some(o) => lean_types::Option::<DeprecatedModuleEntry>::cast_ref(o).clone(),
        None => lean_types::Option::none(),
    }
}

lean_obj::import! {
    pap fn sdm_lam_0_pap(entry: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Environment_setDeprecatedModule___lam__0" / 2;
}

/// `setDeprecatedModule`'s update (`_lam_0`, given the entry): `{ s with state := entry }`.
#[lean_obj::lean_export("Lean.Environment.setDeprecatedModule._lam_0")]
pub fn sdm_lam_0(entry: lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    crate::env::environment::pess_lam_0(entry, s)
}

/// `Environment.setDeprecatedModule entry env`: `deprecatedModuleExt.setState env entry` (its
/// extension's async mode, the generation bumped, an unlogged write).
#[lean_obj::lean_export("Lean.Environment.setDeprecatedModule")]
pub fn set_deprecated_module(
    entry: lean_types::Option<lean_types::lean::deprecated_module::DeprecatedModuleEntry>,
    env: lean_types::lean::environment::LeanEnvironment,
) -> lean_types::lean::environment::LeanEnvironment {
    use lean_obj::Value;
    use lean_types::lean::environment::{EnvExtension, EnvExtensionApi};
    let ext = crate::lean_globals::lean::deprecated_module::DEPRECATED_MODULE_EXT.get();
    // a `ModuleEnvExtension` is its `EnvExtension` first
    let e = EnvExtension::<lean_obj::Obj>::cast_ref(
        ext.ctor()
            .expect("ModuleEnvExtension: a structure")
            .field(0),
    )
    .clone();
    let mode = e.async_mode().clone();
    crate::env::environment::env_ext_modify_state(
        e,
        env,
        sdm_lam_0_pap(entry.into_obj()).into_obj(),
        &mode,
        lean_types::init::prelude::Name::anonymous(),
        true,
        lean_types::lean::environment::WriteLog::missing(),
    )
}
