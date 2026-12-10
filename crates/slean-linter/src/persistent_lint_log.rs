//! Port of Lean v4.36.0's `src/Lean/Linter/PersistentLintLog.lean` (Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: reading every imported module's recorded lints and
//! code-quality entries.

#![forbid(unsafe_code)]

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::environment::{
    EnvironmentHeaderApi as _, LeanEnvironment, PersistentEnvExtension,
};
use lean_types::lean::linter::persistent_lint_log::{CodeQualityLogEntry, LintEntry};
use lean_types::prelude::*;

lean_obj::global! {
    /// `lintLogExt`.
    pub static LINT_LOG_EXT: Obj = "l_Lean_Linter_lintLogExt";
    /// `codeQualityLogExt`.
    pub static CODE_QUALITY_LOG_EXT: Obj = "l_Lean_Linter_codeQualityLogExt";
}

/// `env.header.moduleNames.mapIdx fun i mod => (mod, ext.getModuleEntries env i (level := .server))`.
fn all_module_entries<T: Value>(env: &LeanEnvironment, ext: &Obj) -> LArray<Prod<Name, LArray<T>>> {
    let header = lean_calls::lean::environment::header(env);
    let ext = PersistentEnvExtension::<T, Obj, Obj>::from_obj(ext.clone());
    // The state's `Inhabited` instance, as compiled `getAllLints` passes it: `#[]`.
    let inst = || Inhabited::<Obj>::from_obj(LArray::<Obj>::new().into_obj());
    let mut out = Vec::new();
    for (i, m) in header.module_names().iter().enumerate() {
        // `OLeanLevel.server`.
        let entries =
            lean_calls::lean::environment::get_module_entries(inst(), &ext, env, &Nat::small(i), 1);
        out.push(Prod::new(m.clone(), entries));
    }
    LArray::from_vec(out)
}

/// `getAllLints env`: each imported module with the lints its build recorded.
pub fn get_all_lints(env: &LeanEnvironment) -> LArray<Prod<Name, LArray<LintEntry>>> {
    all_module_entries(env, LINT_LOG_EXT.get())
}

/// `getAllCodeQualityEntries env`: each imported module with its recorded code-quality entries.
pub fn get_all_code_quality_entries(
    env: &LeanEnvironment,
) -> LArray<Prod<Name, LArray<CodeQualityLogEntry>>> {
    all_module_entries(env, CODE_QUALITY_LOG_EXT.get())
}

/// Port entries of `Lean.Linter.PersistentLintLog`.
pub mod entries {
    use super::*;

    /// `getAllLints`.
    pub fn get_all_lints(env: &LeanEnvironment) -> LArray<Prod<Name, LArray<LintEntry>>> {
        super::get_all_lints(env)
    }
    /// `getAllCodeQualityEntries`.
    pub fn get_all_code_quality_entries(
        env: &LeanEnvironment,
    ) -> LArray<Prod<Name, LArray<CodeQualityLogEntry>>> {
        super::get_all_code_quality_entries(env)
    }
}
