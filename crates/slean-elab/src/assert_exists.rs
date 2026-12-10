//! Port of Lean v4.36.0's `src/Lean/Elab/AssertExists.lean` (Copyright (c) 2022 Patrick Massot,
//! Apache 2.0): the import-path queries. The `assert_not_exists` / `assert_not_imported` /
//! `#check_assertions` / `#import_path` elaborators and the environment extension's entry
//! points stay compiled for now.

use lean_obj::{LArray, LString, Nat};
use lean_types::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::{
    EnvironmentHeaderApi, LeanEnvironment, ModuleData, ModuleDataApi,
};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::lean::setup::ImportApi;

fn name_eq(a: &Name, b: &Name) -> bool {
    lean_calls::init::prelude::name_beq(a, b)
}

/// `Environment.importPath env imported`: the modules between `imported` and the current module
/// on an import chain (both excluded).
pub fn environment_import_path(env: &LeanEnvironment, imported: Name) -> LArray<Name> {
    let mut result: Vec<Name> = Vec::new();
    let header = lean_calls::lean::environment::header(env);
    let mod_data: Vec<ModuleData> = header.module_data().iter().cloned().collect();
    let mod_names: Vec<Name> = header.module_names().iter().cloned().collect();
    if let Some(idx) = lean_calls::lean::environment::get_module_idx_q(env, &imported).get() {
        let mut target = imported.clone();
        let start = idx.to_u64().map(|i| i as usize + 1).unwrap_or(usize::MAX);
        for i in start..mod_data.len() {
            if mod_data[i]
                .imports()
                .iter()
                .any(|imp| name_eq(imp.module(), &target))
            {
                // `modNames[i]!`
                let n = mod_names
                    .get(i)
                    .cloned()
                    .unwrap_or_else(<Name as lean_types::init::prelude::NameApi>::anonymous);
                target = n.clone();
                result.push(n);
            }
        }
    }
    LArray::from_vec(result)
}

/// `importPathMessage env idx`: the import chain from module `idx` to the current file.
pub fn import_path_message(env: &LeanEnvironment, idx: &Nat) -> MessageData {
    let header = lean_calls::lean::environment::header(env);
    let mod_names: Vec<Name> = header.module_names().iter().cloned().collect();
    let text = |s: &str| lean_calls::lean::message::string_to_message_data(LString::new(s));
    let of_name = |n: Name| lean_calls::lean::message::of_name(n);
    // `modNames[idx]!`
    let n = idx
        .to_u64()
        .and_then(|i| mod_names.get(i as usize).cloned())
        .unwrap_or_else(<Name as lean_types::init::prelude::NameApi>::anonymous);
    let mut msg = MessageData::compose(of_name(n.clone()), text(","));
    for m in environment_import_path(env, n).iter() {
        let line = MessageData::compose(
            MessageData::compose(text("\n  which is imported by "), of_name(m.clone())),
            text(","),
        );
        msg = MessageData::compose(msg, line);
    }
    MessageData::compose(msg, text("\n  which is imported by this file."))
}
