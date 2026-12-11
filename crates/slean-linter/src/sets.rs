//! `Lean.Linter.Sets` (src/Lean/Linter/Sets.lean): `registerSet`, the option a linter set is, and
//! `insertLinterSet`, the set's linters recorded in `linterSetsExt`.

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::Boxed;
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::kv_map::{DataValue, DataValueApi as _};
use lean_types::lean::data::options::{
    Option as LeanOption, OptionApi as _, OptionDecl, OptionDeclApi as _,
};
use lean_types::lean::environment::{
    EnvExtensionApi as _, LeanEnvironment, MonadEnv, MonadEnvApi as _, PersistentEnvExtension,
    PersistentEnvExtensionApi as _, WriteLog, WriteLogApi as _,
};
use lean_types::prelude::*;

lean_obj::global! {
    /// `Lean.Linter.linterSetsExt`.
    pub static LINTER_SETS_EXT: Obj = "l_Lean_Linter_linterSetsExt";
}

/// `registerSet setName ref`: the option `setName` (`false` by default, declared at `ref`)
/// registered, and returned as an `Option Bool`.
pub fn register_set(set_name: Name, r#ref: Name) -> Result<LeanOption<Boxed<bool>>, IoError> {
    let decl = OptionDecl::mk(
        set_name.clone(),
        r#ref,
        DataValue::of_bool(false),
        LString::new(""),
        lean_types::Option::none(),
    );
    slean_data::data::options::register_option(set_name.clone(), decl)?;
    Ok(LeanOption::<Boxed<bool>>::mk(set_name, Boxed::new(false)))
}

/// `linterSetsExt.addEntry env (setName, linterNames)` (the extension's own async mode, no
/// async declaration, a missing write log).
fn add_linter_set_entry(
    env: LeanEnvironment,
    set_name: Name,
    linter_names: Obj,
) -> LeanEnvironment {
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(LINTER_SETS_EXT.get()).clone();
    let mode = ext.to_env_extension().async_mode().clone();
    let entry = lean_types::Prod::new(set_name, linter_names).into_obj();
    slean_env::environment::add_entry(
        ext,
        env,
        entry,
        &mode,
        Name::anonymous(),
        WriteLog::missing(),
    )
}

/// `insertLinterSet setName linterNames` at a monad with `MonadEnv`: its `modifyEnv` applied to
/// the entry's addition (the returned value is that action).
pub fn insert_linter_set(inst: MonadEnv<Obj>, set_name: Name, linter_names: Obj) -> Obj {
    let f = Closure::from_fn_with(vec![set_name.into_obj(), linter_names], 1, |caps, args| {
        let env = LeanEnvironment::from_obj(args[0].clone());
        add_linter_set_entry(env, Name::cast_ref(&caps[0]).clone(), caps[1].clone()).into_obj()
    });
    Closure::cast_ref(inst.modify_env()).apply1(f.into_obj())
}

/// Entries for the generated exports (`ports.txt`).
pub mod entries {
    use super::*;

    /// `registerSet setName ref`.
    pub fn register_set(set_name: Name, r#ref: Name) -> Result<LeanOption<Boxed<bool>>, IoError> {
        super::register_set(set_name, r#ref)
    }

    /// `insertLinterSet setName linterNames` (its monad argument erased).
    pub fn insert_linter_set(
        inst: MonadEnv<Obj>,
        set_name: Name,
        linter_names: lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    ) -> Obj {
        super::insert_linter_set(inst, set_name, linter_names.into_obj())
    }
}

/// `o.toLinterOptions` (`Lean/Linter/Init.lean`) given the environment:
/// `{ toOptions := o, linterSets := (linterSetsExt.getState env).merged }`.
pub fn to_linter_options(
    env: &LeanEnvironment,
    o: lean_types::lean::data::options::Options,
) -> lean_types::lean::linter::init::LinterOptions {
    use lean_containers::tree_map::TreeMapExt as _;
    use lean_types::lean::linter::init::{
        LinterOptions, LinterOptionsApi as _, LinterSetsState, LinterSetsStateApi as _,
    };
    let ext = PersistentEnvExtension::<Obj, Obj, LinterSetsState>::cast_ref(LINTER_SETS_EXT.get());
    let mode = ext.to_env_extension().async_mode().clone();
    // `Inhabited LinterSetsState`: `{ merged := {}, localEntries := #[] }`.
    let inh = lean_types::init::prelude::Inhabited::mk(LinterSetsState::mk(
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Obj>::empty().into_obj(),
        lean_obj::LArray::new(),
    ));
    let st = lean_calls::lean::environment::get_state(
        inh,
        ext,
        env.clone(),
        &mode,
        Name::anonymous(),
        false,
    );
    LinterOptions::mk(o, st.merged().clone())
}
