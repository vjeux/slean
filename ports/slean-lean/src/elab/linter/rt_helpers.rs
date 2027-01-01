//! The `CommandElabM` helpers the linters' ports used to reach as compiled specializations
//! (`getLinterOptions`, `Options.toLinterOptions`, `getInfoTrees`, `getMainModule`, `logLint`,
//! `logLintIf`, `logWarningAt`), over `crate::core::rt::log` (src/Lean/Linter/Init.lean,
//! src/Lean/Elab/InfoTree/Main.lean, src/Lean/MonadEnv.lean, src/Lean/Log.lean). The signatures
//! are those of the specializations they replace.

#![forbid(unsafe_code)]

use lean_obj::Obj;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::exception::Exception;
use lean_types::lean::linter::init::LinterOptions;
use lean_types::lean::message::MessageData;
use lean_types::monad::CommandM;

/// `getLinterOptions`.
pub fn get_linter_options(m: &mut CommandM<'_>) -> Result<LinterOptions, Exception> {
    Ok(crate::core::rt::log::get_linter_options(m))
}

/// `Options.toLinterOptions o`.
pub fn to_linter_options(
    m: &mut CommandM<'_>,
    o: lean_types::lean::data::options::Options,
) -> Result<LinterOptions, Exception> {
    Ok(crate::core::rt::log::to_linter_options(m, o))
}

/// `getInfoTrees`: the command state's info trees.
pub fn get_info_trees(m: &mut CommandM<'_>) -> Result<PersistentArray<InfoTree>, Exception> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    crate::env::raw_fields::looked_at_info_trees();
    Ok(m.with_state(|s| s.info_state().trees().clone()))
}

/// `getMainModule`: the environment's main module.
pub fn get_main_module(m: &mut CommandM<'_>) -> Result<Name, Exception> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    Ok(m.with_state(|s| {
        crate::env::environment::header(s.env())
            .main_module()
            .clone()
    }))
}

/// `logLint opt stx msg`.
pub fn log_lint(
    m: &mut CommandM<'_>,
    opt: Obj,
    stx: Syntax,
    msg: MessageData,
) -> Result<Obj, Exception> {
    use lean_types::lean::data::options::OptionApi as _;
    let opt = lean_types::lean::data::options::Option::<lean_types::Boxed<bool>>::from_obj(opt);
    crate::core::rt::log::log_lint(m, opt.name(), &stx, msg)?;
    Ok(Obj::boxed(0))
}

/// `logLintIf opt stx msg`.
pub fn log_lint_if(
    m: &mut CommandM<'_>,
    opt: Obj,
    stx: Syntax,
    msg: MessageData,
) -> Result<Obj, Exception> {
    let opt = lean_types::lean::data::options::Option::<lean_types::Boxed<bool>>::from_obj(opt);
    crate::core::rt::log::log_lint_if(m, &opt, &stx, msg)?;
    Ok(Obj::boxed(0))
}

/// `logWarningAt ref msg`.
pub fn log_warning_at(
    m: &mut CommandM<'_>,
    r#ref: Syntax,
    msg: MessageData,
) -> Result<Obj, Exception> {
    crate::core::rt::log::log_warning_at(m, &r#ref, msg)?;
    Ok(Obj::boxed(0))
}
