//! Port of `Lean.Compiler.LCNF.ConfigOptions` (`src/Lean/Compiler/LCNF/ConfigOptions.lean`,
//! Copyright Lean FRO, Apache 2.0) on lean-obj's safe API: the code generator's options.

use lean_types::lean::compiler::lcnf::config_options::ConfigOptions;
use lean_types::lean::data::options::Options;

/// `toConfigOptions opts`.
pub fn to_config_options(opts: &Options) -> ConfigOptions {
    use lean_types::lean::compiler::lcnf::config_options::ConfigOptionsApi as _;
    ConfigOptions::mk(
        crate::data::data::options::get(opts, crate::lean_globals::lean::compiler::lcnf::config_options::COMPILER_SMALL.get()),
        crate::data::data::options::get(opts, crate::lean_globals::lean::compiler::lcnf::config_options::COMPILER_MAX_REC_INLINE.get()),
        crate::data::data::options::get(opts, crate::lean_globals::lean::compiler::lcnf::config_options::COMPILER_MAX_REC_INLINE_IF_REDUCE.get()),
        crate::data::data::options::get(opts, crate::lean_globals::lean::compiler::lcnf::config_options::COMPILER_CHECK_TYPES.get()),
        crate::data::data::options::get(opts, crate::lean_globals::lean::compiler::lcnf::config_options::COMPILER_EXTRACT_CLOSED.get()),
        crate::data::data::options::get(opts, crate::lean_globals::lean::compiler::lcnf::config_options::COMPILER_MAX_REC_SPECIALIZE.get()),
        crate::data::data::options::get(opts, crate::lean_globals::lean::compiler::lcnf::config_options::COMPILER_REUSE.get()),
    )
}

/// Port entries of `Lean.Compiler.LCNF.ConfigOptions`.
pub mod entries {
    use super::*;

    /// `toConfigOptions`.
    pub fn to_config_options(opts: &Options) -> ConfigOptions {
        super::to_config_options(opts)
    }
}
