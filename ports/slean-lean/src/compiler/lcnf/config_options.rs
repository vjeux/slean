//! Port of `Lean.Compiler.LCNF.ConfigOptions` (`src/Lean/Compiler/LCNF/ConfigOptions.lean`,
//! Copyright Lean FRO, Apache 2.0) on lean-obj's safe API: the code generator's options.

use lean_obj::Nat;
use lean_types::lean::compiler::lcnf::config_options::ConfigOptions;
use lean_types::lean::data::options::Options;

fn opt_nat(opts: &Options, parts: &[&str], default: usize) -> Nat {
    let n = crate::core::rt::names::name(parts);
    Nat::small(crate::core::rt::options::get_nat(opts, &n, default))
}

fn opt_bool(opts: &Options, parts: &[&str], default: bool) -> bool {
    let n = crate::core::rt::names::name(parts);
    crate::core::rt::options::get_bool(opts, &n, default)
}

/// `toConfigOptions opts`.
pub fn to_config_options(opts: &Options) -> ConfigOptions {
    use lean_types::lean::compiler::lcnf::config_options::ConfigOptionsApi as _;
    ConfigOptions::mk(
        opt_nat(opts, &["compiler", "small"], 1),
        opt_nat(opts, &["compiler", "maxRecInline"], 1),
        opt_nat(opts, &["compiler", "maxRecInlineIfReduce"], 16),
        opt_bool(opts, &["compiler", "checkTypes"], false),
        opt_bool(opts, &["compiler", "extract_closed"], true),
        opt_nat(opts, &["compiler", "maxRecSpecialize"], 64),
        opt_bool(opts, &["compiler", "reuse"], true),
    )
}

/// Port entries of `Lean.Compiler.LCNF.ConfigOptions`.
pub mod entries {
    use super::*;

    /// `toConfigOptions`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.toConfigOptions", boxed)]
    pub fn to_config_options(opts: &Options) -> ConfigOptions {
        super::to_config_options(opts)
    }
}
