//! Port entries of the linters, with abi-gen's signatures.

#![forbid(unsafe_code)]

use lean_types::init::prelude::Name;
use lean_types::lean::data::options::{Option as LeanOption, OptionApi};
use lean_types::lean::linter::init::LinterOptions;
use lean_types::{Boxed, BoxedApi};

/// `getLinterAll`.
#[lean_obj::lean_export("Lean.Linter.getLinterAll", boxed)]
pub fn get_linter_all(o: &LinterOptions, def: bool) -> bool {
    crate::elab::linter::init::get_linter_all(o, def)
}

/// `getLinterValue`.
#[lean_obj::lean_export("Lean.Linter.getLinterValue", boxed)]
pub fn get_linter_value(opt: &LeanOption<Boxed<bool>>, o: &LinterOptions) -> bool {
    crate::elab::linter::init::get_linter_value(opt.name(), opt.def_value().get(), o)
}

/// `isLinterEnabledByOptions`.
#[lean_obj::lean_export("Lean.Linter.isLinterEnabledByOptions", boxed)]
pub fn is_linter_enabled_by_options(n: &Name, o: &LinterOptions) -> bool {
    crate::elab::linter::init::is_linter_enabled_by_options(n, o)
}
