//! Port of Lean v4.36.0's `src/Lean/Linter/Init.lean` (Copyright Lars König, Apache 2.0) on
//! lean-obj's safe API: reading linter options (`getLinterAll`, `getLinterValue`,
//! `isLinterEnabledByOptions`, `LinterOptions.getSet`), which every linter runs on every command.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::data::options::Options;
use lean_types::lean::linter::init::{LinterOptions, LinterOptionsApi};
use lean_types::prelude::*;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `o.get? n` at `Bool`: the option's value when it is set to a Boolean.
pub fn get_bool_q(o: &Options, n: &Name) -> Option<bool> {
    match lean_calls::lean::data::options::find_q(o, n).get() {
        Some(v) => match v.view() {
            DataValueView::OfBool { v } => Some(v),
            _ => None,
        },
        None => None,
    }
}

/// `o.get n defValue` at `Bool`.
pub fn get_bool(o: &Options, n: &Name, def: bool) -> bool {
    match lean_calls::lean::data::options::find_q(o, n).get() {
        Some(v) => match v.view() {
            DataValueView::OfBool { v } => v,
            _ => def,
        },
        None => def,
    }
}

/// `LinterOptions.getSet o opt` by the option's name: the linter sets the option belongs to.
pub fn get_set(o: &LinterOptions, opt_name: &Name) -> Vec<Name> {
    let found: lean_types::Option<LArray<Name>> =
        lean_calls::lean::data::name_map::basic::find_q(o.linter_sets(), opt_name);
    match found.get() {
        Some(a) => a.iter().cloned().collect(),
        None => Vec::new(),
    }
}

/// `getLinterAll o defValue`.
pub fn get_linter_all(o: &LinterOptions, def: bool) -> bool {
    get_bool(o.to_options(), &name(&["linter", "all"]), def)
}

fn any_set_on(o: &LinterOptions, sets: &[Name]) -> bool {
    sets.iter()
        .any(|n| get_bool_q(o.to_options(), n) == Some(true))
}

/// `getLinterValue opt o`: the option, else `linter.all`, else whether a set enabling it is on,
/// else its default.
pub fn get_linter_value(opt_name: &Name, def_value: bool, o: &LinterOptions) -> bool {
    let all_default = any_set_on(o, &get_set(o, opt_name)) || def_value;
    get_bool(o.to_options(), opt_name, get_linter_all(o, all_default))
}

/// `isLinterEnabledByOptions name o`.
pub fn is_linter_enabled_by_options(n: &Name, o: &LinterOptions) -> bool {
    let all_default = any_set_on(o, &get_set(o, n));
    get_bool(o.to_options(), n, get_linter_all(o, all_default))
}
