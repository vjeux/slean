//! Reading `Lean.Options` (`map : NameMap DataValue`) the way `Lean.Option.get` does: the value
//! stored under the option's name when it has the option's type, else the default.

use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::kv_map::{DataValue, DataValueView};
use lean_types::lean::data::options::{Options, OptionsApi};

/// The value stored under `name` (a `Std.TreeMap` lookup in `Name.quickCmp` order).
pub(crate) fn option_value(opts: &Options, name: &Name) -> Option<DataValue> {
    let mut t: &Obj = opts.map();
    loop {
        let c = t.ctor().filter(|c| c.tag() == 0)?;
        match lean_containers::name::quick_cmp(name, Name::cast_ref(c.field(1))) {
            std::cmp::Ordering::Less => t = c.field(3),
            std::cmp::Ordering::Greater => t = c.field(4),
            std::cmp::Ordering::Equal => return Some(DataValue::cast_ref(c.field(2)).clone()),
        }
    }
}

/// `opt.get opts` for a natural number option.
pub(crate) fn get_nat_option(opts: &Options, name: &Name, default: u64) -> Nat {
    match option_value(opts, name).as_ref().map(|v| v.view()) {
        Some(DataValueView::OfNat { v }) => v.clone(),
        _ => Nat::from_u64(default),
    }
}

/// `opt.get opts` for a Boolean option.
pub(crate) fn get_bool_option(opts: &Options, name: &Name, default: bool) -> bool {
    match option_value(opts, name).as_ref().map(|v| v.view()) {
        Some(DataValueView::OfBool { v }) => v,
        _ => default,
    }
}

/// A name from its components, built once per thread (`slean_core::rt::names::name`): the
/// elaborator's constant names (syntax kinds, trace classes, declarations) are Lean's closed terms.
pub(crate) fn name_of(parts: &[&str]) -> Name {
    slean_core::rt::names::name(parts)
}
