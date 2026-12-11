//! Lean/Util/LeanOptions.lean: option values as given on the command line or in Lake
//! configurations (`LeanOptionValue`, `LeanOption`, `LeanOptions`) and their conversions to and
//! from `Options`.

use crate::data::options::{empty as options_empty, insert as options_insert};
use lean_containers::TreeMapExt;
use lean_containers::name::quick_cmp;
use lean_obj::{LArray, LString, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, DataValueView};
use lean_types::lean::data::options::{Options, OptionsApi};
use lean_types::lean::util::lean_options::{
    LeanOption, LeanOptionApi, LeanOptionValue, LeanOptionValueApi, LeanOptionValueView,
    LeanOptions, LeanOptionsApi,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;
type Values = TreeMap<Name, LeanOptionValue>;

fn of_data_value(v: &DataValue) -> Option<LeanOptionValue> {
    match v.view() {
        DataValueView::OfString { v } => Some(LeanOptionValue::of_string(v.clone())),
        DataValueView::OfBool { v } => Some(LeanOptionValue::of_bool(v)),
        DataValueView::OfNat { v } => Some(LeanOptionValue::of_nat(v.clone())),
        _ => None,
    }
}
/// `LeanOptionValue.ofDataValue? v`.
pub fn of_data_value_q(v: DataValue) -> LOption<LeanOptionValue> {
    LOption::from_option(of_data_value(&v))
}
fn to_data_value_u(v: &LeanOptionValue) -> DataValue {
    match v.view() {
        LeanOptionValueView::OfString { s } => DataValue::of_string(s.clone()),
        LeanOptionValueView::OfBool { b } => DataValue::of_bool(b),
        LeanOptionValueView::OfNat { n } => DataValue::of_nat(n.clone()),
        _ => unreachable!("LeanOptionValue has three constructors"),
    }
}
/// `LeanOptionValue.toDataValue v`.
pub fn to_data_value(v: LeanOptionValue) -> DataValue {
    to_data_value_u(&v)
}
fn cli_flag_value(v: &LeanOptionValue) -> String {
    match v.view() {
        LeanOptionValueView::OfString { s } => format!("\"{}\"", s.as_str()),
        LeanOptionValueView::OfBool { b } => b.to_string(),
        LeanOptionValueView::OfNat { n } => n.to_string(),
        _ => unreachable!("LeanOptionValue has three constructors"),
    }
}
/// `LeanOptionValue.asCliFlagValue v`.
pub fn as_cli_flag_value(v: LeanOptionValue) -> LString {
    LString::new(&cli_flag_value(&v))
}
/// `LeanOption.asCliArg o`: `-D<name>=<value>`.
pub fn as_cli_arg(o: LeanOption) -> LString {
    let name = lean_calls::init::data::to_string::name::to_string(o.name().clone(), true);
    LString::new(&format!(
        "-D{}={}",
        name.as_str(),
        cli_flag_value(o.value())
    ))
}
fn values(o: &LeanOptions) -> &Values {
    Values::cast_ref(o.values())
}
fn insert_all(values: Values, opts: &LArray<LeanOption>) -> Values {
    opts.iter().fold(values, |m, o| {
        m.insert(quick_cmp, o.name().clone(), o.value().clone())
    })
}
/// `LeanOptions.ofArray opts`.
pub fn of_array(opts: &LArray<LeanOption>) -> LeanOptions {
    LeanOptions::mk(insert_all(Values::empty(), opts).into_obj())
}
/// `LeanOptions.append self new`: `new`'s values win.
pub fn append(this: LeanOptions, new: LeanOptions) -> LeanOptions {
    let m = values(&new).foldl(values(&this).clone(), |m, k, v| {
        m.insert(quick_cmp, k.clone(), v.clone())
    });
    LeanOptions::mk(m.into_obj())
}
/// `LeanOptions.appendArray self new`.
pub fn append_array(this: LeanOptions, new: &LArray<LeanOption>) -> LeanOptions {
    LeanOptions::mk(insert_all(values(&this).clone(), new).into_obj())
}
/// `LeanOptions.toOptions o`: the values inserted in name order.
pub fn to_options(o: LeanOptions) -> Options {
    values(&o).foldl(options_empty(), |opts, k, v| {
        options_insert(opts, k.clone(), to_data_value_u(v))
    })
}
/// `LeanOptions.fromOptions? o`: `none` if a value is not a string, Boolean or natural number.
pub fn from_options_q(o: Options) -> LOption<LeanOptions> {
    let map = TreeMap::<Name, DataValue>::cast_ref(o.map());
    let r = map.foldl(Some(Values::empty()), |acc, k, v| {
        let acc = acc?;
        Some(acc.insert(quick_cmp, k.clone(), of_data_value(v)?))
    });
    LOption::from_option(r.map(|m| LeanOptions::mk(m.into_obj())))
}
