//! Lean/Util/LeanOptions.lean: option values as given on the command line or in Lake
//! configurations (`LeanOptionValue`, `LeanOption`, `LeanOptions`) and their conversions to and
//! from `Options`.

use crate::data::data::options::{empty as options_empty, insert as options_insert};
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
use slean_rt::containers::TreeMapExt;
use slean_rt::containers::name::quick_cmp;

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
#[lean_obj::lean_export("Lean.LeanOptionValue.ofDataValue?")]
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
#[lean_obj::lean_export("Lean.LeanOptionValue.toDataValue")]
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
#[lean_obj::lean_export("Lean.LeanOptionValue.asCliFlagValue", boxed)]
pub fn as_cli_flag_value(v: &LeanOptionValue) -> LString {
    let v = v.clone();
    LString::new(&cli_flag_value(&v))
}
/// `LeanOption.asCliArg o`: `-D<name>=<value>`.
#[lean_obj::lean_export("Lean.LeanOption.asCliArg")]
pub fn as_cli_arg(o: LeanOption) -> LString {
    let name =
        slean_init::core_data::init::data::to_string::name::name_to_string(o.name().clone(), true);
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
#[lean_obj::lean_export("Lean.LeanOptions.ofArray", boxed)]
pub fn of_array(opts: &LArray<LeanOption>) -> LeanOptions {
    LeanOptions::mk(insert_all(Values::empty(), opts).into_obj())
}
/// `LeanOptions.append self new`: `new`'s values win.
#[lean_obj::lean_export("Lean.LeanOptions.append")]
pub fn append(this: LeanOptions, new: LeanOptions) -> LeanOptions {
    let m = values(&new).foldl(values(&this).clone(), |m, k, v| {
        m.insert(quick_cmp, k.clone(), v.clone())
    });
    LeanOptions::mk(m.into_obj())
}
/// `LeanOptions.appendArray self new`.
#[lean_obj::lean_export("Lean.LeanOptions.appendArray", boxed)]
pub fn append_array(this: LeanOptions, new: &LArray<LeanOption>) -> LeanOptions {
    LeanOptions::mk(insert_all(values(&this).clone(), new).into_obj())
}
/// `LeanOptions.toOptions o`: the values inserted in name order.
#[lean_obj::lean_export("Lean.LeanOptions.toOptions")]
pub fn to_options(o: LeanOptions) -> Options {
    values(&o).foldl(options_empty(), |opts, k, v| {
        options_insert(opts, k.clone(), to_data_value_u(v))
    })
}
/// `LeanOptions.fromOptions? o`: `none` if a value is not a string, Boolean or natural number.
#[lean_obj::lean_export("Lean.LeanOptions.fromOptions?")]
pub fn from_options_q(o: Options) -> LOption<LeanOptions> {
    let map = TreeMap::<Name, DataValue>::cast_ref(o.map());
    let r = map.foldl(Some(Values::empty()), |acc, k, v| {
        let acc = acc?;
        Some(acc.insert(quick_cmp, k.clone(), of_data_value(v)?))
    });
    LOption::from_option(r.map(|m| LeanOptions::mk(m.into_obj())))
}

/// The compiled lambdas behind the instances FR46 generates as closed constants (paps of these),
/// LeanOptions.lean's `Coe`, `FromJson` and `ToJson` instances. Their glue passes objects (and the
/// Boolean as a byte), as the compiled lambdas take them.
pub mod instance_lambdas {
    use super::*;
    use lean_obj::Obj;
    use lean_types::init::prelude::Except;
    use lean_types::lean::data::json::basic::{Json, JsonView};

    /// `Coe Bool LeanOptionValue`: `.ofBool`.
    #[lean_obj::lean_export("Lean.instCoeBoolLeanOptionValue._lam_0", boxed)]
    pub fn coe_bool(b: u8) -> Obj {
        LeanOptionValue::of_bool(b != 0).into_obj()
    }
    /// `Coe Nat LeanOptionValue`: `.ofNat`.
    #[lean_obj::lean_export("Lean.instCoeNatLeanOptionValue._lam_0")]
    pub fn coe_nat(n: Obj) -> Obj {
        LeanOptionValue::of_nat(lean_obj::Nat::from_obj(n)).into_obj()
    }
    /// `Coe String LeanOptionValue`: `.ofString`.
    #[lean_obj::lean_export("Lean.instCoeStringLeanOptionValue._lam_0")]
    pub fn coe_string(s: Obj) -> Obj {
        LeanOptionValue::of_string(LString::from_obj(s)).into_obj()
    }

    /// `FromJson LeanOptionValue`: a string, a Boolean, or a number that is a natural (mantissa
    /// not negative, exponent 0); anything else is `"invalid LeanOptionValue type"`.
    #[lean_obj::lean_export("Lean.instFromJsonLeanOptionValue._lam_0")]
    pub fn from_json_value(j: Obj) -> Obj {
        let j = Json::from_obj(j);
        let v = match j.view() {
            JsonView::Str { s } => Some(LeanOptionValue::of_string(s.clone())),
            JsonView::Bool { b } => Some(LeanOptionValue::of_bool(b)),
            JsonView::Num { n } => {
                if *n.mantissa() < lean_obj::Int::from_i64(0)
                    || *n.exponent() != lean_obj::Nat::small(0)
                {
                    None
                } else {
                    Some(LeanOptionValue::of_nat(n.mantissa().nat_abs()))
                }
            }
            _ => None,
        };
        match v {
            Some(v) => Except::<LString, LeanOptionValue>::ok(v).into_obj(),
            None => Except::<LString, LeanOptionValue>::error(LString::new(
                "invalid LeanOptionValue type",
            ))
            .into_obj(),
        }
    }

    /// `ToJson LeanOptionValue`: the string, the Boolean, or the natural as a number
    /// (`JsonNumber.fromNat`).
    #[lean_obj::lean_export("Lean.instToJsonLeanOptionValue._lam_0")]
    pub fn to_json_value(v: Obj) -> Obj {
        let v = LeanOptionValue::from_obj(v);
        match v.view() {
            LeanOptionValueView::OfString { s } => Json::str(s.clone()),
            LeanOptionValueView::OfBool { b } => Json::bool(b),
            LeanOptionValueView::OfNat { n } => {
                Json::num(crate::data::data::json::from_nat(n.clone()))
            }
        }
        .into_obj()
    }

    /// `FromJson LeanOptions`: `LeanOptions.mk <$> fromJson? j` at the captured
    /// `FromJson LeanOptionValue` (`NameMap.fromJson?`). `LeanOptions` is a one-field structure.
    #[lean_obj::lean_export("Lean.instFromJsonLeanOptions._lam_0")]
    pub fn from_json_options(inst: Obj, j: Obj) -> Obj {
        crate::data::data::json_from_to::name_map_from_json_q(
            Value::from_obj(inst),
            Json::from_obj(j),
        )
        .into_obj()
    }

    /// `ToJson LeanOptions`: `toJson options.values` (`NameMap.toJson` at the captured
    /// `ToJson LeanOptionValue`).
    #[lean_obj::lean_export("Lean.instToJsonLeanOptions._lam_0")]
    pub fn to_json_options(inst: Obj, o: Obj) -> Obj {
        crate::data::data::json_from_to::name_map_to_json(Value::from_obj(inst), o).into_obj()
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_instcoeboolleanoptionvalue_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instCoeBoolLeanOptionValue___lam__0___boxed" / 1;
        pap fn p_l_lean_instcoenatleanoptionvalue_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instCoeNatLeanOptionValue___lam__0" / 1;
        pap fn p_l_lean_instcoestringleanoptionvalue_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instCoeStringLeanOptionValue___lam__0" / 1;
        pap fn p_l_lean_instfromjsonleanoptions_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_instFromJsonLeanOptions___lam__0" / 2;
        pap fn p_l_lean_instfromjsonleanoptionvalue_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instFromJsonLeanOptionValue___lam__0" / 1;
        pap fn p_l_lean_insttojsonleanoptions_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_instToJsonLeanOptions___lam__0" / 2;
        pap fn p_l_lean_insttojsonleanoptionvalue_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instToJsonLeanOptionValue___lam__0" / 1;
        pap fn p_l_lean_leanoptions_append_0() -> lean_obj::closure::Closure = "l_Lean_LeanOptions_append" / 2;
        pap fn p_l_lean_leanoptions_appendarray_boxed_0() -> lean_obj::closure::Closure = "l_Lean_LeanOptions_appendArray___boxed" / 2;
        pap fn p_l_lean_leanoptionvalue_ofdatavalue_x3f_0() -> lean_obj::closure::Closure = "l_Lean_LeanOptionValue_ofDataValue_x3f" / 1;
        pap fn p_l_lean_leanoptionvalue_todatavalue_0() -> lean_obj::closure::Closure = "l_Lean_LeanOptionValue_toDataValue" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instAppendLeanOptions", module = "Lean.Util.LeanOptions")] pub c_l_lean_instappendleanoptions "Lean.instAppendLeanOptions" = { obj(p_l_lean_leanoptions_append_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instCoeBoolLeanOptionValue", module = "Lean.Util.LeanOptions")] pub c_l_lean_instcoeboolleanoptionvalue "Lean.instCoeBoolLeanOptionValue" = { obj(p_l_lean_instcoeboolleanoptionvalue_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instCoeNatLeanOptionValue", module = "Lean.Util.LeanOptions")] pub c_l_lean_instcoenatleanoptionvalue "Lean.instCoeNatLeanOptionValue" = { obj(p_l_lean_instcoenatleanoptionvalue_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instCoeStringLeanOptionValue", module = "Lean.Util.LeanOptions")] pub c_l_lean_instcoestringleanoptionvalue "Lean.instCoeStringLeanOptionValue" = { obj(p_l_lean_instcoestringleanoptionvalue_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instEmptyCollectionLeanOptions", module = "Lean.Util.LeanOptions")] pub c_l_lean_instemptycollectionleanoptions "Lean.instEmptyCollectionLeanOptions" = { boxed(1) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instFromJsonLeanOptions", module = "Lean.Util.LeanOptions")] pub c_l_lean_instfromjsonleanoptions "Lean.instFromJsonLeanOptions" = {
        let v722_x_1 = c_l_lean_instfromjsonleanoptionvalue_closed_0();
        obj(p_l_lean_instfromjsonleanoptions_lam_0_1(v722_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instFromJsonLeanOptionValue", module = "Lean.Util.LeanOptions")] pub c_l_lean_instfromjsonleanoptionvalue "Lean.instFromJsonLeanOptionValue" = { c_l_lean_instfromjsonleanoptionvalue_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_instfromjsonleanoptionvalue_closed_0 "Lean.instFromJsonLeanOptionValue._closed_0" = { obj(p_l_lean_instfromjsonleanoptionvalue_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instHAppendLeanOptionsArrayLeanOption", module = "Lean.Util.LeanOptions")] pub c_l_lean_insthappendleanoptionsarrayleanoption "Lean.instHAppendLeanOptionsArrayLeanOption" = { obj(p_l_lean_leanoptions_appendarray_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instToJsonLeanOptions", module = "Lean.Util.LeanOptions")] pub c_l_lean_insttojsonleanoptions "Lean.instToJsonLeanOptions" = {
        let v780_x_1 = c_l_lean_insttojsonleanoptionvalue_closed_0();
        obj(p_l_lean_insttojsonleanoptions_lam_0_1(v780_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instToJsonLeanOptionValue", module = "Lean.Util.LeanOptions")] pub c_l_lean_insttojsonleanoptionvalue "Lean.instToJsonLeanOptionValue" = { c_l_lean_insttojsonleanoptionvalue_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_insttojsonleanoptionvalue_closed_0 "Lean.instToJsonLeanOptionValue._closed_0" = { obj(p_l_lean_insttojsonleanoptionvalue_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instValueLeanOptionValue", module = "Lean.Util.LeanOptions")] pub c_l_lean_instvalueleanoptionvalue "Lean.instValueLeanOptionValue" = {
        let v785_x_1 = obj(p_l_lean_leanoptionvalue_ofdatavalue_x3f_0());
        let v785_x_2 = obj(p_l_lean_leanoptionvalue_todatavalue_0());
        ctor(0, [v785_x_2.clone(), v785_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "lean_options/derived.rs"]
pub mod derived;
