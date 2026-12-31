//! Lean/Data/Json/Basic.lean: JSON numbers (a mantissa and a decimal exponent) and the accessors
//! of `Json` values (objects are `Std.TreeMap.Raw String Json` by `compare`).

use lean_obj::{Int, LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Except;
use lean_types::lean::data::json::basic::{Json, JsonNumber, JsonView};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_map::raw::basic::Raw;
use lean_types::prelude::*;
use lean_types::{Boxed, List, Prod};
use slean_rt::containers::TreeMapExt;
use std::cmp::Ordering;

type Obj_ = Raw<LString, Json>;
type Map = TreeMap<LString, Json>;

fn nat(n: u64) -> Nat {
    Nat::from_u64(n)
}
fn int(n: i64) -> Int {
    Int::from_i64(n)
}
fn pow10(k: &Nat) -> Nat {
    nat(10).pow(k)
}
/// `String`'s `compare` (by code points, the order of their UTF-8 bytes).
pub(super) fn cmp(a: &LString, b: &LString) -> Ordering {
    a.as_bytes().cmp(b.as_bytes())
}
pub fn map(kvs: &Obj_) -> &Map {
    Map::cast_ref(kvs.as_obj())
}
/// What the object `j` has under `key`, if there is something.
pub fn field(j: &Json, key: &str) -> Option<Json> {
    let v = get_obj_val_d(j.clone(), &LString::new(key));
    (!is_null(&v)).then_some(v)
}
/// The text that `j` is, if it is one.
pub fn as_text(j: &Json) -> Option<&str> {
    match j.view() {
        JsonView::Str { s } => Some(s.as_str()),
        _ => None,
    }
}
/// The entries of the object `j`, by their names.
pub fn entries(j: &Json) -> Vec<(String, Json)> {
    let JsonView::Obj { kv_pairs } = j.view() else {
        return Vec::new();
    };
    map(kv_pairs).foldl(Vec::new(), |mut out, k, v| {
        out.push((k.as_str().to_string(), v.clone()));
        out
    })
}
fn err<T: Value>(msg: &str) -> Except<LString, T> {
    Except::error(LString::new(msg))
}

/// `JsonNumber.fromNat n`.
#[lean_obj::lean_export("Lean.JsonNumber.fromNat")]
pub fn from_nat(n: Nat) -> JsonNumber {
    JsonNumber::mk(n.to_int(), nat(0))
}
/// `JsonNumber.fromInt n`.
#[lean_obj::lean_export("Lean.JsonNumber.fromInt")]
pub fn from_int(n: Int) -> JsonNumber {
    JsonNumber::mk(n, nat(0))
}
/// `JsonNumber.shiftl ⟨m, e⟩ s`: `⟨m * 10^(s - e), e - s⟩`.
#[lean_obj::lean_export("Lean.JsonNumber.shiftl", boxed)]
pub fn shiftl(n: JsonNumber, s: &Nat) -> JsonNumber {
    let (m, e) = (n.mantissa(), n.exponent());
    JsonNumber::mk(m.mul(&pow10(&s.sub(e)).to_int()), e.sub(s))
}
/// `JsonNumber.shiftr ⟨m, e⟩ s`: `⟨m, e + s⟩`.
#[lean_obj::lean_export("Lean.JsonNumber.shiftr", boxed)]
pub fn shiftr(n: JsonNumber, s: &Nat) -> JsonNumber {
    let m = n.mantissa().clone();
    let e = n.exponent().add(s);
    JsonNumber::mk(m, e)
}
/// `countDigits n`: decimal digits of `n` (1 for 0).
#[lean_obj::lean_export("_private.Lean.Data.Json.Basic.0.Lean.JsonNumber.countDigits", lends = [0])]
pub fn count_digits(n: &Nat) -> Nat {
    nat(n.to_string().len() as u64)
}
fn normalize_parts(n: &JsonNumber) -> (Int, Nat, Int) {
    let (m, e) = (n.mantissa(), n.exponent());
    if *m == int(0) {
        return (int(0), nat(0), int(0));
    }
    let sign = if *m > int(0) { int(1) } else { int(-1) };
    let mut m_abs = m.nat_abs();
    let n_digits = count_digits(&m_abs);
    let (ten, zero) = (nat(10), nat(0));
    let mut i = nat(0);
    while i < n_digits {
        if m_abs.modulo(&ten) == zero {
            m_abs = m_abs.div(&ten);
        } else {
            break;
        }
        i = i.add(&nat(1));
    }
    (sign, m_abs, e.to_int().neg().add(&n_digits.to_int()))
}
/// `JsonNumber.normalize n`: `(sign, mantissa without trailing zeros, exponent)`.
#[lean_obj::lean_export("Lean.JsonNumber.normalize")]
pub fn normalize(n: JsonNumber) -> Prod<Int, Prod<Nat, Int>> {
    let (s, m, e) = normalize_parts(&n);
    Prod::new(s, Prod::new(m, e))
}
/// `JsonNumber.lt a b`.
#[lean_obj::lean_export("Lean.JsonNumber.lt", boxed)]
pub fn lt(a: JsonNumber, b: JsonNumber) -> bool {
    let (as_, am, ae) = normalize_parts(&a);
    let (bs, bm, be) = normalize_parts(&b);
    {
        if as_ != bs {
            return as_ < bs;
        }
        if as_ == int(0) {
            return false;
        }
        let ((am, ae), (bm, be)) = if as_ == int(-1) {
            ((bm, be), (am, ae))
        } else {
            ((am, ae), (bm, be))
        };
        if ae < be {
            return true;
        }
        if ae > be {
            return false;
        }
        let (ad, bd) = (count_digits(&am), count_digits(&bm));
        let (am, bm) = if ad < bd {
            (am.mul(&pow10(&bd.sub(&ad))), bm)
        } else {
            (am, bm.mul(&pow10(&ad.sub(&bd))))
        };
        am < bm
    }
}
/// `JsonNumber.toString n`: an integer as is; otherwise a decimal, with an exponent when it would
/// have more than nine zeros after the point. From v4.37 a zero mantissa is `"0"` whatever the
/// exponent (the exponent branch left no digit after the point: `0.e-2`).
#[lean_obj::lean_export("Lean.JsonNumber.toString")]
pub fn to_string(n: JsonNumber) -> LString {
    let (m, e) = (n.mantissa(), n.exponent());
    // The exponent branch below would leave no digit after the point for a zero mantissa.
    if *m == int(0) {
        return LString::new("0");
    }
    if *e == nat(0) {
        return LString::new(&m.to_string());
    }
    let sign = if *m >= int(0) { "" } else { "-" };
    let m = m.nat_abs();
    let exp = int(9).add(&count_digits(&m).to_int()).sub(&e.to_int());
    let exp = if exp < int(0) { exp } else { int(0) };
    let e2 = pow10(&e.sub(&exp.nat_abs()));
    let left = m.div(&e2).to_string();
    let rem = m.modulo(&e2);
    if rem == nat(0) && exp == int(0) {
        return LString::new(&format!("{sign}{left}"));
    }
    let r = e2.add(&rem).to_string();
    let right = r[1..].trim_end_matches('0');
    let exp = if exp == int(0) {
        String::new()
    } else {
        format!("e{exp}")
    };
    LString::new(&format!("{sign}{left}.{right}{exp}"))
}

/// `strLt a b`.
#[lean_obj::lean_export("Lean.strLt", boxed)]
pub fn str_lt(a: &LString, b: &LString) -> bool {
    a.as_str() < b.as_str()
}
/// `Json.isNull j`.
#[lean_obj::lean_export("Lean.Json.isNull", boxed)]
pub fn is_null(j: &Json) -> bool {
    matches!(j.view(), JsonView::Null)
}
/// `Json.getObj? j`.
#[lean_obj::lean_export("Lean.Json.getObj?")]
pub fn get_obj_q(j: Json) -> Except<LString, Obj_> {
    match j.view() {
        JsonView::Obj { kv_pairs } => Except::ok(kv_pairs.clone()),
        _ => err("object expected"),
    }
}
/// `Json.getArr? j`.
#[lean_obj::lean_export("Lean.Json.getArr?")]
pub fn get_arr_q(j: Json) -> Except<LString, LArray<Json>> {
    match j.view() {
        JsonView::Arr { elems } => Except::ok(elems.clone()),
        _ => err("array expected"),
    }
}
/// `Json.getStr? j`.
#[lean_obj::lean_export("Lean.Json.getStr?")]
pub fn get_str_q(j: Json) -> Except<LString, LString> {
    match j.view() {
        JsonView::Str { s } => Except::ok(s.clone()),
        _ => err("String expected"),
    }
}
/// `Json.getNat? j`: a number `⟨n, 0⟩` with `n ≥ 0`.
#[lean_obj::lean_export("Lean.Json.getNat?")]
pub fn get_nat_q(j: Json) -> Except<LString, Nat> {
    match j.view() {
        JsonView::Num { n } if *n.exponent() == nat(0) && *n.mantissa() >= int(0) => {
            Except::ok(n.mantissa().nat_abs())
        }
        _ => err("Natural number expected"),
    }
}
/// `Json.getInt? j`: a number `⟨i, 0⟩`.
#[lean_obj::lean_export("Lean.Json.getInt?")]
pub fn get_int_q(j: Json) -> Except<LString, Int> {
    match j.view() {
        JsonView::Num { n } if *n.exponent() == nat(0) => Except::ok(n.mantissa().clone()),
        _ => err("Integer expected"),
    }
}
/// `Json.getBool? j`.
#[lean_obj::lean_export("Lean.Json.getBool?", boxed)]
pub fn get_bool_q(j: &Json) -> Except<LString, Boxed<bool>> {
    match j.view() {
        JsonView::Bool { b } => Except::ok(Boxed::new(b)),
        _ => err("Bool expected"),
    }
}
/// `Json.getNum? j`.
#[lean_obj::lean_export("Lean.Json.getNum?")]
pub fn get_num_q(j: Json) -> Except<LString, JsonNumber> {
    match j.view() {
        JsonView::Num { n } => Except::ok(n.clone()),
        _ => err("number expected"),
    }
}
/// `Json.getObjVal? j k`.
#[lean_obj::lean_export("Lean.Json.getObjVal?", boxed)]
pub fn get_obj_val_q(j: Json, k: &LString) -> Except<LString, Json> {
    match j.view() {
        JsonView::Obj { kv_pairs } => match map(kv_pairs).get(cmp, k) {
            Some(v) => Except::ok(v.clone()),
            None => err(&format!("property not found: {}", k.as_str())),
        },
        _ => err("object expected"),
    }
}
/// `Json.getArrVal? j i`.
#[lean_obj::lean_export("Lean.Json.getArrVal?")]
pub fn get_arr_val_q(j: Json, i: Nat) -> Except<LString, Json> {
    match j.view() {
        JsonView::Arr { elems } => match i.to_u64().and_then(|i| elems.get(i as usize)) {
            Some(v) => Except::ok(v.clone()),
            None => err(&format!("index out of bounds: {i}")),
        },
        _ => err("array expected"),
    }
}
/// `Json.getObjValD j k`: the value, else `null`.
#[lean_obj::lean_export("Lean.Json.getObjValD", boxed)]
pub fn get_obj_val_d(j: Json, k: &LString) -> Json {
    match j.view() {
        JsonView::Obj { kv_pairs } => map(kv_pairs)
            .get(cmp, k)
            .cloned()
            .unwrap_or_else(Json::null),
        _ => Json::null(),
    }
}
/// The object `j` with other fields: `f` gets the ones that it has as the only holder, where nobody else holds `j`.
fn with_fields(j: Json, f: impl FnOnce(Map) -> Map) -> Json {
    crate::core::rt::fields::modify_field(
        j,
        0,
        |j| j.as_obj().ctor().expect("an object").field(0),
        |m| f(Map::from_obj(m)).into_obj(),
    )
}
/// `Json.setObjVal! j k v`; not an object is the source's `panic!` (its literal message, `{j}`
/// included: `panic!` does not interpolate) returning `default` (`null`).
#[lean_obj::lean_export("Lean.Json.setObjVal!")]
pub fn set_obj_val_bang(j: Json, k: LString, v: Json) -> Json {
    match j.view() {
        // (in place where nobody else holds the object)
        JsonView::Obj { .. } => with_fields(j, |m| m.insert(cmp, k, v)),
        _ => crate::data::panic::panic_with_pos(
            Json::null(),
            "Lean.Data.Json.Basic",
            "Lean.Json.setObjVal!",
            292,
            21,
            "Json.setObjVal!: not an object: {j}",
        ),
    }
}
/// `Json.mergeObj o₁ o₂`: `o₂`'s fields inserted into `o₁`, else `o₂`.
#[lean_obj::lean_export("Lean.Json.mergeObj")]
pub fn merge_obj(a: Json, b: Json) -> Json {
    match (a.view(), b.view()) {
        (JsonView::Obj { .. }, JsonView::Obj { kv_pairs }) => with_fields(a, |m| {
            map(kv_pairs).foldl(m, |m, k, v| m.insert(cmp, k.clone(), v.clone()))
        }),
        _ => b,
    }
}
/// `Json.mkObj o`: the fields inserted in order.
#[lean_obj::lean_export("Lean.Json.mkObj", boxed)]
pub fn mk_obj(o: &List<Prod<LString, Json>>) -> Json {
    let m = o.iter().fold(Map::empty(), |m, p| {
        m.insert(cmp, p.fst().clone(), p.snd().clone())
    });
    Json::obj_(Obj_::from_obj(m.into_obj()))
}

// Lean's `Json` of Rust's values.

/// `Json.str s`.
pub fn jstr(s: &str) -> Json {
    Json::str(LString::new(s))
}

/// `Json.num n`.
pub fn jnat(n: Nat) -> Json {
    Json::num(from_nat(n))
}

/// `Json.arr values`.
pub fn jarr(values: Vec<Json>) -> Json {
    Json::arr(LArray::from_vec(values))
}

/// `Json.mkObj fields`.
pub fn jobj(fields: Vec<(&str, Json)>) -> Json {
    let field = |(name, value)| Prod::new(LString::new(name), value);
    mk_obj(&List::from_vec(fields.into_iter().map(field).collect()))
}

/// A `Std.TreeMap String α compare` with `pairs` inserted in order into `∅` (the derived
/// `FromJson` of such a map, Lean/Data/Json/FromToJson/Extra.lean's `TreeMap.fromJson?`): its object.
/// The tree's shape depends on the keys and their order only, so `Json`'s map type builds it.
/// A `NameMap α` with `pairs` inserted in order into `∅` (`Name.quickCmp`): its object (derived
/// JSON's `NameMap.fromJson?`).
pub fn name_map_of_pairs(
    pairs: Vec<(lean_types::init::prelude::Name, lean_obj::Obj)>,
) -> lean_obj::Obj {
    pairs
        .into_iter()
        .fold(
            TreeMap::<lean_types::init::prelude::Name, lean_obj::Obj>::empty(),
            |m, (k, v)| m.insert(slean_rt::containers::name::quick_cmp, k, v),
        )
        .into_obj()
}

pub fn str_map_of_pairs(pairs: Vec<(LString, lean_obj::Obj)>) -> lean_obj::Obj {
    pairs
        .into_iter()
        .fold(TreeMap::<LString, lean_obj::Obj>::empty(), |m, (k, v)| {
            m.insert(cmp, k, v)
        })
        .into_obj()
}

// The rest of Lean/Data/Json/Basic.lean: the instances, floats, `Json`'s `BEq` and `Hashable`.

lean_obj::import! {
    /// `Float.ofScientific m s e`.
    fn float_of_scientific(m: Nat, s: bool, e: Nat) -> f64 = "l_Float_ofScientific";
    /// `Float.toString x`.
    fn float_to_string(x: f64) -> LString = "lean_float_to_string";
    pap fn json_number_from_nat_pap() -> lean_obj::closure::Closure = "l_Lean_JsonNumber_fromNat" / 1;
    pap fn json_number_from_int_pap() -> lean_obj::closure::Closure = "l_Lean_JsonNumber_fromInt" / 1;
    pap fn json_number_to_string_pap() -> lean_obj::closure::Closure = "l_Lean_JsonNumber_toString" / 1;
    pap fn json_number_hash_pap() -> lean_obj::closure::Closure = "l_Lean_instHashableJsonNumber_hash___boxed" / 1;
    pap fn inst_ord_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_JsonNumber_instOrd___lam__0___boxed" / 2;
    pap fn inst_repr_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_JsonNumber_instRepr___lam__0___boxed" / 2;
    pap fn inst_of_scientific_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_JsonNumber_instOfScientific___lam__0___boxed" / 3;
    pap fn inst_neg_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_JsonNumber_instNeg___lam__0" / 1;
    pap fn inst_beq_private_1_pap() -> lean_obj::closure::Closure = "l_Lean_Json_instBEq___private__1___boxed" / 2;
    pap fn inst_hashable_private_1_pap() -> lean_obj::closure::Closure = "l_Lean_Json_instHashable___private__1___boxed" / 1;
    pap fn inst_coe_bool_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Json_instCoeBool___lam__0___boxed" / 1;
    pap fn inst_coe_nat_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Json_instCoeNat___lam__0" / 1;
    pap fn inst_coe_int_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Json_instCoeInt___lam__0" / 1;
    pap fn inst_coe_string_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Json_instCoeString___lam__0" / 1;
    pap fn inst_coe_array_structured_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Json_instCoeArrayStructured___lam__0" / 1;
    pap fn inst_coe_raw_string_structured_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Json_instCoeRawStringStructured___lam__0" / 1;
}

/// An instance compiled as a closed closure: built once.
macro_rules! closed_inst {
    ($(#[$doc:meta])* $name:ident, $pap:ident) => {
        $(#[$doc])*
        pub fn $name() -> Obj {
            static INST: lean_obj::LeanLazy<Obj> =
                lean_obj::LeanLazy::new(|| Value::into_obj($pap()));
            INST.get().clone()
        }
    };
}

/// `countDigits.loop n digits`.
#[lean_obj::lean_export("_private.Lean.Data.Json.Basic.0.Lean.JsonNumber.countDigits.loop")]
pub fn count_digits_loop(n: Nat, digits: Nat) -> Nat {
    let (nine, ten) = (nat(9), nat(10));
    let (mut n, mut digits) = (n, digits);
    while n > nine {
        n = n.div(&ten);
        digits = digits.add(&nat(1));
    }
    digits
}

/// `instDecidableEqJsonNumber.decEq a b` (derived: the mantissas, then the exponents).
pub fn dec_eq_json_number(a: &JsonNumber, b: &JsonNumber) -> bool {
    a.mantissa() == b.mantissa() && a.exponent() == b.exponent()
}
closed_inst!(
    /// `instHashableJsonNumber`: `⟨instHashableJsonNumber.hash⟩`.
    inst_hashable_json_number,
    json_number_hash_pap
);
closed_inst!(
    /// `JsonNumber.instCoeNat`: `⟨JsonNumber.fromNat⟩`.
    #[lean_obj::lean_export("Lean.JsonNumber.instCoeNat", module = "Lean.Data.Json.Basic")]
    inst_coe_nat_json_number,
    json_number_from_nat_pap
);
closed_inst!(
    /// `JsonNumber.instCoeInt`: `⟨JsonNumber.fromInt⟩`.
    #[lean_obj::lean_export("Lean.JsonNumber.instCoeInt", module = "Lean.Data.Json.Basic")]
    inst_coe_int_json_number,
    json_number_from_int_pap
);
/// `JsonNumber.instOfNat n`: `⟨JsonNumber.fromNat n⟩`.
#[lean_obj::lean_export("Lean.JsonNumber.instOfNat")]
pub fn inst_of_nat_json_number(n: Nat) -> JsonNumber {
    from_nat(n)
}
/// `JsonNumber.ltProp` (a proposition's instance: erased).
#[lean_obj::lean_export("Lean.JsonNumber.ltProp", module = "Lean.Data.Json.Basic")]
pub fn lt_prop() -> Obj {
    Obj::boxed(0)
}
/// `JsonNumber.instDecidableLt a b`: `lt a b`.
#[lean_obj::lean_export("Lean.JsonNumber.instDecidableLt", boxed)]
pub fn inst_decidable_lt(a: JsonNumber, b: JsonNumber) -> bool {
    lt(a, b)
}
/// `JsonNumber.instOrd`'s `compare x y`: by `<` both ways (`Ordering` as its tag).
#[lean_obj::lean_export("Lean.JsonNumber.instOrd._lam_0", boxed)]
pub fn inst_ord_lam_0(x: Obj, y: Obj) -> u8 {
    let (x, y) = (JsonNumber::from_obj(x), JsonNumber::from_obj(y));
    if lt(x.clone(), y.clone()) {
        0
    } else if lt(y, x) {
        2
    } else {
        1
    }
}
closed_inst!(
    /// `JsonNumber.instOrd`.
    #[lean_obj::lean_export("Lean.JsonNumber.instOrd", module = "Lean.Data.Json.Basic")]
    inst_ord,
    inst_ord_lam_0_pap
);
closed_inst!(
    /// `JsonNumber.instToString`: `⟨JsonNumber.toString⟩`.
    #[lean_obj::lean_export("Lean.JsonNumber.instToString", module = "Lean.Data.Json.Basic")]
    inst_to_string,
    json_number_to_string_pap
);
/// `JsonNumber.instRepr`'s `reprPrec ⟨m, e⟩ _`: `Format.bracket "⟨" (repr m ++ "," ++ repr e) "⟩"`.
#[lean_obj::lean_export("Lean.JsonNumber.instRepr._lam_0", boxed)]
pub fn inst_repr_lam_0(n: Obj, _prec: &Obj) -> Obj {
    let n = JsonNumber::from_obj(n);
    let m = text(&n.mantissa().to_string());
    let e = text(&n.exponent().to_string());
    bracket("⟨", app(app(m, text(",")), e), "⟩").into_obj()
}
closed_inst!(
    /// `JsonNumber.instRepr`.
    #[lean_obj::lean_export("Lean.JsonNumber.instRepr", module = "Lean.Data.Json.Basic")]
    inst_repr,
    inst_repr_lam_0_pap
);
/// `JsonNumber.instOfScientific`'s `ofScientific mantissa exponentSign decimalExponent`.
#[lean_obj::lean_export("Lean.JsonNumber.instOfScientific._lam_0", boxed)]
pub fn inst_of_scientific_lam_0(mantissa: Obj, exponent_sign: u8, decimal_exponent: Obj) -> Obj {
    of_scientific(
        Nat::from_obj(mantissa),
        exponent_sign != 0,
        Nat::from_obj(decimal_exponent),
    )
    .into_obj()
}
fn of_scientific(mantissa: Nat, exponent_sign: bool, decimal_exponent: Nat) -> JsonNumber {
    if exponent_sign {
        JsonNumber::mk(mantissa.to_int(), decimal_exponent)
    } else {
        JsonNumber::mk(mantissa.mul(&pow10(&decimal_exponent)).to_int(), nat(0))
    }
}
closed_inst!(
    /// `JsonNumber.instOfScientific`.
    #[lean_obj::lean_export("Lean.JsonNumber.instOfScientific", module = "Lean.Data.Json.Basic")]
    inst_of_scientific,
    inst_of_scientific_lam_0_pap
);
/// `JsonNumber.instNeg`'s `neg jn`: `⟨-jn.mantissa, jn.exponent⟩`.
#[lean_obj::lean_export("Lean.JsonNumber.instNeg._lam_0")]
pub fn inst_neg_lam_0(jn: Obj) -> Obj {
    neg(JsonNumber::from_obj(jn)).into_obj()
}
fn neg(jn: JsonNumber) -> JsonNumber {
    JsonNumber::mk(jn.mantissa().neg(), jn.exponent().clone())
}
closed_inst!(
    /// `JsonNumber.instNeg`.
    #[lean_obj::lean_export("Lean.JsonNumber.instNeg", module = "Lean.Data.Json.Basic")]
    inst_neg,
    inst_neg_lam_0_pap
);
/// `JsonNumber.instInhabited`: `⟨0⟩`.
#[lean_obj::lean_export("Lean.JsonNumber.instInhabited", module = "Lean.Data.Json.Basic")]
pub fn inst_inhabited_json_number() -> JsonNumber {
    from_nat(nat(0))
}
/// `JsonNumber.toFloat ⟨m, e⟩`: `(if m ≥ 0 then 1.0 else -1.0) * ofScientific m.natAbs true e`.
#[lean_obj::lean_export("Lean.JsonNumber.toFloat", boxed)]
pub fn to_float(n: JsonNumber) -> f64 {
    let (m, e) = (n.mantissa(), n.exponent());
    let sign = if *m >= int(0) { 1.0 } else { -1.0 };
    sign * float_of_scientific(m.nat_abs(), true, e.clone())
}
/// `fromPositiveFloat! x`: through `x`'s string and `decodeScientificLitVal?`; a string that does
/// not decode panics (the default `0`).
#[lean_obj::lean_export(
    "_private.Lean.Data.Json.Basic.0.Lean.JsonNumber.fromPositiveFloat!",
    boxed
)]
pub fn from_positive_float_bang(x: f64) -> JsonNumber {
    let s = float_to_string(x);
    match slean_init::core_data::init::meta::defs::decode_scientific_lit_val_q(&s)
        .get()
        .cloned()
    {
        Some(p) => {
            let (m, rest) = (p.fst().clone(), p.snd().clone());
            of_scientific(m, rest.fst().get(), rest.snd().clone())
        }
        None => {
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Data.Json.Basic"),
                &LString::new("_private.Lean.Data.Json.Basic.0.Lean.JsonNumber.fromPositiveFloat!"),
                nat(164),
                nat(12),
                &LString::new(&format!("Failed to parse {}", s.as_str())),
            );
            let d = lean_types::init::prelude::Inhabited::mk(inst_inhabited_json_number());
            ::lean_obj::retype(slean_init::core_data::init::prelude::panic(
                ::lean_obj::retype_ref(&d),
                msg,
            ))
        }
    }
}
/// `JsonNumber.fromFloat? x`: `"NaN"`, `"Infinity"` or `"-Infinity"` for the non-finite floats;
/// `0` for both zeros.
#[lean_obj::lean_export("Lean.JsonNumber.fromFloat?", boxed)]
pub fn from_float_q(x: f64) -> lean_types::init::core::Sum<LString, JsonNumber> {
    if x.is_nan() {
        lean_types::init::core::Sum::inl(LString::new("NaN"))
    } else if x.is_infinite() {
        lean_types::init::core::Sum::inl(LString::new(if x > 0.0 {
            "Infinity"
        } else {
            "-Infinity"
        }))
    } else if x == 0.0 {
        lean_types::init::core::Sum::inr(inst_inhabited_json_number())
    } else if x < 0.0 {
        lean_types::init::core::Sum::inr(neg(from_positive_float_bang(-x)))
    } else {
        lean_types::init::core::Sum::inr(from_positive_float_bang(x))
    }
}

/// `Json.beq' a b`: structural, objects by size and each field's value.
#[lean_obj::lean_export("_private.Lean.Data.Json.Basic.0.Lean.Json.beq'", boxed)]
pub fn beq_prime(a: &Json, b: &Json) -> bool {
    match (a.view(), b.view()) {
        (JsonView::Null, JsonView::Null) => true,
        (JsonView::Bool { b: x }, JsonView::Bool { b: y }) => x == y,
        (JsonView::Num { n: x }, JsonView::Num { n: y }) => dec_eq_json_number(x, y),
        (JsonView::Str { s: x }, JsonView::Str { s: y }) => x.as_bytes() == y.as_bytes(),
        (JsonView::Arr { elems: x }, JsonView::Arr { elems: y }) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(x, y)| beq_prime(x, y))
        }
        (JsonView::Obj { kv_pairs: x }, JsonView::Obj { kv_pairs: y }) => {
            let (x, y) = (map(x), map(y));
            let size = |m: &Map| m.foldl(0usize, |n, _, _| n + 1);
            size(x) == size(y)
                && x.foldl(true, |ok, k, fa| {
                    ok && match y.get(cmp, k) {
                        None => false,
                        Some(fb) => beq_prime(fa, fb),
                    }
                })
        }
        _ => false,
    }
}
/// `Json.instBEq`'s `beq`: `beq'`.
#[lean_obj::lean_export("Lean.Json.instBEq._private_1", boxed)]
pub fn inst_beq_private_1(a: &Json, b: &Json) -> bool {
    beq_prime(a, b)
}
closed_inst!(
    /// `Json.instBEq`.
    #[lean_obj::lean_export("Lean.Json.instBEq", module = "Lean.Data.Json.Basic")]
    inst_beq,
    inst_beq_private_1_pap
);
/// `Json.hash' j`.
#[lean_obj::lean_export("_private.Lean.Data.Json.Basic.0.Lean.Json.hash'", boxed)]
pub fn hash_prime(j: &Json) -> u64 {
    use lean_types::derive::Hashable;
    let mix = slean_base::hash::mix_hash;
    match j.view() {
        JsonView::Null => 11,
        JsonView::Bool { b } => mix(13, b.hash()),
        JsonView::Num { n } => mix(17, n.hash()),
        JsonView::Str { s } => mix(19, s.hash()),
        JsonView::Arr { elems } => mix(23, elems.iter().fold(7, |r, a| mix(r, hash_prime(a)))),
        JsonView::Obj { kv_pairs } => mix(
            29,
            map(kv_pairs).foldl(7u64, |r, k, v| mix(r, mix(k.hash(), hash_prime(v)))),
        ),
        _ => unreachable!("Json has six constructors"),
    }
}
/// `Json.instHashable`'s `hash`: `hash'`.
#[lean_obj::lean_export("Lean.Json.instHashable._private_1", boxed)]
pub fn inst_hashable_private_1(j: &Json) -> u64 {
    hash_prime(j)
}
closed_inst!(
    /// `Json.instHashable`.
    #[lean_obj::lean_export("Lean.Json.instHashable", module = "Lean.Data.Json.Basic")]
    inst_hashable,
    inst_hashable_private_1_pap
);
/// `Json.instCoeNat`'s `fun n => Json.num n`.
#[lean_obj::lean_export("Lean.Json.instCoeNat._lam_0")]
pub fn inst_coe_nat_lam_0(n: Obj) -> Obj {
    Json::num(from_nat(Nat::from_obj(n))).into_obj()
}
/// `Json.instCoeInt`'s `fun n => Json.num n`.
#[lean_obj::lean_export("Lean.Json.instCoeInt._lam_0")]
pub fn inst_coe_int_lam_0(n: Obj) -> Obj {
    Json::num(from_int(Int::from_obj(n))).into_obj()
}
/// `Json.instCoeString`'s `Json.str`.
#[lean_obj::lean_export("Lean.Json.instCoeString._lam_0")]
pub fn inst_coe_string_lam_0(s: Obj) -> Obj {
    Json::str(LString::from_obj(s)).into_obj()
}
/// `Json.instCoeBool`'s `Json.bool`.
#[lean_obj::lean_export("Lean.Json.instCoeBool._lam_0", boxed)]
pub fn inst_coe_bool_lam_0(b: u8) -> Obj {
    Json::bool(b != 0).into_obj()
}
closed_inst!(
    /// `Json.instCoeNat`.
    #[lean_obj::lean_export("Lean.Json.instCoeNat", module = "Lean.Data.Json.Basic")]
    inst_coe_nat,
    inst_coe_nat_lam_0_pap
);
closed_inst!(
    /// `Json.instCoeInt`.
    #[lean_obj::lean_export("Lean.Json.instCoeInt", module = "Lean.Data.Json.Basic")]
    inst_coe_int,
    inst_coe_int_lam_0_pap
);
closed_inst!(
    /// `Json.instCoeString`.
    #[lean_obj::lean_export("Lean.Json.instCoeString", module = "Lean.Data.Json.Basic")]
    inst_coe_string,
    inst_coe_string_lam_0_pap
);
closed_inst!(
    /// `Json.instCoeBool`.
    #[lean_obj::lean_export("Lean.Json.instCoeBool", module = "Lean.Data.Json.Basic")]
    inst_coe_bool,
    inst_coe_bool_lam_0_pap
);
/// `Json.instOfNat n`: `⟨Json.num n⟩`.
#[lean_obj::lean_export("Lean.Json.instOfNat")]
pub fn inst_of_nat(n: Nat) -> Json {
    Json::num(from_nat(n))
}
/// `Json.instCoeArrayStructured`'s `Structured.arr`.
#[lean_obj::lean_export("Lean.Json.instCoeArrayStructured._lam_0")]
pub fn inst_coe_array_structured_lam_0(a: Obj) -> Obj {
    lean_types::lean::data::json::basic::Structured::arr(LArray::from_obj(a)).into_obj()
}
/// `Json.instCoeRawStringStructured`'s `Structured.obj`.
#[lean_obj::lean_export("Lean.Json.instCoeRawStringStructured._lam_0")]
pub fn inst_coe_raw_string_structured_lam_0(o: Obj) -> Obj {
    lean_types::lean::data::json::basic::Structured::obj_(Obj_::from_obj(o)).into_obj()
}
closed_inst!(
    /// `Json.instCoeArrayStructured`.
    #[lean_obj::lean_export("Lean.Json.instCoeArrayStructured", module = "Lean.Data.Json.Basic")]
    inst_coe_array_structured,
    inst_coe_array_structured_lam_0_pap
);
closed_inst!(
    /// `Json.instCoeRawStringStructured`.
    #[lean_obj::lean_export(
        "Lean.Json.instCoeRawStringStructured",
        module = "Lean.Data.Json.Basic"
    )]
    inst_coe_raw_string_structured,
    inst_coe_raw_string_structured_lam_0_pap
);

// Lean/Data/Json/Printer.lean.

/// `Json.escape s acc`. (Lean v4.37: a string without a byte that needs it is put behind `acc` as it is, also one whose bytes are no UTF-8, spec 010 FR84; of any other one its characters are.)
#[lean_obj::lean_export("Lean.Json.escape")]
pub fn escape(s: LString, acc: LString) -> LString {
    if !s.is_text() && !need_escape(&s) {
        return acc.append_string(&s);
    }
    let mut piece = String::with_capacity(s.as_bytes().len() + 8);
    slean_base::json::escape(&slean_rt::string::read(&s), &mut piece);
    acc.append(&piece)
}
/// `Json.renderString s acc`: `acc`, then `s` quoted and escaped.
#[lean_obj::lean_export("Lean.Json.renderString")]
pub fn render_string(s: LString, acc: LString) -> LString {
    if !s.is_text() {
        return escape(s, acc.append("\"")).append("\"");
    }
    let mut piece = String::with_capacity(s.as_bytes().len() + 10);
    slean_base::json::string(s.as_str(), &mut piece);
    acc.append(&piece)
}
/// `Json.compress j`: compact JSON, objects' fields in key order (an explicit stack, as Lean's
/// work queue, so deep values do not recurse).
#[lean_obj::lean_export("Lean.Json.compress")]
pub fn compress(j: Json) -> LString {
    enum Item {
        Json(Json),
        Str(&'static str),
        Key(LString),
    }
    let mut out = String::new();
    let mut stack = vec![Item::Json(j.clone())];
    // (one that's no text is written by its bytes and its own length, spec 010 FR84: by Lean's steps)
    let by_bytes = || {
        let kinds = vec![lean_types::Boxed::new(CompressWorkItemKind::Json)];
        let (kinds, values) = (LArray::from_vec(kinds), LArray::from_vec(vec![j.clone()]));
        let q = CompressWorkItemQueue::mk(kinds, values, LArray::new());
        compress_go(LString::new(""), q)
    };
    while let Some(item) = stack.pop() {
        match item {
            Item::Str(s) => out.push_str(s),
            Item::Key(k) => {
                if !k.is_text() {
                    return by_bytes();
                }
                slean_base::json::string(k.as_str(), &mut out);
                out.push(':');
            }
            Item::Json(j) => match j.view() {
                JsonView::Null => out.push_str("null"),
                JsonView::Bool { b } => out.push_str(if b { "true" } else { "false" }),
                JsonView::Num { n } => out.push_str(to_string(n.clone()).as_str()),
                JsonView::Str { s } if !s.is_text() => return by_bytes(),
                JsonView::Str { s } => slean_base::json::string(s.as_str(), &mut out),
                JsonView::Arr { elems } => {
                    out.push('[');
                    stack.push(Item::Str("]"));
                    let elems: Vec<Json> = elems.iter().cloned().collect();
                    let n = elems.len();
                    for (i, e) in elems.into_iter().enumerate().rev() {
                        if i + 1 < n {
                            stack.push(Item::Str(","));
                        }
                        stack.push(Item::Json(e));
                    }
                }
                JsonView::Obj { kv_pairs } => {
                    out.push('{');
                    stack.push(Item::Str("}"));
                    let kvs: Vec<(LString, Json)> =
                        map(kv_pairs).foldl(Vec::new(), |mut v, k, x| {
                            v.push((k.clone(), x.clone()));
                            v
                        });
                    let n = kvs.len();
                    for (i, (k, v)) in kvs.into_iter().enumerate().rev() {
                        if i + 1 < n {
                            stack.push(Item::Str(","));
                        }
                        stack.push(Item::Json(v));
                        stack.push(Item::Key(k));
                    }
                }
            },
        }
    }
    LString::new(&out)
}

// `Json.render` and `Json.pretty` (Lean/Data/Json/Printer.lean).

use lean_types::init::data::format::basic::{FlattenBehavior, Format};

pub(crate) fn text(s: &str) -> Format {
    Format::text(LString::new(s))
}
pub(crate) fn app(a: Format, b: Format) -> Format {
    Format::append(a, b)
}
/// `Format.joinSep fs sep`: `((f₀ ++ sep) ++ f₁) ++ …`.
fn join_sep(fs: Vec<Format>, sep: &Format) -> Format {
    let mut it = fs.into_iter();
    match it.next() {
        None => Format::nil(),
        Some(first) => it.fold(first, |acc, f| app(app(acc, sep.clone()), f)),
    }
}
/// `Format.bracket l f r`: `group (nest l.length (l ++ f ++ r))`.
fn bracket(l: &str, f: Format, r: &str) -> Format {
    let inner = app(app(text(l), f), text(r));
    Format::group(
        Format::nest(Int::from_i64(l.chars().count() as i64), inner),
        FlattenBehavior::AllOrNone,
    )
}
fn comma_line() -> Format {
    app(text(","), Format::line())
}
/// `Json.render j`.
#[lean_obj::lean_export("Lean.Json.render", lends = [0])]
pub fn render(j: &Json) -> Format {
    match j.view() {
        JsonView::Null => text("null"),
        JsonView::Bool { b: true } => text("true"),
        JsonView::Bool { b: false } => text("false"),
        JsonView::Num { n } => Format::text(to_string(n.clone())),
        JsonView::Str { s } => Format::text(render_string(s.clone(), LString::new(""))),
        JsonView::Arr { elems } => {
            let fs: Vec<Format> = elems.iter().map(render).collect();
            bracket("[", join_sep(fs, &comma_line()), "]")
        }
        JsonView::Obj { kv_pairs } => {
            // `kvs.foldl (fun acc k j => renderKV k j :: acc) []`: the keys in reverse order.
            let mut fs = map(kv_pairs).foldl(Vec::new(), |mut acc, k, v| {
                // `renderString k ++ ":" ++ Format.line ++ render v`, all `Format` appends
                let key = Format::text(render_string(k.clone(), LString::new("")));
                let kv = app(app(app(key, text(":")), Format::line()), render(v));
                acc.push(Format::group(kv, FlattenBehavior::AllOrNone));
                acc
            });
            fs.reverse();
            bracket("{", join_sep(fs, &comma_line()), "}")
        }
        _ => unreachable!("Json has six constructors"),
    }
}
/// `Json.pretty j lineWidth`: `Format.pretty (render j) lineWidth`, laid out from the value's
/// tokens rather than through the `Format` (spec 031 FR116).
#[lean_obj::lean_export("Lean.Json.pretty", boxed)]
pub fn pretty(j: Json, line_width: &Nat) -> LString {
    let mut d = Doc {
        toks: Vec::new(),
        buf: String::new(),
        is_text: true,
    };
    d.json(&j);
    if !d.is_text {
        let of = render(&j);
        return slean_init::core_data::init::data::format::basic::pretty(
            of,
            line_width,
            nat(0),
            nat(0),
        );
    }
    LString::new(&d.pretty(line_width.to_u64().unwrap_or(u64::MAX)))
}

/// spec 031 FR116: `Json.pretty`'s layout computed without its `Format`. The document
/// [`render`] builds is a sequence of tokens: texts (adjacent ones merged), line breaks, and the
/// groups and nests of `Format.bracket` and of each object field's `Format.group`.
enum Tok {
    /// `buf[start..end]`, `width` characters wide (`String.length`, as `Format.pretty` counts).
    Text {
        start: u32,
        end: u32,
        width: u32,
    },
    Line,
    /// A group's start, with the index of its [`Tok::Close`].
    Open {
        close: u32,
    },
    Close,
    /// `Format.nest n` over what follows, until its [`Tok::Unnest`].
    Nest(u32),
    Unnest,
}

/// The tokens of `render j` and the bytes of their texts.
struct Doc {
    toks: Vec<Tok>,
    buf: String,
    /// Whether each string in it is a text. (One that's none is laid out by its bytes and its own length, spec 010 FR84: as a `Format`.)
    is_text: bool,
}

impl Doc {
    /// What `push` appends to the text, as a text token (merged into one just before).
    fn append(&mut self, push: impl FnOnce(&mut String)) {
        let start = self.buf.len();
        push(&mut self.buf);
        let width = self.buf[start..].chars().count() as u32;
        let end = self.buf.len() as u32;
        if let Some(Tok::Text {
            end: e, width: w, ..
        }) = self.toks.last_mut()
        {
            *e = end;
            *w += width;
        } else {
            self.toks.push(Tok::Text {
                start: start as u32,
                end,
                width,
            });
        }
    }
    fn text(&mut self, s: &str) {
        self.append(|b| b.push_str(s));
    }
    /// `renderString s`.
    fn quoted(&mut self, s: &LString) {
        match s.is_text() {
            true => self.append(|b| slean_base::json::string(s.as_str(), b)),
            false => self.is_text = false,
        }
    }
    fn open(&mut self) -> usize {
        self.toks.push(Tok::Open { close: 0 });
        self.toks.len() - 1
    }
    fn close(&mut self, open: usize) {
        let close = self.toks.len() as u32;
        self.toks.push(Tok::Close);
        self.toks[open] = Tok::Open { close };
    }
    /// `Format.bracket l (Format.joinSep items ("," ++ Format.line)) r`.
    fn bracket(&mut self, l: &str, n: usize, r: &str, mut item: impl FnMut(&mut Doc, usize)) {
        let open = self.open();
        self.toks.push(Tok::Nest(l.chars().count() as u32));
        self.text(l);
        for i in 0..n {
            if i > 0 {
                self.text(",");
                self.toks.push(Tok::Line);
            }
            item(self, i);
        }
        self.text(r);
        self.toks.push(Tok::Unnest);
        self.close(open);
    }
    /// The tokens of `render j`.
    fn json(&mut self, j: &Json) {
        match j.view() {
            JsonView::Null => self.text("null"),
            JsonView::Bool { b: true } => self.text("true"),
            JsonView::Bool { b: false } => self.text("false"),
            JsonView::Num { n } => self.text(to_string(n.clone()).as_str()),
            JsonView::Str { s } => self.quoted(s),
            JsonView::Arr { elems } => {
                let elems: Vec<&Json> = elems.iter().collect();
                self.bracket("[", elems.len(), "]", |d, i| d.json(elems[i]));
            }
            JsonView::Obj { kv_pairs } => {
                // `kvs.foldl (fun acc k j => renderKV k j :: acc) []`: the keys in reverse order.
                let mut kvs = map(kv_pairs).foldl(Vec::new(), |mut acc, k, v| {
                    acc.push((k.clone(), v.clone()));
                    acc
                });
                kvs.reverse();
                self.bracket("{", kvs.len(), "}", |d, i| {
                    // `Format.group (renderString k ++ ":" ++ Format.line ++ render v)`
                    let open = d.open();
                    d.quoted(&kvs[i].0);
                    d.text(":");
                    d.toks.push(Tok::Line);
                    d.json(&kvs[i].1);
                    d.close(open);
                });
            }
            _ => unreachable!("Json has six constructors"),
        }
    }

    /// `Format.pretty` of the document at width `w`: a group in a broken group (or at the top) is
    /// flattened when its flattened width and what follows it up to the next line break of a
    /// broken group (a later group measured flattened) fit in what is left of the line
    /// (`pushGroup`'s `spaceUptoLine`); a group in a flattened group is flattened. The texts hold
    /// no line break and no group is `fill`'s, which simplifies `Format.pretty`'s cases.
    fn pretty(&self, w: u64) -> String {
        let mut out = String::with_capacity(self.buf.len() + self.buf.len() / 4);
        let mut col: u64 = 0;
        let mut indent: Vec<u64> = vec![0];
        let mut flat: Vec<bool> = vec![false];
        for (i, t) in self.toks.iter().enumerate() {
            match *t {
                Tok::Text { start, end, width } => {
                    out.push_str(&self.buf[start as usize..end as usize]);
                    col += u64::from(width);
                }
                Tok::Line => {
                    if *flat.last().expect("the top level") {
                        out.push(' ');
                        col += 1;
                    } else {
                        let n = *indent.last().expect("the top level");
                        out.push('\n');
                        out.extend(std::iter::repeat_n(' ', n as usize));
                        col = n;
                    }
                }
                Tok::Nest(n) => {
                    let base = *indent.last().expect("the top level");
                    indent.push(base + u64::from(n));
                }
                Tok::Unnest => {
                    indent.pop();
                }
                Tok::Open { close } => {
                    let f = *flat.last().expect("the top level")
                        || self.fits(i, close as usize, w.saturating_sub(col));
                    flat.push(f);
                }
                Tok::Close => {
                    flat.pop();
                }
            }
        }
        out
    }

    /// Whether the group opened at `open` (closed at `close`), flattened, and what follows it up
    /// to the next line break of a broken group take at most `room` characters.
    fn fits(&self, open: usize, close: usize, room: u64) -> bool {
        let mut space: u64 = 0;
        for t in &self.toks[open + 1..close] {
            match *t {
                Tok::Text { width, .. } => space += u64::from(width),
                Tok::Line => space += 1,
                _ => {}
            }
            if space > room {
                return false;
            }
        }
        // What follows: in the broken groups around, up to their next line break; a group opened
        // there is measured flattened.
        let mut depth = 0usize;
        for t in &self.toks[close + 1..] {
            match *t {
                Tok::Text { width, .. } => space += u64::from(width),
                Tok::Line if depth > 0 => space += 1,
                Tok::Line => break,
                Tok::Open { .. } => depth += 1,
                Tok::Close => depth = depth.saturating_sub(1),
                Tok::Nest(_) | Tok::Unnest => {}
            }
            if space > room {
                return false;
            }
        }
        true
    }
}

// The rest of Lean/Data/Json/Printer.lean: the escape table, the work-queue helpers of
// `compress`, and the instances.

use lean_types::lean::data::json::printer::{
    CompressWorkItemKind, CompressWorkItemQueue, CompressWorkItemQueueApi,
};

lean_obj::import! {
    pap fn json_render_pap() -> lean_obj::closure::Closure = "l_Lean_Json_render" / 1;
    pap fn inst_to_string_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Json_instToString___lam__0" / 1;
}

/// `escapeTable`: for each UTF-8 byte, whether a string containing it needs escaping (the
/// control bytes, `"` and `\`).
const ESCAPE_TABLE: [u8; 256] = {
    let mut t = [0u8; 256];
    let mut i = 0;
    while i < 256 {
        t[i] = (i < 0x20 || i == 0x22 || i == 0x5c) as u8;
        i += 1;
    }
    t
};
/// `escapeTable` (its subtype's value, the byte array).
#[lean_obj::lean_export(
    "_private.Lean.Data.Json.Printer.0.Lean.Json.escapeTable",
    module = "Lean.Data.Json.Printer"
)]
pub fn escape_table() -> lean_obj::LByteArray {
    static TABLE: lean_obj::LeanLazy<lean_obj::LByteArray> =
        lean_obj::LeanLazy::new(|| lean_obj::LByteArray::from_slice(&ESCAPE_TABLE));
    TABLE.get().clone()
}
/// `escapeAux acc c`: `"`, `\`, newline and carriage return escaped, the characters below
/// `0x20` as `\u00XX`, the rest kept.
#[lean_obj::lean_export("_private.Lean.Data.Json.Printer.0.Lean.Json.escapeAux", boxed)]
pub fn escape_aux(acc: LString, c: char) -> LString {
    let n = c as u32;
    match c {
        '"' => acc.append("\\\""),
        '\\' => acc.append("\\\\"),
        '\n' => acc.append("\\n"),
        '\r' => acc.append("\\r"),
        c if (0x20..=0x10ffff).contains(&n) => acc.push(c),
        _ => {
            let mut acc = acc.append("\\u");
            for d in [n / 4096, (n % 4096) / 256, (n % 256) / 16, n % 16] {
                acc = acc.push(nat_digit_char(d));
            }
            acc
        }
    }
}
/// `Nat.digitChar d` for a digit below 16 (`*` past it, as Lean's).
fn nat_digit_char(d: u32) -> char {
    std::char::from_digit(d, 16).unwrap_or('*')
}
/// `needEscape s`.
#[lean_obj::lean_export("_private.Lean.Data.Json.Printer.0.Lean.Json.needEscape", boxed)]
pub fn need_escape(s: &LString) -> bool {
    need_escape_go(s, nat(0))
}
/// `needEscape.go s i`: a byte at or after `i` that needs escaping.
#[lean_obj::lean_export("_private.Lean.Data.Json.Printer.0.Lean.Json.needEscape.go", boxed)]
pub fn need_escape_go(s: &LString, i: Nat) -> bool {
    let bytes = s.as_bytes();
    let start = i
        .to_u64()
        .map_or(bytes.len(), |i| (i as usize).min(bytes.len()));
    bytes[start..]
        .iter()
        .any(|b| ESCAPE_TABLE[*b as usize] != 0)
}
/// `Json.escape`'s fold step (`WellFounded.opaqueFix₃`'s functional): the character at `pos`
/// escaped onto `acc`, then the recursion `rec` from the next position.
#[lean_obj::lean_export("Lean.Json.escape._lam_0", erased = [4], boxed)]
pub fn escape_lam_0(end_pos: &Obj, s: &Obj, pos: &Obj, acc: Obj, rec: Obj) -> Obj {
    let s = LString::cast_ref(s);
    let (end_pos, pos) = (Nat::cast_ref(end_pos), Nat::cast_ref(pos));
    if pos == end_pos {
        return acc;
    }
    let c = pos
        .to_u64()
        .and_then(|i| s.as_str().get(i as usize..))
        .and_then(|t| t.chars().next());
    let (c, len) = match c {
        Some(c) => (c, c.len_utf8()),
        // `String.decodeChar` off a character boundary: Lean's default character
        None => ('A', 1),
    };
    let acc = escape_aux(LString::from_obj(acc), c);
    let next = pos.add(&Nat::small(len));
    lean_obj::closure::Closure::from_obj(rec).into_apply4(
        next.into_obj(),
        acc.into_obj(),
        Obj::boxed(0),
        Obj::boxed(0),
    )
}

/// `CompressWorkItemQueue.pushKind q kind`.
#[lean_obj::lean_export("_private.Lean.Data.Json.Printer.0.Lean.Json.CompressWorkItemQueue.pushKind", boxed, repr(x1 = u8))]
pub fn queue_push_kind(
    q: CompressWorkItemQueue,
    kind: CompressWorkItemKind,
) -> CompressWorkItemQueue {
    q.update_kinds(|kinds| kinds.push(lean_types::Boxed::new(kind)))
}
/// `CompressWorkItemQueue.pushValue q value`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Json.Printer.0.Lean.Json.CompressWorkItemQueue.pushValue"
)]
pub fn queue_push_value(q: CompressWorkItemQueue, value: Json) -> CompressWorkItemQueue {
    let values = q.values().clone();
    let q = q.with_values(LArray::new());
    q.with_values(values.push(value))
}
/// `CompressWorkItemQueue.pushObjectFieldKey q key`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Json.Printer.0.Lean.Json.CompressWorkItemQueue.pushObjectFieldKey"
)]
pub fn queue_push_object_field_key(
    q: CompressWorkItemQueue,
    key: LString,
) -> CompressWorkItemQueue {
    let keys = q.object_field_keys().clone();
    let q = q.with_object_field_keys(LArray::new());
    q.with_object_field_keys(keys.push(key))
}
/// `CompressWorkItemQueue.popKind q h`: the last kind and the rest (`h`: the kinds are not empty).
#[lean_obj::lean_export("_private.Lean.Data.Json.Printer.0.Lean.Json.CompressWorkItemQueue.popKind", erased = [1], red_arg(x0))]
pub fn queue_pop_kind(
    q: CompressWorkItemQueue,
) -> Prod<lean_types::Boxed<CompressWorkItemKind>, CompressWorkItemQueue> {
    let kinds = q.kinds().clone();
    let q = q.with_kinds(LArray::new());
    let kind = kinds
        .get(kinds.len().wrapping_sub(1))
        .cloned()
        .expect("popKind: the kinds are not empty");
    Prod::new(kind, q.with_kinds(pop_arr(kinds)))
}
/// `xs[xs.size - 1]!`.
fn last_bang<T: Value + Clone>(xs: &LArray<T>, d: T) -> T {
    crate::data::panic::elem(xs.as_slice(), xs.len().saturating_sub(1), || d)
}
/// `CompressWorkItemQueue.popValue! q`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Json.Printer.0.Lean.Json.CompressWorkItemQueue.popValue!"
)]
pub fn queue_pop_value_bang(q: CompressWorkItemQueue) -> Prod<Json, CompressWorkItemQueue> {
    let values = q.values().clone();
    let q = q.with_values(LArray::new());
    let v = last_bang(&values, Json::null());
    Prod::new(v, q.with_values(pop_arr(values)))
}
/// `CompressWorkItemQueue.popObjectFieldKey! q`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Json.Printer.0.Lean.Json.CompressWorkItemQueue.popObjectFieldKey!"
)]
pub fn queue_pop_object_field_key_bang(
    q: CompressWorkItemQueue,
) -> Prod<LString, CompressWorkItemQueue> {
    let keys = q.object_field_keys().clone();
    let q = q.with_object_field_keys(LArray::new());
    let k = last_bang(&keys, LString::new(""));
    Prod::new(k, q.with_object_field_keys(pop_arr(keys)))
}
/// `compress.go acc q`: the work queue run to the end.
#[lean_obj::lean_export("_private.Lean.Data.Json.Printer.0.Lean.Json.compress.go")]
pub fn compress_go(acc: LString, q: CompressWorkItemQueue) -> LString {
    use CompressWorkItemKind as K;
    let (mut acc, mut q) = (acc, q);
    let fresh = |j: Json| {
        CompressWorkItemQueue::mk(
            LArray::from_vec(vec![
                lean_types::Boxed::new(K::Comma),
                lean_types::Boxed::new(K::Json),
            ]),
            LArray::from_vec(vec![j]),
            LArray::new(),
        )
    };
    let last_kind = |q: &CompressWorkItemQueue| q.kinds().iter().last().map(|k| k.get());
    while !q.kinds().is_empty() {
        let p = queue_pop_kind(q);
        let (kind, rest) = (p.fst().get(), p.snd().clone());
        q = rest;
        match kind {
            K::Json => {
                let p = queue_pop_value_bang(q);
                let (j, rest) = (p.fst().clone(), p.snd().clone());
                q = rest;
                match j.view() {
                    JsonView::Null => acc = acc.append("null"),
                    JsonView::Bool { b } => acc = acc.append(if b { "true" } else { "false" }),
                    JsonView::Num { n } => acc = acc.append(to_string(n.clone()).as_str()),
                    JsonView::Str { s } => acc = render_string(s.clone(), acc),
                    JsonView::Arr { elems } => {
                        q = queue_push_kind(q, K::ArrayEnd);
                        let elems: Vec<Json> = elems.iter().cloned().collect();
                        for e in elems.into_iter().rev() {
                            q = queue_push_value(queue_push_kind(q, K::ArrayElem), e);
                        }
                        acc = acc.append("[");
                    }
                    JsonView::Obj { kv_pairs } => {
                        q = queue_push_kind(q, K::ObjectEnd);
                        let kvs: Vec<(LString, Json)> =
                            map(kv_pairs).foldl(Vec::new(), |mut v, k, x| {
                                v.push((k.clone(), x.clone()));
                                v
                            });
                        for (k, v) in kvs.into_iter().rev() {
                            q = queue_push_value(
                                queue_push_object_field_key(queue_push_kind(q, K::ObjectField), k),
                                v,
                            );
                        }
                        acc = acc.append("{");
                    }
                    _ => unreachable!("Json has six constructors"),
                }
            }
            K::ArrayElem => {
                let p = queue_pop_value_bang(q);
                let (j, rest) = (p.fst().clone(), p.snd().clone());
                q = match last_kind(&rest) {
                    None => fresh(j),
                    Some(K::ArrayEnd) => queue_push_value(queue_push_kind(rest, K::Json), j),
                    Some(_) => queue_push_value(
                        queue_push_kind(queue_push_kind(rest, K::Comma), K::Json),
                        j,
                    ),
                };
            }
            K::ArrayEnd => acc = acc.append("]"),
            K::ObjectField => {
                let p = queue_pop_object_field_key_bang(q);
                let (k, rest) = (p.fst().clone(), p.snd().clone());
                let p = queue_pop_value_bang(rest);
                let (j, rest) = (p.fst().clone(), p.snd().clone());
                acc = render_string(k, acc).append(":");
                q = match last_kind(&rest) {
                    None => fresh(j),
                    Some(K::ObjectEnd) => queue_push_value(queue_push_kind(rest, K::Json), j),
                    Some(_) => queue_push_value(
                        queue_push_kind(queue_push_kind(rest, K::Comma), K::Json),
                        j,
                    ),
                };
            }
            K::ObjectEnd => acc = acc.append("}"),
            K::Comma => acc = acc.append(","),
        }
    }
    acc
}
closed_inst!(
    /// `Json.instToFormat`: `⟨render⟩`.
    #[lean_obj::lean_export("Lean.Json.instToFormat", module = "Lean.Data.Json.Printer")]
    inst_to_format,
    json_render_pap
);
/// `Json.instToString`'s `fun j => pretty j` (line width 80).
#[lean_obj::lean_export("Lean.Json.instToString._lam_0")]
pub fn inst_to_string_lam_0(j: Obj) -> Obj {
    pretty(Json::from_obj(j), &nat(80)).into_obj()
}
closed_inst!(
    /// `Json.instToString`: `⟨pretty⟩`.
    #[lean_obj::lean_export("Lean.Json.instToString", module = "Lean.Data.Json.Printer")]
    inst_to_string_json,
    inst_to_string_lam_0_pap
);
/// `xs.pop` (in place when `xs` is exclusive).
fn pop_arr<T: Value>(mut xs: LArray<T>) -> LArray<T> {
    xs.make_mut().pop();
    xs
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "json/derived.rs"]
pub mod derived;
