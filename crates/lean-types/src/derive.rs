//! The runtime side of lean-derive's derived instances (spec 002 FR17): the traits the derives
//! implement, and Lean's hand-written instances of the base types they call
//! (Lean/Data/Json/FromToJson/Basic.lean), over [`JsonRt`]: the JSON operations the deriving
//! handlers' code calls (`Json.mkObj`, `getObjValD`, `getTag?`, `parseCtorFields`, and
//! `toString` for error messages), which slean-data provides with its ports of Lean.Data.Json.

use crate::init::prelude::Name;
use crate::lean::data::json::basic::{Json, JsonApi, JsonNumber, JsonNumberApi, JsonView};
use crate::prelude::*;
use lean_obj::{Int, LArray, LString, Nat, Value};

/// The JSON operations of Lean.Data.Json that derived instances call.
pub trait JsonRt {
    /// `Json.mkObj pairs`: the pairs inserted in order.
    fn mk_obj(pairs: Vec<(LString, Json)>) -> Json;
    /// `j.getObjValD k`: the property, or `null`.
    fn get_obj_val_d(j: &Json, k: &str) -> Json;
    /// `Json.getTag? j`.
    fn get_tag_q(j: &Json) -> Option<LString>;
    /// `Json.parseCtorFields j tag nFields fieldNames?`.
    fn parse_ctor_fields(
        j: &Json,
        tag: &str,
        n_fields: usize,
        field_names: Option<&[&str]>,
    ) -> Result<Vec<Json>, LString>;
    /// `toString j` (`Json.pretty`), for error messages.
    fn to_string(j: &Json) -> String;
    /// `toString n` (`Name.toString`).
    fn name_to_string(n: &Name) -> LString;
    /// `Name.fromJson? j`.
    fn name_from_json(j: &Json) -> Result<Name, LString>;
    /// `UInt64.fromJson? j` (a string-encoded number).
    fn u64_from_json(j: &Json) -> Result<u64, LString>;
    /// `USize.fromJson? j` (a string-encoded number).
    fn usize_from_json(j: &Json) -> Result<usize, LString>;
}

/// `ToJson α`.
pub trait ToJson {
    fn to_json<R: JsonRt>(&self) -> Json;
}
/// `FromJson α`.
pub trait FromJson: Sized {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString>;
}

fn err<T>(s: &str) -> Result<T, LString> {
    Err(LString::new(s))
}

/// `opt k v?`: the property when the value is present.
pub fn opt<R: JsonRt, T: ToJson + Value>(k: &str, v: &crate::Option<T>) -> Vec<(LString, Json)> {
    match v.get() {
        Some(x) => vec![(LString::new(k), x.to_json::<R>())],
        None => Vec::new(),
    }
}
/// `getObjValAs? j α k`.
pub fn get_obj_val_as<R: JsonRt, T: FromJson>(j: &Json, k: &str) -> Result<T, LString> {
    T::from_json::<R>(&R::get_obj_val_d(j, k))
}
/// The structure field getter's error: `"<Type>.<field>: " ++ err`.
pub fn field_error<T>(r: Result<T, LString>, ty: &str, field: &str) -> Result<T, LString> {
    r.map_err(|e| LString::new(&format!("{ty}.{field}: {}", e.as_str())))
}

impl ToJson for Json {
    fn to_json<R: JsonRt>(&self) -> Json {
        self.clone()
    }
}
impl FromJson for Json {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        Ok(j.clone())
    }
}
impl ToJson for JsonNumber {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::num(self.clone())
    }
}
impl FromJson for JsonNumber {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Num { n } => Ok(n.clone()),
            _ => err("number expected"),
        }
    }
}
impl ToJson for bool {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::bool(*self)
    }
}
impl FromJson for bool {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Bool { b } => Ok(b),
            _ => err("Bool expected"),
        }
    }
}
impl ToJson for Nat {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::num(JsonNumber::mk(Int::of_nat(self), Nat::small(0)))
    }
}
/// The number `n` when it is `⟨n, 0⟩`, as `getNat?`/`getInt?` match it.
fn integral(j: &Json) -> Option<Int> {
    match j.view() {
        JsonView::Num { n } if n.exponent().to_u64() == Some(0) => Some(n.mantissa().clone()),
        _ => None,
    }
}
impl FromJson for Nat {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match integral(j) {
            Some(i) if i.cmp(&Int::from_i64(0)) != std::cmp::Ordering::Less => Ok(i.to_nat()),
            _ => err("Natural number expected"),
        }
    }
}
impl ToJson for Int {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::num(JsonNumber::mk(self.clone(), Nat::small(0)))
    }
}
impl FromJson for Int {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match integral(j) {
            Some(i) => Ok(i),
            None => err("Integer expected"),
        }
    }
}
impl ToJson for LString {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::str(self.clone())
    }
}
impl FromJson for LString {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Str { s } => Ok(s.clone()),
            _ => err("String expected"),
        }
    }
}
impl ToJson for Name {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::str(R::name_to_string(self))
    }
}
impl FromJson for Name {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        R::name_from_json(j)
    }
}
impl<T: ToJson + Value> ToJson for crate::Option<T> {
    fn to_json<R: JsonRt>(&self) -> Json {
        match self.get() {
            None => Json::null(),
            Some(a) => a.to_json::<R>(),
        }
    }
}
impl<T: FromJson + Value> FromJson for crate::Option<T> {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Null => Ok(crate::Option::none()),
            _ => Ok(crate::Option::some(T::from_json::<R>(j)?)),
        }
    }
}
impl<T: ToJson + Value> ToJson for LArray<T> {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::arr(LArray::from_vec(
            self.iter().map(|x| x.to_json::<R>()).collect(),
        ))
    }
}
/// `Array.fromJson?`.
fn array_from_json<R: JsonRt, T: FromJson>(j: &Json) -> Result<Vec<T>, LString> {
    match j.view() {
        JsonView::Arr { elems } => elems.iter().map(|x| T::from_json::<R>(x)).collect(),
        _ => Err(LString::new(&format!(
            "expected JSON array, got '{}'",
            R::to_string(j)
        ))),
    }
}
impl<T: FromJson + Value> FromJson for LArray<T> {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        Ok(LArray::from_vec(array_from_json::<R, T>(j)?))
    }
}
impl<T: ToJson + Value> ToJson for crate::List<T> {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::arr(LArray::from_vec(
            self.iter().map(|x| x.to_json::<R>()).collect(),
        ))
    }
}
impl<T: FromJson + Value> FromJson for crate::List<T> {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        Ok(crate::List::from_vec(array_from_json::<R, T>(j)?))
    }
}
impl<A: ToJson + Value, B: ToJson + Value> ToJson for crate::Prod<A, B> {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::arr(LArray::from_vec(vec![
            self.fst().to_json::<R>(),
            self.snd().to_json::<R>(),
        ]))
    }
}
impl<A: FromJson + Value, B: FromJson + Value> FromJson for crate::Prod<A, B> {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        if let JsonView::Arr { elems } = j.view() {
            if elems.len() == 2 {
                let a = A::from_json::<R>(elems.get(0).expect("two elements"))?;
                let b = B::from_json::<R>(elems.get(1).expect("two elements"))?;
                return Ok(crate::Prod::new(a, b));
            }
        }
        Err(LString::new(&format!(
            "expected pair, got '{}'",
            R::to_string(j)
        )))
    }
}
impl<T: crate::BoxedScalar + ToJson + Copy> ToJson for crate::Boxed<T> {
    fn to_json<R: JsonRt>(&self) -> Json {
        self.get().to_json::<R>()
    }
}
impl<T: crate::BoxedScalar + FromJson + Copy> FromJson for crate::Boxed<T> {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        Ok(crate::Boxed::new(T::from_json::<R>(j)?))
    }
}
/// `bignumToJson`: the decimal string.
impl ToJson for u64 {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::str(LString::new(&self.to_string()))
    }
}
impl FromJson for u64 {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        R::u64_from_json(j)
    }
}
impl ToJson for usize {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::str(LString::new(&self.to_string()))
    }
}
impl FromJson for usize {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        R::usize_from_json(j)
    }
}
/// Lean/SubExpr.lean: `toJson f.name`, `FVarId.mk <$> fromJson? j`.
impl ToJson for crate::lean::expr::FVarId {
    fn to_json<R: JsonRt>(&self) -> Json {
        self.name().to_json::<R>()
    }
}
impl FromJson for crate::lean::expr::FVarId {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        Ok(<Self as crate::lean::expr::FVarIdApi>::mk(
            Name::from_json::<R>(j)?,
        ))
    }
}
/// Lean/SubExpr.lean: `toJson f.name`, `MVarId.mk <$> fromJson? j`.
impl ToJson for crate::lean::expr::MVarId {
    fn to_json<R: JsonRt>(&self) -> Json {
        self.name().to_json::<R>()
    }
}
impl FromJson for crate::lean::expr::MVarId {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        Ok(<Self as crate::lean::expr::MVarIdApi>::mk(
            Name::from_json::<R>(j)?,
        ))
    }
}
/// `p.toString`, `FilePath.mk <$> Json.getStr? j`.
impl ToJson for crate::init::system::file_path::FilePath {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::str(crate::init::system::file_path::FilePathApi::to_string(self).clone())
    }
}
impl FromJson for crate::init::system::file_path::FilePath {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        Ok(<Self as crate::init::system::file_path::FilePathApi>::mk(
            LString::from_json::<R>(j)?,
        ))
    }
}
