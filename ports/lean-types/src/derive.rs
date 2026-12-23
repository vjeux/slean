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
    /// `JsonNumber.toFloat n`.
    fn number_to_float(n: &JsonNumber) -> f64;
    /// `Name.fromJson? j`.
    fn name_from_json(j: &Json) -> Result<Name, LString>;
    /// `UInt64.fromJson? j` (a string-encoded number).
    fn u64_from_json(j: &Json) -> Result<u64, LString>;
    /// `USize.fromJson? j` (a string-encoded number).
    fn usize_from_json(j: &Json) -> Result<usize, LString>;
    /// A `Std.TreeMap String α compare` with `pairs` inserted in order into `∅` (`compare` on
    /// strings): its object.
    fn str_map_of_pairs(pairs: Vec<(LString, lean_obj::Obj)>) -> lean_obj::Obj;
    /// `j.setObjVal! k v` on an object: the property set (`kvPairs.insert k v`).
    fn set_obj_val(j: Json, k: &str, v: Json) -> Json;
    /// `String.toName s`.
    fn string_to_name(s: &LString) -> Name;
    /// `Lean.SubExpr.Pos.toString p`.
    fn pos_to_string(p: &Nat) -> LString;
    /// `Lean.SubExpr.Pos.fromString? s`.
    fn pos_from_string(s: &LString) -> Result<Nat, LString>;
    /// A `NameMap α` with `pairs` inserted in order into `∅` (`Name.quickCmp`): its object.
    fn name_map_of_pairs(pairs: Vec<(Name, lean_obj::Obj)>) -> lean_obj::Obj;
    /// `dt.toISO8601String` of a `Std.Time.DateTime`.
    fn date_time_to_iso8601(dt: lean_obj::Obj) -> LString;
    /// `Std.Time.DateTime.fromISO8601String s`: the date-time object, or the parse error.
    fn date_time_of_iso8601(s: LString) -> Result<lean_obj::Obj, LString>;
    /// `s.toArray` of a `Std.HashSet String`: its elements bucket by bucket.
    fn string_hash_set_to_array(s: &lean_obj::Obj) -> Vec<LString>;
    /// `Std.HashSet.ofArray xs` of `String`s: each inserted (`insertIfNew`) into `∅`.
    fn string_hash_set_of_array(xs: Vec<LString>) -> lean_obj::Obj;
    /// `toJson d` of a `Lean.Lsp.ResolvableCompletionItemData` (hand-written in
    /// Lean/Data/Lsp/LanguageFeatures.lean: `[uri, line, character, cPos?, id?]`).
    fn resolvable_completion_item_data_to_json(d: &lean_obj::Obj) -> Json;
    /// `fromJson? j` of a `Lean.Lsp.ResolvableCompletionItemData`: the item.
    fn resolvable_completion_item_data_from_json(j: &Json) -> Result<lean_obj::Obj, LString>;
    /// `toJson m` of a `Lean.Lsp.ModuleRefs` (`instToJsonModuleRefs`, hand-written in
    /// Lean/Data/Lsp/Internal.lean: keyed by each identifier's compressed JSON).
    fn module_refs_to_json(m: &lean_obj::Obj) -> Json;
    /// `fromJson? j` of a `Lean.Lsp.ModuleRefs` (each key parsed back to its identifier): the map.
    fn module_refs_from_json(j: &Json) -> Result<lean_obj::Obj, LString>;
    /// `toJson m` of a `Lean.Lsp.Decls` (`instToJsonDecls`, hand-written in Lean/Data/Lsp/Internal.lean).
    fn decls_to_json(m: &lean_obj::Obj) -> Json;
    /// `fromJson? j` of a `Lean.Lsp.Decls`: the map.
    fn decls_from_json(j: &Json) -> Result<lean_obj::Obj, LString>;
    /// `toJson m` of a `JsonRpc.Message` (`instToJsonMessage`, hand-written in
    /// Lean/Data/JsonRpc.lean).
    fn json_rpc_message_to_json(m: lean_obj::Obj) -> Json;
    /// `fromJson? j` of a `JsonRpc.Message` (`instFromJsonMessage`).
    fn json_rpc_message_from_json(j: &Json) -> Result<lean_obj::Obj, LString>;
}

/// A derived `fromJson?`'s result as Lean's `Except String α` (spec 016: the derived
/// functions of `#[derive(LeanFromJson)]`).
pub fn except<T: Value>(r: Result<T, LString>) -> crate::init::prelude::Except<LString, T> {
    use crate::init::prelude::{Except, ExceptApi};
    match r {
        Ok(x) => Except::ok(x),
        Err(e) => Except::error(e),
    }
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
pub(crate) fn integral(j: &Json) -> Option<Int> {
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
/// Lean/SubExpr.lean: `toJson ∘ Pos.toString`, `fromJson? j >>= Pos.fromString?`.
impl ToJson for crate::lean::sub_expr::Pos {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::str(R::pos_to_string(self.view()))
    }
}
impl FromJson for crate::lean::sub_expr::Pos {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        let path = LString::from_json::<R>(j)?;
        R::pos_from_string(&path).map(|n| Self::from_obj(n.into_obj()))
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

// ----- Hashable and BEq (Lean/Elab/Deriving/Hashable.lean, BEq.lean) -----

/// `Hashable α`.
pub trait Hashable {
    fn hash(&self) -> u64;
}
/// `BEq α`.
pub trait BEq {
    fn beq(&self, other: &Self) -> bool;
}
/// `hash a`, for a field as its getter returns it (a reference or a scalar).
pub fn hash<T: Hashable + ?Sized>(a: &T) -> u64 {
    a.hash()
}
/// `a == b`, for fields as their getters return them.
pub fn beq<T: BEq + ?Sized>(a: &T, b: &T) -> bool {
    a.beq(b)
}
pub use crate::hash_eq::mix_hash;

impl<T: Hashable + ?Sized> Hashable for &T {
    fn hash(&self) -> u64 {
        (**self).hash()
    }
}
impl<T: BEq + ?Sized> BEq for &T {
    fn beq(&self, other: &Self) -> bool {
        (**self).beq(*other)
    }
}

/// `String.hash` (`lean_string_hash`: MurmurHash64A over the bytes, seed 11): slean-hash's.
pub use slean_base::hash::string_hash;

impl Hashable for Nat {
    /// `UInt64.ofNat n`: the low 64 bits.
    fn hash(&self) -> u64 {
        match self.to_u64() {
            Some(n) => n,
            None => self.limbs().and_then(|l| l.first().copied()).unwrap_or(0),
        }
    }
}
impl BEq for Nat {
    fn beq(&self, other: &Self) -> bool {
        self == other
    }
}
impl Hashable for Int {
    fn hash(&self) -> u64 {
        crate::hash_eq::int_hash(self)
    }
}
impl BEq for Int {
    fn beq(&self, other: &Self) -> bool {
        self == other
    }
}
impl Hashable for LString {
    fn hash(&self) -> u64 {
        string_hash(self.as_str().as_bytes())
    }
}
impl BEq for LString {
    fn beq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}
impl Hashable for bool {
    fn hash(&self) -> u64 {
        if *self { 11 } else { 13 }
    }
}
impl BEq for bool {
    fn beq(&self, other: &Self) -> bool {
        self == other
    }
}
macro_rules! scalar_hash_beq {
    ($($t:ty),*) => {$(
        impl Hashable for $t {
            fn hash(&self) -> u64 {
                *self as u64
            }
        }
        impl BEq for $t {
            fn beq(&self, other: &Self) -> bool {
                self == other
            }
        }
    )*};
}
scalar_hash_beq!(u8, u16, u32, u64, usize);
impl Hashable for Name {
    fn hash(&self) -> u64 {
        <crate::init::prelude::kinds::Name as lean_obj::HashEq>::lean_hash(self.obj())
    }
}
impl BEq for Name {
    fn beq(&self, other: &Self) -> bool {
        <crate::init::prelude::kinds::Name as lean_obj::HashEq>::lean_beq(self.obj(), other.obj())
    }
}
impl<T: Hashable + Value> Hashable for crate::Option<T> {
    fn hash(&self) -> u64 {
        match self.get() {
            None => 11,
            Some(a) => mix_hash(a.hash(), 13),
        }
    }
}
impl<T: BEq + Value> BEq for crate::Option<T> {
    fn beq(&self, other: &Self) -> bool {
        match (self.get(), other.get()) {
            (None, None) => true,
            (Some(a), Some(b)) => a.beq(b),
            _ => false,
        }
    }
}
impl<T: Hashable + Value> Hashable for LArray<T> {
    fn hash(&self) -> u64 {
        self.iter().fold(7, |r, a| mix_hash(r, a.hash()))
    }
}
impl<T: BEq + Value> BEq for LArray<T> {
    fn beq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().zip(other.iter()).all(|(a, b)| a.beq(b))
    }
}
impl<T: Hashable + Value> Hashable for crate::List<T> {
    fn hash(&self) -> u64 {
        self.iter().fold(7, |r, a| mix_hash(r, a.hash()))
    }
}
impl<T: BEq + Value> BEq for crate::List<T> {
    fn beq(&self, other: &Self) -> bool {
        let (mut a, mut b) = (self.iter(), other.iter());
        loop {
            match (a.next(), b.next()) {
                (None, None) => return true,
                (Some(x), Some(y)) if x.beq(y) => {}
                _ => return false,
            }
        }
    }
}
impl<A: Hashable + Value, B: Hashable + Value> Hashable for crate::Prod<A, B> {
    fn hash(&self) -> u64 {
        mix_hash(self.fst().hash(), self.snd().hash())
    }
}
impl<A: BEq + Value, B: BEq + Value> BEq for crate::Prod<A, B> {
    fn beq(&self, other: &Self) -> bool {
        self.fst().beq(other.fst()) && self.snd().beq(other.snd())
    }
}
impl<T: crate::BoxedScalar + Hashable + Copy> Hashable for crate::Boxed<T> {
    fn hash(&self) -> u64 {
        self.get().hash()
    }
}
impl<T: crate::BoxedScalar + BEq + Copy> BEq for crate::Boxed<T> {
    fn beq(&self, other: &Self) -> bool {
        self.get().beq(&other.get())
    }
}

// ----- DecidableEq and Ord (Lean/Elab/Deriving/DecEq.lean, Ord.lean) -----

/// `DecidableEq α` (`Decidable` is a `Bool` at run time): the structural equality `deriving
/// DecidableEq` decides. For the base types it agrees with their `BEq`.
pub trait DecEq {
    fn dec_eq(&self, other: &Self) -> bool;
}
/// `decEq a b`, for fields as their getters return them.
pub fn dec_eq<T: DecEq + ?Sized>(a: &T, b: &T) -> bool {
    a.dec_eq(b)
}
impl<T: DecEq + ?Sized> DecEq for &T {
    fn dec_eq(&self, other: &Self) -> bool {
        (**self).dec_eq(*other)
    }
}
macro_rules! dec_eq_as_beq {
    ($($t:ty),*) => {$(
        impl DecEq for $t {
            fn dec_eq(&self, other: &Self) -> bool {
                BEq::beq(self, other)
            }
        }
    )*};
}
dec_eq_as_beq!(Nat, Int, LString, bool, u8, u16, u32, u64, usize, Name);
impl<T: DecEq + Value> DecEq for crate::Option<T> {
    fn dec_eq(&self, other: &Self) -> bool {
        match (self.get(), other.get()) {
            (None, None) => true,
            (Some(a), Some(b)) => a.dec_eq(b),
            _ => false,
        }
    }
}
impl<T: DecEq + Value> DecEq for LArray<T> {
    fn dec_eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().zip(other.iter()).all(|(a, b)| a.dec_eq(b))
    }
}
impl<T: DecEq + Value> DecEq for crate::List<T> {
    fn dec_eq(&self, other: &Self) -> bool {
        let (mut a, mut b) = (self.iter(), other.iter());
        loop {
            match (a.next(), b.next()) {
                (None, None) => return true,
                (Some(x), Some(y)) if x.dec_eq(y) => {}
                _ => return false,
            }
        }
    }
}
impl<A: DecEq + Value, B: DecEq + Value> DecEq for crate::Prod<A, B> {
    fn dec_eq(&self, other: &Self) -> bool {
        self.fst().dec_eq(other.fst()) && self.snd().dec_eq(other.snd())
    }
}
impl<T: crate::BoxedScalar + DecEq + Copy> DecEq for crate::Boxed<T> {
    fn dec_eq(&self, other: &Self) -> bool {
        self.get().dec_eq(&other.get())
    }
}

/// `Ord α`'s `compare` (Init/Data/Ord/Basic.lean): numbers by value, `false < true`, strings by
/// their UTF-8 bytes, `none < some`, lists and arrays lexicographically.
pub trait LeanOrd {
    fn ord(&self, other: &Self) -> core::cmp::Ordering;
}
/// `compare a b`, for fields as their getters return them.
pub fn ord<T: LeanOrd + ?Sized>(a: &T, b: &T) -> core::cmp::Ordering {
    a.ord(b)
}
impl<T: LeanOrd + ?Sized> LeanOrd for &T {
    fn ord(&self, other: &Self) -> core::cmp::Ordering {
        (**self).ord(*other)
    }
}
macro_rules! ord_as_rust {
    ($($t:ty),*) => {$(
        impl LeanOrd for $t {
            fn ord(&self, other: &Self) -> core::cmp::Ordering {
                self.cmp(other)
            }
        }
    )*};
}
ord_as_rust!(bool, u8, u16, u32, u64, usize);
impl LeanOrd for Nat {
    fn ord(&self, other: &Self) -> core::cmp::Ordering {
        self.cmp(other)
    }
}
impl LeanOrd for Int {
    fn ord(&self, other: &Self) -> core::cmp::Ordering {
        self.cmp(other)
    }
}
impl LeanOrd for LString {
    fn ord(&self, other: &Self) -> core::cmp::Ordering {
        self.as_str().as_bytes().cmp(other.as_str().as_bytes())
    }
}
impl<T: LeanOrd + Value> LeanOrd for crate::Option<T> {
    fn ord(&self, other: &Self) -> core::cmp::Ordering {
        match (self.get(), other.get()) {
            (None, None) => core::cmp::Ordering::Equal,
            (None, Some(_)) => core::cmp::Ordering::Less,
            (Some(_), None) => core::cmp::Ordering::Greater,
            (Some(a), Some(b)) => a.ord(b),
        }
    }
}
impl<T: LeanOrd + Value> LeanOrd for LArray<T> {
    fn ord(&self, other: &Self) -> core::cmp::Ordering {
        let (mut a, mut b) = (self.iter(), other.iter());
        loop {
            match (a.next(), b.next()) {
                (None, None) => return core::cmp::Ordering::Equal,
                (None, Some(_)) => return core::cmp::Ordering::Less,
                (Some(_), None) => return core::cmp::Ordering::Greater,
                (Some(x), Some(y)) => match x.ord(y) {
                    core::cmp::Ordering::Equal => {}
                    o => return o,
                },
            }
        }
    }
}
impl<T: LeanOrd + Value> LeanOrd for crate::List<T> {
    fn ord(&self, other: &Self) -> core::cmp::Ordering {
        let (mut a, mut b) = (self.iter(), other.iter());
        loop {
            match (a.next(), b.next()) {
                (None, None) => return core::cmp::Ordering::Equal,
                (None, Some(_)) => return core::cmp::Ordering::Less,
                (Some(_), None) => return core::cmp::Ordering::Greater,
                (Some(x), Some(y)) => match x.ord(y) {
                    core::cmp::Ordering::Equal => {}
                    o => return o,
                },
            }
        }
    }
}
impl<T: crate::BoxedScalar + LeanOrd + Copy> LeanOrd for crate::Boxed<T> {
    fn ord(&self, other: &Self) -> core::cmp::Ordering {
        self.get().ord(&other.get())
    }
}
/// Lean's `Ordering` of a comparison.
pub fn lean_ordering(o: core::cmp::Ordering) -> crate::init::data::ord::basic::Ordering {
    match o {
        core::cmp::Ordering::Less => crate::init::data::ord::basic::Ordering::Lt,
        core::cmp::Ordering::Equal => crate::init::data::ord::basic::Ordering::Eq,
        core::cmp::Ordering::Greater => crate::init::data::ord::basic::Ordering::Gt,
    }
}

// ----- Repr (Lean/Elab/Deriving/Repr.lean; the base instances of Init/Data/Repr.lean) -----

use crate::init::data::format::basic::{FlattenBehavior, Format, FormatApi};

/// The operations of Lean's implementation that `Repr` instances call (`Name.reprPrec`), and the
/// instance objects of the crate that exports them.
pub trait ReprRt {
    /// `reprPrec n prec` for a `Name`.
    fn name_repr(n: &Name, prec: u64) -> Format;
    /// The instance object `decl` (a `Repr` of a field's type: spec 002 FR17, the instance Lean's
    /// deriving handler chose for the field, read from the derived function's kernel value, when
    /// lean-derive has no Rust `Repr` for the field's type: a `def`'s, `Day.Ordinal`'s).
    fn inst(decl: ReprInst) -> lean_obj::Obj;
}

/// The instance objects derived `Repr`s name (`inst = "Std.Time.Day.instReprOrdinal"`), each with its
/// arguments, `_` for what no identifier has. A derive that names another one does not compile, nor does
/// a [`ReprRt::inst`] that lacks one.
#[allow(non_camel_case_types)]
#[derive(Clone, Copy, Debug)]
pub enum ReprInst {
    Std_Time_Day_instReprOrdinal,
    Std_Time_Hour_instReprOrdinal,
    Std_Time_Internal_Bounded_instRepr_int_0_int_365,
    Std_Time_Internal_Bounded_instRepr_int_1_int_365,
    Std_Time_Millisecond_instReprOffset,
    Std_Time_Minute_instReprOrdinal,
    Std_Time_Month_instReprOrdinal,
    Std_Time_Nanosecond_instReprOrdinal,
    Std_Time_Nanosecond_instReprSpan,
    Std_Time_Second_instReprOffset,
    Std_Time_Second_instReprOrdinal_true,
    Std_Time_Week_Aligned_instReprOrdinal,
    Std_Time_Weekday_instReprOrdinal,
    Std_Time_Year_instReprOffset,
    Std_Time_instReprDuration_1,
}

/// ` α inst x` (with `prec`, `reprPrec`) through the instance object `decl` (`ReprRt::inst`).
pub fn repr_via<R: ReprRt>(decl: ReprInst, x: &lean_obj::Obj, prec: u64) -> Format {
    let f = lean_obj::closure::Closure::cast_ref(&R::inst(decl))
        .apply2(x.clone(), Nat::from_u64(prec).into_obj());
    <Format as lean_obj::Value>::from_obj(f)
}

/// `max_prec`.
pub const MAX_PREC: u64 = 1024;

/// `Repr α`.
pub trait Repr {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format;
    /// `ReprAtom α`: a list of atoms fills its lines (`List.repr'`).
    const ATOM: bool = false;
    /// `reprTuple a xs` (`ReprTuple`): a pair flattens its second component.
    fn repr_tuple<R: ReprRt>(&self, xs: &mut Vec<Format>) {
        xs.push(self.repr_prec::<R>(0));
    }
}
/// `reprPrec a prec`, for a field as its getter returns it.
pub fn repr_prec<R: ReprRt, T: Repr + ?Sized>(a: &T, prec: u64) -> Format {
    a.repr_prec::<R>(prec)
}
impl<T: Repr + ?Sized> Repr for &T {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format {
        (**self).repr_prec::<R>(prec)
    }
    const ATOM: bool = T::ATOM;
    fn repr_tuple<R: ReprRt>(&self, xs: &mut Vec<Format>) {
        (**self).repr_tuple::<R>(xs)
    }
}
/// A `Nat` precedence as the instances compare it.
pub fn prec_of(n: &Nat) -> u64 {
    n.to_u64().unwrap_or(u64::MAX)
}
/// `Format.text s` (a string literal coerced to `Format`).
pub fn text(s: &str) -> Format {
    Format::text(LString::new(s))
}
/// `a ++ b`.
pub fn app(a: Format, b: Format) -> Format {
    Format::append(a, b)
}
/// `Format.group f` (all or none).
pub fn group(f: Format) -> Format {
    Format::group(f, FlattenBehavior::AllOrNone)
}
/// `Format.nest n f`.
pub fn nest(n: i64, f: Format) -> Format {
    Format::nest(Int::from_i64(n), f)
}
/// `Format.bracket l f r`.
pub fn bracket(l: &str, f: Format, r: &str) -> Format {
    group(nest(
        l.chars().count() as i64,
        app(app(text(l), f), text(r)),
    ))
}
/// A one-field structure's derived `Repr` (`{ val := 1723 }`), for one stored as its field's
/// scalar (`Lake.Hash`'s `UInt64`), whose own type has no `Repr` of its own in Rust: the field
/// shown as a structure field is (lean-derive's), the precedence unread.
pub fn repr_field1<R: ReprRt, T: Repr>(field: &str, v: &T) -> Format {
    let indent = (field.chars().count() + 4) as i64;
    bracket(
        "{ ",
        app(
            app(text(field), text(" := ")),
            group(nest(indent, v.repr_prec::<R>(0))),
        ),
        " }",
    )
}
/// `Format.bracketFill l f r`.
pub fn bracket_fill(l: &str, f: Format, r: &str) -> Format {
    Format::group(
        nest(l.chars().count() as i64, app(app(text(l), f), text(r))),
        FlattenBehavior::Fill,
    )
}
/// `Repr.addAppParen f prec`.
pub fn add_app_paren(f: Format, prec: u64) -> Format {
    if prec >= MAX_PREC {
        bracket("(", f, ")")
    } else {
        f
    }
}
/// `Format.joinSep fs sep`, with `sep` the one value `"," ++ Format.line`.
pub fn join_sep(fs: Vec<Format>, sep: &Format) -> Format {
    let mut it = fs.into_iter();
    let Some(first) = it.next() else {
        return Format::nil();
    };
    it.fold(first, |acc, f| app(app(acc, sep.clone()), f))
}
pub fn comma_line() -> Format {
    app(text(","), Format::line())
}
/// `Char.quoteCore c inString`.
fn quote_char(c: char, in_string: bool, out: &mut String) {
    match c {
        '\n' => out.push_str("\\n"),
        '\t' => out.push_str("\\t"),
        '\\' => out.push_str("\\\\"),
        '"' => out.push_str("\\\""),
        '\'' if !in_string => out.push_str("\\'"),
        c if (c as u32) <= 31 || c == '\x7f' => {
            let n = c as u32;
            out.push_str(&format!("\\x{:x}{:x}", n / 16, n % 16));
        }
        c => out.push(c),
    }
}
/// `instance : Repr Char` (Init/Data/Repr.lean): `Char.quote c`, the character between single
/// quotes with `Char.quoteCore`'s escapes; for a `Char` stored as its `u32` (`#[lean(char)]`).
pub fn repr_char(c: impl std::borrow::Borrow<u32>) -> Format {
    text(&char_quote(*c.borrow()))
}
/// `Char.quote c` (Init/Data/Repr.lean) of a `Char`'s `u32`.
pub fn char_quote(c: u32) -> String {
    let c = char::from_u32(c).unwrap_or('\u{FFFD}');
    let mut out = String::from("'");
    quote_char(c, false, &mut out);
    out.push('\'');
    out
}
/// `String.quote s`.
pub fn string_quote(s: &str) -> String {
    if s.is_empty() {
        return "\"\"".to_owned();
    }
    let mut out = String::from("\"");
    for c in s.chars() {
        quote_char(c, true, &mut out);
    }
    out.push('"');
    out
}

impl Repr for Nat {
    fn repr_prec<R: ReprRt>(&self, _: u64) -> Format {
        text(&self.to_string())
    }
    const ATOM: bool = true;
}
impl Repr for Int {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format {
        let t = text(&self.to_string());
        if *self < Int::from_i64(0) {
            add_app_paren(t, prec)
        } else {
            t
        }
    }
    const ATOM: bool = true;
}
impl Repr for LString {
    fn repr_prec<R: ReprRt>(&self, _: u64) -> Format {
        text(&string_quote(self.as_str()))
    }
    const ATOM: bool = true;
}
impl Repr for bool {
    fn repr_prec<R: ReprRt>(&self, _: u64) -> Format {
        text(if *self { "true" } else { "false" })
    }
    const ATOM: bool = true;
}
macro_rules! scalar_repr {
    ($($t:ty),*) => {$(
        /// `repr n.toNat`.
        impl Repr for $t {
            fn repr_prec<R: ReprRt>(&self, _: u64) -> Format {
                text(&self.to_string())
            }
            const ATOM: bool = true;
        }
    )*};
}
scalar_repr!(u8, u16, u32, u64, usize);
impl Repr for Name {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format {
        R::name_repr(self, prec)
    }
}
impl<T: Repr + Value> Repr for crate::Option<T> {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format {
        match self.get() {
            None => text("none"),
            Some(a) => add_app_paren(app(text("some "), a.repr_prec::<R>(MAX_PREC)), prec),
        }
    }
}
impl<T: Repr + Value> Repr for crate::List<T> {
    fn repr_prec<R: ReprRt>(&self, _: u64) -> Format {
        let fs: Vec<Format> = self.iter().map(|a| a.repr_prec::<R>(0)).collect();
        if fs.is_empty() {
            return text("[]");
        }
        let body = join_sep(fs, &comma_line());
        if T::ATOM {
            bracket_fill("[", body, "]")
        } else {
            bracket("[", body, "]")
        }
    }
}
impl<T: Repr + Value> Repr for LArray<T> {
    fn repr_prec<R: ReprRt>(&self, _: u64) -> Format {
        if self.is_empty() {
            return text("#[]");
        }
        let fs: Vec<Format> = self.iter().map(|a| a.repr_prec::<R>(0)).collect();
        bracket_fill("#[", join_sep(fs, &comma_line()), "]")
    }
}
impl<A: Repr + Value, B: Repr + Value> Repr for crate::Prod<A, B> {
    fn repr_prec<R: ReprRt>(&self, _: u64) -> Format {
        let mut xs = vec![self.fst().repr_prec::<R>(0)];
        self.snd().repr_tuple::<R>(&mut xs);
        bracket("(", join_sep(xs, &comma_line()), ")")
    }
    /// `Prod.reprTuple (a, b) xs = reprTuple b (repr a :: xs)`.
    fn repr_tuple<R: ReprRt>(&self, xs: &mut Vec<Format>) {
        xs.push(self.fst().repr_prec::<R>(0));
        self.snd().repr_tuple::<R>(xs);
    }
}
impl<T: crate::BoxedScalar + Repr + Copy> Repr for crate::Boxed<T> {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format {
        self.get().repr_prec::<R>(prec)
    }
    const ATOM: bool = T::ATOM;
}

/// `Inhabited`: a type's default value, as `deriving Inhabited` builds it (lean-derive, spec 002
/// FR17).
pub trait Inhabited: Sized {
    fn default_value() -> Self;
}

/// `opt k x?` for an optional field whose value reaches its JSON through a wrapper (`via`: a
/// one-field structure over a scalar, boxed inside the option).
pub fn opt_via<R: JsonRt, S: crate::BoxedScalar, W: ToJson + From<S>>(
    k: &str,
    v: &crate::Option<crate::Boxed<S>>,
) -> Vec<(LString, Json)> {
    use crate::BoxedApi;
    match v.get() {
        Some(b) => vec![(LString::new(k), W::from(b.get()).to_json::<R>())],
        None => Vec::new(),
    }
}
/// `toJson x` of an option (not a `?` field) through a wrapper: `null` for `none`.
pub fn opt_json_via<R: JsonRt, S: crate::BoxedScalar, W: ToJson + From<S>>(
    v: &crate::Option<crate::Boxed<S>>,
) -> Json {
    use crate::BoxedApi;
    match v.get() {
        Some(b) => W::from(b.get()).to_json::<R>(),
        None => Json::null(),
    }
}
/// `getObjValAs? j (Option α) k` through a wrapper: `null` (or no such property) is `none`.
pub fn get_opt_via<R: JsonRt, S: crate::BoxedScalar, W: FromJson + Into<S>>(
    j: &Json,
    k: &str,
) -> Result<crate::Option<crate::Boxed<S>>, LString> {
    use crate::BoxedApi;
    let v = R::get_obj_val_d(j, k);
    if matches!(v.view(), JsonView::Null) {
        return Ok(crate::Option::none());
    }
    W::from_json::<R>(&v).map(|w| crate::Option::some(crate::Boxed::new(w.into())))
}

#[cfg(test)]
mod char_tests {
    /// spec 016: a `Char` field's derived `Repr` is `Char.quote`'s: between single quotes,
    /// `Char.quoteCore`'s escapes outside a string (the quote itself escaped, control characters
    /// as `\xHH`).
    #[test]
    fn a_char_s_repr_is_char_quote() {
        assert_eq!(super::char_quote('a' as u32), "'a'");
        assert_eq!(super::char_quote('\n' as u32), "'\\n'");
        assert_eq!(super::char_quote('\'' as u32), "'\\''");
        assert_eq!(super::char_quote('"' as u32), "'\\\"'");
        assert_eq!(super::char_quote(0x7f), "'\\x7f'");
        assert_eq!(super::char_quote('λ' as u32), "'λ'");
    }
}
