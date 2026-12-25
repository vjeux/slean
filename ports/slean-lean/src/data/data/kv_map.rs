//! Lean/Data/KVMap.lean: a `KVMap` is its entry list (`List (Name × DataValue)`, one field);
//! `DataValue`'s constructors are `ofString`, `ofBool`, `ofName`, `ofNat`, `ofInt`, `ofSyntax`.
//! `DataValue`'s derived `BEq` and `toString` stay Lean's.

use lean_obj::closure::Closure;
use lean_obj::{Int, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, Syntax};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, DataValueView, KVMap};
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_rt::containers::key::Key;

type LOption<T> = lean_types::Option<T>;
type Entries = List<Prod<Name, DataValue>>;

fn entries(m: &KVMap) -> &Entries {
    Entries::cast_ref(m.as_obj())
}

/// Whether an entry is a syntax, which has its places in the file with it.
pub(crate) fn holds_a_syntax(m: &KVMap) -> bool {
    entries(m).iter().any(|entry| is_syntax(entry.snd()))
}
pub(crate) fn is_syntax(v: &DataValue) -> bool {
    matches!(v.view(), DataValueView::OfSyntax { .. })
}

fn find_in<'a>(m: &'a Entries, k: &Name) -> Option<&'a DataValue> {
    m.iter().find(|p| p.fst().key_eq(k)).map(|p| p.snd())
}

/// `mkBoolDataValueEx b` (`lean_mk_bool_data_value`).
#[lean_obj::lean_export("Lean.mkBoolDataValueEx", symbol = "lean_mk_bool_data_value", boxed)]
pub fn mk_bool_data_value_ex(b: bool) -> DataValue {
    DataValue::of_bool(b)
}
/// `DataValue.getBoolEx v` (`lean_data_value_bool`).
#[lean_obj::lean_export("Lean.DataValue.getBoolEx", symbol = "lean_data_value_bool", boxed)]
pub fn get_bool_ex(v: DataValue) -> bool {
    matches!(v.view(), DataValueView::OfBool { v: true })
}
/// `DataValue.sameCtor a b`.
#[lean_obj::lean_export("Lean.DataValue.sameCtor", boxed)]
pub fn same_ctor(a: &DataValue, b: &DataValue) -> bool {
    fn tag(v: &DataValue) -> u8 {
        match v.view() {
            DataValueView::OfString { .. } => 0,
            DataValueView::OfBool { .. } => 1,
            DataValueView::OfName { .. } => 2,
            DataValueView::OfNat { .. } => 3,
            DataValueView::OfInt { .. } => 4,
            DataValueView::OfSyntax { .. } => 5,
            _ => 6,
        }
    }
    tag(a) == tag(b)
}
/// `KVMap.empty`.
#[lean_obj::lean_export("Lean.KVMap.empty", module = "Lean.Data.KVMap")]
pub fn empty() -> KVMap {
    KVMap::from_obj(Entries::nil().into_obj())
}
/// `KVMap.isEmpty m`.
#[lean_obj::lean_export("Lean.KVMap.isEmpty", boxed)]
pub fn is_empty(m: &KVMap) -> bool {
    entries(m).is_nil()
}
/// `KVMap.size m`.
#[lean_obj::lean_export("Lean.KVMap.size", boxed)]
pub fn size(m: &KVMap) -> Nat {
    Nat::from_u64(entries(m).len() as u64)
}
/// `KVMap.findCore m k`: the first entry whose key is `k`.
#[lean_obj::lean_export("Lean.KVMap.findCore", boxed)]
pub fn find_core(m: &Entries, k: &Name) -> LOption<DataValue> {
    LOption::from_option(find_in(m, k).cloned())
}
/// `KVMap.find m k`.
#[lean_obj::lean_export("Lean.KVMap.find", boxed)]
pub fn find(m: &KVMap, k: &Name) -> LOption<DataValue> {
    LOption::from_option(find_in(entries(m), k).cloned())
}
/// `KVMap.findD m k d₀`.
#[lean_obj::lean_export("Lean.KVMap.findD", boxed)]
pub fn find_d(m: &KVMap, k: &Name, d0: &DataValue) -> DataValue {
    find_in(entries(m), k).unwrap_or(d0).clone()
}
/// `KVMap.insertCore m k v`: the first entry of `k` keeps its key and gets `v`, else `(k, v)`
/// is appended.
#[lean_obj::lean_export("Lean.KVMap.insertCore")]
pub fn insert_core(m: Entries, k: Name, v: DataValue) -> Entries {
    let mut items: Vec<Prod<Name, DataValue>> = m.iter().cloned().collect();
    match items.iter().position(|p| p.fst().key_eq(&k)) {
        Some(i) => {
            let key = items[i].fst().clone();
            items[i] = Prod::new(key, v);
        }
        None => items.push(Prod::new(k, v)),
    }
    List::from_vec(items)
}
/// `KVMap.insert m k v`.
#[lean_obj::lean_export("Lean.KVMap.insert")]
pub fn insert(m: KVMap, k: Name, v: DataValue) -> KVMap {
    let e = Entries::from_obj(m.into_obj());
    KVMap::from_obj(insert_core(e, k, v).into_obj())
}
/// `KVMap.contains m n`.
#[lean_obj::lean_export("Lean.KVMap.contains", boxed)]
pub fn contains(m: &KVMap, n: &Name) -> bool {
    find_in(entries(m), n).is_some()
}
/// `KVMap.erase m k`: every entry of `k` removed.
#[lean_obj::lean_export("Lean.KVMap.erase", boxed)]
pub fn erase(m: KVMap, k: &Name) -> KVMap {
    let items: Vec<Prod<Name, DataValue>> = entries(&m)
        .iter()
        .filter(|p| !p.fst().key_eq(k))
        .cloned()
        .collect();
    KVMap::from_obj(List::from_vec(items).into_obj())
}
/// `KVMap.getString m k defVal`.
#[lean_obj::lean_export("Lean.KVMap.getString", boxed)]
pub fn get_string(m: &KVMap, k: &Name, def_val: &LString) -> LString {
    match find_in(entries(m), k).map(|v| v.view()) {
        Some(DataValueView::OfString { v }) => v.clone(),
        _ => def_val.clone(),
    }
}
/// `KVMap.getNat m k defVal`.
#[lean_obj::lean_export("Lean.KVMap.getNat", boxed)]
pub fn get_nat(m: &KVMap, k: &Name, def_val: &Nat) -> Nat {
    match find_in(entries(m), k).map(|v| v.view()) {
        Some(DataValueView::OfNat { v }) => v.clone(),
        _ => def_val.clone(),
    }
}
/// `KVMap.getInt m k defVal`.
#[lean_obj::lean_export("Lean.KVMap.getInt", boxed)]
pub fn get_int(m: &KVMap, k: &Name, def_val: &Int) -> Int {
    match find_in(entries(m), k).map(|v| v.view()) {
        Some(DataValueView::OfInt { v }) => v.clone(),
        _ => def_val.clone(),
    }
}
/// `KVMap.getBool m k defVal`.
#[lean_obj::lean_export("Lean.KVMap.getBool", boxed)]
pub fn get_bool(m: &KVMap, k: &Name, def_val: bool) -> bool {
    match find_in(entries(m), k).map(|v| v.view()) {
        Some(DataValueView::OfBool { v }) => v,
        _ => def_val,
    }
}
/// `KVMap.getName m k defVal`.
#[lean_obj::lean_export("Lean.KVMap.getName", boxed)]
pub fn get_name(m: &KVMap, k: &Name, def_val: &Name) -> Name {
    match find_in(entries(m), k).map(|v| v.view()) {
        Some(DataValueView::OfName { v }) => v.clone(),
        _ => def_val.clone(),
    }
}
/// `KVMap.getSyntax m k defVal`.
#[lean_obj::lean_export("Lean.KVMap.getSyntax", boxed)]
pub fn get_syntax(m: &KVMap, k: &Name, def_val: &Syntax) -> Syntax {
    match find_in(entries(m), k).map(|v| v.view()) {
        Some(DataValueView::OfSyntax { v }) => v.clone(),
        _ => def_val.clone(),
    }
}
/// `KVMap.setString m k v`.
#[lean_obj::lean_export("Lean.KVMap.setString")]
pub fn set_string(m: KVMap, k: Name, v: LString) -> KVMap {
    insert(m, k, DataValue::of_string(v))
}
/// `KVMap.setNat m k v`.
#[lean_obj::lean_export("Lean.KVMap.setNat")]
pub fn set_nat(m: KVMap, k: Name, v: Nat) -> KVMap {
    insert(m, k, DataValue::of_nat(v))
}
/// `KVMap.setInt m k v`.
#[lean_obj::lean_export("Lean.KVMap.setInt")]
pub fn set_int(m: KVMap, k: Name, v: Int) -> KVMap {
    insert(m, k, DataValue::of_int(v))
}
/// `KVMap.setBool m k v`.
#[lean_obj::lean_export("Lean.KVMap.setBool", boxed)]
pub fn set_bool(m: KVMap, k: Name, v: bool) -> KVMap {
    insert(m, k, DataValue::of_bool(v))
}
/// `KVMap.setName m k v`.
#[lean_obj::lean_export("Lean.KVMap.setName")]
pub fn set_name(m: KVMap, k: Name, v: Name) -> KVMap {
    insert(m, k, DataValue::of_name(v))
}
/// `KVMap.setSyntax m k v`.
#[lean_obj::lean_export("Lean.KVMap.setSyntax")]
pub fn set_syntax(m: KVMap, k: Name, v: Syntax) -> KVMap {
    insert(m, k, DataValue::of_syntax(v))
}
/// `KVMap.updateString m k f`.
#[lean_obj::lean_export("Lean.KVMap.updateString")]
pub fn update_string(m: KVMap, k: Name, f: Obj) -> KVMap {
    let f = Closure::from_obj(f);
    let old = get_string(&m, &k, &LString::new(""));
    let v = LString::from_obj(f.into_apply1(old.into_obj()));
    insert(m, k, DataValue::of_string(v))
}
/// `KVMap.updateNat m k f`.
#[lean_obj::lean_export("Lean.KVMap.updateNat")]
pub fn update_nat(m: KVMap, k: Name, f: Obj) -> KVMap {
    let f = Closure::from_obj(f);
    let old = get_nat(&m, &k, &Nat::from_u64(0));
    let v = Nat::from_obj(f.into_apply1(old.into_obj()));
    insert(m, k, DataValue::of_nat(v))
}
/// `KVMap.updateInt m k f`.
#[lean_obj::lean_export("Lean.KVMap.updateInt")]
pub fn update_int(m: KVMap, k: Name, f: Obj) -> KVMap {
    let f = Closure::from_obj(f);
    let old = get_int(&m, &k, &Int::from_i64(0));
    let v = Int::from_obj(f.into_apply1(old.into_obj()));
    insert(m, k, DataValue::of_int(v))
}
/// `KVMap.updateBool m k f`.
#[lean_obj::lean_export("Lean.KVMap.updateBool")]
pub fn update_bool(m: KVMap, k: Name, f: Obj) -> KVMap {
    let f = Closure::from_obj(f);
    let old = get_bool(&m, &k, false);
    let v = f.into_apply1(Obj::boxed(old as usize)).unbox() == Some(1);
    insert(m, k, DataValue::of_bool(v))
}
/// `KVMap.updateName m k f`.
#[lean_obj::lean_export("Lean.KVMap.updateName")]
pub fn update_name(m: KVMap, k: Name, f: Obj) -> KVMap {
    let f = Closure::from_obj(f);
    let old = get_name(&m, &k, &Name::anonymous());
    let v = Name::from_obj(f.into_apply1(old.into_obj()));
    insert(m, k, DataValue::of_name(v))
}
/// `KVMap.updateSyntax m k f`: the default is `Syntax.missing`.
#[lean_obj::lean_export("Lean.KVMap.updateSyntax")]
pub fn update_syntax(m: KVMap, k: Name, f: Obj) -> KVMap {
    let f = Closure::from_obj(f);
    let old = get_syntax(&m, &k, &Syntax::from_obj(Obj::boxed(0)));
    let v = Syntax::from_obj(f.into_apply1(old.into_obj()));
    insert(m, k, DataValue::of_syntax(v))
}
/// `DataValue`'s derived `==` (Lean's).
fn data_value_eq(a: &DataValue, b: &DataValue) -> bool {
    ::lean_types::lean::data::kv_map::lean_inst_beq_data_value_beq::<crate::data::derive_rt::Rt>(
        a, b,
    )
}
/// `KVMap.subsetAux m₁ m₂`.
#[lean_obj::lean_export("Lean.KVMap.subsetAux", boxed)]
pub fn subset_aux(m1: &Entries, m2: &KVMap) -> bool {
    m1.iter().all(|p| match find_in(entries(m2), p.fst()) {
        Some(v2) => data_value_eq(p.snd(), v2),
        None => false,
    })
}
/// `KVMap.subset m₁ m₂`.
#[lean_obj::lean_export("Lean.KVMap.subset", boxed)]
pub fn subset(m1: &KVMap, m2: &KVMap) -> bool {
    subset_aux(entries(m1), m2)
}
/// `KVMap.eqv m₁ m₂`.
#[lean_obj::lean_export("Lean.KVMap.eqv", boxed)]
pub fn eqv(m1: &KVMap, m2: &KVMap) -> bool {
    subset(m1, m2) && subset(m2, m1)
}
/// `KVMap.mergeBy mergeFn l r`: `r`'s entries in order, merged into `l`.
#[lean_obj::lean_export("Lean.KVMap.mergeBy", boxed)]
pub fn merge_by(merge_fn: Obj, l: KVMap, r: &KVMap) -> KVMap {
    let merge_fn = Closure::from_obj(merge_fn);
    let mut result = l;
    for p in entries(r).iter() {
        let (k, vr) = (p.fst(), p.snd());
        let v = match find_in(entries(&result), k) {
            Some(vl) => DataValue::from_obj(merge_fn.clone().into_apply3(
                k.clone().into_obj(),
                vl.clone().into_obj(),
                vr.clone().into_obj(),
            )),
            None => vr.clone(),
        };
        result = insert(result, k.clone(), v);
    }
    result
}

/// `DataValue.beqExp a b` (`lean_data_value_beq`): the derived `BEq`.
#[lean_obj::lean_export("Lean.DataValue.beqExp", symbol = "lean_data_value_beq", boxed)]
pub fn data_value_beq_exp(
    a: lean_types::lean::data::kv_map::DataValue,
    b: lean_types::lean::data::kv_map::DataValue,
) -> bool {
    ::lean_types::lean::data::kv_map::lean_inst_beq_data_value_beq::<crate::data::derive_rt::Rt>(
        &a, &b,
    )
}

/// `DataValue.str v` (src/Lean/Data/KVMap.lean): the value's `toString` (a string as itself).
#[lean_obj::lean_export("Lean.DataValue.str", symbol = "lean_data_value_to_string")]
pub fn data_value_str(v: DataValue) -> LString {
    match v.view() {
        DataValueView::OfString { v } => v.clone(),
        DataValueView::OfBool { v } => LString::new(if v { "true" } else { "false" }),
        DataValueView::OfName { v } => {
            slean_init::core_data::init::data::to_string::name::name_to_string(v.clone(), true)
        }
        DataValueView::OfNat { v } => LString::new(&v.to_string()),
        DataValueView::OfInt { v } => LString::new(&v.to_string()),
        DataValueView::OfSyntax { v } => {
            let inst = slean_init::lean_globals::init::data::format::syntax::INST_TO_STRING.get();
            LString::from_obj(
                lean_obj::closure::Closure::cast_ref(inst.as_obj()).apply1(v.clone().into_obj()),
            )
        }
    }
}

/// A `KVMap.Value α` instance's `(toDataValue, ofDataValue?)` (a two-field structure).
fn value_methods(inst: &Obj) -> (Closure, Closure) {
    let c = inst.ctor().expect("a KVMap.Value instance");
    (
        Closure::cast_ref(c.field(0)).clone(),
        Closure::cast_ref(c.field(1)).clone(),
    )
}

/// `KVMap.get? m k` (src/Lean/Data/KVMap.lean): `m.find k |>.bind Value.ofDataValue?`.
#[lean_obj::lean_export("Lean.KVMap.get?", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed), red_arg_boxed)]
pub fn kv_get_q(inst: lean_types::lean::data::kv_map::Value<Obj>, m: &KVMap, k: &Name) -> Obj {
    match find(m, k).get() {
        None => lean_types::Option::<Obj>::none().into_obj(),
        Some(v) => value_methods(inst.as_obj()).1.apply1(v.clone().into_obj()),
    }
}

/// `KVMap.get m k defVal`: `m.get? k |>.getD defVal`.
#[lean_obj::lean_export("Lean.KVMap.get", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed), red_arg_boxed)]
pub fn kv_get(
    inst: lean_types::lean::data::kv_map::Value<Obj>,
    m: &KVMap,
    k: &Name,
    def_val: &Obj,
) -> Obj {
    let r = kv_get_q(inst, m, k);
    match lean_types::Option::<Obj>::cast_ref(&r).get() {
        Some(a) => a.clone(),
        None => def_val.clone(),
    }
}

/// `KVMap.set m k v`: `m.insert k (Value.toDataValue v)`.
#[lean_obj::lean_export("Lean.KVMap.set", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn kv_set(
    inst: lean_types::lean::data::kv_map::Value<Obj>,
    m: KVMap,
    k: Name,
    v: Obj,
) -> KVMap {
    let dv = DataValue::from_obj(value_methods(inst.as_obj()).0.apply1(v));
    insert(m, k, dv)
}

/// `KVMap.update m k f`: `m.set k a` when `f (m.get? k)` is `some a`, `m.erase k` otherwise.
#[lean_obj::lean_export("Lean.KVMap.update", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn kv_update(
    inst: lean_types::lean::data::kv_map::Value<Obj>,
    m: KVMap,
    k: Name,
    f: Obj,
) -> KVMap {
    let cur = kv_get_q(inst.clone(), &m, &k);
    let r = Closure::from_obj(f).into_apply1(cur);
    match lean_types::Option::<Obj>::cast_ref(&r).get() {
        Some(a) => kv_set(inst, m, k, a.clone()),
        None => erase(m, &k),
    }
}

/// `Expr.setOption e optionName val` (src/Lean/Expr.lean): `mkMData (MData.empty.set optionName
/// val) e`.
#[lean_obj::lean_export("Lean.Expr.setOption", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn expr_set_option(
    e: lean_types::lean::expr::Expr,
    option_name: Name,
    inst: lean_types::lean::data::kv_map::Value<Obj>,
    val: Obj,
) -> lean_types::lean::expr::Expr {
    crate::data::vocab::expr::mk_mdata(kv_set(inst, empty(), option_name, val), e)
}

/// `instCoeStringDataValue`'s `coe` (`.ofString`; the lambda's raw form).
#[lean_obj::lean_export("Lean.instCoeStringDataValue._lam_0")]
pub fn coe_string(v: Obj) -> Obj {
    DataValue::of_string(LString::from_obj(v)).into_obj()
}
/// `instCoeBoolDataValue`'s `coe` (`.ofBool`).
#[lean_obj::lean_export("Lean.instCoeBoolDataValue._lam_0", boxed)]
pub fn coe_bool(v: u8) -> Obj {
    DataValue::of_bool(v != 0).into_obj()
}
/// `instCoeNameDataValue`'s `coe` (`.ofName`).
#[lean_obj::lean_export("Lean.instCoeNameDataValue._lam_0")]
pub fn coe_name(v: Obj) -> Obj {
    DataValue::of_name(Name::from_obj(v)).into_obj()
}
/// `instCoeNatDataValue`'s `coe` (`.ofNat`).
#[lean_obj::lean_export("Lean.instCoeNatDataValue._lam_0")]
pub fn coe_nat(v: Obj) -> Obj {
    DataValue::of_nat(Nat::from_obj(v)).into_obj()
}
/// `instCoeIntDataValue`'s `coe` (`.ofInt`).
#[lean_obj::lean_export("Lean.instCoeIntDataValue._lam_0")]
pub fn coe_int(v: Obj) -> Obj {
    DataValue::of_int(Int::from_obj(v)).into_obj()
}

/// `instValueDataValue`'s `ofDataValue? := some`.
#[lean_obj::lean_export("Lean.KVMap.instValueDataValue._lam_0")]
pub fn value_data_value_of(v: Obj) -> Obj {
    LOption::some(v).into_obj()
}
/// `instValueBool`'s `ofDataValue?`.
#[lean_obj::lean_export("Lean.KVMap.instValueBool._lam_1", boxed)]
pub fn value_bool_of(v: &Obj) -> Obj {
    match DataValue::cast_ref(v).view() {
        DataValueView::OfBool { v } => LOption::some(lean_types::Boxed::new(v)).into_obj(),
        _ => LOption::<lean_types::Boxed<bool>>::none().into_obj(),
    }
}
/// `instValueNat`'s `ofDataValue?`.
#[lean_obj::lean_export("Lean.KVMap.instValueNat._lam_1")]
pub fn value_nat_of(v: Obj) -> Obj {
    match DataValue::cast_ref(&v).view() {
        DataValueView::OfNat { v } => LOption::some(v.clone()).into_obj(),
        _ => LOption::<Nat>::none().into_obj(),
    }
}
/// `instValueInt`'s `ofDataValue?`.
#[lean_obj::lean_export("Lean.KVMap.instValueInt._lam_1")]
pub fn value_int_of(v: Obj) -> Obj {
    match DataValue::cast_ref(&v).view() {
        DataValueView::OfInt { v } => LOption::some(v.clone()).into_obj(),
        _ => LOption::<Int>::none().into_obj(),
    }
}
/// `instValueName`'s `ofDataValue?`.
#[lean_obj::lean_export("Lean.KVMap.instValueName._lam_1")]
pub fn value_name_of(v: Obj) -> Obj {
    match DataValue::cast_ref(&v).view() {
        DataValueView::OfName { v } => LOption::some(v.clone()).into_obj(),
        _ => LOption::<Name>::none().into_obj(),
    }
}
/// `instValueString`'s `ofDataValue?`.
#[lean_obj::lean_export("Lean.KVMap.instValueString._lam_1")]
pub fn value_string_of(v: Obj) -> Obj {
    match DataValue::cast_ref(&v).view() {
        DataValueView::OfString { v } => LOption::some(v.clone()).into_obj(),
        _ => LOption::<LString>::none().into_obj(),
    }
}

// The `Value` instances: `Value.mk` of native closures of the `coe` functions above (`id` for
// `DataValue`) and of their `ofDataValue?` functions (spec 016: built from exported
// functions, never Rust closures).
lean_obj::import! {
    pap fn id_pap(erased: Obj) -> Closure = "l_id___boxed" / 2;
    pap fn coe_string_pap() -> Closure = "l_Lean_instCoeStringDataValue___lam__0" / 1;
    pap fn coe_bool_pap() -> Closure = "l_Lean_instCoeBoolDataValue___lam__0___boxed" / 1;
    pap fn coe_name_pap() -> Closure = "l_Lean_instCoeNameDataValue___lam__0" / 1;
    pap fn coe_nat_pap() -> Closure = "l_Lean_instCoeNatDataValue___lam__0" / 1;
    pap fn coe_int_pap() -> Closure = "l_Lean_instCoeIntDataValue___lam__0" / 1;
    pap fn value_data_value_of_pap() -> Closure = "l_Lean_KVMap_instValueDataValue___lam__0" / 1;
    pap fn value_bool_of_pap() -> Closure = "l_Lean_KVMap_instValueBool___lam__1___boxed" / 1;
    pap fn value_nat_of_pap() -> Closure = "l_Lean_KVMap_instValueNat___lam__1" / 1;
    pap fn value_int_of_pap() -> Closure = "l_Lean_KVMap_instValueInt___lam__1" / 1;
    pap fn value_name_of_pap() -> Closure = "l_Lean_KVMap_instValueName___lam__1" / 1;
    pap fn value_string_of_pap() -> Closure = "l_Lean_KVMap_instValueString___lam__1" / 1;
}

fn value_inst(to: Closure, of: Closure) -> lean_types::lean::data::kv_map::Value<Obj> {
    use lean_types::lean::data::kv_map::ValueApi as _;
    lean_types::lean::data::kv_map::Value::mk(to.into_obj(), of.into_obj())
}

/// `KVMap.instValueDataValue`.
#[lean_obj::lean_export("Lean.KVMap.instValueDataValue", module = "Lean.Data.KVMap")]
pub fn inst_value_data_value() -> lean_types::lean::data::kv_map::Value<Obj> {
    value_inst(id_pap(Obj::boxed(0)), value_data_value_of_pap())
}
/// `KVMap.instValueBool`.
#[lean_obj::lean_export("Lean.KVMap.instValueBool", module = "Lean.Data.KVMap")]
pub fn inst_value_bool() -> lean_types::lean::data::kv_map::Value<Obj> {
    value_inst(coe_bool_pap(), value_bool_of_pap())
}
/// `KVMap.instValueNat`.
#[lean_obj::lean_export("Lean.KVMap.instValueNat", module = "Lean.Data.KVMap")]
pub fn inst_value_nat() -> lean_types::lean::data::kv_map::Value<Obj> {
    value_inst(coe_nat_pap(), value_nat_of_pap())
}
/// `KVMap.instValueInt`.
#[lean_obj::lean_export("Lean.KVMap.instValueInt", module = "Lean.Data.KVMap")]
pub fn inst_value_int() -> lean_types::lean::data::kv_map::Value<Obj> {
    value_inst(coe_int_pap(), value_int_of_pap())
}
/// `KVMap.instValueName`.
#[lean_obj::lean_export("Lean.KVMap.instValueName", module = "Lean.Data.KVMap")]
pub fn inst_value_name() -> lean_types::lean::data::kv_map::Value<Obj> {
    value_inst(coe_name_pap(), value_name_of_pap())
}
/// `KVMap.instValueString`.
#[lean_obj::lean_export("Lean.KVMap.instValueString", module = "Lean.Data.KVMap")]
pub fn inst_value_string() -> lean_types::lean::data::kv_map::Value<Obj> {
    value_inst(coe_string_pap(), value_string_of_pap())
}

/// The compiled lambdas of KVMap.lean's and Format.lean's hand-written instances, and
/// `formatKVMap`. The instance objects are FR46 generated constants (paps of these), so the
/// all-Rust link needs them (spec 016).
pub mod instance_lambdas {
    use super::*;
    use lean_types::init::data::format::basic::Format;

    /// `instance : ToFormat DataValue` (Format.lean:57): a string as its `repr`, a Boolean,
    /// a name after a backquote (`Name.toString` escaped), a number or integer as its `repr`, and
    /// syntax through `Syntax.formatStx` (no depth limit, no source info).
    pub fn format_data_value(v: &DataValue) -> Format {
        match v.view() {
            DataValueView::OfString { v } => Format::text(
                slean_init::core_data::init::data::repr::string_quote(v.clone()),
            ),
            DataValueView::OfBool { v } => {
                Format::text(LString::new(if v { "true" } else { "false" }))
            }
            DataValueView::OfName { v } => Format::append(
                Format::text(LString::new("`")),
                Format::text(
                    slean_init::core_data::init::data::to_string::name::name_to_string(
                        v.clone(),
                        true,
                    ),
                ),
            ),
            DataValueView::OfNat { v } => Format::text(LString::new(&v.to_string())),
            DataValueView::OfInt { v } => Format::text(LString::new(&v.to_string())),
            DataValueView::OfSyntax { v } => {
                slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                    v.clone(),
                    lean_types::Option::none(),
                    false,
                )
            }
        }
    }

    /// `instToFormatDataValue._lam_0 v`.
    #[lean_obj::lean_export("Lean.instToFormatDataValue._lam_0")]
    pub fn inst_to_format_data_value(v: Obj) -> Obj {
        format_data_value(&DataValue::from_obj(v)).into_obj()
    }

    /// `instToFormatProdNameDataValue._lam_0 (n, v)` (Format.lean:66): `format n ++ " := " ++
    /// format v`, the name escaped.
    pub fn format_name_data_value(p: &Prod<Name, DataValue>) -> Format {
        use lean_types::ProdApi as _;
        let n = Format::text(
            slean_init::core_data::init::data::to_string::name::name_to_string(
                p.fst().clone(),
                true,
            ),
        );
        Format::append(
            Format::append(n, Format::text(LString::new(" := "))),
            format_data_value(p.snd()),
        )
    }

    /// `instToFormatProdNameDataValue._lam_0`.
    #[lean_obj::lean_export("Lean.instToFormatProdNameDataValue._lam_0")]
    pub fn inst_to_format_prod_name_data_value(p: Obj) -> Obj {
        format_name_data_value(&Prod::<Name, DataValue>::from_obj(p)).into_obj()
    }

    /// `formatKVMap m` (Format.lean:73): `sbracket (Format.joinSep m.entries ", ")`.
    #[lean_obj::lean_export("Lean.formatKVMap")]
    pub fn format_kv_map(m: KVMap) -> Format {
        // `KVMap` is a one-field structure, so the map is its entry list.
        let entries = List::<Prod<Name, DataValue>>::from_obj(m.into_obj());
        let mut out: Option<Format> = None;
        for e in entries.iter() {
            let f = format_name_data_value(e);
            out = Some(match out {
                None => f,
                Some(acc) => {
                    Format::append(Format::append(acc, Format::text(LString::new(", "))), f)
                }
            });
        }
        let body = out.unwrap_or_else(Format::nil);
        slean_init::core_data::init::data::format::basic::sbracket(body)
    }

    /// `KVMap.instToString._lam_0 inst m` (KVMap.lean:75): `toString m.entries`, the list's
    /// `ToString` given its element instance (Init's `List.toString`).
    #[lean_obj::lean_export("Lean.KVMap.instToString._lam_0")]
    pub fn kv_map_to_string(inst: Obj, m: Obj) -> Obj {
        list_to_string_red_arg(inst, m)
    }

    lean_obj::import! {
        /// Init's `List.toString` without its erased type (`_redArg`): the instance and the list,
        /// both owned.
        fn list_to_string_red_arg(inst: Obj, l: Obj) -> Obj = "l_List_toString___redArg";
    }

    /// `KVMap.instValueSyntax._lam_1 v` (KVMap.lean:269): `ofDataValue?`, the syntax of
    /// `.ofSyntax s`, else `none`.
    #[lean_obj::lean_export("Lean.KVMap.instValueSyntax._lam_1")]
    pub fn of_data_value_syntax(v: Obj) -> Obj {
        match DataValue::cast_ref(&v).view() {
            DataValueView::OfSyntax { v } => lean_types::Option::some(v.clone()).into_obj(),
            _ => lean_types::Option::<Syntax>::none().into_obj(),
        }
    }

    /// `instCoeSyntaxDataValue._lam_0 s` (KVMap.lean:60): `.ofSyntax s`.
    #[lean_obj::lean_export("Lean.instCoeSyntaxDataValue._lam_0")]
    pub fn coe_syntax_data_value(s: Obj) -> Obj {
        DataValue::of_syntax(Syntax::from_obj(s)).into_obj()
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_insttostringprod_redarg_lam_0_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_instToStringProd___redArg___lam__0" / 3;
        pap fn p_l_lean_datavalue_str_0() -> lean_obj::closure::Closure = "lean_data_value_to_string" / 1;
        pap fn p_l_lean_instcoebooldatavalue_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instCoeBoolDataValue___lam__0___boxed" / 1;
        pap fn p_l_lean_instcoeintdatavalue_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instCoeIntDataValue___lam__0" / 1;
        pap fn p_l_lean_instcoenamedatavalue_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instCoeNameDataValue___lam__0" / 1;
        pap fn p_l_lean_instcoenatdatavalue_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instCoeNatDataValue___lam__0" / 1;
        pap fn p_l_lean_instcoestringdatavalue_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instCoeStringDataValue___lam__0" / 1;
        pap fn p_l_lean_instcoesyntaxdatavalue_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instCoeSyntaxDataValue___lam__0" / 1;
        pap fn p_l_lean_kvmap_eqv_boxed_0() -> lean_obj::closure::Closure = "l_Lean_KVMap_eqv___boxed" / 2;
        pap fn p_l_lean_kvmap_insttostring_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_KVMap_instToString___lam__0" / 2;
        pap fn p_l_lean_kvmap_instvaluesyntax_lam_1_0() -> lean_obj::closure::Closure = "l_Lean_KVMap_instValueSyntax___lam__1" / 1;
        pap fn p_l_lean_name_insttostring_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Name_instToString___lam__0" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instCoeBoolDataValue", module = "Lean.Data.KVMap")] pub c_l_lean_instcoebooldatavalue "Lean.instCoeBoolDataValue" = { obj(p_l_lean_instcoebooldatavalue_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instCoeIntDataValue", module = "Lean.Data.KVMap")] pub c_l_lean_instcoeintdatavalue "Lean.instCoeIntDataValue" = { obj(p_l_lean_instcoeintdatavalue_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instCoeNameDataValue", module = "Lean.Data.KVMap")] pub c_l_lean_instcoenamedatavalue "Lean.instCoeNameDataValue" = { obj(p_l_lean_instcoenamedatavalue_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instCoeNatDataValue", module = "Lean.Data.KVMap")] pub c_l_lean_instcoenatdatavalue "Lean.instCoeNatDataValue" = { obj(p_l_lean_instcoenatdatavalue_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instCoeStringDataValue", module = "Lean.Data.KVMap")] pub c_l_lean_instcoestringdatavalue "Lean.instCoeStringDataValue" = { obj(p_l_lean_instcoestringdatavalue_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instCoeSyntaxDataValue", module = "Lean.Data.KVMap")] pub c_l_lean_instcoesyntaxdatavalue "Lean.instCoeSyntaxDataValue" = { c_l_lean_instcoesyntaxdatavalue_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_instcoesyntaxdatavalue_closed_0 "Lean.instCoeSyntaxDataValue._closed_0" = { obj(p_l_lean_instcoesyntaxdatavalue_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instToStringDataValue", module = "Lean.Data.KVMap")] pub c_l_lean_insttostringdatavalue "Lean.instToStringDataValue" = { c_l_lean_insttostringdatavalue_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_insttostringdatavalue_closed_0 "Lean.instToStringDataValue._closed_0" = { obj(p_l_lean_datavalue_str_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.KVMap.instBEq", module = "Lean.Data.KVMap")] pub c_l_lean_kvmap_instbeq "Lean.KVMap.instBEq" = { obj(p_l_lean_kvmap_eqv_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.KVMap.instToString", module = "Lean.Data.KVMap")] pub c_l_lean_kvmap_insttostring "Lean.KVMap.instToString" = {
        let v855_x_1 = c_l_lean_insttostringdatavalue_closed_0();
        let v855_x_2 = obj(p_l_lean_name_insttostring_lam_0_0());
        let v856_x_1 = obj(p_l_insttostringprod_redarg_lam_0_2(v855_x_2.clone(), v855_x_1.clone()));
        obj(p_l_lean_kvmap_insttostring_lam_0_1(v856_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.KVMap.instValueSyntax", module = "Lean.Data.KVMap")] pub c_l_lean_kvmap_instvaluesyntax "Lean.KVMap.instValueSyntax" = {
        let v858_x_1 = obj(p_l_lean_kvmap_instvaluesyntax_lam_1_0());
        let v858_x_2 = c_l_lean_instcoesyntaxdatavalue_closed_0();
        ctor(0, [v858_x_2.clone(), v858_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "kv_map/derived.rs"]
pub mod derived;
