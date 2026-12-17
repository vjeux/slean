//! Port of Lake's `Lake.Toml.Encode` (`src/lake/Lake/Toml/Encode.lean`): encoding Lean values
//! into TOML values (`ToToml`, `ToToml?`), inserting them into tables (`Table.insert`,
//! `smartInsert`, `insertD`) and the `SmartInsert` instances that skip empty values.
//!
//! A single-method class instance is its method's closure: the instance constants are closures
//! over the exported symbols of this file's lambdas (the shape compiled code builds, spec 002
//! FR16), and the instances of an instance argument close over it. A `Value` is
//! `string ref s` (0), `integer ref n` (1), `float ref f` (2, the `Float` a scalar),
//! `boolean ref b` (3, the `Bool` a scalar byte), `dateTime` (4), `array ref xs` (5) or
//! `table' ref t` (6); every value here has the reference `Syntax.missing`. A `Table` is an
//! `RBDict` ordered by `Name.quickCmp`.

#![forbid(unsafe_code)]

use crate::toml::dict;
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePath;

/// `Syntax.missing`.
fn missing() -> Obj {
    Obj::boxed(0)
}

/// `Value.string .missing s`.
fn string_value(s: Obj) -> Obj {
    Obj::new_ctor(0, [missing(), s], 0).finish()
}

/// `Value.integer .missing i`.
fn integer_value(i: Obj) -> Obj {
    Obj::new_ctor(1, [missing(), i], 0).finish()
}

/// `Value.array .missing xs`.
fn array_value(xs: Obj) -> Obj {
    Obj::new_ctor(5, [missing(), xs], 0).finish()
}

fn apply(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::cast_ref(f).apply(args)
}

/// `t.insert k v` in a table (`Name.quickCmp`).
fn table_insert_value(k: Obj, v: Obj, t: Obj) -> Obj {
    dict::insert_by(&dict::name_order, k, v, t)
}

// ----- The `ToToml` instances' methods

/// `Lake.instToTomlString._lam_0`: `.string .missing`.
#[lean_obj::lean_export("Lake.instToTomlString._lam_0")]
pub fn to_toml_string(s: Obj) -> Obj {
    string_value(s)
}

/// `Lake.instToTomlFilePath._lam_0`: `toToml <| mkRelPathString ·`.
#[lean_obj::lean_export("Lake.instToTomlFilePath._lam_0")]
pub fn to_toml_file_path(p: Obj) -> Obj {
    string_value(crate::util::file_path::mk_rel_path_string(FilePath::from_obj(p)).into_obj())
}

/// `Lake.instToTomlName._lam_0`: `toToml ·.toString`.
#[lean_obj::lean_export("Lake.instToTomlName._lam_0")]
pub fn to_toml_name(n: Obj) -> Obj {
    string_value(
        slean_init::core_data::init::data::to_string::name::name_to_string(Name::from_obj(n), true)
            .into_obj(),
    )
}

/// `Lake.instToTomlInt._lam_0`: `.integer .missing`.
#[lean_obj::lean_export("Lake.instToTomlInt._lam_0")]
pub fn to_toml_int(i: Obj) -> Obj {
    integer_value(i)
}

/// `Lake.instToTomlNat._lam_0`: `fun n => .integer .missing (.ofNat n)`.
#[lean_obj::lean_export("Lake.instToTomlNat._lam_0")]
pub fn to_toml_nat(n: Obj) -> Obj {
    integer_value(Int::of_nat(Nat::cast_ref(&n)).into_obj())
}

/// `Lake.instToTomlFloat._lam_0`: `.float .missing`.
#[lean_obj::lean_export("Lake.instToTomlFloat._lam_0", boxed)]
pub fn to_toml_float(f: f64) -> Obj {
    Obj::new_ctor(2, [missing()], 8).f64(0, f).finish()
}

/// `Lake.instToTomlBool._lam_0`: `.boolean .missing`.
#[lean_obj::lean_export("Lake.instToTomlBool._lam_0", boxed)]
pub fn to_toml_bool(b: u8) -> Obj {
    Obj::new_ctor(3, [missing()], 1).u8(0, b).finish()
}

/// `Lake.instToTomlArrayValue._lam_0`: `(.array .missing <| ·)`.
#[lean_obj::lean_export("Lake.instToTomlArrayValue._lam_0")]
pub fn to_toml_array_value(xs: Obj) -> Obj {
    array_value(xs)
}

/// `Lake.instToTomlArray._redArg._lam_0`: the element instance's `toToml`.
#[lean_obj::lean_export("Lake.instToTomlArray._redArg._lam_0")]
pub fn to_toml_array_elem(inst: Obj, a: Obj) -> Obj {
    apply(&inst, vec![a])
}

/// `Lake.instToTomlArray._redArg._lam_1`: `(.array .missing <| ·.map toToml)`, `toToml` the
/// element encoder.
#[lean_obj::lean_export("Lake.instToTomlArray._redArg._lam_1")]
pub fn to_toml_array(elem: Obj, xs: Obj) -> Obj {
    let vs: Vec<Obj> = LArray::<Obj>::cast_ref(&xs)
        .iter()
        .map(|a| apply(&elem, vec![a.clone()]))
        .collect();
    array_value(LArray::from_vec(vs).into_obj())
}

// ----- The `ToToml?` instances' methods

/// `Lake.instToToml?OfToToml._redArg._lam_0`: `some (toToml v)`.
#[lean_obj::lean_export("Lake.instToToml?OfToToml._redArg._lam_0")]
pub fn to_toml_q_of_to_toml(inst: Obj, v: Obj) -> Obj {
    LOption::some(apply(&inst, vec![v])).into_obj()
}

/// `Lake.Toml.encodeArray? as`: each element encoded (`toToml?`), or `none` as soon as one is
/// not.
#[lean_obj::lean_export("Lake.Toml.encodeArray?", erased = [0], red_arg(x1, x2))]
pub fn encode_array_q(inst: Obj, xs: LArray<Obj>) -> LOption<LArray<Obj>> {
    let mut vs = Vec::with_capacity(xs.len());
    for a in xs.iter() {
        match apply(&inst, vec![a.clone()]).ctor() {
            Some(c) => vs.push(c.field(0).clone()),
            None => return LOption::none(),
        }
    }
    LOption::some(LArray::from_vec(vs))
}

/// `Lake.Toml.encodeArray?._redArg._lam_0` (the fold's step): `do let vs ← vs?; let v ←
/// toToml? a; return vs.push v`.
#[lean_obj::lean_export("Lake.Toml.encodeArray?._redArg._lam_0")]
pub fn encode_array_step(inst: Obj, vs: Obj, a: Obj) -> Obj {
    let vs = LOption::<LArray<Obj>>::from_obj(vs);
    let Some(vs) = vs.get().cloned() else {
        return Obj::boxed(0);
    };
    match apply(&inst, vec![a]).ctor() {
        Some(c) => LOption::some(vs.push(c.field(0).clone())).into_obj(),
        None => Obj::boxed(0),
    }
}

/// `Lake.instToToml?Array._redArg._lam_0`: `toToml <$> encodeArray? as`.
#[lean_obj::lean_export("Lake.instToToml?Array._redArg._lam_0")]
pub fn to_toml_q_array(inst: Obj, xs: Obj) -> Obj {
    match encode_array_q(inst, LArray::from_obj(xs)).get() {
        Some(vs) => LOption::some(array_value(vs.clone().into_obj())).into_obj(),
        None => Obj::boxed(0),
    }
}

/// `Lake.instToToml?Option._redArg._lam_0` (`[ToToml? α]`): `(·.bind toToml?)`.
#[lean_obj::lean_export("Lake.instToToml?Option._redArg._lam_0")]
pub fn to_toml_q_option(inst: Obj, v: Obj) -> Obj {
    match v.ctor() {
        Some(c) => apply(&inst, vec![c.field(0).clone()]),
        None => Obj::boxed(0),
    }
}

/// `Lake.instToToml?OptionOfToToml._redArg._lam_0` (`[ToToml α]`): `(·.map toToml)`.
#[lean_obj::lean_export("Lake.instToToml?OptionOfToToml._redArg._lam_0")]
pub fn to_toml_q_option_of_to_toml(inst: Obj, v: Obj) -> Obj {
    match v.ctor() {
        Some(c) => LOption::some(apply(&inst, vec![c.field(0).clone()])).into_obj(),
        None => Obj::boxed(0),
    }
}

// ----- Tables

/// `Lake.Toml.Table.insert k v t`: the encoded value inserted.
#[lean_obj::lean_export("Lake.Toml.Table.insert", erased = [0])]
pub fn table_insert(inst: Obj, k: Name, v: Obj, t: Obj) -> Obj {
    table_insert_value(k.into_obj(), apply(&inst, vec![v]), t)
}

/// `Lake.Toml.Table.smartInsert k v t`: `SmartInsert.smartInsert k v t`.
#[lean_obj::lean_export("Lake.Toml.Table.smartInsert", erased = [0])]
pub fn table_smart_insert(inst: Obj, k: Name, v: Obj, t: Obj) -> Obj {
    apply(&inst, vec![k.into_obj(), v, t])
}

/// `Lake.Toml.Table.insertD k v default t`: the encoded value inserted unless it equals
/// `default`.
#[lean_obj::lean_export("Lake.Toml.Table.insertD", erased = [0])]
pub fn table_insert_d(
    enc: Obj,
    beq: lean_types::init::prelude::BEq<Obj>,
    k: Name,
    v: Obj,
    default: Obj,
    t: Obj,
) -> Obj {
    let eq = apply(beq.as_obj(), vec![v.clone(), default])
        .unbox()
        .expect("a Bool")
        != 0;
    if eq { t } else { table_insert(enc, k, v, t) }
}

// ----- The `SmartInsert` instances' methods

/// `Lake.Toml.instSmartInsertOfToToml?._redArg._lam_0`: `t.insertSome k (toToml? v)`.
#[lean_obj::lean_export("Lake.Toml.instSmartInsertOfToToml?._redArg._lam_0")]
pub fn smart_insert_of_to_toml_q(inst: Obj, k: Obj, v: Obj, t: Obj) -> Obj {
    let v = apply(&inst, vec![v]).ctor().map(|c| c.field(0).clone());
    dict::insert_some(&dict::name_order, k, v, t)
}

/// `Lake.Toml.instSmartInsertTable._lam_0`: `t.insertUnless v.isEmpty k (toToml v)` (a table's
/// `toToml` is `.table .missing`).
#[lean_obj::lean_export("Lake.Toml.instSmartInsertTable._lam_0")]
pub fn smart_insert_table(k: Obj, v: Obj, t: Obj) -> Obj {
    let nonempty = LArray::<Obj>::cast_ref(v.ctor().expect("a table").field(0)).len() != 0;
    dict::insert_if(
        &dict::name_order,
        nonempty,
        k,
        Obj::new_ctor(6, [missing(), v], 0).finish(),
        t,
    )
}

/// `Lake.Toml.instSmartInsertArrayOfToToml._redArg._lam_0`: `t.insertUnless v.isEmpty k
/// (toToml v)`.
#[lean_obj::lean_export("Lake.Toml.instSmartInsertArrayOfToToml._redArg._lam_0")]
pub fn smart_insert_array(inst: Obj, k: Obj, v: Obj, t: Obj) -> Obj {
    if LArray::<Obj>::cast_ref(&v).len() == 0 {
        t
    } else {
        table_insert_value(k, apply(&inst, vec![v]), t)
    }
}

/// `Lake.Toml.instSmartInsertString._lam_0`: `t.insertUnless v.isEmpty k (toToml v)`.
#[lean_obj::lean_export("Lake.Toml.instSmartInsertString._lam_0")]
pub fn smart_insert_string(k: Obj, v: Obj, t: Obj) -> Obj {
    let empty = LString::cast_ref(&v).as_str().is_empty();
    dict::insert_unless(&dict::name_order, empty, k, string_value(v), t)
}

/// `Lake.Toml.Table.instSmartInsertOptionOfToToml._redArg._lam_0`: `Table.insertSome`.
#[lean_obj::lean_export("Lake.Toml.Table.instSmartInsertOptionOfToToml._redArg._lam_0")]
pub fn smart_insert_option(inst: Obj, k: Obj, v: Obj, t: Obj) -> Obj {
    match v.ctor() {
        Some(c) => table_insert(inst, Name::from_obj(k), c.field(0).clone(), t),
        None => t,
    }
}

// ----- The instances: closures over the methods' exported symbols.

lean_obj::import! {
    pap fn id_pap(alpha: Obj) -> Closure = "l_id___boxed" / 2;
    pap fn string_pap() -> Closure = "l_Lake_instToTomlString___lam__0" / 1;
    pap fn file_path_pap() -> Closure = "l_Lake_instToTomlFilePath___lam__0" / 1;
    pap fn name_pap() -> Closure = "l_Lake_instToTomlName___lam__0" / 1;
    pap fn int_pap() -> Closure = "l_Lake_instToTomlInt___lam__0" / 1;
    pap fn nat_pap() -> Closure = "l_Lake_instToTomlNat___lam__0" / 1;
    pap fn float_pap() -> Closure = "l_Lake_instToTomlFloat___lam__0___boxed" / 1;
    pap fn bool_pap() -> Closure = "l_Lake_instToTomlBool___lam__0___boxed" / 1;
    pap fn array_value_pap() -> Closure = "l_Lake_instToTomlArrayValue___lam__0" / 1;
    pap fn table_pap(r: Obj) -> Closure = "l_Lake_Toml_Value_table" / 2;
    pap fn array_elem_pap(inst: Obj) -> Closure = "l_Lake_instToTomlArray___redArg___lam__0" / 2;
    pap fn array_pap(elem: Obj) -> Closure = "l_Lake_instToTomlArray___redArg___lam__1" / 2;
    pap fn q_of_to_toml_pap(inst: Obj) -> Closure = "l_Lake_instToToml_x3fOfToToml___redArg___lam__0" / 2;
    pap fn q_array_pap(inst: Obj) -> Closure = "l_Lake_instToToml_x3fArray___redArg___lam__0" / 2;
    pap fn q_option_pap(inst: Obj) -> Closure = "l_Lake_instToToml_x3fOption___redArg___lam__0" / 2;
    pap fn q_option_of_to_toml_pap(inst: Obj) -> Closure = "l_Lake_instToToml_x3fOptionOfToToml___redArg___lam__0" / 2;
    pap fn smart_of_to_toml_q_pap(inst: Obj) -> Closure = "l_Lake_Toml_instSmartInsertOfToToml_x3f___redArg___lam__0" / 4;
    pap fn smart_table_pap() -> Closure = "l_Lake_Toml_instSmartInsertTable___lam__0" / 3;
    pap fn smart_array_pap(inst: Obj) -> Closure = "l_Lake_Toml_instSmartInsertArrayOfToToml___redArg___lam__0" / 4;
    pap fn smart_string_pap() -> Closure = "l_Lake_Toml_instSmartInsertString___lam__0" / 3;
    pap fn smart_option_pap(inst: Obj) -> Closure = "l_Lake_Toml_Table_instSmartInsertOptionOfToToml___redArg___lam__0" / 4;
}

/// `Lake.instToTomlValue`: `⟨id⟩`.
#[lean_obj::lean_export("Lake.instToTomlValue", module = "Lake.Toml.Encode")]
pub fn inst_to_toml_value() -> Obj {
    id_pap(Obj::boxed(0)).into_obj()
}

/// `Lake.instToTomlString`: `⟨.string .missing⟩`.
#[lean_obj::lean_export("Lake.instToTomlString", module = "Lake.Toml.Encode")]
pub fn inst_to_toml_string() -> Obj {
    string_pap().into_obj()
}

/// `Lake.instToTomlFilePath`: `⟨(toToml <| mkRelPathString ·)⟩`.
#[lean_obj::lean_export("Lake.instToTomlFilePath", module = "Lake.Toml.Encode")]
pub fn inst_to_toml_file_path() -> Obj {
    file_path_pap().into_obj()
}

/// `Lake.instToTomlName`: `⟨(toToml ·.toString)⟩`.
#[lean_obj::lean_export("Lake.instToTomlName", module = "Lake.Toml.Encode")]
pub fn inst_to_toml_name() -> Obj {
    name_pap().into_obj()
}

/// `Lake.instToTomlInt`: `⟨.integer .missing⟩`.
#[lean_obj::lean_export("Lake.instToTomlInt", module = "Lake.Toml.Encode")]
pub fn inst_to_toml_int() -> Obj {
    int_pap().into_obj()
}

/// `Lake.instToTomlNat`: `⟨fun n => .integer .missing (.ofNat n)⟩`.
#[lean_obj::lean_export("Lake.instToTomlNat", module = "Lake.Toml.Encode")]
pub fn inst_to_toml_nat() -> Obj {
    nat_pap().into_obj()
}

/// `Lake.instToTomlFloat`: `⟨.float .missing⟩`.
#[lean_obj::lean_export("Lake.instToTomlFloat", module = "Lake.Toml.Encode")]
pub fn inst_to_toml_float() -> Obj {
    float_pap().into_obj()
}

/// `Lake.instToTomlBool`: `⟨.boolean .missing⟩`.
#[lean_obj::lean_export("Lake.instToTomlBool", module = "Lake.Toml.Encode")]
pub fn inst_to_toml_bool() -> Obj {
    bool_pap().into_obj()
}

/// `Lake.instToTomlArrayValue`: `⟨(.array .missing <| ·)⟩`.
#[lean_obj::lean_export("Lake.instToTomlArrayValue", module = "Lake.Toml.Encode")]
pub fn inst_to_toml_array_value() -> Obj {
    array_value_pap().into_obj()
}

/// `Lake.instToTomlTable`: `⟨.table .missing⟩`.
#[lean_obj::lean_export("Lake.instToTomlTable", module = "Lake.Toml.Encode")]
pub fn inst_to_toml_table() -> Obj {
    table_pap(missing()).into_obj()
}

/// `Lake.instToTomlArray._redArg` (`[ToToml α]`): `⟨(.array .missing <| ·.map toToml)⟩`.
pub fn inst_to_toml_array_red_arg(inst: Obj) -> Obj {
    array_pap(array_elem_pap(inst).into_obj()).into_obj()
}

/// `Lake.instToTomlArray`.
#[lean_obj::lean_export("Lake.instToTomlArray", erased = [0], red_arg(x1))]
pub fn inst_to_toml_array(inst: Obj) -> Obj {
    inst_to_toml_array_red_arg(inst)
}

/// `Lake.instToToml?OfToToml._redArg` (`[ToToml α]`): `toToml? v := some (toToml v)`.
#[lean_obj::lean_export("Lake.instToToml?OfToToml._redArg")]
pub fn inst_to_toml_q_of_to_toml_red_arg(inst: Obj) -> Obj {
    q_of_to_toml_pap(inst).into_obj()
}

/// `Lake.instToToml?OfToToml`.
#[lean_obj::lean_export("Lake.instToToml?OfToToml", erased = [0])]
pub fn inst_to_toml_q_of_to_toml(inst: Obj) -> Obj {
    inst_to_toml_q_of_to_toml_red_arg(inst)
}

/// `Lake.instToToml?Array._redArg` (`[ToToml? α]`): `toToml <$> Toml.encodeArray? as`.
#[lean_obj::lean_export("Lake.instToToml?Array._redArg")]
pub fn inst_to_toml_q_array_red_arg(inst: Obj) -> Obj {
    q_array_pap(inst).into_obj()
}

/// `Lake.instToToml?Array`.
#[lean_obj::lean_export("Lake.instToToml?Array", erased = [0])]
pub fn inst_to_toml_q_array(inst: Obj) -> Obj {
    inst_to_toml_q_array_red_arg(inst)
}

/// `Lake.instToToml?Option._redArg` (`[ToToml? α]`): `⟨(·.bind toToml?)⟩`.
#[lean_obj::lean_export("Lake.instToToml?Option._redArg")]
pub fn inst_to_toml_q_option_red_arg(inst: Obj) -> Obj {
    q_option_pap(inst).into_obj()
}

/// `Lake.instToToml?Option`.
#[lean_obj::lean_export("Lake.instToToml?Option", erased = [0])]
pub fn inst_to_toml_q_option(inst: Obj) -> Obj {
    inst_to_toml_q_option_red_arg(inst)
}

/// `Lake.instToToml?OptionOfToToml._redArg` (`[ToToml α]`): `⟨(·.map toToml)⟩`.
#[lean_obj::lean_export("Lake.instToToml?OptionOfToToml._redArg")]
pub fn inst_to_toml_q_option_of_to_toml_red_arg(inst: Obj) -> Obj {
    q_option_of_to_toml_pap(inst).into_obj()
}

/// `Lake.instToToml?OptionOfToToml`.
#[lean_obj::lean_export("Lake.instToToml?OptionOfToToml", erased = [0])]
pub fn inst_to_toml_q_option_of_to_toml(inst: Obj) -> Obj {
    inst_to_toml_q_option_of_to_toml_red_arg(inst)
}

/// `Lake.Toml.instSmartInsertOfToToml?._redArg` (`[ToToml? α]`): `t.insertSome k (toToml? v)`.
#[lean_obj::lean_export("Lake.Toml.instSmartInsertOfToToml?._redArg")]
pub fn inst_smart_insert_of_to_toml_q_red_arg(inst: Obj) -> Obj {
    smart_of_to_toml_q_pap(inst).into_obj()
}

/// `Lake.Toml.instSmartInsertOfToToml?`.
#[lean_obj::lean_export("Lake.Toml.instSmartInsertOfToToml?", erased = [0])]
pub fn inst_smart_insert_of_to_toml_q(inst: Obj) -> Obj {
    inst_smart_insert_of_to_toml_q_red_arg(inst)
}

/// `Lake.Toml.instSmartInsertTable`.
#[lean_obj::lean_export("Lake.Toml.instSmartInsertTable", module = "Lake.Toml.Encode")]
pub fn inst_smart_insert_table() -> Obj {
    smart_table_pap().into_obj()
}

/// `Lake.Toml.instSmartInsertArrayOfToToml._redArg` (`[ToToml (Array α)]`).
#[lean_obj::lean_export("Lake.Toml.instSmartInsertArrayOfToToml._redArg")]
pub fn inst_smart_insert_array_red_arg(inst: Obj) -> Obj {
    smart_array_pap(inst).into_obj()
}

/// `Lake.Toml.instSmartInsertArrayOfToToml`.
#[lean_obj::lean_export("Lake.Toml.instSmartInsertArrayOfToToml", erased = [0])]
pub fn inst_smart_insert_array(inst: Obj) -> Obj {
    inst_smart_insert_array_red_arg(inst)
}

/// `Lake.Toml.instSmartInsertString`.
#[lean_obj::lean_export("Lake.Toml.instSmartInsertString", module = "Lake.Toml.Encode")]
pub fn inst_smart_insert_string() -> Obj {
    smart_string_pap().into_obj()
}

/// `Lake.Toml.Table.instSmartInsertOptionOfToToml._redArg` (`[ToToml α]`): `⟨Table.insertSome⟩`.
#[lean_obj::lean_export("Lake.Toml.Table.instSmartInsertOptionOfToToml._redArg")]
pub fn inst_smart_insert_option_red_arg(inst: Obj) -> Obj {
    smart_option_pap(inst).into_obj()
}

/// `Lake.Toml.Table.instSmartInsertOptionOfToToml`.
#[lean_obj::lean_export("Lake.Toml.Table.instSmartInsertOptionOfToToml", erased = [0])]
pub fn inst_smart_insert_option(inst: Obj) -> Obj {
    inst_smart_insert_option_red_arg(inst)
}

// ----- The `_redArg` forms (no type arguments; objects throughout).

/// `Lake.Toml.Table.insert._redArg`.
#[lean_obj::lean_export("Lake.Toml.Table.insert._redArg")]
pub fn table_insert_red_arg(inst: Obj, k: Obj, v: Obj, t: Obj) -> Obj {
    table_insert(inst, Name::from_obj(k), v, t)
}

/// `Lake.Toml.Table.smartInsert._redArg`.
#[lean_obj::lean_export("Lake.Toml.Table.smartInsert._redArg")]
pub fn table_smart_insert_red_arg(inst: Obj, k: Obj, v: Obj, t: Obj) -> Obj {
    table_smart_insert(inst, Name::from_obj(k), v, t)
}

/// `Lake.Toml.Table.insertD._redArg`.
#[lean_obj::lean_export("Lake.Toml.Table.insertD._redArg")]
pub fn table_insert_d_red_arg(enc: Obj, beq: Obj, k: Obj, v: Obj, default: Obj, t: Obj) -> Obj {
    table_insert_d(
        enc,
        lean_types::init::prelude::BEq::from_obj(beq),
        Name::from_obj(k),
        v,
        default,
        t,
    )
}
