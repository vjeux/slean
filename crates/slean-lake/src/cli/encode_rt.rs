//! The runtime of Lake's generated configuration encoders (`gen/encoders.rs`, spec 016 FR50):
//! a configuration's field reads, and the strategies of `Lake.CLI.Translate.Lean`'s
//! `AddDeclField` instances (`addDeclFieldD`, `addDeclFieldNotEmpty`, `addDeclField?`, the
//! `ToLean?` one) and `Lake.CLI.Translate.Toml`'s `InsertField` instances (`insertD`,
//! `smartInsert`) over the instance objects the elaborated encoders name
//! (`src/lake/Lake/CLI/Translate/{Lean,Toml}.lean`, Copyright (c) 2024 Mac Malone, Apache 2.0).

use crate::cli::translate_lean::add_decl_field_core;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{BEq, Name};
use lean_types::prelude::*;

fn apply(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::cast_ref(f).apply(args)
}

/// The one-component name `` `s ``.
pub fn name(s: &str) -> Obj {
    Name::str(Name::anonymous(), LString::new(s)).into_obj()
}

/// `t.insert `n v` (a named configuration's table starts with its `name`).
pub fn insert_value(acc: Obj, n: &str, inst: Obj, v: Obj) -> Obj {
    crate::toml::encode::table_insert(inst, Name::from_obj(name(n)), v, acc)
}

/// Object field `i` of a configuration (or of its parent).
pub fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("a configuration").field(i).clone()
}

/// Object field `i` of the object a structure spills its later fields into, reached through its
/// last object slot `last`, `depth` times.
pub fn spilled(o: &Obj, last: usize, depth: usize, i: usize) -> Obj {
    let mut cur = o.clone();
    for _ in 0..depth {
        cur = field(&cur, last);
    }
    field(&cur, i)
}

/// A one-byte scalar field (a `Bool` or an enumeration), boxed as Lean passes it to an instance.
pub fn scalar_u8(o: &Obj, off: usize) -> Obj {
    Obj::boxed(o.ctor().expect("a configuration").u8(off) as usize)
}

/// `ConfigProj.mkDefault cfg` of a `ConfigField` instance (a `ConfigProj`: get, set, modify,
/// mkDefault).
pub fn mk_default(inst: &Obj, cfg: &Obj) -> Obj {
    apply(&field(inst, 3), vec![cfg.clone()])
}

fn beq(inst: &Obj, a: Obj, b: Obj) -> bool {
    apply(inst, vec![a, b]).unbox().expect("a Bool") != 0
}

fn core(acc: Obj, n: &str, val: Obj) -> Obj {
    add_decl_field_core(
        Name::from_obj(name(n)),
        Value::from_obj(val),
        LArray::from_obj(acc),
    )
    .into_obj()
}

/// `addDeclFieldD name val default fs`: the field unless it equals its default.
pub fn add_decl_field_d(acc: Obj, n: &str, v: Obj, d: Obj, enc: &Obj, eq: &Obj) -> Obj {
    if beq(eq, v.clone(), d) {
        acc
    } else {
        core(acc, n, apply(enc, vec![v]))
    }
}

/// `addDeclFieldNotEmpty name val fs`: the field unless the array is empty.
pub fn add_decl_field_not_empty(acc: Obj, n: &str, v: Obj, enc: &Obj) -> Obj {
    if LArray::<Obj>::cast_ref(&v).is_empty() {
        acc
    } else {
        core(acc, n, apply(enc, vec![v]))
    }
}

/// `addDeclField? name val? fs`: the field when it is set.
pub fn add_decl_field_q(acc: Obj, n: &str, v: Obj, enc: &Obj) -> Obj {
    match v.ctor() {
        Some(c) => {
            let x = c.field(0).clone();
            core(acc, n, apply(enc, vec![x]))
        }
        None => acc,
    }
}

/// The `ToLean?` strategy: the field when `toLean?` gives a term.
pub fn add_decl_field_to_lean_q(acc: Obj, n: &str, v: Obj, enc: &Obj) -> Obj {
    match apply(enc, vec![v]).ctor() {
        Some(c) => core(acc, n, c.field(0).clone()),
        None => acc,
    }
}

/// `t.insertD name val default` (`EncodeField` + `BEq`).
pub fn insert_d(acc: Obj, n: &str, v: Obj, d: Obj, enc: Obj, eq: Obj) -> Obj {
    crate::toml::encode::table_insert_d(enc, BEq::from_obj(eq), Name::from_obj(name(n)), v, d, acc)
}

/// `t.smartInsert name val`.
pub fn smart_insert(acc: Obj, n: &str, v: Obj, smart: Obj) -> Obj {
    crate::toml::encode::table_smart_insert(smart, Name::from_obj(name(n)), v, acc)
}
