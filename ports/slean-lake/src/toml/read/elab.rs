//! spec 031 FR113: Lake's TOML elaboration (`src/lake/Lake/Toml/Elab/Expression.lean`,
//! `Elab/Value.lean`), natively: from the syntax of [`super::grammar`] to the values
//! `Lake.Toml.loadToml` returns, with Lake's errors ("cannot redefine table key `a`", "invalid
//! date-time", ...) at the ranges Lake reports them, and its recovery: after an error, key-value
//! pairs are skipped until a table header elaborates.
//!
//! The values are Lake's: integers, floats and date-times are decoded by the ports of Lake's
//! decoders (`decodeDecInt`, `decodeFloat` through `Float.ofScientific`, `DateTime.ofString?`),
//! strings by `elabBasicStringCore`'s. An expression that fails leaves the elaboration's state as it
//! found it (`TomlElabM` is a `StateT` over `CoreM`, whose `try … catch` restores the state): the
//! state's changes are logged and undone on an error.

#![forbid(unsafe_code)]

use super::grammar::{Atom, Expr, Key, KeyVal, Lit, Range, Val};
use crate::toml::elab_value as ev;
use lean_obj::{LString, Obj};
use lean_types::containers::OptionApi;
use std::collections::HashMap;

/// A key: its simple keys' strings.
pub type Path = Vec<String>;

/// A TOML value with the range of the syntax it came from (`Value.ref`'s).
#[derive(Clone)]
pub enum Value {
    String(Range, String),
    Integer(Range, lean_obj::Int),
    Float(Range, f64),
    Boolean(Range, bool),
    /// A `Lake.Toml.DateTime`.
    DateTime(Range, Obj),
    Array(Range, Vec<Value>),
    Table(Range, Table),
}

impl Value {
    pub fn range(&self) -> Range {
        match self {
            Value::String(r, _)
            | Value::Integer(r, _)
            | Value::Float(r, _)
            | Value::Boolean(r, _)
            | Value::DateTime(r, _)
            | Value::Array(r, _)
            | Value::Table(r, _) => *r,
        }
    }
}

/// A table: its keys in insertion order (`NameDict`), indexed.
#[derive(Clone, Default)]
pub struct Table {
    items: Vec<(String, Value)>,
    index: HashMap<String, usize>,
}

impl Table {
    pub fn items(&self) -> &[(String, Value)] {
        &self.items
    }

    pub fn get(&self, k: &str) -> Option<&Value> {
        self.index.get(k).map(|&i| &self.items[i].1)
    }

    fn get_mut(&mut self, k: &str) -> Option<&mut Value> {
        self.index.get(k).map(|&i| &mut self.items[i].1)
    }

    fn push(&mut self, k: &str, v: Value) {
        self.index.insert(k.to_string(), self.items.len());
        self.items.push((k.to_string(), v));
    }

    /// `RBDict.alter`: the value at `k` (none if absent) replaced by `f`'s, in place.
    fn alter(&mut self, k: &str, f: impl FnOnce(Option<Value>) -> Value) {
        match self.index.get(k) {
            Some(&i) => {
                let old = std::mem::replace(
                    &mut self.items[i].1,
                    Value::Boolean(Range::default(), false),
                );
                self.items[i].1 = f(Some(old));
            }
            None => {
                let v = f(None);
                self.push(k, v);
            }
        }
    }

    /// `RBDict.insert`: an equal key's value replaced in place, else pushed.
    fn insert(&mut self, k: &str, v: Value) {
        match self.index.get(k) {
            Some(&i) => self.items[i].1 = v,
            None => self.push(k, v),
        }
    }
}

/// An elaboration error: the range of the syntax it is about (`getPos?`, `getTailPos?`) and its
/// message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub range: Range,
    pub msg: String,
}

/// `toString k` of a key's `Name` (`Name.toString`, escaped where Lean escapes).
pub fn show(k: &[String]) -> String {
    use lean_types::init::prelude::{Name, NameApi};
    let n = k
        .iter()
        .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c)));
    slean_init::core_data::init::data::to_string::name::name_to_string(n, true)
        .as_str()
        .to_string()
}

/// The manner in which a key was declared (`KeyTy`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum KeyTy {
    Value,
    StdTable,
    Array,
    DottedPrefix,
    HeaderPrefix,
}

impl KeyTy {
    fn name(self) -> &'static str {
        match self {
            KeyTy::Value => "value",
            KeyTy::StdTable => "table",
            KeyTy::Array => "array",
            KeyTy::DottedPrefix => "dotted",
            KeyTy::HeaderPrefix => "header",
        }
    }
}

type KeyTys = HashMap<Path, KeyTy>;

/// One change of the state, as its inverse.
enum Undo {
    KeyTy(Path, Option<KeyTy>),
    KeyTys(KeyTys),
    ArrKeyTys(Path, Option<KeyTys>),
    ArrParent(Path, Option<Path>),
    CurrArrKey(Path),
    CurrKey(Path),
    Item,
}

/// `ElabState`, with the changes of the expression being elaborated.
#[derive(Default)]
struct State {
    key_tys: KeyTys,
    arr_key_tys: HashMap<Path, KeyTys>,
    arr_parents: HashMap<Path, Path>,
    curr_arr_key: Path,
    curr_key: Path,
    items: Vec<(Range, Path, Value)>,
    undo: Vec<Undo>,
}

impl State {
    fn set_key_ty(&mut self, k: Path, ty: KeyTy) {
        let old = self.key_tys.insert(k.clone(), ty);
        self.undo.push(Undo::KeyTy(k, old));
    }

    fn set_key_tys(&mut self, m: KeyTys) {
        let old = std::mem::replace(&mut self.key_tys, m);
        self.undo.push(Undo::KeyTys(old));
    }

    fn set_arr_key_tys(&mut self, k: Path, m: KeyTys) {
        let old = self.arr_key_tys.insert(k.clone(), m);
        self.undo.push(Undo::ArrKeyTys(k, old));
    }

    fn set_arr_parent(&mut self, k: Path, p: Path) {
        let old = self.arr_parents.insert(k.clone(), p);
        self.undo.push(Undo::ArrParent(k, old));
    }

    fn set_curr_arr_key(&mut self, k: Path) {
        let old = std::mem::replace(&mut self.curr_arr_key, k);
        self.undo.push(Undo::CurrArrKey(old));
    }

    fn set_curr_key(&mut self, k: Path) {
        let old = std::mem::replace(&mut self.curr_key, k);
        self.undo.push(Undo::CurrKey(old));
    }

    fn push_item(&mut self, r: Range, k: Path, v: Value) {
        self.items.push((r, k, v));
        self.undo.push(Undo::Item);
    }

    fn commit(&mut self) {
        self.undo.clear();
    }

    /// The state as the expression found it.
    fn rollback(&mut self) {
        while let Some(u) = self.undo.pop() {
            match u {
                Undo::KeyTy(k, old) => {
                    match old {
                        Some(ty) => self.key_tys.insert(k, ty),
                        None => self.key_tys.remove(&k),
                    };
                }
                Undo::KeyTys(m) => self.key_tys = m,
                Undo::ArrKeyTys(k, old) => {
                    match old {
                        Some(m) => self.arr_key_tys.insert(k, m),
                        None => self.arr_key_tys.remove(&k),
                    };
                }
                Undo::ArrParent(k, old) => {
                    match old {
                        Some(p) => self.arr_parents.insert(k, p),
                        None => self.arr_parents.remove(&k),
                    };
                }
                Undo::CurrArrKey(k) => self.curr_arr_key = k,
                Undo::CurrKey(k) => self.curr_key = k,
                Undo::Item => {
                    self.items.pop();
                }
            }
        }
    }
}

fn redefine(r: Range, ty: KeyTy, k: &[String]) -> Error {
    Error {
        range: r,
        msg: format!("cannot redefine {} key `{}`", ty.name(), show(k)),
    }
}

struct Elab<'a> {
    input: &'a str,
}

impl<'a> Elab<'a> {
    fn text(&self, r: Range) -> &'a str {
        &self.input[r.start..r.stop]
    }

    /// `elabBasicStringCore` on a basic string's body, the error at the literal (`withRef x`).
    fn basic(&self, body: &str, r: Range) -> Result<String, Error> {
        ev::decode_basic_string(body).map_err(|escape| Error {
            range: r,
            msg: format!("invalid unicode escape `{escape}`"),
        })
    }

    /// `elabSimpleKey`.
    fn simple_key(&self, a: &Atom) -> Result<String, Error> {
        let t = self.text(a.range);
        match a.kind {
            Lit::UnquotedKey => Ok(t.to_string()),
            Lit::LiteralString => Ok(ev::strip(t, 1, 1)),
            Lit::BasicString => self.basic(&ev::strip(t, 1, 1), a.range),
            _ => Err(Error {
                range: a.range,
                msg: "ill-formed simple key syntax".into(),
            }),
        }
    }

    /// `elabVal`, on a literal.
    fn lit(&self, a: &Atom) -> Result<Value, Error> {
        let t = self.text(a.range);
        let r = a.range;
        Ok(match a.kind {
            Lit::True => Value::Boolean(r, true),
            Lit::False => Value::Boolean(r, false),
            Lit::DecInt => Value::Integer(r, ev::dec_int(t)),
            Lit::BinNum => Value::Integer(r, lean_obj::Int::of_nat(&ev::decode_radix(t, 2))),
            Lit::OctNum => Value::Integer(r, lean_obj::Int::of_nat(&ev::decode_radix(t, 8))),
            Lit::HexNum => Value::Integer(r, lean_obj::Int::of_nat(&ev::decode_radix(t, 16))),
            Lit::Float => Value::Float(r, ev::decode_float(LString::new(t))),
            Lit::DateTime => {
                match crate::toml::date_time::date_time_of_string_q(LString::new(t)).get() {
                    Some(dt) => Value::DateTime(r, dt.clone()),
                    None => {
                        return Err(Error {
                            range: r,
                            msg: "invalid date-time".into(),
                        });
                    }
                }
            }
            Lit::LiteralString => Value::String(r, ev::strip(t, 1, 1)),
            Lit::BasicString => Value::String(r, self.basic(&ev::strip(t, 1, 1), r)?),
            Lit::MlLiteralString => {
                Value::String(r, ev::drop_initial(&ev::strip(t, 3, 3)).to_string())
            }
            Lit::MlBasicString => {
                Value::String(r, self.basic(ev::drop_initial(&ev::strip(t, 3, 3)), r)?)
            }
            Lit::UnquotedKey => {
                return Err(Error {
                    range: r,
                    msg: "ill-formed value syntax".into(),
                });
            }
        })
    }

    /// `elabVal`.
    fn val(&self, v: &Val) -> Result<Value, Error> {
        match v {
            Val::Lit(a) => self.lit(a),
            Val::Array(vs, r) => {
                let mut out = Vec::with_capacity(vs.len());
                for v in vs {
                    out.push(self.val(v)?);
                }
                Ok(Value::Array(*r, out))
            }
            Val::Inline(kvs, r) => Ok(Value::Table(*r, self.inline_table(kvs, *r)?)),
        }
    }

    /// `elabInlineTable`, its dotted keys then nested as `mkSimpleTable.simpVal` nests them (the
    /// inner tables' reference the inline table's).
    fn inline_table(&self, kvs: &[KeyVal], r: Range) -> Result<Table, Error> {
        // `NameDict (Option Value)`: `Some` for a value, `None` for a partial table.
        let mut t: Vec<(Path, Option<Value>)> = Vec::new();
        let mut index: HashMap<Path, usize> = HashMap::new();
        for kv in kvs {
            let (tail, prefix) = kv.key.parts.split_last().expect("a key has a simple key");
            // The prefixes are checked against the table before this pair (Lake's fold reads the
            // outer `t`), and pushed to it.
            let before = index.clone();
            let mut k: Path = Vec::new();
            for p in prefix {
                k.push(self.simple_key(p)?);
                match before.get(&k) {
                    Some(&i) => {
                        if t[i].1.is_some() {
                            return Err(Error {
                                range: p.range,
                                msg: format!("cannot redefine key `{}`", show(&k)),
                            });
                        }
                    }
                    None => {
                        index.insert(k.clone(), t.len());
                        t.push((k.clone(), None));
                    }
                }
            }
            k.push(self.simple_key(tail)?);
            if index.contains_key(&k) {
                return Err(Error {
                    range: tail.range,
                    msg: format!("cannot redefine key `{}`", show(&k)),
                });
            }
            let v = self.val(&kv.val)?;
            index.insert(k.clone(), t.len());
            t.push((k, Some(v)));
        }
        let mut out = Table::default();
        for (k, v) in t {
            if let Some(v) = v {
                insert(&mut out, r, &k, v);
            }
        }
        Ok(out)
    }

    /// `elabSubKeys`: the key under the current table, its prefixes declared dotted.
    fn sub_keys(&self, st: &mut State, ks: &[Atom]) -> Result<Path, Error> {
        let mut k = st.curr_key.clone();
        for a in ks {
            k.push(self.simple_key(a)?);
            match st.key_tys.get(&k) {
                Some(KeyTy::DottedPrefix) => {}
                Some(&ty) => return Err(redefine(a.range, ty, &k)),
                None => st.set_key_ty(k.clone(), KeyTy::DottedPrefix),
            }
        }
        Ok(k)
    }

    /// `elabKeyval`.
    fn keyval(&self, st: &mut State, kv: &KeyVal) -> Result<(), Error> {
        let (tail, prefix) = kv.key.parts.split_last().expect("a key has a simple key");
        let mut k = self.sub_keys(st, prefix)?;
        k.push(self.simple_key(tail)?);
        if let Some(&ty) = st.key_tys.get(&k) {
            return Err(redefine(tail.range, ty, &k));
        }
        let v = self.val(&kv.val)?;
        st.push_item(kv.key.range, k.clone(), v);
        st.set_key_ty(k, KeyTy::Value);
        Ok(())
    }

    /// `elabHeaderKeys`: the current array's key types saved, the root's taken, then the header's
    /// prefixes declared (entering the arrays they name).
    fn header_keys(&self, st: &mut State, ks: &[Atom], r: Range) -> Result<Path, Error> {
        let curr = st.curr_arr_key.clone();
        let tys = st.key_tys.clone();
        st.set_arr_key_tys(curr, tys);
        st.set_curr_arr_key(Vec::new());
        let root = st.arr_key_tys.get(&Vec::new()).cloned().unwrap_or_default();
        st.set_key_tys(root);
        let mut k: Path = Vec::new();
        for a in ks {
            k.push(self.simple_key(a)?);
            match st.key_tys.get(&k).copied() {
                Some(KeyTy::Array) => {
                    let Some(tys) = st.arr_key_tys.get(&k).cloned() else {
                        return Err(Error {
                            range: r,
                            msg: format!("(internal) bad array key `{}`", show(&k)),
                        });
                    };
                    st.set_key_tys(tys);
                    st.set_curr_arr_key(k.clone());
                }
                Some(KeyTy::StdTable | KeyTy::HeaderPrefix | KeyTy::DottedPrefix) => {}
                Some(ty) => return Err(redefine(a.range, ty, &k)),
                None => st.set_key_ty(k.clone(), KeyTy::HeaderPrefix),
            }
        }
        Ok(k)
    }

    /// `elabStdTable`.
    fn std_table(&self, st: &mut State, key: &Key, r: Range) -> Result<(), Error> {
        let (tail, prefix) = key.parts.split_last().expect("a key has a simple key");
        let mut k = self.header_keys(st, prefix, r)?;
        k.push(self.simple_key(tail)?);
        if let Some(&ty) = st.key_tys.get(&k)
            && ty != KeyTy::HeaderPrefix
        {
            return Err(redefine(tail.range, ty, &k));
        }
        st.set_curr_key(k.clone());
        st.set_key_ty(k.clone(), KeyTy::StdTable);
        st.push_item(r, k, Value::Table(r, Table::default()));
        Ok(())
    }

    /// `elabArrayTable`.
    fn array_table(&self, st: &mut State, key: &Key, r: Range) -> Result<(), Error> {
        let (tail, prefix) = key.parts.split_last().expect("a key has a simple key");
        let mut k = self.header_keys(st, prefix, r)?;
        k.push(self.simple_key(tail)?);
        let item = || Value::Array(r, vec![Value::Table(r, Table::default())]);
        match st.key_tys.get(&k).copied() {
            Some(KeyTy::Array) => {
                let tys = st
                    .arr_parents
                    .get(&k)
                    .and_then(|p| st.arr_key_tys.get(p))
                    .cloned();
                let Some(tys) = tys else {
                    return Err(Error {
                        range: r,
                        msg: format!("(internal) bad array key `{}`", show(&k)),
                    });
                };
                st.set_key_tys(tys);
                st.set_curr_key(k.clone());
                st.set_curr_arr_key(k.clone());
                st.push_item(r, k, item());
            }
            Some(ty) => return Err(redefine(tail.range, ty, &k)),
            None => {
                st.set_key_ty(k.clone(), KeyTy::Array);
                let parent = st.curr_arr_key.clone();
                let tys = st.key_tys.clone();
                st.set_curr_key(k.clone());
                st.set_curr_arr_key(k.clone());
                st.set_arr_key_tys(parent.clone(), tys);
                st.set_arr_parent(k.clone(), parent);
                st.push_item(r, k, item());
            }
        }
        Ok(())
    }
}

/// `mkSimpleTable.insert`: `new_v` at the dotted key `ks` of `t`, merging tables and arrays
/// (`simpVal` is the identity on the values built here: inline tables are nested already).
fn insert(t: &mut Table, k_ref: Range, ks: &[String], new_v: Value) {
    let Some((k, rest)) = ks.split_first() else {
        return;
    };
    if rest.is_empty() {
        t.alter(k, |v| match (v, new_v) {
            (Some(Value::Table(r, mut vt)), Value::Table(_, nt)) => {
                // `vt ++ newT`: `RBDict.append`, each pair inserted.
                for (k, v) in nt.items {
                    vt.insert(&k, v);
                }
                Value::Table(r, vt)
            }
            (Some(Value::Array(r, mut vs)), Value::Array(_, nvs)) => {
                vs.extend(nvs);
                Value::Array(r, vs)
            }
            (Some(Value::Array(r, mut vs)), nv) => {
                vs.push(nv);
                Value::Array(r, vs)
            }
            (_, nv) => nv,
        });
        return;
    }
    match t.get_mut(k) {
        None => {
            let mut inner = Table::default();
            insert(&mut inner, k_ref, rest, new_v);
            t.push(k, Value::Table(k_ref, inner));
        }
        Some(Value::Array(_, vs)) => {
            if let Some(last) = vs.last_mut() {
                match last {
                    Value::Table(_, t2) => insert(t2, k_ref, rest, new_v),
                    _ => *last = Value::Table(k_ref, Table::default()),
                }
            }
        }
        Some(Value::Table(_, t2)) => insert(t2, k_ref, rest, new_v),
        Some(v) => {
            let mut inner = Table::default();
            insert(&mut inner, k_ref, rest, new_v);
            *v = Value::Table(k_ref, inner);
        }
    }
}

/// `elabToml`: the document's table (`mkSimpleTable` of the items) and the errors logged, in
/// order.
pub fn elab_toml(input: &str, exprs: &[Expr]) -> (Table, Vec<Error>) {
    let e = Elab { input };
    let mut st = State::default();
    let mut errors = Vec::new();
    let mut recovering = false;
    for x in exprs {
        let r = match x {
            Expr::KeyVal(kv) => {
                if recovering {
                    Ok(())
                } else {
                    e.keyval(&mut st, kv)
                }
            }
            Expr::StdTable(k, r) => e.std_table(&mut st, k, *r).map(|()| recovering = false),
            Expr::ArrayTable(k, r) => e.array_table(&mut st, k, *r).map(|()| recovering = false),
        };
        match r {
            Ok(()) => st.commit(),
            Err(err) => {
                st.rollback();
                recovering = true;
                errors.push(err);
            }
        }
    }
    let mut t = Table::default();
    for (r, k, v) in std::mem::take(&mut st.items) {
        insert(&mut t, r, &k, v);
    }
    (t, errors)
}
