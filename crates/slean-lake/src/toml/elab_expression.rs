//! Port of Lake's `Lake.Toml.Elab.Expression` (`src/lake/Lake/Toml/Elab/Expression.lean`):
//! elaborating top-level TOML syntax (key-value pairs, `[table]`s and `[[array]]`s) into a
//! `Toml.Table` in `CoreM`. Lake code is not under a heartbeat budget.
//!
//! `TomlElabM` is `StateT ElabState CoreM`: here the state is a Rust structure over Lean's maps and
//! values (it never escapes to Lean code: `elabToml` runs it whole), and `try … catch` restores
//! it as `StateT` does. The syntax is Lake's TOML grammar (`Lake.Toml.Grammar`): a `toml` node is
//! the header and the expressions separated by line breaks; a `key` is the simple keys separated
//! by `.`; a `keyval` is `key = val`; a table header is `[ key ]`, an array one `[[ key ]]`.

#![forbid(unsafe_code)]

use super::dict::{self, name_order};
use lean_containers::name::quick_cmp;
use lean_containers::tree_map::TreeMapExt;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::containers::{ListApi, ProdApi};
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax, TSyntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;
use slean_core::rt::message as msg;

type CoreResult<T> = Result<T, Exception>;

lean_obj::import! {
    /// `throwErrorAt ref msg` in `CoreM` (`Lake.Toml.Elab.Value`'s specialization).
    fn throw_error_at<T0: lean_obj::Value>(m: &mut CoreM<'_>, r: &Syntax, msg: MessageData) -> core::result::Result<T0, Exception> = "l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg"(r, msg, m..2);
    /// `throwError msg` in `CoreM` (`Lake.Toml.Elab.Value`'s specialization).
    fn throw_error<T0: lean_obj::Value>(m: &mut CoreM<'_>, msg: MessageData) -> core::result::Result<T0, Exception> = "l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0___redArg"(msg, m..2);
    /// `Lake.Toml.elabVal x` (compiled).
    fn elab_val_compiled(m: &mut CoreM<'_>, x: TSyntax) -> core::result::Result<lean_obj::Obj, Exception> = "l_Lake_Toml_elabVal"(x, m..2);
}

/// `KeyTy`: how a key was declared.
const VALUE: u8 = 0;
const STD_TABLE: u8 = 1;
const ARRAY: u8 = 2;
const DOTTED_PREFIX: u8 = 3;
const HEADER_PREFIX: u8 = 4;

fn key_ty_str(ty: u8) -> &'static str {
    match ty {
        VALUE => "value",
        STD_TABLE => "table",
        ARRAY => "array",
        DOTTED_PREFIX => "dotted",
        _ => "header",
    }
}

/// `KeyTy.toString` (private).
pub fn key_ty_to_string(ty: u8) -> LString {
    LString::new(key_ty_str(ty))
}

/// `KeyTy.isValidPrefix` (private): a table, header or dotted key.
pub fn key_ty_is_valid_prefix(ty: u8) -> bool {
    matches!(ty, STD_TABLE | HEADER_PREFIX | DOTTED_PREFIX)
}

/// `NameMap KeyTy`.
type KeyTys = TreeMap<Name, Obj>;

/// `ElabState`.
#[derive(Clone)]
struct ElabState {
    key_tys: KeyTys,
    arr_key_tys: TreeMap<Name, KeyTys>,
    arr_parents: TreeMap<Name, Name>,
    curr_arr_key: Name,
    curr_key: Name,
    /// `Keyval`s: `{ref, key, val}`.
    items: LArray<Obj>,
}

impl ElabState {
    fn new() -> Self {
        ElabState {
            key_tys: KeyTys::empty(),
            arr_key_tys: TreeMap::empty(),
            arr_parents: TreeMap::empty(),
            curr_arr_key: Name::anonymous(),
            curr_key: Name::anonymous(),
            items: LArray::new(),
        }
    }

    /// `keyTys.find? k`.
    fn key_ty(&self, k: &Name) -> Option<u8> {
        self.key_tys
            .get(quick_cmp, k)
            .map(|ty| ty.unbox().expect("a KeyTy is an enumeration") as u8)
    }

    /// `keyTys := keyTys.insert k ty`.
    fn set_key_ty(&mut self, k: Name, ty: u8) {
        let m = std::mem::replace(&mut self.key_tys, KeyTys::empty());
        self.key_tys = m.insert(quick_cmp, k, Obj::boxed(usize::from(ty)));
    }

    /// `items := items.push ⟨ref, k, v⟩`.
    fn push_item(&mut self, r: Syntax, k: Name, v: Obj) {
        let kv = Obj::new_ctor(0, [r.into_obj(), k.into_obj(), v], 0).finish();
        let items = std::mem::take(&mut self.items);
        self.items = items.push(kv);
    }
}

/// `Lake.Toml.<s>`.
fn kind(s: &str) -> Name {
    let lake = Name::str(Name::anonymous(), LString::new("Lake"));
    Name::str(Name::str(lake, LString::new("Toml")), LString::new(s))
}

fn is_of_kind(x: &Syntax, k: &str) -> bool {
    lean_calls::init::prelude::is_of_kind(x.clone(), &kind(k))
}

fn arg(x: &Syntax, i: u64) -> Syntax {
    lean_calls::init::prelude::get_arg(x, &Nat::from_u64(i))
}

fn text(s: &str) -> MessageData {
    msg::of_str(s)
}

/// `throwErrorAt ref msg`, of any result type.
fn throw_at<T>(m: &mut CoreM<'_>, r: &Syntax, msg: MessageData) -> CoreResult<T> {
    throw_error_at::<Obj>(m, r, msg).map(|_| unreachable!("throwErrorAt returns no value"))
}

/// `throwError msg`, of any result type.
fn throw<T>(m: &mut CoreM<'_>, msg: MessageData) -> CoreResult<T> {
    throw_error::<Obj>(m, msg).map(|_| unreachable!("throwError returns no value"))
}

/// `m!"cannot redefine {ty} key `{k}`"`.
fn redefine(ty: u8, k: &Name) -> MessageData {
    let mut acc = None;
    msg::push_chunk(&mut acc, msg::of_str("cannot redefine "));
    msg::push_chunk(&mut acc, msg::of_text(key_ty_str(ty)));
    msg::push_chunk(&mut acc, msg::of_str(" key `"));
    msg::push_chunk(&mut acc, msg::of_name(k));
    msg::push_chunk(&mut acc, msg::of_str("`"));
    acc.expect("chunks")
}

/// `m!"(internal) bad array key `{k}`"`.
fn bad_array_key(k: &Name) -> MessageData {
    let mut acc = None;
    msg::push_chunk(&mut acc, msg::of_str("(internal) bad array key `"));
    msg::push_chunk(&mut acc, msg::of_name(k));
    msg::push_chunk(&mut acc, msg::of_str("`"));
    acc.expect("chunks")
}

/// `` `(key|$[$ks:simpleKey].*) ``: the simple keys of a key.
fn simple_keys(k: &Syntax) -> Option<Vec<Syntax>> {
    if !is_of_kind(k, "key") {
        return None;
    }
    let args = lean_calls::init::prelude::get_args(&arg(k, 0));
    let ks: Vec<Syntax> = args.iter().step_by(2).cloned().collect();
    ks.iter().all(|k| is_of_kind(k, "simpleKey")).then_some(ks)
}

/// `ks.back!` and `ks.pop`.
fn split_last(ks: &[Syntax]) -> (Syntax, &[Syntax]) {
    match ks.split_last() {
        Some((last, init)) => (last.clone(), init),
        None => (Syntax::missing(), ks),
    }
}

fn elab_simple_key(m: &mut CoreM<'_>, k: &Syntax) -> CoreResult<LString> {
    super::elab_value::elab_simple_key(m, TSyntax::from_obj(k.clone().into_obj()))
}

/// `elabSubKeys ks`: the dotted prefixes of a key-value pair's key, from the current table.
fn elab_sub_keys(m: &mut CoreM<'_>, st: &mut ElabState, ks: &[Syntax]) -> CoreResult<Name> {
    let mut k = st.curr_key.clone();
    for k_stx in ks {
        k = Name::str(k, elab_simple_key(m, k_stx)?);
        match st.key_ty(&k) {
            Some(ty) => {
                if ty != DOTTED_PREFIX {
                    return throw_at(m, k_stx, redefine(ty, &k));
                }
            }
            None => st.set_key_ty(k.clone(), DOTTED_PREFIX),
        }
    }
    Ok(k)
}

/// `elabKeyval kv`: a key-value pair.
fn elab_keyval(m: &mut CoreM<'_>, st: &mut ElabState, kv: &Syntax) -> CoreResult<()> {
    if !is_of_kind(kv, "keyval") {
        return throw_at(m, kv, text("ill-formed key-value pair syntax"));
    }
    let k_stx = arg(kv, 0);
    let Some(ks) = simple_keys(&k_stx) else {
        return throw_at(m, &k_stx, text("ill-formed key syntax"));
    };
    let v = arg(kv, 2);
    let (tail_key_stx, init) = split_last(&ks);
    let k = elab_sub_keys(m, st, init)?;
    let k = Name::str(k, elab_simple_key(m, &tail_key_stx)?);
    if let Some(ty) = st.key_ty(&k) {
        return throw_at(m, &tail_key_stx, redefine(ty, &k));
    }
    let v = elab_val_compiled(m, TSyntax::from_obj(v.into_obj()))?;
    st.push_item(k_stx, k.clone(), v);
    st.set_key_ty(k, VALUE);
    Ok(())
}

/// `elabHeaderKeys ks`: the prefixes of a table header's key, from the root (in the current array
/// table's scope when they name it).
fn elab_header_keys(m: &mut CoreM<'_>, st: &mut ElabState, ks: &[Syntax]) -> CoreResult<Name> {
    let arr = std::mem::replace(&mut st.arr_key_tys, TreeMap::empty());
    let arr = arr.insert(quick_cmp, st.curr_arr_key.clone(), st.key_tys.clone());
    st.key_tys = arr
        .get(quick_cmp, &Name::anonymous())
        .cloned()
        .unwrap_or_else(KeyTys::empty);
    st.arr_key_tys = arr;
    st.curr_arr_key = Name::anonymous();
    let mut k = Name::anonymous();
    for k_stx in ks {
        k = Name::str(k, elab_simple_key(m, k_stx)?);
        match st.key_ty(&k) {
            Some(ARRAY) => {
                let Some(key_tys) = st.arr_key_tys.get(quick_cmp, &k).cloned() else {
                    return throw(m, bad_array_key(&k));
                };
                st.key_tys = key_tys;
                st.curr_arr_key = k.clone();
            }
            Some(STD_TABLE | HEADER_PREFIX | DOTTED_PREFIX) => {}
            Some(ty) => return throw_at(m, k_stx, redefine(ty, &k)),
            None => st.set_key_ty(k.clone(), HEADER_PREFIX),
        }
    }
    Ok(k)
}

/// `Value.table x {}`.
fn empty_table_value(x: &Syntax) -> Obj {
    Obj::new_ctor(6, [x.clone().into_obj(), dict::empty_dict()], 0).finish()
}

/// `Value.array x #[.table x {}]`.
fn array_of_empty_table(x: &Syntax) -> Obj {
    let vs = LArray::from_vec(vec![empty_table_value(x)]);
    Obj::new_ctor(5, [x.clone().into_obj(), vs.into_obj()], 0).finish()
}

/// `elabStdTable x`: a `[table]` header.
fn elab_std_table(m: &mut CoreM<'_>, st: &mut ElabState, x: &Syntax) -> CoreResult<()> {
    m.with_ref(x.clone(), |m| {
        if !is_of_kind(x, "stdTable") {
            return throw_at(m, x, text("ill-formed table syntax"));
        }
        let k_stx = arg(x, 1);
        let Some(ks) = simple_keys(&k_stx) else {
            return throw_at(m, &k_stx, text("ill-formed key syntax"));
        };
        let (tail_key, init) = split_last(&ks);
        let k = elab_header_keys(m, st, init)?;
        let k = Name::str(k, elab_simple_key(m, &tail_key)?);
        if let Some(ty) = st.key_ty(&k) {
            if ty != HEADER_PREFIX {
                return throw_at(m, &tail_key, redefine(ty, &k));
            }
        }
        st.curr_key = k.clone();
        st.set_key_ty(k.clone(), STD_TABLE);
        st.push_item(x.clone(), k, empty_table_value(x));
        Ok(())
    })
}

/// `elabArrayTable x`: a `[[array]]` header.
fn elab_array_table(m: &mut CoreM<'_>, st: &mut ElabState, x: &Syntax) -> CoreResult<()> {
    m.with_ref(x.clone(), |m| {
        if !is_of_kind(x, "arrayTable") {
            return throw_at(m, x, text("ill-formed array table syntax"));
        }
        let Some(ks) = simple_keys(&arg(x, 2)) else {
            return throw_at(m, x, text("ill-formed key syntax"));
        };
        let (tail_key, init) = split_last(&ks);
        let k = elab_header_keys(m, st, init)?;
        let k = Name::str(k, elab_simple_key(m, &tail_key)?);
        match st.key_ty(&k) {
            Some(ARRAY) => {
                let key_tys = st
                    .arr_parents
                    .get(quick_cmp, &k)
                    .and_then(|p| st.arr_key_tys.get(quick_cmp, p))
                    .cloned();
                let Some(key_tys) = key_tys else {
                    return throw(m, bad_array_key(&k));
                };
                st.key_tys = key_tys;
                st.curr_key = k.clone();
                st.curr_arr_key = k.clone();
                st.push_item(x.clone(), k, array_of_empty_table(x));
                Ok(())
            }
            Some(ty) => {
                // `s!"…"`: the key's `toString`, the message one string.
                let s = format!(
                    "cannot redefine {} key `{}`",
                    key_ty_str(ty),
                    lean_calls::init::data::to_string::name::to_string(k.clone(), true).as_str()
                );
                throw_at(m, &tail_key, msg::of_str(&s))
            }
            None => {
                st.set_key_ty(k.clone(), ARRAY);
                let parent = st.curr_arr_key.clone();
                let arr = std::mem::replace(&mut st.arr_key_tys, TreeMap::empty());
                st.arr_key_tys = arr.insert(quick_cmp, parent.clone(), st.key_tys.clone());
                let parents = std::mem::replace(&mut st.arr_parents, TreeMap::empty());
                st.arr_parents = parents.insert(quick_cmp, k.clone(), parent);
                st.curr_key = k.clone();
                st.curr_arr_key = k.clone();
                st.push_item(x.clone(), k, array_of_empty_table(x));
                Ok(())
            }
        }
    })
}

/// `elabExpression x` (private): a key-value pair or a table header (unused by Lake: `elabToml`
/// matches the expressions itself).
#[allow(dead_code)]
fn elab_expression(m: &mut CoreM<'_>, st: &mut ElabState, x: &Syntax) -> CoreResult<()> {
    if is_of_kind(x, "keyval") {
        elab_keyval(m, st, x)
    } else if is_of_kind(x, "stdTable") {
        elab_std_table(m, st, x)
    } else if is_of_kind(x, "arrayTable") {
        elab_array_table(m, st, x)
    } else {
        throw_at(m, x, text("ill-formed expression syntax"))
    }
}

/// `Name.components`: the single-component names of `k`, outermost first.
fn components(k: &Name, out: &mut Vec<Name>) {
    match k.view() {
        NameView::Str { pre, str } => {
            components(pre, out);
            out.push(Name::str(Name::anonymous(), str.clone()));
        }
        NameView::Num { pre, i } => {
            components(pre, out);
            out.push(Name::num(Name::anonymous(), i.clone()));
        }
        _ => {}
    }
}

/// `Value.table ref t`.
fn table_value(r: Obj, t: Obj) -> Obj {
    Obj::new_ctor(6, [r, t], 0).finish()
}

/// `Value.array ref vs`.
fn array_value(r: Obj, vs: LArray<Obj>) -> Obj {
    Obj::new_ctor(5, [r, vs.into_obj()], 0).finish()
}

/// A value's constructor and fields, taken out of it (in place when it is exclusive).
fn value_parts(mut v: Obj) -> (u8, Obj, Obj) {
    let tag = v.tag().expect("a TOML value is a constructor");
    if tag == 5 || tag == 6 {
        let mut c = v.make_mut().expect("a TOML value");
        (tag, c.take(0), c.take(1))
    } else {
        (tag, Obj::boxed(0), v)
    }
}

/// `mkSimpleTable.simpVal v` (private): tables' dotted keys nested, arrays' values too.
pub fn mk_simple_table_simp_val(v: Obj) -> Obj {
    match value_parts(v) {
        (6, r, t) => {
            let mut out = dict::empty_dict();
            for kv in dict::items(&t).iter() {
                let mut ks = Vec::new();
                components(Name::cast_ref(kv.fst()), &mut ks);
                if !ks.is_empty() {
                    let k = ks.remove(0);
                    out = insert(out, r.clone(), k, &ks, kv.snd().clone());
                }
            }
            table_value(r, out)
        }
        (5, r, vs) => {
            let vs = LArray::<Obj>::from_obj(vs);
            array_value(
                r,
                vs.iter()
                    .map(|v| mk_simple_table_simp_val(v.clone()))
                    .collect(),
            )
        }
        (_, _, v) => v,
    }
}

/// `mkSimpleTable.insert t kRef k ks newV` (private): `newV` at the key `k.ks` of `t`.
pub fn mk_simple_table_insert(
    t: Obj,
    k_ref: Syntax,
    k: Name,
    ks: lean_types::List<Name>,
    new_v: Obj,
) -> Obj {
    let ks: Vec<Name> = ks.iter().cloned().collect();
    insert(t, k_ref.into_obj(), k, &ks, new_v)
}

fn insert(t: Obj, k_ref: Obj, k: Name, ks: &[Name], new_v: Obj) -> Obj {
    match ks.split_first() {
        None => dict::alter_by(
            &name_order,
            k.into_obj(),
            |v| {
                let new_v = mk_simple_table_simp_val(new_v);
                match v.map(value_parts) {
                    Some((6, r, vt)) if new_v.tag() == Some(6) => {
                        let new_t = new_v.ctor().expect("a table value").field(1).clone();
                        table_value(
                            r,
                            dict::append_array_by(&name_order, vt, dict::items(&new_t)),
                        )
                    }
                    Some((5, r, vs)) => {
                        let vs = LArray::<Obj>::from_obj(vs);
                        if new_v.tag() == Some(5) {
                            let new_vs = LArray::<Obj>::cast_ref(
                                new_v.ctor().expect("an array value").field(1),
                            );
                            let vs = new_vs.iter().fold(vs, |vs, v| vs.push(v.clone()));
                            array_value(r, vs)
                        } else {
                            array_value(r, vs.push(new_v))
                        }
                    }
                    _ => new_v,
                }
            },
            t,
        ),
        Some((k2, ks)) => dict::alter_by(
            &name_order,
            k.into_obj(),
            |v| match v.map(value_parts) {
                Some((5, r, vs)) => {
                    let mut vs = LArray::<Obj>::from_obj(vs);
                    // `vs.modify (vs.size - 1)`: nothing for an empty array.
                    if let Some(last) = vs.len().checked_sub(1) {
                        let x = vs.make_mut().take(last);
                        let x = match value_parts(x) {
                            (6, r, t2) => {
                                table_value(r, insert(t2, k_ref.clone(), k2.clone(), ks, new_v))
                            }
                            _ => table_value(k_ref.clone(), dict::empty_dict()),
                        };
                        vs = vs.set(last, x);
                    }
                    array_value(r, vs)
                }
                Some((6, r, t2)) => {
                    table_value(r, insert(t2, k_ref.clone(), k2.clone(), ks, new_v))
                }
                _ => table_value(
                    k_ref.clone(),
                    insert(dict::empty_dict(), k_ref.clone(), k2.clone(), ks, new_v),
                ),
            },
            t,
        ),
    }
}

/// `mkSimpleTable items` (private): a table of simple key-value pairs from dotted ones
/// (`{a.b := [c.d := 0]}, {a.b := [c.e := 1]}` is `{a := {b := [{c := {d := 0, e := 1}}]}}`).
pub fn mk_simple_table(items: &LArray<Obj>) -> Obj {
    let mut t = dict::empty_dict();
    for kv in items.iter() {
        let c = kv.ctor().expect("a Keyval is a structure");
        let (k_ref, k, v) = (c.field(0), Name::cast_ref(c.field(1)), c.field(2));
        let mut ks = Vec::new();
        components(k, &mut ks);
        if !ks.is_empty() {
            let k = ks.remove(0);
            t = insert(t, k_ref.clone(), k, &ks, v.clone());
        }
    }
    t
}

/// `logErrorAt ref msg` in `CoreM`.
fn log_error_at(m: &mut CoreM<'_>, r: Syntax, msg: MessageData) -> CoreResult<()> {
    use lean_calls::lean::core_m as core;
    let act = lean_calls::lean::log::log_at::<Obj>(
        core::INST_MONAD_CORE_M.get().clone(),
        core::INST_MONAD_LOG_CORE_M.get().clone(),
        core::INST_ADD_MESSAGE_CONTEXT_CORE_M.get().clone(),
        core::INST_MONAD_OPTIONS_CORE_M.get().clone(),
        r,
        msg,
        2,
        false,
    );
    lean_obj::closure::Closure::from_obj(act)
        .call(m, vec![])
        .map(drop)
        .map_err(Exception::from_obj)
}

/// `Lake.Toml.elabToml x`: the table of a TOML document. After an error the expressions up to the
/// next table header are skipped; every error is logged.
pub fn elab_toml(m: &mut CoreM<'_>, x: TSyntax) -> CoreResult<Obj> {
    use std::cell::{Cell, RefCell};
    let x = Syntax::cast_ref(x.as_obj()).clone();
    if !(is_of_kind(&x, "toml") && is_of_kind(&arg(&x, 0), "header")) {
        return throw_at(m, &x, text("ill-formed TOML syntax"));
    }
    let xs = lean_calls::init::prelude::get_args(&arg(&x, 1));
    let st = RefCell::new(ElabState::new());
    let recovering = Cell::new(false);
    for x in xs.iter().step_by(2) {
        let saved = st.borrow().clone();
        lean_obj::except::try_catch(
            m,
            |m| -> CoreResult<()> {
                let st = &mut *st.borrow_mut();
                if is_of_kind(x, "keyval") {
                    if !recovering.get() {
                        elab_keyval(m, st, x)?;
                    }
                } else if is_of_kind(x, "stdTable") {
                    elab_std_table(m, st, x)?;
                    recovering.set(false);
                } else if is_of_kind(x, "arrayTable") {
                    elab_array_table(m, st, x)?;
                    recovering.set(false);
                } else {
                    log_error_at(m, x.clone(), text("ill-formed expression syntax"))?;
                }
                Ok(())
            },
            |m, e| {
                // `StateT`'s `tryCatch`: the handler runs from the state before the `try`.
                *st.borrow_mut() = saved;
                recovering.set(true);
                let r = lean_calls::lean::exception::get_ref(&e);
                log_error_at(m, r, lean_calls::lean::exception::to_message_data(e))
            },
        )?;
    }
    Ok(mk_simple_table(&st.borrow().items))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn toml_key_kinds_print_as_lakes() {
        let all: Vec<&str> = (0..5).map(key_ty_str).collect();
        assert_eq!(all, ["value", "table", "array", "dotted", "header"]);
        assert!(key_ty_is_valid_prefix(STD_TABLE) && !key_ty_is_valid_prefix(VALUE));
    }
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

/// `Lake.Toml.instInhabitedElabState.default` (private structure): the derived default (empty
/// maps, anonymous names, no array-of-tables keys).
pub fn inst_inhabited_elab_state() -> Obj {
    // An empty map is the tree's `leaf` (constructor 1).
    let leaf = || Obj::boxed(1);
    Obj::new_ctor(
        0,
        [
            leaf(),
            leaf(),
            leaf(),
            Obj::boxed(0),
            Obj::boxed(0),
            LArray::<Obj>::new().into_obj(),
        ],
        0,
    )
    .finish()
}
