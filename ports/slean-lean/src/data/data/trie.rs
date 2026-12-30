//! Lean/Data/Trie.lean: a string trie branching on UTF-8 bytes (the tokenizer's token table).
//! `leaf v` is constructor 0 with the field `v`; `node1 v c t` constructor 1 with the fields `v`,
//! `t` and the byte `c`; `node v cs ts` constructor 2 with the fields `v`, `cs` (a `ByteArray`),
//! `ts`.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LByteArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Inhabited;
use lean_types::lean::data::trie::Trie;
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;

enum View<'a> {
    Leaf(&'a Obj),
    Node1(&'a Obj, u8, &'a Obj),
    Node(&'a Obj, &'a LByteArray, &'a LArray<Obj>),
}

fn view(t: &Obj) -> View<'_> {
    let c = t.ctor().expect("a trie");
    match c.tag() {
        0 => View::Leaf(c.field(0)),
        1 => View::Node1(c.field(0), c.u8(0), c.field(1)),
        _ => View::Node(
            c.field(0),
            LByteArray::cast_ref(c.field(1)),
            LArray::cast_ref(c.field(2)),
        ),
    }
}

fn leaf(v: Obj) -> Obj {
    Obj::new_ctor(0, [v], 0).finish()
}

fn node1(v: Obj, c: u8, t: Obj) -> Obj {
    Obj::new_ctor(1, [v, t], 1).u8(0, c).finish()
}

fn node(v: Obj, cs: LByteArray, ts: LArray<Obj>) -> Obj {
    Obj::new_ctor(2, [v, cs.into_obj(), ts.into_obj()], 0).finish()
}

fn is_some(o: &Obj) -> bool {
    o.unbox().is_none()
}

/// `ts[idx]!`: in bounds whenever the trie is well formed; otherwise Lean's out-of-bounds panic
/// and `default` (`leaf none`).
fn child(ts: &LArray<Obj>, idx: usize) -> Obj {
    match ts.get(idx) {
        Some(t) => t.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            &Inhabited::mk(leaf(Obj::boxed(0))),
            LString::new("Error: index out of bounds"),
        ),
    }
}

/// `empty`: `leaf none`.
#[lean_obj::lean_export("Lean.Data.Trie.empty", erased = [0], red_arg(void), red_arg_boxed)]
pub fn empty() -> Trie<Obj> {
    Trie::from_obj(leaf(Obj::boxed(0)))
}

/// `upsert.insertEmpty i`.
fn insert_empty(s: &[u8], i: usize, f: &Closure) -> Obj {
    if i < s.len() {
        node1(Obj::boxed(0), s[i], insert_empty(s, i + 1, f))
    } else {
        // `leaf (f .none)`: the value coerced to `some`.
        leaf(update(f, Obj::boxed(0)))
    }
}

/// `f v` as the new value (`some (f v)`).
fn update(f: &Closure, v: Obj) -> Obj {
    LOption::<Obj>::from_option(Some(f.apply1(v))).into_obj()
}

/// The fields of an owned node, taken out (in place when it is exclusive).
fn take(mut t: Obj) -> (u8, u8, Obj, Obj, Obj) {
    let c = t.ctor().expect("a trie");
    let (tag, byte) = (c.tag(), if c.tag() == 1 { c.u8(0) } else { 0 });
    let mut m = t.make_mut().expect("a trie");
    match tag {
        0 => (0, 0, m.take(0), Obj::boxed(0), Obj::boxed(0)),
        1 => (1, byte, m.take(0), m.take(1), Obj::boxed(0)),
        _ => (2, 0, m.take(0), m.take(1), m.take(2)),
    }
}

fn upsert_loop(s: &[u8], i: usize, t: Obj, f: &Closure) -> Obj {
    let (tag, c2, v, a, b) = take(t);
    match tag {
        0 => {
            if i < s.len() {
                node1(v, s[i], insert_empty(s, i + 1, f))
            } else {
                leaf(update(f, v))
            }
        }
        1 => {
            if i < s.len() {
                let c = s[i];
                if c == c2 {
                    node1(v, c2, upsert_loop(s, i + 1, a, f))
                } else {
                    let t = insert_empty(s, i + 1, f);
                    node(
                        v,
                        LByteArray::from_slice(&[c, c2]),
                        LArray::from_vec(vec![t, a]),
                    )
                }
            } else {
                node1(update(f, v), c2, a)
            }
        }
        _ => {
            let cs = LByteArray::from_obj(a);
            let mut ts = LArray::<Obj>::from_obj(b);
            if i < s.len() {
                let c = s[i];
                match cs.as_slice().iter().position(|&x| x == c) {
                    None => {
                        let t = insert_empty(s, i + 1, f);
                        node(v, cs.push(c), ts.push(t))
                    }
                    Some(idx) => {
                        if idx < ts.len() {
                            let mut m = ts.make_mut();
                            let old = m.take(idx);
                            m.set(idx, upsert_loop(s, i + 1, old, f));
                        }
                        node(v, cs, ts)
                    }
                }
            } else {
                node(update(f, v), cs, ts)
            }
        }
    }
}
/// `upsert t s f`.
#[lean_obj::lean_export("Lean.Data.Trie.upsert", erased = [0], boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed)]
pub fn upsert(t: Trie<Obj>, s: &LString, f: Obj) -> Trie<Obj> {
    let f = Closure::from_obj(f);
    Trie::from_obj(upsert_loop(s.as_bytes(), 0, t.into_obj(), &f))
}
/// `insert t s val`: `upsert t s fun _ => val`.
#[lean_obj::lean_export("Lean.Data.Trie.insert", erased = [0], boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed)]
pub fn insert(t: Trie<Obj>, s: &LString, val: Obj) -> Trie<Obj> {
    let f = Closure::from_fn_with(vec![val], 1, |c, _| c[0].take());
    Trie::from_obj(upsert_loop(s.as_bytes(), 0, t.into_obj(), &f))
}
/// `find? t s`.
#[lean_obj::lean_export("Lean.Data.Trie.find?", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn find_q(t: &Trie<Obj>, s: &LString) -> LOption<Obj> {
    LOption::from_obj(find_in(t, s).cloned().unwrap_or(Obj::boxed(0)))
}

/// Whether `find? t s` is some value. (Nobody counts who holds that: all files with one header look up all of its tokens in the same tables.)
pub fn has(t: &Trie<Obj>, s: &LString) -> bool {
    find_in(t, s).is_some_and(is_some)
}

/// The value at `s`, the `Option` that a node of `t` holds, if there is such a node.
fn find_in<'a>(t: &'a Trie<Obj>, s: &LString) -> Option<&'a Obj> {
    // Walked by reference: the trie is borrowed for the whole call, so no node is cloned on the
    // way (each clone and drop is a reference-count update on shared, often multi-threaded nodes).
    let s = s.as_bytes();
    let mut t: &Obj = t.as_obj();
    let mut i = 0;
    loop {
        match view(t) {
            View::Leaf(v) => return (i >= s.len()).then_some(v),
            View::Node1(v, c2, t2) => {
                if i >= s.len() {
                    return Some(v);
                }
                if s[i] != c2 {
                    return None;
                }
                t = t2;
            }
            View::Node(v, cs, ts) => {
                if i >= s.len() {
                    return Some(v);
                }
                let idx = cs.as_slice().iter().position(|&x| x == s[i])?;
                match ts.get(idx) {
                    Some(next) => t = next,
                    None => {
                        // `ts[idx]!` out of bounds: Lean's panic, then `leaf none`, under which
                        // nothing is found.
                        let _ = child(ts, idx);
                        return None;
                    }
                }
            }
        }
        i += 1;
    }
}
/// `values.go`: the node's value, then its children's, depth first.
fn values_into(t: &Obj, out: &mut Vec<Obj>) {
    let push = |v: &Obj, out: &mut Vec<Obj>| {
        if is_some(v) {
            out.push(v.ctor().unwrap().field(0).clone());
        }
    };
    match view(t) {
        View::Leaf(v) => push(v, out),
        View::Node1(v, _, t2) => {
            push(v, out);
            values_into(t2, out);
        }
        View::Node(v, _, ts) => {
            push(v, out);
            for t2 in ts.iter() {
                values_into(t2, out);
            }
        }
    }
}
/// `values t`.
#[lean_obj::lean_export("Lean.Data.Trie.values", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn values(t: &Trie<Obj>) -> LArray<Obj> {
    let mut out = Vec::new();
    values_into(t.as_obj(), &mut out);
    LArray::from_vec(out)
}
/// `findPrefix t pre`: the values under the node of `pre`.
#[lean_obj::lean_export("Lean.Data.Trie.findPrefix", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn find_prefix(t: &Trie<Obj>, pre: &LString) -> LArray<Obj> {
    let pre = pre.as_bytes();
    let mut t = t.as_obj().clone();
    for &c in pre {
        let next = match view(&t) {
            View::Leaf(_) => return LArray::new(),
            View::Node1(_, c2, t2) => {
                if c != c2 {
                    return LArray::new();
                }
                t2.clone()
            }
            View::Node(_, cs, ts) => match cs.as_slice().iter().position(|&x| x == c) {
                None => return LArray::new(),
                Some(idx) => child(ts, idx),
            },
        };
        t = next;
    }
    let mut out = Vec::new();
    values_into(&t, &mut out);
    LArray::from_vec(out)
}
/// `matchPrefix` over raw byte slice and `usize` positions (avoids `PosRaw`/`Nat` boxing).
#[inline]
pub(crate) fn match_prefix_bytes(
    bytes: &[u8],
    t: &Trie<Obj>,
    mut i: usize,
    end: usize,
) -> LOption<Obj> {
    let end = end.min(bytes.len());
    // Walked by reference (as `find_q`), the last value seen kept as a reference until returned.
    let mut t: &Obj = t.as_obj();
    let mut res: Option<&Obj> = None;
    let done = |res: Option<&Obj>| LOption::from_obj(res.map_or(Obj::boxed(0), Obj::clone));
    loop {
        match view(t) {
            View::Leaf(v) => return done(if is_some(v) { Some(v) } else { res }),
            View::Node1(v, c2, t2) => {
                if is_some(v) {
                    res = Some(v);
                }
                if i < end && bytes[i] == c2 {
                    t = t2;
                } else {
                    return done(res);
                }
            }
            View::Node(v, cs, ts) => {
                if is_some(v) {
                    res = Some(v);
                }
                if i >= end {
                    return done(res);
                }
                let b = bytes[i];
                let Some(idx) = cs.as_slice().iter().position(|&x| x == b) else {
                    return done(res);
                };
                match ts.get(idx) {
                    Some(next) => t = next,
                    None => {
                        // `ts[idx]!` out of bounds: Lean's panic, then `leaf none`.
                        let _ = child(ts, idx);
                        return done(res);
                    }
                }
            }
        }
        i += 1;
    }
}

/// `matchPrefix s t i endByte`: the value of the longest prefix of `s[i:endByte]` in `t`.
#[lean_obj::lean_export("Lean.Data.Trie.matchPrefix", erased = [0, 5], boxed, red_arg(x1 borrowed, x2 borrowed, x3, x4 borrowed), red_arg_boxed)]
pub fn match_prefix(
    s: &LString,
    t: &Trie<Obj>,
    i: lean_types::init::prelude::PosRaw,
    end_byte: &Nat,
) -> LOption<Obj> {
    let bytes = s.as_bytes();
    let end = end_byte.to_u64().map_or(bytes.len(), |e| e as usize);
    let i = Nat::cast_ref(i.as_obj())
        .to_u64()
        .map_or(usize::MAX, |i| i as usize);
    match_prefix_bytes(bytes, t, i, end)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Data.Trie.matchPrefix._auto_1", module = "Lean.Data.Trie")] pub c_l_lean_data_trie_matchprefix_auto_1 "Lean.Data.Trie.matchPrefix._auto_1" = {
        let v120_x_1 = c_l_lean_data_trie_matchprefix_auto_1_closed_16();
        let v119_x_1 = c_l_lean_data_trie_matchprefix_auto_1_closed_16();
        let v118_x_1 = c_l_lean_data_trie_matchprefix_auto_1_closed_16();
        let v117_x_1 = c_l_lean_data_trie_matchprefix_auto_1_closed_16();
        let v114_x_1 = c_l_lean_data_trie_matchprefix_auto_1_closed_16();
        let v114_x_2 = c_l_lean_data_trie_matchprefix_auto_1_closed_5();
        let v115_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v114_x_2.clone()).push(v114_x_1.clone()));
        let v113_x_1 = s("optConfig");
        let v113_x_2 = c_l_lean_data_trie_matchprefix_auto_1_closed_2();
        let v113_x_3 = c_l_lean_data_trie_matchprefix_auto_1_closed_1();
        let v113_x_4 = c_l_lean_data_trie_matchprefix_auto_1_closed_0();
        let v115_x_2 = f_l_lean_name_mkstr4(v113_x_4.clone(), v113_x_3.clone(), v113_x_2.clone(), v113_x_1.clone());
        let v115_x_3 = boxed(2);
        let v116_x_1 = ctor(1, [v115_x_3.clone(), v115_x_2.clone(), v115_x_1.clone()], 0).finish();
        let v110_x_1 = c_l_lean_data_trie_matchprefix_auto_1_closed_10();
        let v111_x_1 = f_l_lean_mkatom(v110_x_1.clone());
        let v111_x_2 = c_l_lean_data_trie_matchprefix_auto_1_closed_5();
        let v116_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v111_x_2.clone()).push(v111_x_1.clone()));
        let v117_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v116_x_2.clone()).push(v116_x_1.clone()));
        let v118_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v117_x_2.clone()).push(v117_x_1.clone()));
        let v119_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v118_x_2.clone()).push(v118_x_1.clone()));
        let v120_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v119_x_2.clone()).push(v119_x_1.clone()));
        let v121_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v120_x_2.clone()).push(v120_x_1.clone()));
        let v109_x_1 = c_l_lean_data_trie_matchprefix_auto_1_closed_10();
        let v109_x_2 = c_l_lean_data_trie_matchprefix_auto_1_closed_2();
        let v109_x_3 = c_l_lean_data_trie_matchprefix_auto_1_closed_1();
        let v109_x_4 = c_l_lean_data_trie_matchprefix_auto_1_closed_0();
        let v121_x_2 = f_l_lean_name_mkstr4(v109_x_4.clone(), v109_x_3.clone(), v109_x_2.clone(), v109_x_1.clone());
        let v121_x_3 = boxed(2);
        let v122_x_1 = ctor(1, [v121_x_3.clone(), v121_x_2.clone(), v121_x_1.clone()], 0).finish();
        let v122_x_2 = c_l_lean_data_trie_matchprefix_auto_1_closed_5();
        let v123_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v122_x_2.clone()).push(v122_x_1.clone()));
        let v123_x_2 = c_l_lean_data_trie_matchprefix_auto_1_closed_9();
        let v123_x_3 = boxed(2);
        let v124_x_1 = ctor(1, [v123_x_3.clone(), v123_x_2.clone(), v123_x_1.clone()], 0).finish();
        let v124_x_2 = c_l_lean_data_trie_matchprefix_auto_1_closed_5();
        let v125_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v124_x_2.clone()).push(v124_x_1.clone()));
        let v131_x_1 = s("tacticSeq1Indented");
        let v131_x_2 = c_l_lean_data_trie_matchprefix_auto_1_closed_2();
        let v131_x_3 = c_l_lean_data_trie_matchprefix_auto_1_closed_1();
        let v131_x_4 = c_l_lean_data_trie_matchprefix_auto_1_closed_0();
        let v125_x_2 = f_l_lean_name_mkstr4(v131_x_4.clone(), v131_x_3.clone(), v131_x_2.clone(), v131_x_1.clone());
        let v125_x_3 = boxed(2);
        let v126_x_1 = ctor(1, [v125_x_3.clone(), v125_x_2.clone(), v125_x_1.clone()], 0).finish();
        let v126_x_2 = c_l_lean_data_trie_matchprefix_auto_1_closed_5();
        let v128_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v126_x_2.clone()).push(v126_x_1.clone()));
        let v129_x_1 = s("tacticSeq");
        let v129_x_2 = c_l_lean_data_trie_matchprefix_auto_1_closed_2();
        let v129_x_3 = c_l_lean_data_trie_matchprefix_auto_1_closed_1();
        let v129_x_4 = c_l_lean_data_trie_matchprefix_auto_1_closed_0();
        let v128_x_2 = f_l_lean_name_mkstr4(v129_x_4.clone(), v129_x_3.clone(), v129_x_2.clone(), v129_x_1.clone());
        let v128_x_3 = boxed(2);
        ctor(1, [v128_x_3.clone(), v128_x_2.clone(), v128_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_data_trie_matchprefix_auto_1_closed_0 "Lean.Data.Trie.matchPrefix._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_data_trie_matchprefix_auto_1_closed_1 "Lean.Data.Trie.matchPrefix._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_data_trie_matchprefix_auto_1_closed_10 "Lean.Data.Trie.matchPrefix._auto_1._closed_10" = { s("simp") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_data_trie_matchprefix_auto_1_closed_16 "Lean.Data.Trie.matchPrefix._auto_1._closed_16" = {
        let x_1 = c_l_lean_data_trie_matchprefix_auto_1_closed_5();
        let x_2 = c_l_lean_data_trie_matchprefix_auto_1_closed_9();
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_data_trie_matchprefix_auto_1_closed_2 "Lean.Data.Trie.matchPrefix._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_data_trie_matchprefix_auto_1_closed_5 "Lean.Data.Trie.matchPrefix._auto_1._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_data_trie_matchprefix_auto_1_closed_9 "Lean.Data.Trie.matchPrefix._auto_1._closed_9" = { let x_1 = s("null"); f_l_lean_name_mkstr1(x_1.clone()) } }
}
