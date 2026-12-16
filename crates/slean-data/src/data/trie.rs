//! Lean/Data/Trie.lean: a string trie branching on UTF-8 bytes (the tokenizer's token table).
//! `leaf v` is constructor 0 with the field `v`; `node1 v c t` constructor 1 with the fields `v`,
//! `t` and the byte `c`; `node v cs ts` constructor 2 with the fields `v`, `cs` (a `ByteArray`),
//! `ts`.

use lean_calls::init::prelude::panic_core;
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
        None => panic_core(
            &Inhabited::mk(leaf(Obj::boxed(0))),
            LString::new("Error: index out of bounds"),
        ),
    }
}

/// `empty`: `leaf none`.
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
pub fn upsert(t: Trie<Obj>, s: &LString, f: Obj) -> Trie<Obj> {
    let f = Closure::from_obj(f);
    Trie::from_obj(upsert_loop(s.as_str().as_bytes(), 0, t.into_obj(), &f))
}
/// `insert t s val`: `upsert t s fun _ => val`.
pub fn insert(t: Trie<Obj>, s: &LString, val: Obj) -> Trie<Obj> {
    let f = Closure::from_fn_with(vec![val], 1, |c, _| c[0].clone());
    Trie::from_obj(upsert_loop(s.as_str().as_bytes(), 0, t.into_obj(), &f))
}
/// `find? t s`.
pub fn find_q(t: &Trie<Obj>, s: &LString) -> LOption<Obj> {
    // Walked by reference: the trie is borrowed for the whole call, so no node is cloned on the
    // way (each clone and drop is a reference-count update on shared, often multi-threaded nodes).
    let s = s.as_str().as_bytes();
    let none = || LOption::from_obj(Obj::boxed(0));
    let mut t: &Obj = t.as_obj();
    let mut i = 0;
    loop {
        match view(t) {
            View::Leaf(v) => {
                return if i < s.len() {
                    none()
                } else {
                    LOption::from_obj(v.clone())
                };
            }
            View::Node1(v, c2, t2) => {
                if i >= s.len() {
                    return LOption::from_obj(v.clone());
                }
                if s[i] != c2 {
                    return none();
                }
                t = t2;
            }
            View::Node(v, cs, ts) => {
                if i >= s.len() {
                    return LOption::from_obj(v.clone());
                }
                let Some(idx) = cs.as_slice().iter().position(|&x| x == s[i]) else {
                    return none();
                };
                match ts.get(idx) {
                    Some(next) => t = next,
                    None => {
                        // `ts[idx]!` out of bounds: Lean's panic, then `leaf none`, under which
                        // nothing is found.
                        let _ = child(ts, idx);
                        return none();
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
pub fn values(t: &Trie<Obj>) -> LArray<Obj> {
    let mut out = Vec::new();
    values_into(t.as_obj(), &mut out);
    LArray::from_vec(out)
}
/// `findPrefix t pre`: the values under the node of `pre`.
pub fn find_prefix(t: &Trie<Obj>, pre: &LString) -> LArray<Obj> {
    let pre = pre.as_str().as_bytes();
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
/// `matchPrefix s t i endByte`: the value of the longest prefix of `s[i:endByte]` in `t`.
pub fn match_prefix(
    s: &LString,
    t: &Trie<Obj>,
    i: lean_types::init::prelude::PosRaw,
    end_byte: &Nat,
) -> LOption<Obj> {
    let i = Nat::cast_ref(i.as_obj()).clone();
    let bytes = s.as_str().as_bytes();
    let end = end_byte
        .to_u64()
        .map_or(bytes.len(), |e| (e as usize).min(bytes.len()));
    let mut i = i.to_u64().map_or(usize::MAX, |i| i as usize);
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
                let Some(idx) = cs.as_slice().iter().position(|&x| x == bytes[i]) else {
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
