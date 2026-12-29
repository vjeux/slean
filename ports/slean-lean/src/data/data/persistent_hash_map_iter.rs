//! Lean/Data/Iterators/Producers/PersistentHashMap.lean: `PersistentHashMap.iter`, a finite
//! iterator over a persistent hash map's pairs, whose state is a zipper of the trie frames still to
//! visit (`Zipper`), and the measures its termination proof uses.
//!
//! Shapes, as compiled code lays them out: `Zipper.done` is the scalar 0, `consEntries es z` and
//! `consCollision keys vals z` constructors 1 and 2; a `Subarray` is `⟨array, start, stop⟩`; an
//! `IterStep` is `yield it out` (0), `skip it` (1) or the scalar `done` (2); an `Entry` is `entry k v`
//! (0), `ref node` (1) or the scalar `null` (2); a `Node` is `entries es` (0) or `collision keys vals`
//! (1). `IterM` and `PersistentHashMap` are their one field.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::data::iterators::basic::IterM;
use lean_types::init::prelude::{BEq, Hashable, Monad};
use lean_types::lean::data::iterators::producers::persistent_hash_map::Zipper;
use lean_types::lean::data::persistent_hash_map::{Entry, Node, PersistentHashMap};
use lean_types::prelude::*;

type PNode = Node<Obj, Obj>;
type PEntry = Entry<Obj, Obj, PNode>;

lean_obj::import! {
    fn array_to_subarray(a: Obj, start: Obj, stop: Obj) -> Obj = "l_Array_toSubarray___redArg";
    fn subarray_drop(s: Obj, n: &Obj) -> Obj = "l_Subarray_drop___redArg";
    fn subarray_get(s: &Obj, i: &Obj) -> Obj = "l_Subarray_get___redArg";
}

/// `as.toSubarray`: all of `as`.
fn whole(a: &Obj) -> Obj {
    let n = LArray::<Obj>::cast_ref(a).len() as u64;
    array_to_subarray(
        a.clone(),
        Nat::from_u64(0).into_obj(),
        Nat::from_u64(n).into_obj(),
    )
}

/// A subarray's `size`, `stop - start`.
fn subarray_size(s: &Obj) -> Nat {
    let c = s.ctor().expect("a Subarray");
    Nat::cast_ref(c.field(2)).sub(Nat::cast_ref(c.field(1)))
}

/// `Zipper.prependNode node z`: the node's entries, or its collision keys and values, as a frame
/// in front of `z`.
#[lean_obj::lean_export("Lean.PersistentHashMap.Zipper.prependNode", erased = [0, 1], red_arg(x2, x3))]
pub fn prepend_node(node: PNode, z: Zipper<Obj, Obj>) -> Obj {
    prepend_node_obj(node.as_obj(), z.into_obj())
}

fn prepend_node_obj(node: &Obj, z: Obj) -> Obj {
    slean_rt::containers::walked::looked_into(node);
    let n = node.ctor().expect("a PersistentHashMap.Node");
    if n.tag() == 0 {
        Obj::new_ctor(1, [whole(n.field(0)), z], 0).finish()
    } else {
        Obj::new_ctor(2, [whole(n.field(0)), whole(n.field(1)), z], 0).finish()
    }
}

/// `IterStep.yield it out`.
fn yield_step(it: Obj, out: Obj) -> Obj {
    Obj::new_ctor(0, [it, out], 0).finish()
}

/// `IterStep.skip it`.
fn skip_step(it: Obj) -> Obj {
    Obj::new_ctor(1, [it], 0).finish()
}

/// `Zipper.step it`: the next pair of the first frame (`yield`), a step into a child node or past
/// a null entry or an exhausted frame (`skip`), or `done`.
#[lean_obj::lean_export("Lean.PersistentHashMap.Zipper.step", erased = [0, 1], red_arg(x2))]
pub fn step(it: IterM<Zipper<Obj, Obj>, Obj, lean_types::Prod<Obj, Obj>>) -> Obj {
    step_obj(it.into_obj())
}

fn step_obj(it: Obj) -> Obj {
    let Some(z) = it.ctor() else {
        return Obj::boxed(2);
    };
    let one = Nat::from_u64(1).into_obj();
    let zero = Nat::from_u64(0).into_obj();
    if z.tag() == 1 {
        let es = z.field(0);
        let rest = z.field(1).clone();
        if subarray_size(es).is_zero() {
            return skip_step(rest);
        }
        let next = Obj::new_ctor(1, [subarray_drop(es.clone(), &one), rest], 0).finish();
        let e = subarray_get(es, &zero);
        match e.ctor() {
            None => skip_step(next),
            Some(c) if c.tag() == 0 => {
                let pair =
                    lean_types::Prod::<Obj, Obj>::new(c.field(0).clone(), c.field(1).clone());
                yield_step(next, pair.into_obj())
            }
            Some(c) => skip_step(prepend_node_obj(c.field(0), next)),
        }
    } else {
        let keys = z.field(0);
        let vals = z.field(1);
        let rest = z.field(2).clone();
        if subarray_size(vals).is_zero() {
            return skip_step(rest);
        }
        let next = Obj::new_ctor(
            2,
            [
                subarray_drop(keys.clone(), &one),
                subarray_drop(vals.clone(), &one),
                rest,
            ],
            0,
        )
        .finish();
        let pair =
            lean_types::Prod::<Obj, Obj>::new(subarray_get(keys, &zero), subarray_get(vals, &zero));
        yield_step(next, pair.into_obj())
    }
}

/// `instance : Iterator (Zipper α β) Id (α × β)`: its step function, `Zipper.step`.
#[lean_obj::lean_export("Lean.PersistentHashMap.instIterator", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn inst_iterator() -> Obj {
    crate::data::data::lsp::closure_fn(1, |mut args| step_obj(args.remove(0))).into_obj()
}

/// `Node.measure node`: the entries reachable from the node, nested children included.
#[lean_obj::lean_export("Lean.PersistentHashMap.Node.measure", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn node_measure(node: &PNode) -> Nat {
    node_measure_obj(node.as_obj())
}

fn node_measure_obj(node: &Obj) -> Nat {
    slean_rt::containers::walked::looked_into(node);
    let n = node.ctor().expect("a PersistentHashMap.Node");
    if n.tag() == 0 {
        measure_entries_obj(n.field(0), &Nat::from_u64(0))
    } else {
        Nat::from_u64(LArray::<Obj>::cast_ref(n.field(1)).len() as u64)
    }
}

/// `Node.measure.measureEntries es i`: the entries of `es` from `i`, a child node counting 2 plus
/// its own.
#[lean_obj::lean_export("_private.Lean.Data.Iterators.Producers.PersistentHashMap.0.Lean.PersistentHashMap.Node.measure.measureEntries", erased = [0, 1], boxed, red_arg(x2 borrowed, x3 borrowed), red_arg_boxed)]
pub fn measure_entries(es: &LArray<PEntry>, i: &Nat) -> Nat {
    measure_entries_obj(es.as_obj(), i)
}

fn measure_entries_obj(es: &Obj, i: &Nat) -> Nat {
    let es_arr = LArray::<Obj>::cast_ref(es);
    let mut total = Nat::from_u64(0);
    let mut parts = Vec::new();
    let start = i.to_u64().map_or(usize::MAX, |v| v as usize);
    for k in start..es_arr.len() {
        parts.push(entry_measure_obj(es_arr.get(k).expect("an entry")));
    }
    // `(measure es[i]) + measureEntries es (i + 1)`, summed from the end as the recursion does.
    for p in parts.into_iter().rev() {
        total = p.add(&total);
    }
    total
}

/// `Entry.measure entry`: 1, or 2 plus the child node's measure.
#[lean_obj::lean_export("Lean.PersistentHashMap.Entry.measure", erased = [0, 1], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn entry_measure(entry: &PEntry) -> Nat {
    entry_measure_obj(entry.as_obj())
}

fn entry_measure_obj(entry: &Obj) -> Nat {
    match entry.ctor() {
        Some(c) if c.tag() == 1 => Nat::from_u64(2).add(&node_measure_obj(c.field(0))),
        _ => Nat::from_u64(1),
    }
}

/// `subarrayMeasure es`: the entries' measures, summed (`es.toList.map (·.measure) |>.sum`).
#[lean_obj::lean_export("Lean.PersistentHashMap.subarrayMeasure", erased = [0, 1], red_arg(x2))]
pub fn subarray_measure(es: Obj) -> Nat {
    let c = es.ctor().expect("a Subarray");
    let arr = LArray::<Obj>::cast_ref(c.field(0));
    let (start, stop) = (Nat::cast_ref(c.field(1)), Nat::cast_ref(c.field(2)));
    let mut measures = Vec::new();
    let (mut k, stop) = (
        start.to_u64().unwrap_or(u64::MAX),
        stop.to_u64().unwrap_or(u64::MAX),
    );
    while k < stop {
        measures.push(entry_measure_obj(arr.get(k as usize).expect("an entry")));
        k += 1;
    }
    // `List.sum` is a right fold from 0.
    measures
        .into_iter()
        .rev()
        .fold(Nat::from_u64(0), |acc, m| m.add(&acc))
}

/// `Zipper.measure z`: the remaining work, each frame counting 1 plus its entries (nested children
/// included) or its collision values.
#[lean_obj::lean_export("Lean.PersistentHashMap.Zipper.measure", erased = [0, 1], red_arg(x2))]
pub fn zipper_measure(z: Zipper<Obj, Obj>) -> Nat {
    let mut z = z.into_obj();
    let mut frames = Vec::new();
    while let Some(c) = z.ctor() {
        let (own, next) = if c.tag() == 1 {
            (subarray_measure(c.field(0).clone()), c.field(1))
        } else {
            (subarray_size(c.field(1)), c.field(2))
        };
        frames.push(own);
        z = next.clone();
    }
    // `own + z'.measure + 1`, from the innermost frame out.
    frames.into_iter().rev().fold(Nat::from_u64(0), |acc, own| {
        own.add(&acc).add(&Nat::from_u64(1))
    })
}

/// `instFinitenessRelation` (private): its relation and proofs are erased.
#[lean_obj::lean_export("_private.Lean.Data.Iterators.Producers.PersistentHashMap.0.Lean.PersistentHashMap.instFinitenessRelation", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn inst_finiteness_relation() -> Obj {
    Obj::boxed(0)
}

/// `instIteratorLoop`'s loop (`IteratorLoop.defaultImplementation`): each step lifted into `n` by
/// `lift`, `f out acc` on each yielded pair until it is `done`.
fn iterate(inst: &Obj, lift: &Obj, f: &Obj, it: Obj, acc: Obj) -> Obj {
    let k = Closure::from_fn_with(
        vec![inst.clone(), lift.clone(), f.clone(), acc],
        1,
        |c, mut args| {
            let s = args.pop().expect("the step");
            let d = crate::data::monad::Dict::of(&c[0]);
            let Some(sc) = s.ctor() else {
                return d.pure(c[3].clone());
            };
            if sc.tag() == 1 {
                return iterate(&c[0], &c[1], &c[2], sc.field(0).clone(), c[3].clone());
            }
            let next_it = sc.field(0).clone();
            let x =
                Closure::cast_ref(&c[2]).apply3(sc.field(1).clone(), Obj::boxed(0), c[3].clone());
            d.bind_with(
                x,
                vec![c[0].clone(), c[1].clone(), c[2].clone(), next_it],
                |c, r| {
                    let next_it = c[3].take();
                    let rc = r.ctor().expect("a ForInStep");
                    let a = rc.field(0).clone();
                    if rc.tag() == 0 {
                        return crate::data::monad::Dict::of(&c[0]).pure(a);
                    }
                    iterate(&c[0], &c[1], &c[2], next_it, a)
                },
            )
        },
    );
    Closure::cast_ref(lift).apply4(Obj::boxed(0), Obj::boxed(0), k.into_obj(), step_obj(it))
}

/// `instance [Monad n] : IteratorLoop (Zipper α β) Id n`: the default loop.
#[lean_obj::lean_export("Lean.PersistentHashMap.instIteratorLoop", erased = [0, 1, 2], red_arg(x3))]
pub fn inst_iterator_loop(inst: Monad<Obj>) -> Obj {
    Closure::from_fn_with(vec![inst.into_obj()], 6, |c, mut args| {
        let (it, init) = (args[3].take(), args[4].take());
        iterate(&c[0], &args[0], &args[5], it, init)
    })
    .into_obj()
}

/// `PersistentHashMap.iter map`: the iterator from the root's frame.
#[lean_obj::lean_export("Lean.PersistentHashMap.iter", erased = [0, 1], boxed, red_arg(x4))]
pub fn iter(_beq: &BEq<Obj>, _hashable: &Hashable<Obj>, map: PersistentHashMap<Obj, Obj>) -> Obj {
    prepend_node_obj(map.as_obj(), Obj::boxed(0))
}
