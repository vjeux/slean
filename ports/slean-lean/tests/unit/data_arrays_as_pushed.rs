//! Which `PersistentArray`s have their elements where `push` puts them.

use lean_obj::{LArray, Nat, Value};
use lean_types::lean::data::persistent_array::{
    PersistentArray, PersistentArrayNode, PersistentArrayNodeApi,
};
use lean_types::prelude::*;
use slean_lean::data::data::persistent_array::is_as_pushed;
use slean_rt::containers::PersistentArrayExt;

type Array = PersistentArray<Nat>;

/// spec 002 FR36: an array that Lean's functions made is one, however many were pushed and popped before: past one leaf, one level of the tree
/// and two, on the way up and on the way down.
#[test]
fn what_push_and_pop_make() {
    let mut a = Array::empty();
    let is_asked =
        |n: usize| n < 100 || n % 331 == 0 || [1023, 1024, 1056, 32_768, 32_800].contains(&n);
    for n in 0..33_000 {
        a = a.push(Nat::small(n));
        assert!(!is_asked(n) || is_as_pushed(&a), "{n}");
    }
    let mut i = 0;
    a.foldl((), |(), x| {
        assert_eq!(a.get(i), Some(x));
        i += 1;
    });
    assert_eq!(i, 33_000);
    for n in (0..33_000).rev() {
        a = a.pop();
        assert!(!is_asked(n) || is_as_pushed(&a), "{n} left");
    }
}

/// spec 002 FR36: one that a program made isn't where a place or the size is another than `push`'s, or would be after the next one.
#[test]
fn what_a_program_makes() {
    let numbers = |n: usize| (0..n).map(Nat::small).collect::<LArray<Nat>>();
    let leaf = |n: usize| PersistentArrayNode::<Nat>::leaf(numbers(n));
    let node = |xs: Vec<PersistentArrayNode<Nat>>| {
        PersistentArrayNode::<Nat>::node(xs.into_iter().collect())
    };
    let array = |root, tail: usize, size: usize, shift: usize, tail_off: usize| {
        let (size, tail_off) = (Nat::small(size), Nat::small(tail_off));
        Array::mk(root, numbers(tail), size, shift, tail_off)
    };
    assert!(is_as_pushed(&array(node(vec![]), 5, 5, 5, 0)));
    assert!(is_as_pushed(&array(node(vec![leaf(32)]), 5, 37, 5, 32)));
    let by_hand = [
        array(node(vec![]), 5, 4, 5, 0),
        array(node(vec![]), 5, 5, 5, 32),
        array(node(vec![]), 32, 32, 5, 0),
        array(node(vec![leaf(5)]), 0, 5, 5, 5),
        array(leaf(32), 0, 32, 5, 32),
        array(leaf(32), 0, 32, 0, 32),
        array(node(vec![leaf(32), leaf(32)]), 0, 32, 5, 32),
        array(node(vec![leaf(32)]), 0, 32, 10, 32),
        array(node(vec![leaf(32)]), 0, 32, 69, 32),
        array(
            node(vec![node(vec![leaf(32)]), node(vec![])]),
            0,
            32,
            10,
            32,
        ),
    ];
    for (i, a) in by_hand.iter().enumerate() {
        assert!(!is_as_pushed(a), "{i}: {:?}", a.as_obj());
    }
}
