//! spec 003 FR31: what `lean_name_eq` says of names, and of another object that a module's file has in place of one.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s), and slean-rt-std's C entries those call
use slean_init as _;
use slean_rt as _;

use slean_rt_core::lean::*;
use slean_rt_core::object::lean_name_eq;
use slean_rt_core::session::{Ended, Session};
use slean_rt_core::stop::run_apart;
use slean_rt_core::string::lean_mk_string;

type Object = *mut lean_object;

/// A constructor's object: its tag, its fields, and the number after them, if any.
fn object(tag: u32, fields: [Object; 2], number: Option<u64>) -> Object {
    // SAFETY: a fresh object, which is filled.
    unsafe {
        let o = lean_alloc_ctor(tag, 2, if number.is_some() { 8 } else { 0 });
        lean_ctor_set(o, 0, fields[0]);
        lean_ctor_set(o, 1, fields[1]);
        if let Some(number) = number {
            lean_ctor_set_uint64(o, 16, number);
        }
        o
    }
}

fn string(text: &str) -> Object {
    let text = std::ffi::CString::new(text).unwrap();
    // SAFETY: a string that ends with a zero.
    unsafe { lean_mk_string(text.as_ptr()) }
}

/// `prefix` with one more part, a number or a text. All of these have one hash, so that it tells no two apart.
fn with(prefix: Object, part: &str) -> Object {
    let (tag, part) = match part.parse::<usize>() {
        Ok(n) => (2, lean_box(n)),
        Err(_) => (1, string(part)),
    };
    object(tag, [prefix, part], Some(7))
}

/// The name of these parts.
fn name(parts: &str) -> Object {
    parts.split('.').fold(lean_box(0), with)
}

/// `lean_name_eq` in a process of its own, as it were: `None` where it ends that.
fn says(a: Object, b: Object) -> Option<bool> {
    let [a, b] = [a, b].map(|o| o as usize);
    let session = Session::new();
    // SAFETY: scalars and live objects, kept for the process's life, which nobody changes.
    let r = run_apart(&session, move || unsafe {
        lean_name_eq(a as Object, b as Object) != 0
    });
    match r.unwrap() {
        Ok(same) => Some(same),
        Err(Ended::Stopped(_) | Ended::Panic(_)) => None,
        Err(e) => panic!("{e:?}"),
    }
}

#[test]
fn names_are_compared_part_by_part() {
    let names = ["a", "b", "1", "a.b", "b.a", "a.1", "a.b.c", "a.1.c", "a.bc"];
    for (i, a) in names.iter().enumerate() {
        for (j, b) in names.iter().enumerate() {
            assert_eq!(says(name(a), name(b)), Some(i == j), "{a} {b}");
        }
        for scalar in [0, 1, usize::MAX >> 1].map(lean_box) {
            assert_eq!(says(name(a), scalar), Some(false));
            assert_eq!(says(scalar, name(a)), Some(false));
        }
    }
    assert_eq!(says(lean_box(0), lean_box(0)), Some(true));
    let same = name("a.b");
    assert_eq!(says(same, same), Some(true));
    // (its hash tells it from another one at once)
    let other = object(1, [name("a"), string("b")], Some(8));
    assert_eq!(says(same, other), Some(false));
    let deep = || (0..200_000).fold(lean_box(0), |n, _| with(n, "x"));
    assert_eq!(says(deep(), deep()), Some(true));
}

/// (Red first: two lists were one name, by the bytes that lie behind them.)
#[test]
fn what_is_no_name_is_the_same_as_none() {
    let nil = lean_box(0);
    // a list's cell, which has a `Name.str`'s tag and as many fields, but no hash
    let list = || object(1, [nil, nil], None);
    for (what, o, n) in [
        ("two lists", list(), list()),
        ("a list", list(), name("a")),
        (
            "another constructor's",
            object(3, [nil, nil], Some(7)),
            name("a"),
        ),
        ("a string", string("some text"), name("a")),
        ("a list for the prefix", with(list(), "a"), name("a.a")),
        (
            "a scalar for a text",
            object(1, [nil, nil], Some(7)),
            name("a"),
        ),
    ] {
        assert_eq!(says(o, n), Some(false), "{what}");
        assert_eq!(says(n, o), Some(false), "{what}");
    }
}
