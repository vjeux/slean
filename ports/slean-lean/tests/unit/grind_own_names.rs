//! `slean_rt::containers::walked`: whether an object has a name that a step made (spec 027 FR75). (slean-rt's own tests don't link what
//! a name's number needs.)

use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, LTask, LThunk, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::prelude::*;
use slean_base::random::Random;
use slean_rt::containers::walked::{Looked, Unsure};

lean_obj::import! {
    fn lean_mk_thunk(run: Obj) -> Obj = "lean_mk_thunk";
}

fn uniq(s: &str) -> Name {
    Name::str(Name::anonymous(), LString::new(s))
}

fn name(prefix: &str, n: u64) -> Obj {
    Name::num(uniq(prefix), Nat::from_u64(n)).into_obj()
}

/// Each kind of object that has parts, with `part` inside.
fn holders(part: &Obj) -> Vec<(&'static str, Obj)> {
    let own = || part.clone();
    let list = |o: Obj| Obj::new_ctor(1, [o, Obj::boxed(0)], 0).finish();
    let array = LArray::from_vec(vec![Obj::boxed(3), own()]).into_obj();
    let closure = Closure::from_fn_with(vec![own()], 1, |_, _| Obj::boxed(0));
    vec![
        ("the name itself", own()),
        ("a constructor", list(own())),
        ("a constructor deep down", list(list(list(own())))),
        ("an array", array),
        ("a closure", closure.into_obj()),
        ("a cell", LeanRef::alloc(own()).as_obj().clone()),
        ("a thunk with its value", LThunk::pure(own()).into_obj()),
    ]
}

/// spec 027 FR75: a name that a step made is found in every kind of object that has parts, and one from before isn't one: with a lower
/// number, or that begins with something else.
#[test]
fn a_steps_name_is_found_in_every_kind_of_object() {
    let prefix = uniq("_uniq");
    let finds = |o: &Obj| Looked::new(&prefix, 10..20, 1000).finds(o);
    for (what, o) in holders(&name("_uniq", 10)) {
        assert!(finds(&o), "{what}");
    }
    for older in [name("_uniq", 9), name("other", 12)] {
        for (what, o) in holders(&older) {
            assert!(!finds(&o), "{what}");
        }
    }
    for o in [
        Obj::boxed(7),
        LString::new("_uniq.12").into_obj(),
        Nat::from_u64(u64::MAX).into_obj(),
    ] {
        assert!(!finds(&o));
    }
}

/// spec 027 FR75: an object that nobody can look into, and one with more parts than are looked at, count as if they had one.
#[test]
fn what_cant_be_looked_into_counts() {
    let prefix = uniq("_uniq");
    let asked = |o: &Obj, most: usize| {
        let mut looked = Looked::new(&prefix, 10..20, most);
        (looked.finds(o), looked.unsure())
    };
    let task = LTask::pure(Obj::boxed(3)).into_obj();
    assert_eq!(asked(&task, 1000), (true, Some(Unsure::Closed)));
    let many = (0..50).map(|n| name("other", n)).collect();
    let many = LArray::from_vec(many).into_obj();
    assert_eq!(asked(&many, 20), (true, Some(Unsure::TooMany)));
    assert_eq!(asked(&many, 1000), (false, None));
    assert_eq!(asked(&name("_uniq", 10), 1000), (true, None));
}

/// spec 027 FR75: what's never freed isn't the step's, whether one thread made it or several, so it isn't looked at for the step's names,
/// even where one in it has the number of one of these.
#[test]
fn what_is_never_freed_isnt_the_steps() {
    let prefix = uniq("_uniq");
    for by_several in [false, true] {
        let o = never_freed((8..12).map(|n| name("_uniq", n)).collect(), by_several);
        let mut looked = Looked::new(&prefix, 10..20, 0);
        assert!(!looked.finds(&o));
        assert_eq!(looked.unsure(), None);
    }
}

fn never_freed(names: Vec<Obj>, by_several: bool) -> Obj {
    let o = LArray::from_vec(names).into_obj();
    let shared = by_several.then(|| lean_obj::threads::Shared::new(o.clone()));
    o.mark_persistent();
    assert_eq!(o.rc() == 0, shared.is_none());
    o
}

/// (No file has the entries of an array that a test makes.)
fn nobody_knows(
    _: &LArray<Obj>,
    _: &mut usize,
    _: &mut std::collections::BTreeSet<u64>,
) -> Result<(), Unsure> {
    Err(Unsure::Closed)
}

/// spec 027 FR75: each name in what was there before a step is noted by its number, in every kind of object that has parts and in what's
/// never freed, but for those that begin with something else; and one past a word is no step's.
#[test]
fn the_names_that_were_there_are_noted() {
    let prefix = uniq("_uniq");
    let numbers = |all: &[&Obj], most: usize| {
        let mut looked = Looked::new(&prefix, 10..20, most);
        let numbers = looked.were_there(all.iter().copied(), nobody_knows);
        assert_eq!(numbers.is_none(), looked.unsure().is_some());
        numbers.map(|n| n.into_iter().collect::<Vec<_>>())
    };
    for (what, o) in holders(&name("_uniq", 7101)) {
        assert_eq!(numbers(&[&o], 1000), Some(vec![7101]), "{what}");
    }
    let past = Nat::from_u64(u64::MAX).add(&Nat::small(1));
    let past = Name::num(uniq("_uniq"), past).into_obj();
    let others = LArray::from_vec(vec![name("other", 5), past, name("_uniq", 3)]).into_obj();
    let old = [false, true].map(|several| {
        let n = 40 + u64::from(several);
        never_freed(vec![name("_uniq", n), name("other", 6)], several)
    });
    let all = [&others, &old[0], &old[1], &others, &old[0]];
    assert_eq!(numbers(&all, 1000), Some(vec![3, 40, 41]));
    // more than are looked at
    assert_eq!(numbers(&all, 5), None);
}

/// spec 027 FR75: nobody can say which names are in an object that can't be looked into, whether it's freed some day or not: a task, a thunk
/// that nobody has asked, and the array of a module's entries that nobody has read, where no file says them, or more than may be looked at.
#[test]
fn whats_there_and_cant_be_looked_into_counts() {
    let prefix = uniq("_uniq");
    let unsure = |o: &Obj| {
        let mut looked = Looked::new(&prefix, 10..20, 1000);
        let numbers = looked.were_there([o].into_iter(), nobody_knows);
        assert_eq!(numbers.is_none(), looked.unsure().is_some());
        looked.unsure()
    };
    let task = || LTask::pure(Obj::boxed(3)).into_obj();
    let thunk = || lean_mk_thunk(Closure::from_fn_with(vec![], 1, |_, _| Obj::boxed(0)).into_obj());
    for make in [task as fn() -> Obj, thunk] {
        let old = make();
        old.mark_persistent();
        for o in [make(), old] {
            assert_eq!(unsure(&o), Some(Unsure::Closed));
        }
    }
    let entries = LArray::<Obj>::to_fill(1);
    assert_eq!(unsure(entries.as_obj()), Some(Unsure::Closed));
    // (its file says that it has a name, and one more than may be looked at)
    let of_file = |left: usize| {
        let around = LArray::from_vec(vec![entries.as_obj().clone(), name("_uniq", 2)]).into_obj();
        let mut looked = Looked::new(&prefix, 10..20, left);
        let numbers = looked.were_there([&around].into_iter(), |its, left, to| {
            assert!(its.as_obj().ptr_eq(entries.as_obj()));
            *left = left.checked_sub(1).ok_or(Unsure::TooMany)?;
            to.insert(5);
            Ok(())
        });
        (numbers.map(Vec::from_iter), looked.unsure())
    };
    assert_eq!(of_file(3), (Some(vec![2, 5]), None));
    assert_eq!(of_file(1), (None, Some(Unsure::TooMany)));
    let its = name("_uniq", 5);
    its.mark_persistent();
    entries.fill(&[lean_obj::Persistent::of(&its).unwrap()]);
    assert_eq!(unsure(entries.as_obj()), None);
    assert_eq!(unsure(LArray::<Obj>::new().as_obj()), None);
}

/// spec 027 FR75, spec 017 FR101: a map that waits is asked what it's made of, and none is made for that; where it can't say, nobody knows.
#[test]
fn a_map_that_waits_says_what_it_is_made_of() {
    use lean_obj::later::{Later, is_made, later};
    struct Of(Option<lean_obj::Shared<Obj>>);
    impl Later for Of {
        fn make(&self) -> (usize, LArray<Obj>) {
            unreachable!("nobody reads it")
        }
        fn made_of(&self) -> Option<&Obj> {
            self.0.as_ref().map(|its| its.get())
        }
    }
    let prefix = uniq("_uniq");
    for (its, numbers) in [
        (Some(name("_uniq", 6)), Some(vec![6])),
        (Some(name("other", 6)), Some(vec![])),
        (None, None),
    ] {
        let map = later(
            None,
            std::sync::Arc::new(Of(its.map(lean_obj::Shared::new))),
            false,
        );
        let around = LArray::from_vec(vec![map.clone()]).into_obj();
        let mut looked = Looked::new(&prefix, 10..20, 1000);
        let there = looked.were_there([&around].into_iter(), nobody_knows);
        assert_eq!(looked.unsure().is_some(), numbers.is_none());
        assert_eq!(there.map(Vec::from_iter), numbers);
        // (it's no part of what a step has made, whatever it's made of)
        assert!(!Looked::new(&prefix, 0..100, 1000).finds(&around));
        assert!(!is_made(&map));
    }
}

/// spec 027 FR75: what's found of a part that several have is known of it from then on.
#[test]
fn a_part_that_many_have_is_looked_at_once() {
    let prefix = uniq("_uniq");
    // 2^60 ways to the name, and 61 objects
    let mut o = name("_uniq", 11);
    for _ in 0..60 {
        o = Obj::new_ctor(1, [o.clone(), o], 0).finish();
    }
    // (one that's held once is looked at each time that it's asked itself)
    let held_twice = o.clone();
    let mut looked = Looked::new(&prefix, 10..20, 61);
    assert!(looked.finds(&o));
    assert!(looked.finds(&o), "it's known of the whole");
    let part = o.ctor().unwrap().fields()[1].clone();
    assert!(looked.finds(&part), "and of each part");
    assert_eq!(looked.unsure(), None);
    drop(held_twice);
}

/// spec 027 FR75: a cell can hold what has it, so a part can lead to a name that stands above it: it's found from there, too.
#[test]
fn a_cell_leads_back() {
    let prefix = uniq("_uniq");
    let cell = LeanRef::alloc(Obj::boxed(0));
    let part = LArray::from_vec(vec![cell.as_obj().clone()]).into_obj();
    // (the part is looked at before the name)
    let whole = LArray::from_vec(vec![name("_uniq", 10), part.clone()]).into_obj();
    cell.set(whole.clone());
    let mut looked = Looked::new(&prefix, 10..20, 1000);
    assert!(looked.finds(&whole));
    assert!(looked.finds(&part));
    assert_eq!(looked.unsure(), None);
    // without a name on the way round there's none
    cell.set(LArray::from_vec(vec![name("_uniq", 9), part.clone()]).into_obj());
    let mut looked = Looked::new(&prefix, 10..20, 1000);
    assert!(!looked.finds(&part));
    assert_eq!(looked.unsure(), None);
    // (so that it goes)
    cell.set(Obj::boxed(0));
}

/// spec 027 FR75: what's known of a part is right whichever of its holders is asked first, and the same as when each is asked by itself: for
/// 2,000 heaps of 30 objects, whose parts are any of the ones before.
#[test]
fn whats_known_of_a_part_is_right() {
    let prefix = uniq("_uniq");
    let mut random = Random::new(7);
    let mut below = |n: usize| random.below(n);
    let (mut with, mut without) = (0, 0);
    for _ in 0..2000 {
        let mut heap = vec![name("other", 3), name("_uniq", 9), Obj::boxed(4)];
        // (whether each has one)
        let mut has = vec![false; 3];
        for _ in 0..30 {
            let parts: Vec<usize> = (0..below(4)).map(|_| below(heap.len())).collect();
            let is_own = below(25) == 0;
            has.push(is_own || parts.iter().any(|&i| has[i]));
            heap.push(match (is_own, parts.is_empty()) {
                (true, _) => name("_uniq", 10 + below(5) as u64),
                (false, true) => LString::new("a text").into_obj(),
                (false, false) => {
                    LArray::from_vec(parts.iter().map(|&i| heap[i].clone()).collect()).into_obj()
                }
            });
        }
        let mut looked = Looked::new(&prefix, 10..20, 1000);
        for _ in 0..60 {
            let i = below(heap.len());
            assert_eq!(looked.finds(&heap[i]), has[i]);
            *(if has[i] { &mut with } else { &mut without }) += 1;
        }
        assert_eq!(looked.unsure(), None);
    }
    assert!(with > 10_000 && without > 10_000, "{with} {without}");
}
