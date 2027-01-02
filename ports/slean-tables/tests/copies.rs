//! The table of copies beside the one that `addEntry` makes, entry by entry; and a question about one copy, which makes no table.

use lean_obj::{LArray, LString, Nat, Obj, Value as _};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::specialize::{CacheEntry, CacheEntryApi as _};
use lean_types::lean::data::s_map::SMapApi as _;
use lean_types::lean::expr::{BinderInfo, Expr, Literal};
use lean_types::lean::level::Level;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use slean_base::random::Random;
use slean_base::sync::Arc;
use slean_rt::containers::HashMapExt as _;
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::smap::SMapExt as _;
use slean_tables::copies::{Cache, Files, Kept, add_entry, state};

// Lean's library isn't linked: `==` of terms needs this symbol for metadata, which no term here has.
#[unsafe(no_mangle)]
pub extern "C" fn lean_data_value_beq(_: Obj, _: Obj) -> u8 {
    unreachable!("terms without metadata")
}

fn name(s: &str, n: usize) -> Name {
    Name::num(Name::str(Name::anonymous(), LString::new(s)), Nat::small(n))
}

/// A key of one of a few forms, over constants of which there are few: so many are the same, and more look the same at first. Binders are called by `n`, which no key's hash or `==` goes by.
fn key(r: &mut Random, n: usize, deep: usize) -> Expr {
    let constant = |r: &mut Random| {
        let level = |r: &mut Random| Level::param(name("u", r.below(2u64) as usize));
        let levels = (0..r.below(2u64)).fold(List::nil(), |rest, _| List::cons(level(r), rest));
        Expr::r#const(name("c", r.below(3u64) as usize), levels)
    };
    if deep == 0 {
        return match r.below(4u64) {
            0 => Expr::bvar(Nat::small(r.below(2u64) as usize)),
            1 => Expr::lit(Literal::nat_val(Nat::small(r.below(2u64) as usize))),
            _ => constant(r),
        };
    }
    let binder = [BinderInfo::Default, BinderInfo::Implicit][n % 2];
    let (x, two) = (name("x", n), |r: &mut Random| {
        (key(r, n, deep - 1), key(r, n, deep - 1))
    });
    match r.below(6u64) {
        0 => {
            let (t, b) = two(r);
            Expr::lam(x, t, b, binder)
        }
        1 => {
            let (t, b) = two(r);
            Expr::forall_e(x, t, b, binder)
        }
        2 => {
            let ((t, v), b) = (two(r), key(r, n, deep - 1));
            Expr::let_e(x, t, v, b, r.below(2u64) == 0)
        }
        _ => {
            let (f, a) = two(r);
            Expr::app(f, a)
        }
    }
}

/// An entry for the `n`-th copy: by a key of Lean's, or kept with what a call says, and with what it is or without.
fn entry(r: &mut Random, n: usize) -> Obj {
    let deep = r.below(4u64) as usize;
    let its = key(r, n, deep);
    let its = match r.below(5u64) {
        0 => {
            let (call, copy) = (key(r, n, 1), (r.below(2u64) == 0).then(|| key(r, n, 1)));
            let (key, first) = (its, r.below(2u64) == 0);
            let kept = Kept {
                key,
                first,
                call,
                copy,
            };
            kept.to_expr()
        }
        _ => its,
    };
    CacheEntry::mk(its, name("copy", n)).into_obj()
}

/// As of files that have no rows: each module's are there as objects.
fn files(may_be_freed: bool) -> Files {
    Files {
        may_be_freed,
        in_file: |_| None,
        there: |_| (),
    }
}

/// The imported part of a state's map.
fn imported(cache: &Cache) -> Obj {
    cache.map1().as_obj().clone()
}

/// `mkStateFromImportedEntries addEntry {} entries`.
fn leans(entries: &LArray<LArray<Obj>>) -> Obj {
    let all = entries.iter().flat_map(|its| its.iter());
    let add = |cache, e: &Obj| add_entry(cache, CacheEntry::cast_ref(e));
    imported(&all.fold(Cache::empty(), add))
}

/// Entries of up to `modules` modules, `n` in all.
fn entries(r: &mut Random, modules: usize, n: usize) -> LArray<LArray<Obj>> {
    let mut all = vec![Vec::new(); modules];
    for i in 0..n {
        all[r.below(modules as u64) as usize].push(entry(r, i));
    }
    LArray::from_vec(all.into_iter().map(LArray::from_vec).collect())
}

/// spec 017 FR101: the table that's made of all entries is the one that Lean's inserts make, object by object and bucket by bucket: with entries of one key, of which the last one stays, with keys of one
/// hash, and with such as stand for several. And what's found for a key without the table is what the table has: the same key and the same name, also where there's none.
#[test]
fn the_table_is_the_one_that_inserts_make() {
    let (mut twice, mut none) = (0, 0);
    for case in 0..60 {
        let r = &mut Random::of_case(101, case);
        let n = *r.pick(&[0, 1, 5, 40, 900]);
        let entries = entries(r, 1 + case as usize % 7, n);
        let leans = leans(&entries);
        let ours = imported(&state(entries.clone(), files(false)));
        let its = lean_obj::later::of(&ours).expect("it waits").clone();
        // (keys that it has, and others that look like these)
        let all: Vec<_> = entries.iter().flat_map(|its| its.iter()).collect();
        let keys = all.iter().map(|e| CacheEntry::cast_ref(e).key().clone());
        let others = (0..60).map(|i| key(r, i, i % 4)).collect::<Vec<_>>();
        let lean = HashMap::<Expr, Name>::cast_ref(&leans);
        for key in keys.chain(others) {
            let has = lean.get_key(&key).zip(lean.get(&key));
            match its.find(key.as_obj()) {
                // (two keys with one hash: the table is asked)
                None => twice += 1,
                Some(None) => {
                    none += 1;
                    assert!(has.is_none(), "case {case}: {key:?}");
                }
                Some(Some((k, name))) => {
                    let (its, copy) = has.expect("the table has it, too");
                    assert!(
                        k.ptr_eq(its.as_obj()) && name.ptr_eq(copy.as_obj()),
                        "case {case}: {key:?}"
                    );
                }
            }
        }
        assert!(!lean_obj::later::is_made(&ours), "nobody has read it");
        let map = ours.structure(2, 0).expect("a map");
        assert_eq!(map.field(0).unbox(), Some(raw::size(&leans)), "case {case}");
        let differ = lean_obj::graph::Walk::new(usize::MAX)
            .differ(map.field(1), raw::bucket_array(&leans).as_obj());
        assert_eq!(differ, None, "case {case}");
    }
    assert!(twice < none / 20 && none > 1000, "{twice}, {none}");
}

/// spec 017 FR101, spec 001 FR5: a question about one key counts no more heartbeats than Lean's search, whoever asks first.
#[test]
fn a_question_counts_no_heartbeats_for_what_is_kept() {
    let r = &mut Random::of_case(102, 0);
    let (all, wanted) = (entries(r, 3, 400), name("nobody", 0));
    let ours = imported(&state(all.clone(), files(false)));
    let its = lean_obj::later::of(&ours).expect("it waits");
    let beats = |key: &Expr| {
        let before = slean_rt::alloc::get_num_heartbeats();
        let found = its
            .find(key.as_obj())
            .expect("no two keys with one hash")
            .is_some();
        (found, slean_rt::alloc::get_num_heartbeats() - before)
    };
    let none = Expr::r#const(wanted, List::nil());
    assert_eq!([beats(&none), beats(&none)], [(false, 0); 2]);
    let has = all.iter().flat_map(|its| its.iter()).next().expect("some");
    let has = CacheEntry::cast_ref(has).key();
    let (first, again) = (beats(has), beats(has));
    assert!(first.0 && first == again, "{first:?}, {again:?}");
}

/// spec 003 FR17: a table of which some entries lie where a program can free them is made before it does, and nobody reads these for it later. Any other one goes on waiting.
#[test]
fn a_table_is_made_before_its_entries_are_freed() {
    let r = &mut Random::of_case(103, 0);
    let all = entries(r, 2, 50);
    let [freed, stays] = [true, false].map(|free| imported(&state(all.clone(), files(free))));
    let gone = imported(&state(all.clone(), files(true)));
    let of_gone = Arc::downgrade(lean_obj::later::of(&gone).expect("it waits"));
    drop(gone);
    slean_rt::containers::regions::note_freed();
    assert!(lean_obj::later::is_made(&freed) && !lean_obj::later::is_made(&stays));
    assert!(of_gone.upgrade().is_none(), "nobody had it any more");
    // (what it says stays what it was)
    let differ = lean_obj::graph::Walk::new(usize::MAX).differ(
        freed.structure(2, 0).expect("a map").field(1),
        raw::bucket_array(&leans(&all)).as_obj(),
    );
    assert_eq!(differ, None);
}
