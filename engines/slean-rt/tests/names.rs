//! spec 016: `Name.beq` (the `HashEq` of `Name` keys) and `Name.quickCmpAux`/`quickCmp`, read
//! from the constructors' fields directly, agree with the view-based definitions they replaced on
//! sample names: equal names that are distinct objects, shared prefixes, numeric components small
//! and big, and names whose cached hashes collide. On slean-rt alone (names built from their
//! constructors, hashes chosen by the test).

use lean_obj::{HashEq, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, NameView, kinds};
use slean_rt::containers::name::{quick_cmp, quick_cmp_aux};
use std::cmp::Ordering;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt_core::lean::lean_object,
) -> *mut slean_rt_core::lean::lean_object {
    slean_rt_core::lean::lean_box(0)
}

// Nor is `Name.hash`'s accessor, which `NameApi::hash` calls only for `anonymous` (1723).
#[unsafe(no_mangle)]
pub extern "C" fn l_Lean_Name_hash___override(_x: *mut slean_rt_core::lean::lean_object) -> u64 {
    1723
}

#[derive(Clone)]
enum C {
    S(&'static str),
    N(u64),
    /// A number above `u64::MAX`: `u64::MAX * k` (an mpz object).
    Big(u64),
}

fn comp_hash(h: u64, c: &C) -> u64 {
    let k = match c {
        C::S(s) => slean_base::hash::fnv1a(slean_base::hash::FNV1A_OFFSET, s.as_bytes()),
        C::N(n) => *n,
        C::Big(k) => k.wrapping_mul(31).wrapping_add(7),
    };
    (h ^ k).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(17)
}

/// The name `comps` (root first), each level a fresh object; its cached hash `forge` when given
/// (for collisions), else one computed from the components.
fn mk(comps: &[C], forge: Option<u64>) -> Name {
    let mut o = Obj::boxed(0);
    let mut h = 1723u64;
    for (i, c) in comps.iter().enumerate() {
        h = comp_hash(h, c);
        let hash = if i + 1 == comps.len() {
            forge.unwrap_or(h)
        } else {
            h
        };
        let (tag, field) = match c {
            C::S(s) => (1, LString::new(s).into_obj()),
            C::N(n) => (2, Nat::from_u64(*n).into_obj()),
            C::Big(k) => (
                2,
                Nat::from_u64(u64::MAX).mul(&Nat::from_u64(*k)).into_obj(),
            ),
        };
        o = Obj::new_ctor(tag, [o, field], 8).u64(0, hash).finish();
    }
    Name::from_obj(o)
}

/// The view-based `Name.beq` this replaced.
fn beq_by_views(a: &Name, b: &Name) -> bool {
    if a.ptr_eq(b) {
        return true;
    }
    if a.obj().is_scalar() || b.obj().is_scalar() {
        return a.obj().unbox().is_some() && a.obj().unbox() == b.obj().unbox();
    }
    if a.hash() != b.hash() {
        return false;
    }
    match (a.view(), b.view()) {
        (NameView::Str { pre: p1, str: s1 }, NameView::Str { pre: p2, str: s2 }) => {
            s1.as_str() == s2.as_str() && beq_by_views(p1, p2)
        }
        (NameView::Num { pre: p1, i: n1 }, NameView::Num { pre: p2, i: n2 }) => {
            n1 == n2 && beq_by_views(p1, p2)
        }
        _ => false,
    }
}

/// The view-based `Name.quickCmpAux` this replaced.
fn quick_cmp_aux_by_views(a: &Name, b: &Name) -> Ordering {
    match (a.view(), b.view()) {
        (NameView::Anonymous, NameView::Anonymous) => Ordering::Equal,
        (NameView::Anonymous, _) => Ordering::Less,
        (_, NameView::Anonymous) => Ordering::Greater,
        (NameView::Num { pre: p1, i: i1 }, NameView::Num { pre: p2, i: i2 }) => {
            i1.cmp(i2).then_with(|| quick_cmp_aux_by_views(p1, p2))
        }
        (NameView::Num { .. }, NameView::Str { .. }) => Ordering::Less,
        (NameView::Str { .. }, NameView::Num { .. }) => Ordering::Greater,
        (NameView::Str { pre: p1, str: s1 }, NameView::Str { pre: p2, str: s2 }) => s1
            .as_str()
            .cmp(s2.as_str())
            .then_with(|| quick_cmp_aux_by_views(p1, p2)),
    }
}

fn samples() -> Vec<Name> {
    use C::*;
    let shapes: Vec<Vec<C>> = vec![
        vec![],
        vec![S("Lean")],
        vec![S("Lean"), S("Meta")],
        vec![S("Lean"), S("Meta"), S("simp")],
        vec![S("Lean"), S("Meta"), S("simq")],
        vec![S("Lean"), S("Elab"), S("simp")],
        vec![S("Lean"), N(0)],
        vec![S("Lean"), N(7)],
        vec![S("Lean"), N(7), S("x")],
        vec![N(3)],
        vec![S("_private"), S("Lean"), N(0), S("f")],
        vec![S("a"), Big(2)],
        vec![S("a"), Big(3)],
        vec![S("a"), Big(2), S("b")],
        vec![S("é"), S("ß")],
        vec![S("e"), S("ß")],
        vec![S(""), S("")],
    ];
    let mut out = Vec::new();
    for s in &shapes {
        // Twice: equal names that are distinct objects.
        out.push(mk(s, None));
        out.push(mk(s, None));
    }
    // A shared prefix: one object under two names.
    let pre = mk(&[S("Std"), S("HashMap")], None);
    for last in ["insert", "erase"] {
        let h = comp_hash(pre.hash(), &S(last));
        let o = Obj::new_ctor(
            1,
            [pre.clone().into_obj(), LString::new(last).into_obj()],
            8,
        )
        .u64(0, h)
        .finish();
        out.push(Name::from_obj(o));
    }
    // Colliding hashes: different names, one cached hash (and an equal pair under it).
    for s in [
        vec![S("x")],
        vec![S("y")],
        vec![S("x"), S("y")],
        vec![N(1)],
        vec![S("a"), Big(2)],
        vec![S("a"), Big(5)],
    ] {
        out.push(mk(&s, Some(42)));
    }
    out.push(mk(&[S("x")], Some(42)));
    out
}

#[test]
fn name_beq_matches_the_view_based_definition() {
    let names = samples();
    let mut equal_distinct = 0;
    for a in &names {
        for b in &names {
            let got = <kinds::Name as HashEq>::lean_beq(a.obj(), b.obj());
            assert_eq!(got, beq_by_views(a, b), "beq {a:?} {b:?}");
            if got && !a.ptr_eq(b) {
                equal_distinct += 1;
            }
        }
    }
    // The pairs this is about: equal names that are distinct objects.
    assert!(equal_distinct >= 30, "{equal_distinct}");
}

#[test]
fn quick_cmp_matches_the_view_based_definition() {
    let names = samples();
    for a in &names {
        for b in &names {
            assert_eq!(
                quick_cmp_aux(a, b),
                quick_cmp_aux_by_views(a, b),
                "quickCmpAux {a:?} {b:?}"
            );
            let by_views = if a.ptr_eq(b) {
                Ordering::Equal
            } else {
                a.hash()
                    .cmp(&b.hash())
                    .then_with(|| quick_cmp_aux_by_views(a, b))
            };
            assert_eq!(quick_cmp(a, b), by_views, "quickCmp {a:?} {b:?}");
        }
    }
}

/// spec 043 FR38: what a map is made of is known by its form, and a fresh name among its keys by its number: wherever the name is in the map, and whatever the
/// other keys are. Nothing else is taken for a map with such a key, nor a map that has such a name as a value.
#[test]
fn a_fresh_name_is_found_among_a_maps_keys() {
    use lean_obj::LArray;
    use lean_obj::graph::{Node, node};
    use lean_obj::numbers::{has_number, is_a_key};
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::data::rb_map::RBNode;
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::{HashMapExt, PersistentHashMapExt, RBMapExt, TreeMapExt};
    const FIRST: u64 = 500;
    type Pairs = Vec<(Name, Obj)>;
    type Make = fn(Pairs) -> Obj;
    let makes: [(&str, Make); 4] = [
        ("HashMap", |all| {
            let m = HashMap::<Name, Obj>::empty();
            all.into_iter()
                .fold(m, |m, (k, v)| m.insert(k, v))
                .into_obj()
        }),
        ("PersistentHashMap", |all| {
            let m = PersistentHashMap::<Name, Obj>::empty();
            all.into_iter()
                .fold(m, |m, (k, v)| m.insert(k, v))
                .into_obj()
        }),
        ("TreeMap", |all| {
            let m = TreeMap::<Name, Obj>::empty();
            let insert = |m: TreeMap<Name, Obj>, (k, v)| m.insert(quick_cmp, k, v);
            all.into_iter().fold(m, insert).into_obj()
        }),
        ("RBNode", |all| {
            let m = RBNode::<Name, Obj>::empty();
            let insert = |m: RBNode<Name, Obj>, (k, v)| m.insert(quick_cmp, k, v);
            all.into_iter().fold(m, insert).into_obj()
        }),
    ];
    fn parts(o: &Obj, out: &mut Vec<Obj>) {
        out.push(o.clone());
        match node(o) {
            Node::Ctor { .. } => o
                .ctor()
                .unwrap()
                .fields()
                .iter()
                .for_each(|f| parts(f, out)),
            Node::Array(all) => all.iter().for_each(|f| parts(f, out)),
            _ => {}
        }
    }
    let is_a_node = |o: &Obj| {
        let c = o.ctor();
        let form = c.map(|c| (c.tag(), c.fields().len(), c.scalar_size()));
        matches!(form, Some((0, 1 | 5, 0) | (1, 2, 0) | (1, 4, _)))
    };
    let mut collisions = 0;
    for (kind, make) in makes {
        for n in [0usize, 1, 2, 5, 40, 300] {
            for turn in 0..24u64 {
                // (every fourth time all keys have one hash)
                let hash = (turn % 4 == 0).then_some(77);
                let own = || mk(&[C::S("_uniq"), C::N(FIRST + turn)], hash);
                let old = |i: usize| mk(&[C::S("a"), C::N(FIRST + i as u64)], hash);
                let mut all: Pairs = (0..n).map(|i| (old(i), Obj::boxed(i))).collect();
                let says = |m: &Obj| is_a_key(m, FIRST);
                assert!(!says(&make(all.clone())), "{kind} {n}");
                if let Some((_, value)) = all.first_mut() {
                    *value = own().into_obj();
                    let m = make(all.clone());
                    assert!(has_number(&m, FIRST) && !says(&m), "{kind} {n}: a value");
                }
                all.iter_mut().for_each(|(_, v)| *v = Obj::boxed(0));
                all.insert(turn as usize % (n + 1), (own(), Obj::boxed(0)));
                let m = make(all);
                assert!(says(&m), "{kind} {n} {turn}");
                let mut its = Vec::new();
                parts(&m, &mut its);
                for o in &its[1..] {
                    let has = is_a_node(o) && has_number(o, FIRST);
                    assert_eq!(says(o), has, "{kind} {n} {turn}: {o:?}");
                    collisions += usize::from(has && o.tag() == Some(1) && kind.starts_with('P'));
                }
            }
        }
    }
    assert!(collisions > 10, "{collisions} nodes of keys with one hash");
    let own = || mk(&[C::S("_uniq"), C::N(FIRST)], None).into_obj();
    let array = |all: Vec<Obj>| LArray::from_vec(all).into_obj();
    fn object<const N: usize>(tag: u8, fields: [Obj; N]) -> Obj {
        Obj::new_ctor(tag, fields, 0).finish()
    }
    let zero = || Obj::boxed(0);
    for o in [
        own(),
        array(vec![own()]),
        object(0, [own(), zero()]),
        object(0, [Obj::boxed(3), array(vec![own()])]),
        object(1, [own(), object(1, [own(), zero()])]),
        object(0, [own()]),
        object(0, [array(vec![own()])]),
        object(0, [Obj::boxed(3), own(), zero(), zero(), zero()]),
    ] {
        let c = o.ctor().map(|c| c.fields().len());
        assert!(has_number(&o, FIRST) && !is_a_key(&o, FIRST), "{o:?} {c:?}");
    }
    // (a node of a discrimination tree: its children's order shows where there are two)
    for (tag, keys, has) in [
        (1, vec![own()], false),
        (1, vec![zero(), own()], true),
        (0, vec![own(), zero()], true),
        (1, vec![zero(), Obj::boxed(1)], false),
    ] {
        let leaf = object(tag, [array(vec![own()]), array(vec![])]);
        let children = keys.into_iter().map(|key| object(0, [key, leaf.clone()]));
        let o = object(tag, [array(vec![]), array(children.collect())]);
        assert_eq!(is_a_key(&o, FIRST), has, "{o:?}");
    }
    // (however large a map is, each of its keys is looked at)
    let many = (0..30_000).map(|i| (mk(&[C::N(i)], None), zero()));
    let many: Pairs = many.collect();
    assert!(!is_a_key(&makes[2].1(many.clone()), FIRST));
    let last = [(mk(&[C::S("_uniq"), C::N(FIRST)], None), zero())];
    assert!(is_a_key(&makes[2].1([many, last.to_vec()].concat()), FIRST));
}

/// spec 043 FR38: the two generators of names are known by their form, too: that of fresh names by its prefix and the number that comes next, and that of the file's own auxiliary declarations by the
/// module's private prefix. Another structure of two or three parts is none, nor is a generator below a declaration's name, which counts from 1 there, nor one whose number was there before.
#[test]
fn the_generators_are_known_by_their_form() {
    use lean_obj::numbers::{has_number, is_a_key, is_auxiliary, is_numbered};
    const FIRST: u64 = 500;
    let made = |parts: &[Obj]| Obj::new_ctor_from(0, parts.to_vec(), &[]);
    let name = |words: &[&str]| -> Obj {
        let add = |n, word: &&str| match word.parse() {
            Ok(k) => Name::num(n, Nat::from_u64(k)),
            Err(_) => Name::str(n, LString::new(word)),
        };
        words.iter().fold(Name::anonymous(), add).into_obj()
    };
    let n = |k: u64| Nat::from_u64(k).into_obj();
    let large = || Nat::from_limbs(&[1, 1]).into_obj();
    for (prefix, k, is) in [
        (name(&["_uniq"]), n(FIRST), true),
        (name(&["_uniq"]), large(), true),
        (name(&["foo", "_uniq"]), n(FIRST + 3), true),
        (name(&["_uniq"]), n(FIRST - 1), false),
        (name(&["foo"]), n(FIRST), false),
        (name(&["_uniq", "3"]), n(FIRST), false),
        (name(&["_uniq"]), name(&["a"]), false),
        (n(3), n(FIRST), false),
    ] {
        let g = made(&[prefix, k]);
        let all = [
            is_numbered(&g, FIRST),
            is_a_key(&g, FIRST),
            has_number(&g, FIRST),
        ];
        assert_eq!(all, [is; 3], "{g:?}");
    }
    let parents = || n(0);
    for (prefix, k, is) in [
        (name(&["_private", "M", "0"]), n(1), true),
        (name(&["_private", "A", "B", "0"]), large(), true),
        (name(&["_private", "M", "0", "foo"]), n(1), false),
        (name(&["_private", "M", "1"]), n(1), false),
        (name(&["M", "0"]), n(1), false),
        (name(&["foo"]), n(1), false),
        (name(&["_private", "M", "0"]), name(&["a"]), false),
    ] {
        let g = made(&[prefix.clone(), k.clone(), parents()]);
        assert_eq!(is_auxiliary(&g), is, "{g:?}");
        // (with another number of parts it's something else)
        assert!(!is_auxiliary(&made(&[prefix.clone(), k.clone()])));
        assert!(!is_auxiliary(&made(&[prefix, k, parents(), parents()])));
    }
}
