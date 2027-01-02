//! spec 036 FR4: lookups in v4.37's constant prefix trees (lean4 src/Lean/ConstTrie.lean),
//! `ConstTrie.findAux` and `ImportedConsts.findEntry?`, on trees built from their constructors:
//! a node's value, a value-less inner node, a leaf, a missing child, children whose name hashes
//! collide (told apart by their final components), and a merged tree over two modules' trees,
//! whose entries carry the module index. On slean-rt alone (hashes chosen by the test).

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::Name;
use slean_rt::containers::const_trie::{Found, find, find_entry, find_mod_idx, find_val};

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt_core::lean::lean_object,
) -> *mut slean_rt_core::lean::lean_object {
    slean_rt_core::lean::lean_box(0)
}

/// `Name.str pre s`, with the hash `h` (the trees only need hashes consistent with their order).
fn str_name(pre: &Obj, s: &str, h: u64) -> Obj {
    Obj::new_ctor(1, [pre.clone(), LString::new(s).into_obj()], 8)
        .u64(0, h)
        .finish()
}

fn hash_of(n: &Obj) -> u64 {
    n.ctor().map_or(1723, |c| c.u64(0))
}

fn leaf(key: &Obj, v: Obj) -> Obj {
    Obj::new_ctor(0, [key.clone(), v], 0).finish()
}

/// A node with children sorted by key hash: `inner` without a value, `node` with one.
fn branch(key: &Obj, v: Option<Obj>, mut children: Vec<Obj>) -> Obj {
    children.sort_by_key(|c| hash_of(c.ctor().unwrap().field(0)));
    let cs = LArray::from_vec(children).into_obj();
    match v {
        Some(v) => Obj::new_ctor(2, [key.clone(), v, cs], 0).finish(),
        None => Obj::new_ctor(1, [key.clone(), cs], 0).finish(),
    }
}

fn name(o: &Obj) -> &Name {
    Name::cast_ref(o)
}

/// `ImportedConsts` over one `ImportedTree`: `{ cache? := none, tree }`.
fn imported(tree: Obj) -> Obj {
    Obj::new_ctor(0, [Obj::boxed(0), tree], 0).finish()
}

/// `ImportedTree.mod idx t`.
fn module(idx: usize, t: Obj) -> Obj {
    Obj::new_ctor(0, [Obj::boxed(idx), t], 0).finish()
}

#[test]
fn trie_lookups() {
    let anon = Obj::boxed(0);
    // A (a value) with children A.b, A.c; B (no value) with the child B.x. A.b and A.c have the
    // same hash: only the final component tells them apart.
    let a = str_name(&anon, "A", 10);
    let b = str_name(&anon, "B", 20);
    let ab = str_name(&a, "b", 7);
    let ac = str_name(&a, "c", 7);
    let bx = str_name(&b, "x", 3);
    let (va, vb, vc, vx) = (
        Obj::boxed(100),
        Obj::boxed(101),
        Obj::boxed(102),
        Obj::boxed(103),
    );
    let trie = branch(
        &anon,
        None,
        vec![
            branch(
                &a,
                Some(va.clone()),
                vec![leaf(&ab, vb.clone()), leaf(&ac, vc.clone())],
            ),
            branch(&b, None, vec![leaf(&bx, vx.clone())]),
        ],
    );
    let consts = imported(module(3, trie));
    let val = |n: &Obj| find_val(&consts, name(n)).map(|v| v.unbox().unwrap());
    assert_eq!(val(&a), Some(100));
    assert_eq!(val(&ab), Some(101));
    assert_eq!(val(&ac), Some(102));
    assert_eq!(val(&bx), Some(103));
    // B is an inner node: no value; A.d and C are not in the tree, nor is anonymous.
    assert_eq!(val(&b), None);
    assert_eq!(val(&str_name(&a, "d", 7)), None);
    assert_eq!(val(&str_name(&anon, "C", 10)), None);
    assert_eq!(val(&anon), None);
    // Entries carry the module's index: `some (v, 3)`, so its index plus one is 4.
    let e = find_entry(&consts, name(&ac));
    let pair = e.ctor().expect("some").field(0).ctor().expect("a pair");
    assert_eq!(pair.field(0).unbox(), Some(102));
    assert_eq!(pair.field(1).unbox(), Some(3));
    assert_eq!(find_mod_idx(&consts, name(&ac)), 4);
    assert_eq!(find_mod_idx(&consts, name(&b)), 0);
    assert!(find_entry(&consts, name(&b)).is_scalar());
}

#[test]
fn merged_trees_keep_module_indices() {
    let anon = Obj::boxed(0);
    // Two modules: module 0 declares A.p, module 1 declares A.q, so A is merged; B is module 1's
    // alone.
    let a = str_name(&anon, "A", 5);
    let b = str_name(&anon, "B", 9);
    let ap = str_name(&a, "p", 1);
    let aq = str_name(&a, "q", 2);
    let m0 = module(0, branch(&a, None, vec![leaf(&ap, Obj::boxed(1))]));
    let m1 = module(1, branch(&a, None, vec![leaf(&aq, Obj::boxed(2))]));
    let mb = module(1, leaf(&b, Obj::boxed(3)));
    // `merged A none #[mod 0 …p, mod 1 …q]` keyed by A's children: the module nodes' keys are
    // their trees' keys.
    let a_merged = {
        let mut cs = vec![
            module(0, leaf(&ap, Obj::boxed(1))),
            module(1, leaf(&aq, Obj::boxed(2))),
        ];
        cs.sort_by_key(|m| hash_of(m.ctor().unwrap().field(1).ctor().unwrap().field(0)));
        Obj::new_ctor(
            1,
            [a.clone(), Obj::boxed(0), LArray::from_vec(cs).into_obj()],
            0,
        )
        .finish()
    };
    let _ = (m0, m1);
    let root = {
        let mut cs = vec![a_merged, mb];
        cs.sort_by_key(|t| {
            let c = t.ctor().unwrap();
            if c.tag() == 0 {
                hash_of(c.field(1).ctor().unwrap().field(0))
            } else {
                hash_of(c.field(0))
            }
        });
        Obj::new_ctor(
            1,
            [anon.clone(), Obj::boxed(0), LArray::from_vec(cs).into_obj()],
            0,
        )
        .finish()
    };
    let consts = imported(root);
    assert_eq!(find_mod_idx(&consts, name(&ap)), 1);
    assert_eq!(find_mod_idx(&consts, name(&aq)), 2);
    assert_eq!(find_mod_idx(&consts, name(&b)), 2);
    // The merged node A has no entry of its own.
    assert!(matches!(find(&consts, name(&a)), Found::Entry(e) if e.is_scalar()));
    assert!(find_val(&consts, name(&a)).is_none());
    assert_eq!(find_val(&consts, name(&aq)).and_then(Obj::unbox), Some(2));
}

/// A `lazy` node's children are forced when a walk passes through it: `lazy A none (Thunk.pure
/// #[mod 2 …])` finds A.r in module 2; at A itself, its own `entry?`.
#[test]
fn lazy_nodes_are_forced() {
    use lean_obj::LThunk;
    let anon = Obj::boxed(0);
    let a = str_name(&anon, "A", 5);
    let ar = str_name(&a, "r", 4);
    let entry = {
        let pair = Obj::new_ctor(0, [Obj::boxed(50), Obj::boxed(1)], 0).finish();
        Obj::new_ctor(1, [pair], 0).finish()
    };
    let children = LArray::from_vec(vec![module(2, leaf(&ar, Obj::boxed(7)))]);
    let lazy = Obj::new_ctor(2, [a.clone(), entry, LThunk::pure(children).into_obj()], 0).finish();
    let root = Obj::new_ctor(
        1,
        [
            anon.clone(),
            Obj::boxed(0),
            LArray::from_vec(vec![lazy]).into_obj(),
        ],
        0,
    )
    .finish();
    let consts = imported(root);
    assert_eq!(find_mod_idx(&consts, name(&ar)), 3);
    assert_eq!(find_val(&consts, name(&ar)).and_then(Obj::unbox), Some(7));
    // A's own entry: `some (50, 1)`.
    assert_eq!(find_mod_idx(&consts, name(&a)), 2);
    assert_eq!(find_val(&consts, name(&a)).and_then(Obj::unbox), Some(50));
}

/// v4.37's lookup cache (src/library/const_cache.cpp): the walk's results, misses included, a
/// repeated lookup answering with the stored object; results multi-threaded (a negative count),
/// never exclusive; a cache an `ImportedConsts` owns is separate from the global one.
#[test]
fn lookup_cache_memoizes_the_walk() {
    use slean_rt::containers::const_trie::LookupCache;
    let anon = Obj::boxed(0);
    let a = str_name(&anon, "A", 10);
    let ab = str_name(&a, "b", 7);
    let ac = str_name(&a, "c", 7);
    let trie = branch(
        &anon,
        None,
        vec![branch(
            &a,
            Some(Obj::boxed(100)),
            vec![leaf(&ab, Obj::boxed(101)), leaf(&ac, Obj::boxed(102))],
        )],
    );
    let consts = imported(module(3, trie));
    let owned = LookupCache::new_object();
    let opt = Obj::new_ctor(1, [owned], 0).finish();
    let caches = [LookupCache::of_option(&opt), LookupCache::global()];
    assert!(!std::ptr::eq(caches[0], caches[1]));
    for cache in caches {
        for n in [&a, &ab, &ac, &str_name(&a, "d", 7)] {
            let first = cache.find_entry(&consts, name(n));
            let walk = find_entry(&consts, name(n));
            match (first.ctor(), walk.ctor()) {
                (None, None) => {}
                (Some(x), Some(y)) => {
                    let (x, y) = (x.field(0).ctor().unwrap(), y.field(0).ctor().unwrap());
                    assert_eq!(x.field(0).unbox(), y.field(0).unbox());
                    assert_eq!(x.field(1).unbox(), y.field(1).unbox());
                    // multi-threaded: never exclusive
                    assert!(first.rc() < 0);
                }
                _ => panic!("the cache and the walk disagree on {n:?}"),
            }
            let second = cache.find_entry(&consts, name(n));
            assert!(
                first.ptr_eq(&second),
                "a hit answers with the stored result"
            );
            assert_eq!(
                cache.find_mod_idx(&consts, name(n)),
                find_mod_idx(&consts, name(n))
            );
        }
    }
}

/// spec 012 FR45: the files of an import's modules stand for the tree that the import made, with a cache of its own or for good without one, in each way that somebody can ask; and for no other tree that a program
/// puts into the same `ImportedConsts`, whose cache it keeps (`{ consts with tree }`).
#[test]
fn files_stand_for_their_own_tree_alone() {
    use slean_rt::containers::const_trie::{InFiles, LookupCache, find_cached, in_files};
    /// They have one name, by its hash.
    struct Files {
        name: u64,
        value: usize,
        module: usize,
    }
    impl InFiles for Files {
        fn value(&self, n: &Name) -> Option<Obj> {
            (hash_of(n.as_obj()) == self.name).then(|| Obj::boxed(self.value))
        }
        fn module(&self, n: &Name) -> Option<usize> {
            (hash_of(n.as_obj()) == self.name).then_some(self.module)
        }
    }
    let anon = Obj::boxed(0);
    let (a, b) = (str_name(&anon, "A", 10), str_name(&anon, "B", 20));
    // (that they say something else than the tree shows who was asked)
    let tree = |v: usize| module(3, branch(&anon, None, vec![leaf(&b, Obj::boxed(v))]));
    // what's found in `consts`: of each name its value and its module, in the five ways there are
    let found = |consts: &Obj| {
        [&a, &b].map(|n| {
            let of = |e: &Obj| {
                let pair = e.ctor()?.field(0).clone();
                let pair = pair.ctor().expect("a pair");
                Some((pair.field(0).unbox()?, pair.field(1).unbox()?))
            };
            let n = name(n);
            let entry = of(&find_entry(consts, n));
            let cache = LookupCache::of_option(consts.ctor().unwrap().field(0));
            assert_eq!(of(&cache.find_entry(consts, n)), entry);
            let (value, module) = (entry.map(|e| e.0), entry.map_or(0, |e| e.1 + 1));
            assert_eq!(find_cached(consts, n).and_then(|v| v.unbox()), value);
            assert_eq!(find_mod_idx(consts, n), module);
            assert_eq!(cache.find_mod_idx(consts, n), module);
            entry
        })
    };
    for for_good in [false, true] {
        let files = |value| {
            Box::new(Files {
                name: 10,
                value,
                module: 7,
            })
        };
        let one = in_files(tree(100), files(50), for_good);
        let other = in_files(tree(101), files(51), for_good);
        assert_eq!(found(&one), [Some((50, 7)), None], "for good: {for_good}");
        assert_eq!(found(&other), [Some((51, 7)), None]);
        // another tree in its place, beside the same cache: that one is searched, and the first one's files still stand for theirs
        let cache = one.ctor().unwrap().field(0).clone();
        let changed = Obj::new_ctor(0, [cache, tree(102)], 0).finish();
        assert_eq!(found(&changed), [None, Some((102, 3))]);
        assert_eq!(found(&one), [Some((50, 7)), None]);
        // and who goes through the tree has that
        let its = one.ctor().unwrap().field(1).clone();
        let alone = Obj::new_ctor(0, [Obj::boxed(0), its], 0).finish();
        assert_eq!(found(&alone), [None, Some((100, 3))]);
    }
}

/// spec 012 FR6: a name is found from the node of its prefix where the walk from the root finds it, whichever of the two was asked for first, one that isn't there, too: in one module's tree, in a merged node
/// and in a lazy one.
#[test]
fn a_name_is_found_from_its_prefix_s_node() {
    use lean_obj::LThunk;
    use slean_rt::containers::const_trie::{LookupCache, find_cached};
    let anon = Obj::boxed(0);
    let num = |pre: &Obj, n: usize, h: u64| {
        let o = Obj::new_ctor(2, [pre.clone(), Obj::boxed(n)], 8);
        o.u64(0, h).finish()
    };
    let (a, b) = (str_name(&anon, "A", 10), str_name(&anon, "B", 20));
    // (two of one hash, and a number)
    let (ab, ac, a7) = (str_name(&a, "b", 7), str_name(&a, "c", 7), num(&a, 7, 30));
    let (abx, a7x) = (str_name(&ab, "x", 1), str_name(&a7, "x", 2));
    let (bx, by, bxz) = (
        str_name(&b, "x", 5),
        str_name(&b, "y", 6),
        num(&str_name(&b, "x", 5), 0, 9),
    );
    let first = branch(
        &a,
        None,
        vec![
            branch(&ab, Some(Obj::boxed(1)), vec![leaf(&abx, Obj::boxed(2))]),
            leaf(&ac, Obj::boxed(3)),
            branch(&a7, None, vec![leaf(&a7x, Obj::boxed(4))]),
        ],
    );
    let entry = Obj::new_ctor(
        1,
        [Obj::new_ctor(0, [Obj::boxed(5), Obj::boxed(1)], 0).finish()],
        0,
    )
    .finish();
    let children = LArray::from_vec(vec![
        module(
            1,
            branch(&bx, Some(Obj::boxed(6)), vec![leaf(&bxz, Obj::boxed(7))]),
        ),
        module(2, leaf(&by, Obj::boxed(8))),
    ]);
    let lazy = Obj::new_ctor(2, [b.clone(), entry, LThunk::pure(children).into_obj()], 0).finish();
    let both = LArray::from_vec(vec![module(0, first), lazy]).into_obj();
    let consts = imported(Obj::new_ctor(1, [anon.clone(), Obj::boxed(0), both], 0).finish());
    let gone = str_name(&anon, "C", 15);
    let all = [
        &anon,
        &a,
        &ab,
        &abx,
        &ac,
        &a7,
        &a7x,
        &b,
        &bx,
        &bxz,
        &by,
        &gone,
        &str_name(&gone, "x", 3),
        &str_name(&ac, "x", 1),
        &str_name(&abx, "x", 1),
        &str_name(&by, "z", 4),
        &str_name(&a, "d", 7),
        &num(&a, 8, 30),
        &num(&a, 7, 31),
    ];
    let shown = |e: &Obj| {
        let pair = e.ctor().map(|e| e.field(0).ctor().expect("a pair"));
        pair.map(|pair| (pair.field(0).unbox(), pair.field(1).unbox()))
    };
    let mut there = 0;
    // (each of them first, and the others after it, forwards and backwards)
    for first in 0..all.len() {
        for backwards in [false, true] {
            let own = Obj::new_ctor(1, [LookupCache::new_object()], 0).finish();
            let own = LookupCache::of_option(&own);
            let mut asked: Vec<&Obj> = all
                .iter()
                .copied()
                .cycle()
                .skip(first)
                .take(all.len())
                .collect();
            if backwards {
                asked[1..].reverse();
            }
            for n in asked {
                let n = name(n);
                let walk = find_entry(&consts, n);
                assert_eq!(
                    shown(&own.find_entry(&consts, n)),
                    shown(&walk),
                    "{n:?} after {first}"
                );
                let its = shown(&walk).map(|(_, module)| module.expect("an index") + 1);
                assert_eq!(own.find_mod_idx(&consts, n), its.unwrap_or(0));
                assert_eq!(
                    find_cached(&consts, n).and_then(|c| c.unbox()),
                    find_val(&consts, n).and_then(Obj::unbox)
                );
                there += usize::from(its.is_some());
            }
        }
    }
    assert_eq!(
        there,
        2 * all.len() * 8,
        "A.b, A.b.x, A.c, A.7.x, B, B.x, B.x.0 and B.y are there"
    );
}

/// spec 036 FR4: `ImportedConsts.foldl`/`foldlEntriesM` order: a merged node's own entry, then its
/// children in order, a module's tree in `ConstTrie.foldlM` order (a node's value before its
/// children), with the first declaring module of each name.
#[test]
fn folds_follow_lean_order() {
    use slean_rt::containers::const_trie::{fold, fold_entries};
    let anon = Obj::boxed(0);
    let a = str_name(&anon, "A", 5);
    let b = str_name(&anon, "B", 9);
    let ap = str_name(&a, "p", 1);
    let aq = str_name(&a, "q", 2);
    // `merged A (some (A's value, 0)) #[mod 0 (leaf A.p), mod 1 (node A.q 22 #[])]`, then module 1's B.
    let entry = Obj::new_ctor(
        1,
        [Obj::new_ctor(0, [Obj::boxed(10), Obj::boxed(0)], 0).finish()],
        0,
    )
    .finish();
    let a_merged = Obj::new_ctor(
        1,
        [
            a.clone(),
            entry,
            LArray::from_vec(vec![
                module(0, leaf(&ap, Obj::boxed(11))),
                module(1, branch(&aq, Some(Obj::boxed(22)), vec![])),
            ])
            .into_obj(),
        ],
        0,
    )
    .finish();
    let root = Obj::new_ctor(
        1,
        [
            anon.clone(),
            Obj::boxed(0),
            LArray::from_vec(vec![a_merged, module(1, leaf(&b, Obj::boxed(33)))]).into_obj(),
        ],
        0,
    )
    .finish();
    let consts = imported(root);
    let vals = fold(&consts, Vec::new(), |mut v, _, x| {
        v.push(x.unbox().unwrap());
        v
    });
    assert_eq!(vals, vec![10, 11, 22, 33]);
    let mods = fold_entries(&consts, Vec::new(), |mut v, _, _, m| {
        v.push(m.unbox().unwrap());
        v
    });
    assert_eq!(mods, vec![0, 0, 1, 1]);
}
