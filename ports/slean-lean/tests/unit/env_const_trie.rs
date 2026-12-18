//! Unit tests of `slean_lean::env::const_trie`: Lean v4.37's constant prefix trees (Lean's
//! src/Lean/ConstTrie.lean), built, merged and checked for duplicates.

use lean_obj::{LArray, LString, LThunk, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};
use slean_lean::env::const_trie::{
    collect_duplicates, first_entry, merge_module_trees_lazy, of_arrays, of_names,
};
use slean_rt::containers::const_trie as rt;

/// The name of the dotted components `s`, from `anonymous` (`lean_box(0)`).
fn name(s: &str) -> Name {
    s.split('.').fold(Name::from_obj(Obj::boxed(0)), |p, c| {
        Name::str(p, LString::new(c))
    })
}

/// Whether the name object `n` is the name `s`.
fn is(n: &Obj, s: &str) -> bool {
    use slean_rt::containers::key::Key as _;
    Name::cast_ref(n).key_eq(&name(s))
}

/// The objects of `names`.
fn names(ns: &[&str]) -> Vec<Obj> {
    ns.iter().map(|n| name(n).into_obj()).collect()
}

/// A value: the boxed `n`.
fn val(n: usize) -> Obj {
    Obj::boxed(n)
}

/// A trie node's tag, key and children.
fn node(t: &Obj) -> (u8, &Obj, &[Obj]) {
    let c = t.ctor().expect("a ConstTrie");
    let cs: &[Obj] = match c.tag() {
        0 => &[],
        1 => LArray::<Obj>::cast_ref(c.field(1)).as_slice(),
        _ => LArray::<Obj>::cast_ref(c.field(2)).as_slice(),
    };
    (c.tag(), c.field(0), cs)
}

/// `(i, tree)`: a module's index and tree.
fn module(i: usize, tree: Obj) -> Obj {
    Obj::new_ctor(0, [Nat::small(i).into_obj(), tree], 0).finish()
}

/// spec 017 FR2: `ConstTrie.ofArrays` builds Lean's tree: a node per name prefix, value-less
/// prefixes `inner`, valued leaves `leaf`, each node's children in key hash order; of a name given
/// twice the last value wins; `ofNames` keys the names with `()`.
#[test]
fn of_arrays_builds_leans_tree() {
    let t = of_arrays(
        &names(&["A.x", "A.y", "B", "A.x", "A"]),
        &[val(1), val(2), val(3), val(4), val(5)],
    );
    let (tag, key, cs) = node(&t);
    assert_eq!((tag, key.ctor().is_none(), cs.len()), (1, true, 2));
    let hashes: Vec<u64> = cs.iter().map(|c| rt::name_hash(rt::trie_key(c))).collect();
    assert!(hashes.is_sorted(), "children in key hash order: {hashes:?}");
    let find = |n: &str| rt::trie_find(&t, &name(n)).and_then(Obj::unbox);
    assert_eq!(
        [
            find("A.x"),
            find("A.y"),
            find("B"),
            find("A"),
            find("C"),
            find("A.z")
        ],
        [Some(4), Some(2), Some(3), Some(5), None, None]
    );
    // `A` holds a value and children: a `node`; `B` a `leaf`.
    let a = cs.iter().find(|c| is(rt::trie_key(c), "A")).expect("A");
    assert_eq!(node(a).0, 2);
    let units = of_names(&names(&["A.x", "B"]));
    assert_eq!(
        rt::trie_find(&units, &name("B")).and_then(Obj::unbox),
        Some(0)
    );
    assert_eq!(rt::trie_find(&units, &name("A")), None);
}

/// spec 017 FR2: the modules' trees merged lazily find every constant with the first module
/// declaring it, keep a subtree one module has as that module's own (not copied), and resolve a
/// name several modules declare with `resolve`; `collectDuplicates` reports that name with each
/// module's declaration, in module order, unless the modules share a `covered` bit.
#[test]
fn merged_module_trees_find_every_constant() {
    let t0 = of_arrays(&names(&["A.x", "B", "C.u"]), &[val(10), val(11), val(12)]);
    let t1 = of_arrays(&names(&["A.y", "B"]), &[val(20), val(21)]);
    let trees = [module(0, t0.clone()), module(1, t1)];
    let merged = merge_module_trees_lazy(&trees, &first_entry());
    let entry = |n: &str| match rt::find(&merged, &name(n)) {
        rt::Found::Module(v, i) => Some((v.unbox(), i.unbox())),
        rt::Found::Entry(e) => e.ctor().map(|c| {
            let p = c.field(0).ctor().expect("a pair");
            (p.field(0).unbox(), p.field(1).unbox())
        }),
        rt::Found::None => None,
    };
    assert_eq!(entry("A.x"), Some((Some(10), Some(0))));
    assert_eq!(entry("A.y"), Some((Some(20), Some(1))));
    assert_eq!(entry("B"), Some((Some(11), Some(0))), "the first module's");
    assert_eq!(entry("C.u"), Some((Some(12), Some(0))));
    assert_eq!(entry("D"), None);
    assert_eq!(rt::fold(&merged, 0, |n, _, _| n + 1), 4, "each name once");
    // `C` is module 0's alone: the merged root's child for it is module 0's own node (`mod 0`).
    let c_own = node(&t0)
        .2
        .iter()
        .find(|c| is(rt::trie_key(c), "C"))
        .expect("C")
        .addr();
    let root = merged.ctor().expect("an ImportedConsts").field(1);
    let root = root.ctor().expect("a lazy node");
    assert_eq!(root.tag(), 2, "several modules: a `lazy` node");
    let children = LThunk::<LArray<Obj>>::cast_ref(root.field(2)).get();
    let c = children
        .iter()
        .find_map(|ch| {
            let ch = ch.ctor()?;
            (ch.tag() == 0 && is(rt::trie_key(ch.field(1)), "C")).then(|| ch.field(1).addr())
        })
        .expect("C's subtree");
    assert_eq!(c, c_own, "shared, not copied");
    let dups = collect_duplicates(&trees, &[]);
    assert_eq!(dups.len(), 1);
    let d = dups[0].ctor().expect("a Duplicate");
    assert!(is(d.field(0), "B"));
    let es: Vec<(Option<usize>, Option<usize>)> = LArray::<Obj>::cast_ref(d.field(1))
        .iter()
        .map(|e| {
            let p = e.ctor().expect("a pair");
            (p.field(0).unbox(), p.field(1).unbox())
        })
        .collect();
    assert_eq!(es, [(Some(11), Some(0)), (Some(21), Some(1))]);
    assert!(collect_duplicates(&trees, &[0b10, 0b11]).is_empty());
    assert_eq!(collect_duplicates(&trees, &[0b01, 0b10]).len(), 1);
}
