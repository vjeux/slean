//! Unit tests of `slean_lean::env::const_trie`: Lean v4.37's constant prefix trees (Lean's
//! src/Lean/ConstTrie.lean), built, merged and checked for duplicates.

use lean_obj::{LArray, LString, LThunk, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};
use slean_lean::env::const_trie::{
    Taken, another_s, collect_duplicates, first_entry, merge_module_trees_lazy, taken_names,
};
use slean_rt::containers::const_trie::{self as rt, of_arrays, of_names};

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
    let hashes: Vec<u64> = cs
        .iter()
        .map(|c| slean_rt::containers::name::hash_of(rt::trie_key(c)))
        .collect();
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
    assert!(rt::trie_find(&units, &name("A")).is_none());
}

/// spec 014 FR90: a tree says what the lists do, with a name listed twice too, or the name of which it doesn't is told: one that it lacks,
/// or has beside them, or with another object, or under another node than a search goes to.
#[test]
fn a_tree_that_says_another_thing_is_told() {
    let object = |s: &str| LString::new(s).into_obj();
    let (vals, all) = ([object("1"), object("2"), object("3")], ["A.x", "A.y", "B"]);
    let of = |n: &[&str], v: &[Obj]| of_arrays(&names(n), v);
    let said = |t: &Obj, n: &[&str], v: &[Obj]| {
        another_s(t, &names(n), Some(v)).map(|n| Name::cast_ref(&n).to_string())
    };
    let t = of(&all, &vals);
    assert_eq!(said(&t, &all, &vals), None);
    let other = [vals[0].clone(), object("2"), vals[2].clone()];
    assert_eq!(
        said(&t, &all, &other).as_deref(),
        Some("A.y"),
        "equal, not the same"
    );
    assert_eq!(
        said(&t, &all[..2], &vals[..2]).as_deref(),
        Some("B"),
        "one more"
    );
    let twice = [vals[2].clone(), vals[1].clone(), vals[2].clone()];
    assert_eq!(said(&t, &["B", "A.y", "B"], &twice).as_deref(), Some("A.x"));
    let less = of(&all[1..], &vals[1..]);
    assert_eq!(said(&less, &all, &vals).as_deref(), Some("A.x"), "one less");
    // (`B`'s leaf below `A`)
    let leaf = |n: &str, v: &Obj| Obj::new_ctor(0, [name(n).into_obj(), v.clone()], 0).finish();
    let inner =
        |n: Obj, cs: Vec<Obj>| Obj::new_ctor(1, [n, LArray::from_vec(cs).into_obj()], 0).finish();
    let below = inner(name("A").into_obj(), vec![leaf("B", &vals[2])]);
    let moved = inner(Obj::boxed(0), vec![below]);
    assert_eq!(said(&moved, &["B"], &vals[2..]).as_deref(), Some("B"));
    // (nodes that are below one another twice, 60 deep: 2^60 ways)
    let mut shared = leaf("B", &vals[2]);
    for _ in 0..60 {
        shared = inner(name("A").into_obj(), vec![shared.clone(), shared]);
    }
    let root = inner(Obj::boxed(0), vec![leaf("B", &vals[2]), shared]);
    assert!(said(&root, &["B"], &vals[2..]).is_some());
    let extra = of_names(&names(&["A", "A", "B"]));
    assert!(another_s(&extra, &names(&["A", "B", "A"]), None).is_none());
    assert!(another_s(&extra, &names(&["A"]), None).is_some());
}

/// spec 017 FR2: a name of 100,000 parts is built, looked through and searched on a small stack.
#[test]
fn a_long_name_takes_no_stack() {
    let long = (0..100_000).fold(name("Deep"), |n, _| Name::str(n, LString::new("a")));
    let names = lean_obj::Shared::new(LArray::from_vec(vec![long.into_obj()]).into_obj());
    let run = move || {
        let names = LArray::<Obj>::cast_ref(names.get()).as_slice();
        let t = of_arrays(names, &[val(7)]);
        assert!(another_s(&t, names, Some(&[val(7)])).is_none());
        rt::trie_find(&t, Name::cast_ref(&names[0])).and_then(Obj::unbox)
    };
    let small = std::thread::Builder::new().stack_size(128 << 10);
    assert_eq!(small.spawn(run).unwrap().join().unwrap(), Some(7));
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

/// spec 015 FR73: an import notes each name of a module that the environment gives to another one
/// (`Environment.getModuleIdxFor?`): a name of its IR that is another module's constant or IR name, a
/// constant whose name looks like the compiler's that is another's IR name; not a constant both
/// define alike, nor a name of its IR that is a constant of its own.
#[test]
fn the_names_another_module_took_are_noted() {
    const TWICE: &str = "P.thm";
    let consts: [&[&str]; 3] = [
        &["P.a", TWICE, "P.f._closed_0", "P.i._lam_0"],
        &["P.b", TWICE],
        &["P.c", "P.d", "P.e._lam_0", "P.h._boxed"],
    ];
    let extra: [&[&str]; 3] = [
        &["P.d", "P.f._closed_1", "P.h._boxed", "P.i._lam_0._boxed"],
        &[
            "P.b",
            "P.a",
            "P.e._lam_0",
            "P.i._lam_0",
            "P.i._lam_0._boxed",
        ],
        &["P.f._closed_1", "P.f._closed_0", "P.g._lam_1"],
    ];
    let of = |all: &[&[&str]; 3], values: bool| -> Vec<Obj> {
        let tree = |ns: &[&str]| match values {
            true => of_arrays(&names(ns), &ns.iter().map(|_| val(1)).collect::<Vec<_>>()),
            false => of_names(&names(ns)),
        };
        all.iter()
            .enumerate()
            .map(|(i, ns)| module(i, tree(ns)))
            .collect()
    };
    // (the module, its name, and the module that has it in the environment)
    let taken = |consts: &[Obj], extra: &[Obj]| {
        let of = |t: &Taken| (t.module, t.name.clone(), t.by);
        let mut all: Vec<_> = taken_names(consts, extra).iter().map(of).collect();
        all.sort_by_key(|(module, name, _)| (*module, format!("{name:?}")));
        all
    };
    let name = |module, name: &str, by| {
        let name: slean_base::names::Name = slean_base::names::printed(name).collect();
        (module, name, by)
    };
    assert_eq!(
        taken(&of(&consts, true), &of(&extra, false)),
        [
            // a constant of module 2
            name(0, "P.d", 2),
            // (what looks like the compiler's is looked up among the IR's names first)
            name(0, "P.f._closed_0", 2),
            name(0, "P.i._lam_0", 1),
            // a constant of module 0
            name(1, "P.a", 0),
            name(1, "P.i._lam_0._boxed", 0),
            name(2, "P.e._lam_0", 1),
            name(2, "P.f._closed_1", 0),
            name(2, "P.h._boxed", 0),
        ]
    );
    let alone: [&[&str]; 3] = [&[], &["P.b"], &["P.g._lam_1"]];
    assert_eq!(taken(&of(&consts, true), &of(&alone, false)), []);
    assert_eq!(taken(&[], &[]), [], "a module that imports nothing");
}

/// spec 036 FR4: v4.37's per-module constant tries (`ModuleData.constTrie?`/`extraConstTrie?`,
/// built by Lean's `ModuleData.setupTries` when it wrote the files) against the reference
/// toolchain's (LEAN_SYSROOT, else `lean --print-prefix`): every module of its `Init`, read with
/// slean-olean-abi's format-4 reader through `readModuleDataParts`, finds each of its constants
/// (the same object as `constants[i]`) and each extra constant name, and misses a name it does not
/// declare; slean's `ofArrays`/`ofNames` rebuild the stored trees. Here rather than in
/// slean-olean-abi's tests because slean-lean's code needs the C entries slean-frontend links.
mod v4_37_reference {
    use lean_obj::{LArray, LString, Obj, Value};
    use lean_types::ProdApi as _;
    use lean_types::containers::OptionApi as _;
    use lean_types::init::prelude::Name;
    use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
    use lean_types::lean::environment::{ModuleData, ModuleDataApi as _};
    use slean_rt::lean::*;
    use std::collections::HashMap;
    use std::path::{Path, PathBuf};
    use std::sync::Once;

    fn init() {
        static INIT: Once = Once::new();
        // SAFETY: initializes slean-rt once for the test process.
        INIT.call_once(|| unsafe { lean_initialize_runtime_module() });
    }

    fn lib_lean() -> PathBuf {
        let root = slean_test_env::stock_lean().expect("stock Lean");
        root.join("lib").join("lean")
    }

    /// The `.olean` files under `dir`, recursively, sorted.
    fn oleans(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(rd) = std::fs::read_dir(dir) else {
            return;
        };
        let mut entries: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
        entries.sort();
        for p in entries {
            if p.is_dir() {
                oleans(&p, out);
            } else if p.extension().is_some_and(|e| e == "olean") {
                out.push(p);
            }
        }
    }

    /// The part files of a module, in chain order.
    fn parts(base: &Path) -> Vec<PathBuf> {
        let mut v = vec![base.to_path_buf()];
        for ext in ["olean.server", "olean.private"] {
            let p = base.with_extension(ext);
            if p.exists() {
                v.push(p);
            }
        }
        v
    }

    #[test]
    fn v4_37_const_tries_find_every_constant() {
        use slean_rt::containers::const_trie::trie_find;
        init();
        let mut files = Vec::new();
        oleans(&lib_lean().join("Init"), &mut files);
        assert!(!files.is_empty(), "no Init .olean files under LEAN_SYSROOT");
        let (mut found, mut extra, mut parts_read, mut missed) = (0usize, 0usize, 0usize, 0usize);
        let mut other_module_name: Option<Name> = None;
        for f in &files {
            let names: Vec<FilePath> = parts(f)
                .iter()
                .map(|p| FilePath::mk(LString::new(p.to_str().unwrap())))
                .collect();
            let mut next_other: Option<Name> = None;
            let read =
                slean_lean::env::module_data::read_module_data_parts(&LArray::from_vec(names))
                    .unwrap_or_else(|e| panic!("{}: {:?}", f.display(), e.as_obj()));
            for part in read.iter() {
                let md = part.fst();
                parts_read += 1;
                let trie = md
                    .const_trie_q()
                    .get()
                    .unwrap_or_else(|| panic!("{}: a part without its constTrie?", f.display()));
                for (n, c) in md.const_names().iter().zip(md.constants().iter()) {
                    let v = trie_find(trie.as_obj(), n)
                        .unwrap_or_else(|| panic!("{}: {n:?} not in its trie", f.display()));
                    assert!(
                        v.ptr_eq(c.as_obj()),
                        "{}: {n:?} found another constant",
                        f.display()
                    );
                    found += 1;
                }
                let etrie = md.extra_const_trie_q().get().unwrap_or_else(|| {
                    panic!("{}: a part without its extraConstTrie?", f.display())
                });
                for n in md.extra_const_names().iter() {
                    assert!(
                        trie_find(etrie.as_obj(), n).is_some(),
                        "{}: extra {n:?}",
                        f.display()
                    );
                    extra += 1;
                }
                // A name the module does not declare, another module's constant (positive control
                // for the hits).
                if let Some(other) = &other_module_name {
                    assert!(
                        trie_find(trie.as_obj(), other).is_none(),
                        "{}: found {other:?}, declared elsewhere",
                        f.display()
                    );
                    missed += 1;
                }
                if let Some(n) = md.const_names().iter().next() {
                    next_other = Some(n.clone());
                }
            }
            if next_other.is_some() {
                other_module_name = next_other;
            }
        }
        eprintln!(
            "{} modules, {parts_read} parts: {found} constants and {extra} extra names found in their tries, {missed} other modules' names missed",
            files.len()
        );
        assert!(found > 10_000, "only {found} constants checked");
    }

    /// Whether two constant prefix trees (`ConstTrie α` objects) are the same tree: each node's
    /// shape (`leaf`, `inner`, `node`), key (`Name` equality), value (the same object) and children,
    /// in order.
    fn same_trie(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        use slean_rt::containers::key::Key as _;
        let children = |t: &lean_obj::Obj| -> Vec<lean_obj::Obj> {
            let c = t.ctor().expect("a ConstTrie");
            match c.tag() {
                0 => Vec::new(),
                1 => LArray::<lean_obj::Obj>::cast_ref(c.field(1))
                    .as_slice()
                    .to_vec(),
                _ => LArray::<lean_obj::Obj>::cast_ref(c.field(2))
                    .as_slice()
                    .to_vec(),
            }
        };
        let (ca, cb) = (
            a.ctor().expect("a ConstTrie"),
            b.ctor().expect("a ConstTrie"),
        );
        let (xs, ys) = (children(a), children(b));
        ca.tag() == cb.tag()
            && Name::cast_ref(ca.field(0)).key_eq(Name::cast_ref(cb.field(0)))
            && (ca.tag() == 1 || ca.field(1).ptr_eq(cb.field(1)))
            && xs.len() == ys.len()
            && xs.iter().zip(&ys).all(|(x, y)| same_trie(x, y))
    }

    /// spec 017 FR2: slean's `ConstTrie.ofArrays` and `ofNames` build, from a part's constant names
    /// and constants, the very trees stock Lean v4.37 stored in it (`ModuleData.setupTries`): the same
    /// nodes, keys and values, each node's children in the same order (Lean's `qsort` by key hash,
    /// equal hashes included), for every part of every `Init` module.
    #[test]
    fn v4_37_const_tries_are_built_as_lean_builds_them() {
        use slean_rt::containers::const_trie::{of_arrays, of_names};
        init();
        let mut files = Vec::new();
        oleans(&lib_lean().join("Init"), &mut files);
        assert!(!files.is_empty(), "no Init .olean files under LEAN_SYSROOT");
        let mut parts_checked = 0usize;
        for f in &files {
            let names: Vec<FilePath> = parts(f)
                .iter()
                .map(|p| FilePath::mk(LString::new(p.to_str().unwrap())))
                .collect();
            let read =
                slean_lean::env::module_data::read_module_data_parts(&LArray::from_vec(names))
                    .unwrap_or_else(|e| panic!("{}: {:?}", f.display(), e.as_obj()));
            for part in read.iter() {
                let md = part.fst();
                let objs =
                    |a: &lean_obj::Obj| LArray::<lean_obj::Obj>::cast_ref(a).as_slice().to_vec();
                let built = of_arrays(
                    &objs(md.const_names().as_obj()),
                    &objs(md.constants().as_obj()),
                );
                let stored = md.const_trie_q().get().expect("constTrie?");
                assert!(
                    same_trie(&built, stored.as_obj()),
                    "{}: constTrie?",
                    f.display()
                );
                let built = of_names(&objs(md.extra_const_names().as_obj()));
                let stored = md.extra_const_trie_q().get().expect("extraConstTrie?");
                assert!(
                    same_trie(&built, stored.as_obj()),
                    "{}: extraConstTrie?",
                    f.display()
                );
                parts_checked += 1;
            }
        }
        assert!(parts_checked > 100, "only {parts_checked} parts checked");
    }

    /// The modules of stock Lean's `Init`, and the one whose names have one hash, each with its `.olean` file.
    fn modules(dir: &Path) -> Vec<(slean_base::names::Name, PathBuf)> {
        let (lib, mut files) = (lib_lean(), Vec::new());
        oleans(&lib.join("Init"), &mut files);
        let init = files.into_iter().map(|f| {
            let of = f.strip_prefix(&lib).expect("a file of the library's");
            (
                slean_base::modname::of_path(&of.with_extension("")).expect("a module's name"),
                f,
            )
        });
        let one_hash = (
            slean_base::name!("A").into(),
            slean_test_env::names_of_one_hash(dir),
        );
        init.chain([one_hash]).collect()
    }

    /// The two trees of a part of a module, each node after the one that it's below: its constructor, its name, which of the part's constants its value is
    /// (`None`: it has none), how many are below it.
    fn nodes(md: &ModuleData) -> Vec<(u8, slean_base::names::Name, Option<usize>, usize)> {
        let constants = LArray::<Obj>::cast_ref(md.constants().as_obj()).as_slice();
        let at: HashMap<usize, usize> = (constants.iter().enumerate())
            .map(|(i, c)| (c.addr(), i))
            .collect();
        let (tree, extra) = (md.const_trie_q(), md.extra_const_trie_q());
        let extra = extra.get().expect("extraConstTrie?").as_obj().clone();
        let mut left = vec![
            (extra, true),
            (tree.get().expect("constTrie?").as_obj().clone(), false),
        ];
        let mut nodes = Vec::new();
        while let Some((t, is_extra)) = left.pop() {
            let c = t.ctor().expect("a ConstTrie");
            let below = match c.tag() {
                0 => &[],
                tag => LArray::<Obj>::cast_ref(c.field(tag as usize)).as_slice(),
            };
            let val = (c.tag() != 1).then(|| c.field(1));
            if is_extra {
                assert!(val.is_none_or(|v| v.unbox() == Some(0)), "`()`");
            }
            let val = val.filter(|_| !is_extra).map(|v| at[&v.addr()]);
            let name = lean_types::names::kept(Name::cast_ref(c.field(0)));
            nodes.push((c.tag(), name, val, below.len()));
            left.extend(below.iter().rev().map(|t| (t.clone(), is_extra)));
        }
        nodes
    }

    /// spec 017 FR54: a pack has no trees of names, so its reader makes them of its rows: the very ones that stock Lean put into the module's files, node by node in their order, each value the constant
    /// itself. For all of `Init`, and where names have one hash: there the order is what Lean's sort leaves.
    #[test]
    fn a_packs_trees_are_the_ones_in_the_files() {
        init();
        let dir = std::env::temp_dir().join(format!("slean-trees-{}", std::process::id()));
        let (mut parts_seen, mut nodes_seen) = (0, 0);
        for (i, (name, file)) in modules(&dir).into_iter().enumerate() {
            let img = slean_olean::image::Image::open_module(&file).unwrap();
            let pack = slean_pack::adapter::module_pack(&name, &img, None, Vec::new()).unwrap();
            let own = dir.join(format!("{i}.slean"));
            std::fs::write(&own, pack).unwrap();
            let of_pack = slean_lean::env::pack_read::read_parts(&own, false, usize::MAX).unwrap();
            let files = parts(&file);
            let files = files
                .iter()
                .map(|p| FilePath::mk(LString::new(p.to_str().unwrap())));
            let of_files = slean_lean::env::module_data::read_module_data_parts(&files.collect());
            let of_files = of_files.unwrap_or_else(|e| panic!("{name}: {:?}", e.as_obj()));
            assert_eq!(of_pack.len(), of_files.len(), "{name}");
            for (of_pack, of_file) in of_pack.iter().zip(of_files.iter()) {
                let (of_pack, of_file) = (nodes(of_pack.fst()), nodes(of_file.fst()));
                assert!(
                    of_pack == of_file,
                    "{name}: {of_pack:?}, in the file {of_file:?}"
                );
                (parts_seen, nodes_seen) = (parts_seen + 1, nodes_seen + of_pack.len());
            }
        }
        std::fs::remove_dir_all(&dir).unwrap();
        println!("{parts_seen} parts, {nodes_seen} nodes");
        assert!(parts_seen > 100 && nodes_seen > 10_000);
    }

    /// spec 017 FR54: a pack that somebody has changed so that two of its rows are one name, its ids right again, is refused where both would be in a tree: each had a node of its own there, where Lean has
    /// one.
    #[test]
    fn a_name_with_two_rows_is_refused() {
        use slean_term::NameView;
        init();
        let dir = std::env::temp_dir().join(format!("slean-two-rows-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let img = slean_olean::image::Image::open_module(&lib_lean().join("Init/Coe.olean"));
        let name = slean_base::name!("Init.Coe").into();
        let bytes = slean_pack::adapter::module_pack(&name, &img.unwrap(), None, Vec::new());
        let mut bytes = bytes.unwrap();
        let pack = slean_pack::raw::Pack::of_bytes(bytes.clone()).unwrap();
        let terms = slean_pack::terms::TermTables::of(&pack).unwrap();
        let above = |id: u32| match terms.name(id).unwrap().view() {
            NameView::Str(p, _) | NameView::Num(p, _) => Some(p.0),
            NameView::Anonymous => None,
        };
        let consts = pack.consts().unwrap();
        let first = slean_pack::adapter::part_infos(&pack).unwrap()[0].consts;
        let names: Vec<u32> = (first.0..first.1)
            .map(|c| consts.get(c).unwrap().name)
            .collect();
        let two = |a: u32| names.iter().map(move |&b| (a as usize, b as usize));
        let mut two = names.iter().flat_map(|&a| two(a));
        let two = two.find(|&(a, b)| a < b && above(a as u32) == above(b as u32));
        let (one, other) = two.expect("two constants below one name");
        let is_names =
            |s: &&slean_pack::raw::SectionEntry| s.kind == slean_pack::format::SectionKind::Name;
        let rows = pack.sections.iter().find(is_names).unwrap().range.start;
        bytes.copy_within(rows + 24 * one..rows + 24 * (one + 1), rows + 24 * other);
        let own = dir.join("Coe.slean");
        std::fs::write(&own, slean_pack::write::sealed_again(bytes)).unwrap();
        let read = slean_lean::env::pack_read::read_parts(&own, false, usize::MAX);
        let said = read.err().expect("it's refused");
        let said = slean_init::system::init::system::io_error::to_string(said);
        std::fs::remove_dir_all(&dir).unwrap();
        assert!(said.as_str().contains("two rows for the name"), "{said:?}");
    }
}
