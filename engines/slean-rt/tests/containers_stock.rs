//! spec 017 FR3: the Rust containers build, from the same operations, the structures stock Lean's
//! compiled code builds, node for node. Stock Lean (spec 004 FR71) runs `containers_stock.lean`,
//! these tests the same operations on the Rust twins; after each step both write their structure as
//! a text (sizes, colors, buckets, collision nodes, the keys and values in their places) and the
//! texts are compared by their hashes, and so is what the lookups find. Each test runs once more with
//! one wrong value inserted, which the comparison has to notice.

use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi as _, NameView};
use lean_types::lean::data::persistent_array::{
    PersistentArray, PersistentArrayApi as _, PersistentArrayNode, PersistentArrayNodeView,
};
use lean_types::lean::data::persistent_hash_map::{
    EntryView, Node, NodeView, PersistentHashMap, PersistentHashMapApi as _,
};
use lean_types::lean::data::rb_map::{RBColor, RBNode, RBNodeView};
use lean_types::lean::data::s_map::{SMap, SMapApi as _};
use lean_types::lean_std::data::d_hash_map::internal::assoc_list::basic::{
    AssocList, AssocListView,
};
use lean_types::lean_std::data::d_hash_map::raw_def::{Raw, RawApi as _};
use lean_types::lean_std::data::d_tree_map::internal::def::{Impl, ImplView};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::tree_map::raw;
use slean_rt::containers::{
    HashMapExt as _, PersistentArrayExt, PersistentHashMapExt as _, RBMapExt as _, SMapExt,
    TreeMapExt as _,
};
use std::fmt::Display;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt_core::lean::lean_object,
) -> *mut slean_rt_core::lean::lean_object {
    slean_rt_core::lean::lean_box(0)
}

/// What stock Lean prints for `container`: its texts' hashes, or the text of one line. (Where Lean panics, over a tree that
/// isn't balanced, it says so on standard error.)
fn stock(container: &str, line: Option<usize>) -> Option<String> {
    let lean = slean_test_env::stock_lean()?;
    let mut run = std::process::Command::new(lean.join("bin").join("lean"));
    run.args(["--run", "containers_stock.lean", container])
        .args(line.map(|l| l.to_string()))
        .env("LEAN_BACKTRACE", "0")
        .current_dir(slean_test_env::root().join("engines/slean-rt/tests"));
    let out = run.output().expect("stock Lean runs");
    let err = String::from_utf8_lossy(&out.stderr);
    let other = err.lines().find(|l| !l.ends_with("input was not balanced"));
    assert!(out.status.success() && other.is_none(), "stock Lean: {err}");
    Some(String::from_utf8(out.stdout).expect("text"))
}

/// The texts of one run of a twin, compared with stock Lean's as they come.
struct Texts<'a> {
    lean: &'a [u64],
    seen: usize,
    /// The insertion that takes a wrong value, in the control run.
    wrong: Option<usize>,
    /// The first line that differs, with the twin's text.
    differs: Option<(usize, String)>,
}

impl Texts<'_> {
    fn put(&mut self, text: String) {
        let hash = slean_rt::string::hash(&LString::new(&text));
        if self.lean.get(self.seen) != Some(&hash) {
            self.differs.get_or_insert((self.seen, text));
        }
        self.seen += 1;
    }

    /// The value insertion `i` takes.
    fn value(&self, i: usize) -> usize {
        i + usize::from(self.wrong == Some(i))
    }
}

/// Runs `twin` against stock Lean's `texts` texts, then with a wrong value in each container.
fn as_lean(container: &str, texts: usize, twin: impl Fn(&mut Texts)) {
    let Some(out) = stock(container, None) else {
        return;
    };
    let lean: Vec<u64> = out.lines().map(|l| l.parse().expect("a hash")).collect();
    let run = |wrong| {
        let mut out = Texts {
            lean: &lean,
            seen: 0,
            wrong,
            differs: None,
        };
        twin(&mut out);
        out
    };
    let done = run(None);
    if let Some((line, text)) = done.differs {
        let lean = stock(container, Some(line)).unwrap_or_default();
        panic!("{container}, text {line}:\n  Lean: {lean}  Rust: {text}");
    }
    assert_eq!((done.seen, lean.len()), (texts, texts), "{container}");
    assert!(
        run(Some(5)).differs.is_some(),
        "{container}: a wrong value goes unnoticed"
    );
}

fn lcg(x: u64) -> u64 {
    (x * 1103515245 + 12345) % 2147483648
}

fn simple(s: &str) -> Name {
    Name::str(Name::anonymous(), LString::new(s))
}

/// `keys seed n a b c d` of the Lean side.
fn keys(seed: u64, n: u64, [a, b, c, d]: [u64; 4]) -> Vec<Name> {
    let mut x = seed;
    (0..n)
        .map(|i| {
            x = lcg(x);
            match x % 4 {
                0 => simple(&format!("k{}", x % a)),
                1 => Name::num(simple("n"), Nat::from_u64(x % b)),
                2 => Name::str(
                    Name::str(simple("a"), LString::new(&format!("s{}", x % c))),
                    LString::new("t"),
                ),
                _ => Name::num(simple(&format!("m{}", i % 7)), Nat::from_u64(x % d)),
            }
        })
        .collect()
}

fn nat(n: usize) -> Obj {
    Nat::from_u64(n as u64).into_obj()
}

fn text(v: &Obj) -> String {
    Nat::cast_ref(v).to_string()
}

fn name(n: &Name) -> String {
    let after = |pre: &Name, last: &dyn Display| match pre.view() {
        NameView::Anonymous => last.to_string(),
        _ => format!("{}.{last}", name(pre)),
    };
    match n.view() {
        NameView::Anonymous => "[anonymous]".to_string(),
        NameView::Str { pre, str } => after(pre, &str.as_str()),
        NameView::Num { pre, i } => after(pre, i),
    }
}

/// `toString` of an `Option Nat`.
fn option(v: Option<&Obj>) -> String {
    v.map_or("none".to_string(), |v| format!("(some {})", text(v)))
}

fn list(items: impl IntoIterator<Item = String>) -> String {
    format!("[{}]", items.into_iter().collect::<Vec<_>>().join(", "))
}

fn erased(i: usize) -> bool {
    i % 2 == 0 || i % 7 == 3
}

fn tree_shape(t: &Impl<Name, Obj>) -> String {
    match t.view() {
        ImplView::Leaf => ".".to_string(),
        ImplView::Inner { size, k, v, l, r } => {
            let (k, v) = (name(k), text(v));
            format!("({size} {k}={v} {} {})", tree_shape(l), tree_shape(r))
        }
    }
}

#[test]
fn tree_maps_are_built_as_lean_builds_them() {
    as_lean("tree map", 16801, |out| {
        let shape = |m: &TreeMap<Name, Obj>| tree_shape(Impl::cast_ref(m.obj()));
        for seed in 0..200 {
            let ks = keys(seed, seed % 120 + 1, [97, 50, 31, 5]);
            let mut m = TreeMap::empty();
            for (i, k) in ks.iter().enumerate() {
                m = m.insert(quick_cmp, k.clone(), nat(out.value(i)));
                out.put(shape(&m));
            }
            let found = ks.iter().map(|k| option(m.get(quick_cmp, k)));
            out.put(format!("#{}", list(found)));
            for (_, k) in ks.iter().enumerate().filter(|(i, _)| erased(*i)) {
                m = m.erase(quick_cmp, k);
                out.put(shape(&m));
            }
        }
    });
}

/// `anyShape` of the Lean side.
fn any_shape(t: &Obj) -> String {
    match t.ctor() {
        None => ".".to_string(),
        Some(c) => format!(
            "({} {}={} {} {})",
            text(c.field(0)),
            text(c.field(1)),
            text(c.field(2)),
            any_shape(c.field(3)),
            any_shape(c.field(4))
        ),
    }
}

/// `anyTree` of the Lean side.
fn any_tree(depth: usize, x: &mut u64) -> Obj {
    let mut next = || {
        *x = lcg(*x);
        *x
    };
    if depth == 0 || next() / 16 % 5 == 0 {
        return raw::empty();
    }
    let (l, r) = (any_tree(depth - 1, x), any_tree(depth - 1, x));
    *x = lcg(*x);
    let y = *x;
    let more = |n: u64| Nat::from_u64(n);
    let word = Nat::small(2).pow(&Nat::small(63));
    let size_of = |t: &Obj| match t.ctor() {
        None => Nat::small(0),
        Some(c) => Nat::cast_ref(c.field(0)).clone(),
    };
    let size = match y / 16 % 6 {
        0 => more(y / 64 % 9),
        1 => word.add(&more(y / 64 % 3)).sub(&Nat::small(1)),
        2 => word.add(&word).add(&more(y / 64 % 5)),
        3 => more(((1 << 63) - 1) / 3 + y / 64 % 3),
        _ => Nat::small(1).add(&size_of(&l)).add(&size_of(&r)),
    };
    let key = nat((y / 256 % 12) as usize);
    let fields = [size.into_obj(), key, nat(depth - 1), l, r];
    Obj::new_ctor(0, fields, 0).finish()
}

/// spec 002 FR36: trees that no operation makes, in no order and with any sizes, some past a machine word: changed as Lean's
/// `insert!`, `erase!` and `filter!` change them, a tree that someone else holds left as it is.
#[test]
fn trees_of_any_size_are_changed_as_lean_changes_them() {
    // (Lean's panic over a tree that isn't balanced, some hundred times here, isn't to fill the log: what it leaves is compared)
    slean_rt_core::object::lean_set_panic_messages(false);
    let by_value = |a: &Obj, b: &Obj| Nat::cast_ref(a).cmp(Nat::cast_ref(b));
    as_lean("trees of any size", 9000, |out| {
        for seed in 0..3000 {
            let mut x = seed as u64;
            let t = any_tree(5, &mut x);
            let before = any_shape(&t);
            let k = nat((x / 16 % 12) as usize);
            let v = nat(77 + usize::from(out.wrong == Some(seed)));
            out.put(any_shape(&raw::insert(&by_value, t.clone(), k.clone(), v)));
            out.put(any_shape(&raw::erase(&by_value, t.clone(), &k)));
            assert_eq!(any_shape(&t), before, "a tree that is held changed");
            let kept = |k: &Obj, v: &Obj| {
                let small = |n: &Obj| n.unbox().unwrap() as u64;
                !(small(k) + small(v) + x / 1024).is_multiple_of(3)
            };
            out.put(any_shape(&raw::filter(t, kept)));
        }
    });
}

fn rb_shape(t: &RBNode<Name, Obj>) -> String {
    match t.view() {
        RBNodeView::Leaf => ".".to_string(),
        RBNodeView::Node {
            color,
            lchild,
            key,
            val,
            rchild,
        } => {
            let c = if color == RBColor::Red { "R" } else { "B" };
            let (k, v) = (name(key), text(val));
            format!("({c} {k}={v} {} {})", rb_shape(lchild), rb_shape(rchild))
        }
    }
}

#[test]
fn red_black_maps_are_built_as_lean_builds_them() {
    as_lean("red-black map", 16801, |out| {
        for seed in 0..200 {
            let ks = keys(seed, seed % 120 + 1, [97, 50, 31, 5]);
            let mut m = RBNode::empty();
            for (i, k) in ks.iter().enumerate() {
                m = m.insert(quick_cmp, k.clone(), nat(out.value(i)));
                out.put(rb_shape(&m));
            }
            let found = ks.iter().map(|k| option(m.find(quick_cmp, k)));
            out.put(format!("#{}", list(found)));
            for (_, k) in ks.iter().enumerate().filter(|(i, _)| erased(*i)) {
                m = m.erase(quick_cmp, k);
                out.put(rb_shape(&m));
            }
        }
    });
}

fn hash_shape(m: &HashMap<Name, Obj>) -> String {
    let m = Raw::<Name, Obj>::cast_ref(m.obj());
    let bucket = |b: &AssocList<Name, Obj>| {
        let (mut b, mut out) = (b, String::new());
        while let AssocListView::Cons { key, value, tail } = b.view() {
            out += &format!("{}={} ", name(key), text(value));
            b = tail;
        }
        out
    };
    let buckets: Vec<String> = m.buckets().iter().map(bucket).collect();
    format!("{}/{}: {}", m.size(), buckets.len(), buckets.join("|"))
}

#[test]
fn hash_maps_are_built_as_lean_builds_them() {
    as_lean("hash map", 12800, |out| {
        for seed in 0..200 {
            let ks = keys(seed, seed % 150 + 1, [97, 50, 31, 5]);
            let mut m = HashMap::empty();
            for (i, k) in ks.iter().enumerate() {
                m = m.insert(k.clone(), nat(out.value(i)));
                out.put(hash_shape(&m));
            }
            out.put(format!("#{}", list(ks.iter().map(|k| option(m.get(k))))));
        }
    });
}

fn trie_shape(n: &Node<Name, Obj>) -> String {
    match n.view() {
        NodeView::Entries { es } => {
            let es = es.iter().map(|e| match e.view() {
                EntryView::Entry { key, val } => format!("{}={}", name(key), text(val)),
                EntryView::Ref { node } => trie_shape(node),
                EntryView::Null => "_".to_string(),
            });
            format!("[{}]", es.collect::<Vec<_>>().join(","))
        }
        NodeView::Collision { ks, vs } => {
            format!(
                "C{}{}",
                list(ks.iter().map(name)),
                list(vs.iter().map(text))
            )
        }
    }
}

#[test]
fn persistent_hash_maps_are_built_as_lean_builds_them() {
    as_lean("persistent hash map", 6715, |out| {
        for seed in 0..150 {
            let ks = keys(seed, seed * 7 % 400 + 1, [997, 500, 331, 50]);
            let mut m = PersistentHashMap::empty();
            for (i, k) in ks.iter().enumerate() {
                m = m.insert(k.clone(), nat(out.value(i)));
                if i % 13 == 0 || i + 1 == ks.len() {
                    out.put(trie_shape(m.root()));
                }
            }
            out.put(format!("#{}", list(ks.iter().map(|k| option(m.find(k))))));
            for k in ks.iter().step_by(3) {
                m = m.erase(k);
            }
            out.put(trie_shape(m.root()));
            // `alter`: removals, updates, no-ops and insertions of absent keys
            for (i, k) in ks.iter().enumerate() {
                m = m.alter(k.clone(), |o: Option<Obj>| match i % 4 {
                    0 => None,
                    1 => {
                        let old = o.map_or(0, |v| Nat::cast_ref(&v).to_small().expect("small"));
                        Some(nat(old + 1000))
                    }
                    2 => o,
                    _ => o.is_none().then(|| nat(i)),
                });
                if i % 7 == 0 || i + 1 == ks.len() {
                    out.put(trie_shape(m.root()));
                }
            }
        }
    });
}

#[test]
fn staged_maps_are_built_as_lean_builds_them() {
    as_lean("staged map", 200, |out| {
        for seed in 0..100 {
            let sizes = [199, 99, 61, 9];
            let ks = keys(seed, seed * 3 % 200 + 2, sizes);
            let mut m = SMap::empty();
            for (i, k) in ks.iter().enumerate() {
                if i == ks.len() / 2 {
                    m = m.switch();
                }
                m = m.insert(k.clone(), nat(out.value(i)));
            }
            let stage2 = PersistentHashMap::<Name, Obj>::cast_ref(m.map2());
            out.put(format!(
                "{} {} {}",
                SMapExt::stage1(&m),
                hash_shape(m.map1()),
                trie_shape(stage2.root())
            ));
            let asked = [ks, keys(seed + 1000, 20, sizes)].concat();
            out.put(format!(
                "#{} #{} #{}",
                list(asked.iter().map(|k| option(m.find(k)))),
                list(asked.iter().map(|k| option(m.find_prime(k)))),
                list(asked.iter().map(|k| m.contains(k).to_string()))
            ));
        }
    });
}

fn node_shape(n: &PersistentArrayNode<Obj>) -> String {
    match n.view() {
        PersistentArrayNodeView::Node { cs } => {
            let cs: Vec<String> = cs.iter().map(node_shape).collect();
            format!("N[{}]", cs.join(","))
        }
        PersistentArrayNodeView::Leaf { vs } => format!("L{}", list(vs.iter().map(text))),
    }
}

#[test]
fn persistent_arrays_are_built_as_lean_builds_them() {
    as_lean("persistent array", 17016, |out| {
        let tail = |t: &PersistentArray<Obj>| list(t.tail().iter().map(text));
        let shape = |t: &PersistentArray<Obj>| {
            let size = PersistentArrayExt::size(t);
            let whole = size.to_u64().is_some_and(|n| n < 2000 || (n + 1) % 32 < 3);
            let trie = if whole {
                node_shape(t.root())
            } else {
                String::new()
            };
            format!("{trie} T{} {size} {} {}", tail(t), t.shift(), t.tail_off())
        };
        for n in [1, 31, 32, 33, 64, 100, 1023, 1024, 1025, 1100, 33000, 33900] {
            let mut t = PersistentArray::empty();
            let checked = |i: usize| i < 2000 || i % 997 == 0;
            for i in 0..n {
                t = t.push(nat(out.value(i) * 7));
                if checked(i) {
                    out.put(shape(&t));
                }
            }
            for i in (0..n).step_by(5) {
                t = t.set(i, nat(i + 1));
            }
            out.put(format!("{} T{}", node_shape(t.root()), tail(&t)));
            out.put(list((0..n + 2).map(|i| option(t.get(i)))));
            for i in 0..n {
                t = t.pop();
                if checked(i) {
                    out.put(shape(&t));
                }
            }
        }
    });
}
