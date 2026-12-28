//! spec 043 FR34: what [`changes::compare`] says of two versions of a module is what differs in the files that stock
//! Lean writes of them. The files are read here as graphs of objects, by a reader of their own.

use slean_base::name;
use slean_base::random::Random;
use slean_olean::{Image, ModuleData, Obj, Part, Ptr};
use slean_pack::adapter;
use slean_pack::changes::{self, Changed};
use slean_pack::raw::Pack;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::hash::{DefaultHasher, Hash as _, Hasher as _};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

const MODULE: &str = "\
/-- A point. -/
structure Point where
  x : Nat
  y : Nat
  deriving Repr

/-- Add. -/
def add (a b : Point) : Point := ⟨a.x + b.x, a.y + b.y⟩

theorem add_comm (a b : Point) : add a b = add b a := by simp [add, Nat.add_comm]

protected theorem Point.zero : (⟨0, 0⟩ : Point).x = 0 := rfl

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

private def hidden : Nat := 5
def shown : Nat := hidden + 1

@[simp] theorem shown_eq : shown = 6 := by simp [shown, hidden]
theorem last : shown + 1 = 7 := by simp [shown, hidden]
def small : Nat := 1
";

/// More of a module, for edits that move it: a proof whose equation has the recursive calls as they were written, by
/// where they stand, and a literal that the compiler makes a function of, whose variables' names go by how many names
/// were made before.
const MOVED: &[(&str, &str)] = &[
    (
        "def ack : Nat → Nat → Nat\n  | 0, n => n + 1\n  | m + 1, 0 => ack m 1\n  | m + 1, n + 1 => ack m (ack (m + 1) n)\n\
         termination_by m n => (m, n)\n",
        "Foo.ack._unary.eq_def",
    ),
    (
        "def big : Nat := 100000000000000000000\n",
        "Lean.Compiler.LCNF.monoExt",
    ),
];

/// What an edit does: it adds, and these names are among what's new, no old declaration moving or some; or it does
/// something else, seen here first.
enum Says {
    Adds(&'static [&'static str], bool),
    Otherwise(&'static str),
}
use Says::{Adds, Otherwise};

/// Edits of [`MODULE`]: the text replaced (at the end for none), and by what.
const EDITS: &[(&str, &str, Says)] = &[
    ("", "-- a comment\n", Adds(&[], false)),
    ("def sum", "-- a comment\ndef sum", Adds(&[], true)),
    ("", "/-! The end. -/\n", Adds(&[], false)),
    (
        "",
        "theorem more : shown + 2 = 8 := by simp\n",
        Adds(&["Foo.more"], false),
    ),
    (
        "def sum",
        "theorem more : 1 + 1 = 2 := rfl\ndef sum",
        Adds(&["Foo.more"], true),
    ),
    (
        "def sum : ",
        "/-- Doc. -/ def sum' (n : Nat) : Nat := match n with | 0 => 1 | k + 1 => k\ndef sum : ",
        Adds(&["Foo.sum'", "Foo.sum'.match_1", "Foo.sum'._boxed"], true),
    ),
    (
        "",
        "@[inline] protected def Point.two : Point := ⟨2, 2⟩\n",
        Adds(&["Foo.Point.two"], false),
    ),
    (
        "",
        "namespace Bar\ntheorem t : True := trivial\nend Bar\n",
        Adds(&["Foo.Bar", "Foo.Bar.t"], false),
    ),
    (
        "",
        "namespace Foo.Point\nend Foo.Point\n",
        Adds(&["Foo.Foo.Point"], false),
    ),
    (
        "",
        "structure Line where\n  a : Point\n  b : Point\n",
        Otherwise("Lean.Meta.instanceExtension"),
    ),
    // one more, and two others the other way round
    (
        "theorem last : shown + 1 = 7 := by simp [shown, hidden]\ndef small : Nat := 1\n",
        "def small : Nat := 1\ntheorem more : 1 = 1 := rfl\ntheorem last : shown + 1 = 7 := by simp [shown, hidden]\n",
        Adds(&["Foo.more"], true),
    ),
    (
        "theorem last : shown + 1 = 7",
        "theorem last : 7 = shown + 1",
        Otherwise("Foo.last"),
    ),
    (
        "theorem last : shown + 1 = 7 := by simp [shown, hidden]",
        "",
        Otherwise("Foo.last"),
    ),
    (
        "theorem last : shown + 1 = 7 := by simp [shown, hidden]",
        "theorem more : shown + 1 = 7 := by simp [shown, hidden]",
        Otherwise("Foo.last"),
    ),
    ("a.x + b.x, a.y", "b.x + a.x, a.y", Otherwise("")),
    (
        "hidden : Nat := 5",
        "hidden : Nat := 2 + 3",
        Otherwise("_private.M.0.Foo.hidden.eq_1"),
    ),
    (
        "def small : Nat := 1",
        "def small : Nat := 2",
        Otherwise("Foo.small"),
    ),
    ("/-- Add. -/", "/-- Sum. -/", Otherwise("Lean.docStringExt")),
    ("/-- Add. -/\n", "", Otherwise("Lean.docStringExt")),
    // (each part of the module is elsewhere in memory)
    ("/-- Add. -/", "/-- LONG -/", Otherwise("Lean.docStringExt")),
    (
        "protected theorem",
        "theorem",
        Otherwise("Lean.protectedExt"),
    ),
    (
        "def small",
        "@[reducible] def small",
        Otherwise("reducibilityCore"),
    ),
    (
        "def add (",
        "@[inline] def add (",
        Otherwise("Lean.Compiler.inlineAttrs"),
    ),
    (
        "theorem last",
        "@[simp] theorem last",
        Otherwise("Lean.Meta.simpExtension"),
    ),
    (
        "",
        "set_option allowUnsafeReducibility true in\nattribute [reducible] Nat.gcd\n",
        Otherwise("reducibilityExtra"),
    ),
    (
        "",
        "instance : Inhabited Point := ⟨⟨0, 0⟩⟩\n",
        Otherwise("Lean.Meta.instanceExtension"),
    ),
    (
        "",
        "notation \"SIX\" => 6\n",
        Otherwise("Lean.Parser.parserExtension"),
    ),
    (
        "",
        "initialize six : IO.Ref Nat ← IO.mkRef 6\n",
        Otherwise("Lean.regularInitAttr"),
    ),
    (
        "",
        "@[export foo_one] def one : Nat := 1\n",
        Otherwise("Lean.exportAttr"),
    ),
    ("", "export Point (x)\n", Otherwise("Lean.aliasExtension")),
];

/// The stock toolchain's directory.
fn sysroot() -> PathBuf {
    slean_test_env::stock_toolchain().expect("stock Lean's toolchain")
}

/// A module's files as Lean wrote them: its data parts and its IR parts.
struct Files {
    data: Image,
    ir: Option<Image>,
}

impl Files {
    /// Its pack, in a file of its own. (An error for what can't be a module.)
    fn pack(&self, dir: &Path) -> Result<Arc<Pack>, String> {
        let name = name!("M").into();
        let pack = adapter::module_pack(&name, &self.data, self.ir.as_ref(), Vec::new());
        let pack = pack.map_err(|e| e.to_string())?;
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let file = dir.join(format!("{}.slean", NEXT.fetch_add(1, Ordering::Relaxed)));
        std::fs::write(&file, pack).unwrap();
        slean_pack::install::open(&file).map_err(|e| format!("{e:?}"))
    }

    fn images(&self) -> impl Iterator<Item = &Image> {
        std::iter::once(&self.data).chain(&self.ir)
    }
}

/// The files that stock Lean writes in `dir` of the module `text`.
fn build(dir: &Path, text: &str) -> Files {
    std::fs::create_dir_all(dir).unwrap();
    std::fs::write(dir.join("M.lean"), text).unwrap();
    let out = std::process::Command::new(sysroot().join("bin").join("lean"))
        .current_dir(dir)
        .env("LEAN_SYSROOT", sysroot())
        .args(["-o", "M.olean", "M.lean"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{text}\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    open(dir)
}

fn open(dir: &Path) -> Files {
    let ir = [dir.join("M.ir.sig"), dir.join("M.ir")];
    Files {
        data: Image::open_module(&dir.join("M.olean")).unwrap(),
        ir: ir[1].exists().then(|| Image::open_chain(&ir).unwrap()),
    }
}

/// The hash of what the object `p` is, whatever else its file holds.
fn content(img: &Image, p: Ptr, seen: &mut HashMap<u64, u64>) -> u64 {
    if let Some(n) = p.unbox() {
        return n;
    }
    if let Some(&h) = seen.get(&p.0) {
        return h;
    }
    let o = img.obj(p).unwrap();
    let mut h = DefaultHasher::new();
    o.tag().hash(&mut h);
    if o.is_ctor() {
        o.scalars().hash(&mut h);
    }
    if let Ok(s) = o.str() {
        s.hash(&mut h);
    }
    if let Ok(big) = o.mpz_limbs() {
        big.hash(&mut h);
    }
    if let Ok(bytes) = o.sarray() {
        bytes.hash(&mut h);
    }
    for c in o.children() {
        content(img, c, seen).hash(&mut h);
    }
    let h = h.finish();
    seen.insert(p.0, h);
    h
}

/// The first name in the object `p`: what an entry of a table is about, when it is about a declaration.
fn first_name(img: &Image, p: Ptr) -> Option<String> {
    let mut p = p;
    loop {
        if let Ok(n) = img.name_string(p)
            && !p.is_scalar()
        {
            return Some(n);
        }
        let o: Obj<'_> = img.obj(p).ok()?;
        p = o.fields().next()?;
    }
}

/// What a module's files say: for each part, of each name in each of its tables (its constants and its names
/// without one among them), and of what has no name, the hash of all that is there.
fn said(files: &Files) -> BTreeMap<(String, String), Vec<u64>> {
    let mut all: BTreeMap<(String, String), Vec<u64>> = BTreeMap::new();
    let mut part = 0;
    for img in files.images() {
        let mut seen = HashMap::new();
        for p in img.parts() {
            part += 1;
            let mut say = |table: &str, name: String, h: u64| {
                let said = all.entry((format!("{table} {part}"), name)).or_default();
                said.push(h);
                said.sort();
            };
            let m = ModuleData::read(img, p.root()).unwrap();
            let o = img.obj(p.root()).unwrap();
            say(
                "",
                "imports".to_string(),
                content(img, o.field(0).unwrap(), &mut seen),
            );
            for (n, c) in m.const_names.iter().zip(&m.constants) {
                say(
                    "constants",
                    img.name_string(*n).unwrap(),
                    content(img, *c, &mut seen),
                );
            }
            for n in &m.extra_const_names {
                say("extra", img.name_string(*n).unwrap(), 0);
            }
            for (table, entries) in &m.entries {
                let table = img.name_string(*table).unwrap();
                for e in img.array(*entries).unwrap() {
                    let about = first_name(img, e).unwrap_or_default();
                    say(&table, about, content(img, e, &mut seen));
                }
            }
        }
    }
    all
}

/// The tables that the comparison says are read by a name, or only as one module has them.
fn is_known(table: &str) -> bool {
    let by_name = changes::BY_NAME.iter().map(|t| t.0);
    let mut all = by_name.chain(changes::ITS_OWN.iter().copied());
    ["constants", "extra"].contains(&table) || all.any(|t| t.text() == table)
}

/// Asserts that `changed` is what differs between `old` and `new`: nothing but what's said, where it says that they
/// add; else something that is no addition.
fn assert_is_what_differs(old: &Files, new: &Files, changed: &Changed, what: &str) {
    let (was, is) = (said(old), said(new));
    let keys: BTreeSet<_> = was.keys().chain(is.keys()).collect();
    let own: Vec<_> = changes::ITS_OWN.iter().map(|t| t.text()).collect();
    let is_a_name = |t: &str| ["constants", "extra", "Lean.IR.declMapExt"].contains(&t);
    let table = |k: &(String, String)| k.0.split(' ').next().unwrap().to_string();
    let had: BTreeSet<&String> = (was.keys().filter(|k| is_a_name(&table(k))))
        .map(|k| &k.1)
        .collect();
    // each table, and each name in one, that has something else than before: the name, and whether it was there
    let mut names: BTreeSet<&str> = BTreeSet::new();
    let mut tables: BTreeSet<&str> = BTreeSet::new();
    let (mut spaces, mut moved, mut others) = (BTreeSet::new(), BTreeSet::new(), Vec::new());
    for k in keys.into_iter().filter(|k| was.get(*k) != is.get(*k)) {
        let table = k.0.split(' ').next().unwrap();
        let (before, after) = (
            was.get(k).map_or(0, Vec::len),
            is.get(k).map_or(0, Vec::len),
        );
        if !["constants", "extra", ""].contains(&table) {
            tables.insert(table);
        }
        match table {
            _ if own.contains(&table) => {}
            _ if !is_known(table) => others.push(k),
            "Lean.declRangeExt" if (before, after) == (1, 1) => _ = moved.insert(k.1.as_str()),
            _ if before > 0 => others.push(k),
            _ if table.ends_with("namespacesExt") => _ = spaces.insert(k.1.as_str()),
            // (one more that says something of a name that was there)
            _ if had.contains(&k.1) && !is_a_name(table) => others.push(k),
            _ => _ = names.insert(k.1.as_str()),
        }
    }
    match changed {
        Changed::Otherwise(why) => assert!(
            !others.is_empty(),
            "{what}: {why}, and nothing is otherwise"
        ),
        Changed::Adds(a) => {
            assert!(others.is_empty(), "{what}: {others:?}");
            let set =
                |names: &changes::Names| -> BTreeSet<String> { names.values().cloned().collect() };
            let own = |names: &BTreeSet<&str>| -> BTreeSet<String> {
                names.iter().map(|n| n.to_string()).collect()
            };
            let ends = a.names.values().filter_map(|n| {
                let end = n.rsplit('.').next().unwrap();
                let word = !end.bytes().all(|b| b.is_ascii_digit());
                word.then(|| slean_base::hash::string_hash(end.as_bytes()))
            });
            assert_eq!(set(&a.names), own(&names), "{what}");
            assert_eq!(set(&a.spaces), own(&spaces), "{what}");
            assert_eq!(set(&a.moved), own(&moved), "{what}");
            assert_eq!(set(&a.tables), own(&tables), "{what}");
            assert_eq!(a.ends, ends.collect(), "{what}");
        }
    }
}

/// [`MODULE`] in the namespace `Foo`, as a file of the module system or not.
fn text(module: bool, body: &str) -> String {
    let start = if module {
        "module\npublic section\n"
    } else {
        ""
    };
    format!("{start}namespace Foo\n{body}end Foo\n")
}

/// `f` of each of `cases`, on some threads (each case waits for `lean`).
fn each<T: Sync>(cases: &[T], f: impl Fn(usize, &T) + Sync) {
    let next = AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..8 {
            s.spawn(|| {
                while let i = next.fetch_add(1, Ordering::Relaxed)
                    && let Some(case) = cases.get(i)
                {
                    f(i, case);
                }
            });
        }
    });
}

/// spec 043 FR34: an edit that only adds is told by what's new, and any other one isn't taken for such a one, in files
/// of the module system and without.
#[test]
fn an_edit_that_adds_is_told_from_any_other() {
    let dir = std::env::temp_dir().join(format!("slean-changes-{}", std::process::id()));
    let compare = |old: &Files, new: &Files, what: &str| {
        let changed = changes::compare(&old.pack(&dir).unwrap(), &new.pack(&dir).unwrap());
        let changed = changed.unwrap();
        assert_is_what_differs(old, new, &changed, what);
        changed
    };
    for module in [false, true] {
        let old = build(&dir.join("old"), &text(module, MODULE));
        each(EDITS, |i, (from, to, says)| {
            let body = match from.is_empty() {
                true => format!("{MODULE}{to}"),
                false => MODULE.replacen(from, &to.replace("LONG", &"long ".repeat(40_000)), 1),
            };
            assert_ne!(body, MODULE, "{from}");
            let new = build(&dir.join(i.to_string()), &text(module, &body));
            let what = format!("module {module}: {from:?} -> {to:?}");
            match (says, compare(&old, &new, &what)) {
                (Otherwise(why), Changed::Otherwise(is)) => {
                    // (of an edit that several names tell, the first differs in the module system)
                    let is = is.split(':').next().unwrap();
                    assert!(is.ends_with(why), "{what}: {is}");
                }
                (Adds(names, moves), Changed::Adds(a)) => {
                    let new = a.names.values().chain(a.spaces.values());
                    let new: BTreeSet<&str> = new.map(String::as_str).collect();
                    let has = |n: &&str| new.iter().any(|is| is.ends_with(*n));
                    assert!(names.iter().all(has), "{what}: {new:?}");
                    assert_eq!(!a.moved.is_empty(), *moves, "{what}: {:?}", a.moved);
                }
                (_, changed) => panic!("{what}: {changed:?}"),
            }
        });
        // what's below another declaration, or above it
        let more = "theorem more : 1 + 1 = 2 := rfl\n";
        each(MOVED, |i, (its, table)| {
            let build =
                |k: &str, body: &str| build(&dir.join(format!("{k}{i}")), &text(module, body));
            let old = build("old", its);
            let what = format!("module {module}: {its}");
            match compare(&old, &build("below", &format!("{more}{its}")), &what) {
                Changed::Otherwise(is) => {
                    assert!(
                        is.split(':').next().unwrap().ends_with(table),
                        "{what}: {is}"
                    );
                }
                changed => panic!("{what}: {changed:?}"),
            }
            // (Up to Lean 4.35 the proof of such a lemma has the syntax of the recursive calls in it, and with that the file's whole text. So it's another
            // one after any edit of the file.)
            let has_the_text = *table == "Foo.ack._unary.eq_def";
            match compare(&old, &build("above", &format!("{its}{more}")), &what) {
                Changed::Otherwise(is) if has_the_text => {
                    assert!(
                        is.split(':').next().unwrap().ends_with(table),
                        "{what}: {is}"
                    );
                }
                Changed::Adds(a) if !has_the_text => {
                    assert!(
                        a.moved.is_empty() && a.names.values().eq(["Foo.more"]),
                        "{a:?}"
                    );
                }
                changed => panic!("{what}: {changed:?}"),
            }
        });
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Where the parts of `img` hold a value that is no pointer (a boxed one, a constructor's scalar field, a
/// letter): the part, the place in its bytes, and what to add there for another value.
fn values(img: &Image) -> Vec<(usize, usize, u8)> {
    let mut stack: Vec<Ptr> = img.parts().iter().map(|p| p.root()).collect();
    let (mut seen, mut all) = (BTreeSet::new(), Vec::new());
    while let Some(p) = stack.pop() {
        if p.is_scalar() || !seen.insert(p.0) {
            continue;
        }
        let o = img.obj(p).unwrap();
        let part = img.part_of(p.0).unwrap();
        let at = (p.0 - img.parts()[part].base()) as usize;
        let bytes = o.bytes();
        if o.is_ctor() || o.array_len().is_ok() {
            // (their pointers are the last of the object, but for a constructor's scalars; the lowest bit of a
            // boxed value is 1)
            let pointers = if o.is_ctor() {
                8..8 + 8 * o.num_objs()
            } else {
                24..bytes.len()
            };
            let boxed = pointers.step_by(8).filter(|&i| bytes[i] & 1 == 1);
            all.extend(boxed.map(|i| (part, at + i, 2)));
        }
        // (the first field, or the one after the hash that names, levels and expressions start with; the level 0
        // is its hash alone)
        let hashed = o.scalars().iter().skip(4).take(4).any(|&b| b != 0);
        let field = 8 + 8 * o.num_objs() + if hashed { 8 } else { 0 };
        if o.is_ctor() && o.num_objs() > 0 && field < bytes.len() {
            all.push((part, at + field, 1));
        }
        if let Ok(s) = o.str() {
            let letters = s
                .bytes()
                .enumerate()
                .filter(|(_, b)| (b'a'..=b'y').contains(b));
            all.extend(letters.map(|(i, _)| (part, at + 32 + i, 1)));
        }
        stack.extend(o.children());
    }
    all
}

/// spec 043 FR34: a value changed anywhere in a module's files is no addition, but for a place in the source, and what
/// only the module itself is asked for.
#[test]
fn a_changed_value_is_seen_wherever_it_is() {
    let dir = std::env::temp_dir().join(format!("slean-changes-value-{}", std::process::id()));
    for module in [false, true] {
        build(&dir, &text(module, MODULE));
        let told = AtomicUsize::new(0);
        each(&[(); 16], |thread, ()| {
            let old = open(&dir);
            let was = old.pack(&dir).unwrap();
            let ir = thread % 2 == 1;
            let Some(img) = (if ir { old.ir.as_ref() } else { Some(&old.data) }) else {
                return;
            };
            let places = values(img);
            let mut random = Random::new(thread as u64);
            for _ in 0..25 {
                let &(part, place, add) = random.pick(&places);
                let changed = |(i, p): (usize, &Part)| {
                    let mut bytes = p.bytes().to_vec();
                    if i == part {
                        bytes[place] = bytes[place].wrapping_add(add);
                    }
                    Part::from_vec(p.path().to_path_buf(), bytes).unwrap()
                };
                let changed = img.parts().iter().enumerate().map(changed).collect();
                let img = Image::from_parts(changed).unwrap();
                let mut new = open(&dir);
                match ir {
                    true => new.ir = Some(img),
                    false => new.data = img,
                }
                // (left out: a value that its place cannot have, and one that a pack does not hold but makes, as
                // an expression's hash)
                let Ok(is) = new.pack(&dir) else { continue };
                let Ok(changed) = changes::compare(&was, &is) else {
                    continue;
                };
                if is.content_id == was.content_id {
                    continue;
                }
                let what = format!("module {module}, IR {ir}, part {part}, {place}");
                assert_is_what_differs(&old, &new, &changed, &what);
                told.fetch_add(1, Ordering::Relaxed);
            }
        });
        let told = told.into_inner();
        assert!(told > 100, "module {module}: {told}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
