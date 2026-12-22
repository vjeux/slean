//! spec 031 FR129: what [`changes::compare`] says of two versions of a module is what differs in the files that
//! Lean writes of them, name by name. The files are read here as graphs of objects, by a reader of their own.

use slean_olean::{Image, ModuleData, Obj, Part, Ptr};
use slean_pack::adapter;
use slean_pack::changes::{self, Changed, Changes};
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

def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

private def hidden : Nat := 5
def shown : Nat := hidden + 1

@[simp] theorem shown_eq : shown = 6 := by simp [shown, hidden]
theorem last : shown + 1 = 7 := by simp [shown, hidden]
def big : Nat := 100000000000000000000
";

/// What an edit says: names, among them these, or all of the module, for this reason.
enum Says {
    Names(&'static [&'static str]),
    All(&'static str),
}
use Says::{All, Names};

/// Edits of [`MODULE`]: the text replaced (at the end for none), and by what.
const EDITS: &[(&str, &str, Says)] = &[
    ("", "-- a comment\n", Names(&[])),
    ("def sum", "-- a comment\ndef sum", Names(&[])),
    (
        "",
        "theorem more : shown + 2 = 8 := by simp\n",
        Names(&["Foo.more"]),
    ),
    (
        "def sum",
        "theorem more : 1 + 1 = 2 := rfl\ndef sum",
        Names(&["Foo.more"]),
    ),
    (
        "def sum : ",
        "def sum' : Nat := 0\ndef sum : ",
        Names(&["Foo.sum'"]),
    ),
    (
        "theorem last : shown + 1 = 7",
        "theorem last : 7 = shown + 1",
        Names(&["Foo.last"]),
    ),
    (
        "theorem last : shown + 1 = 7 := by simp [shown, hidden]",
        "",
        Names(&["Foo.last"]),
    ),
    (
        "a.x + b.x, a.y",
        "b.x + a.x, a.y",
        Names(&["Foo.add", "Foo.add_comm"]),
    ),
    (
        "hidden : Nat := 5",
        "hidden : Nat := 2 + 3",
        Names(&["Foo.shown"]),
    ),
    (
        "def big : Nat := 1",
        "def big : Nat := 2",
        Names(&["Foo.big"]),
    ),
    ("/-- Add. -/", "/-- Sum. -/", Names(&["Foo.add"])),
    ("/-- Add. -/\n", "", Names(&["Foo.add"])),
    // (each part of the module is elsewhere in memory)
    ("/-- Add. -/", "/-- LONG -/", Names(&["Foo.add"])),
    ("protected theorem", "theorem", Names(&["Foo.Point.zero"])),
    ("def big", "@[reducible] def big", Names(&["Foo.big"])),
    ("def add (", "@[inline] def add (", Names(&["Foo.add"])),
    ("def add (", "@[noinline] def add (", Names(&["Foo.add"])),
    (
        "",
        "namespace Bar\ntheorem t : True := trivial\nend Bar\n",
        Names(&["Foo.Bar", "Foo.Bar.t"]),
    ),
    (
        "",
        "namespace Foo.Point\nend Foo.Point\n",
        Names(&["Foo.Foo.Point"]),
    ),
    ("", "/-! The end. -/\n", Names(&[])),
    (
        "theorem last",
        "@[simp] theorem last",
        All("Lean.Meta.simpExtension"),
    ),
    (
        "",
        "instance : Inhabited Point := ⟨⟨0, 0⟩⟩\n",
        All("Lean.Meta.instanceExtension"),
    ),
    (
        "",
        "notation \"SIX\" => 6\n",
        All("Lean.Elab.macroAttribute"),
    ),
    (
        "",
        "initialize six : IO.Ref Nat ← IO.mkRef 6\n",
        All("Lean.regularInitAttr"),
    ),
    (
        "",
        "@[export foo_one] def one : Nat := 1\n",
        All("Lean.exportAttr"),
    ),
    ("", "export Point (x)\n", All("Lean.aliasExtension")),
];

/// The stock toolchain's directory.
fn sysroot() -> PathBuf {
    match std::env::var_os("LEAN_SYSROOT") {
        Some(p) => PathBuf::from(p),
        None => {
            let lean = std::process::Command::new("lean")
                .arg("--print-prefix")
                .output();
            let out =
                lean.expect("Lean toolchain not found: set LEAN_SYSROOT or put `lean` on PATH");
            PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
        }
    }
}

/// A module's files as Lean wrote them: its data parts and its IR parts.
struct Files {
    data: Image,
    ir: Option<Image>,
}

impl Files {
    fn pack(&self) -> Result<Pack, adapter::Error> {
        let pack = adapter::module_pack("M", &self.data, self.ir.as_ref(), Vec::new())?;
        Ok(Pack::open(Arc::new(pack)).unwrap())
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

/// Asserts that `changed` is what differs between `old` and `new`: as many names as there are, each of them
/// different, or a table that is.
fn assert_is_what_differs(old: &Files, new: &Files, changed: &Changed, what: &str) {
    let (was, is) = (said(old), said(new));
    let keys: BTreeSet<_> = was.keys().chain(is.keys()).collect();
    let differ: Vec<_> = keys
        .into_iter()
        .filter(|k| was.get(*k) != is.get(*k))
        .collect();
    let table = |k: &(String, String)| k.0.split(' ').next().unwrap().to_string();
    match changed {
        Changed::All(why) if why == "their order" => {
            assert!(differ.is_empty(), "{what}: {differ:?}")
        }
        Changed::All(why) if why == "its imports" => {
            assert!(
                differ.iter().any(|k| k.1 == "imports"),
                "{what}: {differ:?}"
            )
        }
        Changed::All(why) if why.starts_with("a constant") => assert!(!differ.is_empty(), "{what}"),
        Changed::All(why) => {
            assert!(
                differ.iter().any(|k| table(k) == *why),
                "{what}: {why}, {differ:?}"
            )
        }
        Changed::Names(Changes {
            declared,
            entries,
            ranges,
            own,
        }) => {
            let mut said: BTreeSet<(&str, &String)> = BTreeSet::new();
            said.extend(declared.values().map(|n| ("declared", n)));
            said.extend(entries.values().map(|n| ("entries", n)));
            said.extend(ranges.values().map(|n| ("ranges", n)));
            let mut differs: BTreeSet<(&str, &String)> = BTreeSet::new();
            let mut its_own = BTreeSet::new();
            for k in &differ {
                let table = table(k);
                let kind = match table.as_str() {
                    "constants" | "extra" | "Lean.IR.declMapExt" => "declared",
                    "Lean.declRangeExt" => "ranges",
                    _ => "entries",
                };
                if ["ModuleDocExt", "moduleDocExt", "extraModUses"]
                    .iter()
                    .any(|t| table.ends_with(t))
                {
                    its_own.insert(table);
                } else {
                    differs.insert((kind, &k.1));
                }
            }
            assert_eq!(said, differs, "{what}");
            assert_eq!(*own, its_own, "{what}");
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

#[test]
fn an_edit_is_told_by_the_names_it_changes() {
    let dir = std::env::temp_dir().join(format!("slean-changes-{}", std::process::id()));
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
            let changed = changes::compare(&old.pack().unwrap(), &new.pack().unwrap()).unwrap();
            assert_is_what_differs(&old, &new, &changed, &what);
            match (says, &changed) {
                (All(why), Changed::All(is)) => assert_eq!(is, why, "{what}"),
                (Names(names), Changed::Names(c)) => {
                    let said = c.declared.values().chain(c.entries.values());
                    let said: BTreeSet<&str> = said.map(String::as_str).collect();
                    assert!(names.iter().all(|n| said.contains(n)), "{what}: {said:?}");
                }
                _ => panic!("{what}: {changed:?}"),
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

/// A value changed anywhere in a module's files is told by the names whose constants, code or entries hold it.
#[test]
fn a_changed_value_is_told_wherever_it_is() {
    let dir = std::env::temp_dir().join(format!("slean-changes-value-{}", std::process::id()));
    for module in [false, true] {
        build(&dir, &text(module, MODULE));
        let told = AtomicUsize::new(0);
        each(&[(); 16], |thread, ()| {
            let old = open(&dir);
            let was = old.pack().unwrap();
            let ir = thread % 2 == 1;
            let Some(img) = (if ir { old.ir.as_ref() } else { Some(&old.data) }) else {
                return;
            };
            let places = values(img);
            let mut random = thread as u64 + 1;
            for _ in 0..25 {
                random = random
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1);
                let (part, place, add) = places[(random >> 33) as usize % places.len()];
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
                let Ok(is) = new.pack() else { continue };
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
