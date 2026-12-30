//! spec 043 FR34: what [`changes::steps`] says of two versions of a module is what differs in the files that stock
//! Lean writes of them. The files are read here as graphs of objects, by a reader of their own.

use slean_base::name;
use slean_base::random::Random;
use slean_olean::{Image, ModuleData, Obj, Part, Ptr};
use slean_pack::adapter;
use slean_pack::changes::{self, As, Changed, View};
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
        "Foo.big._closed_0",
    ),
];

/// Of what a module says something else after an edit: of these names among others; of these theorems' proofs alone; or of something that isn't told by a name, in this table.
enum Says {
    Of(&'static [&'static str]),
    Proofs(&'static [&'static str]),
    Otherwise(&'static str),
}
use Says::{Of, Otherwise, Proofs};

/// Edits of [`MODULE`]: the text replaced (at the end for none), and by what.
const EDITS: &[(&str, &str, Says)] = &[
    ("", "-- a comment\n", Of(&[])),
    ("def sum", "-- a comment\ndef sum", Of(&[])),
    ("", "/-! The end. -/\n", Of(&[])),
    (
        "",
        "theorem more : shown + 2 = 8 := by simp\n",
        Of(&["Foo.more"]),
    ),
    (
        "def sum",
        "theorem more : 1 + 1 = 2 := rfl\ndef sum",
        Of(&["Foo.more"]),
    ),
    (
        "def sum : ",
        "/-- Doc. -/ def sum' (n : Nat) : Nat := match n with | 0 => 1 | k + 1 => k\ndef sum : ",
        Of(&["Foo.sum'", "Foo.sum'.match_1", "Foo.sum'._boxed"]),
    ),
    (
        "",
        "@[inline] protected def Point.two : Point := ⟨2, 2⟩\n",
        Of(&["Foo.Point.two"]),
    ),
    (
        "",
        "namespace Bar\ntheorem t : True := trivial\nend Bar\n",
        Of(&["Foo.Bar", "Foo.Bar.t"]),
    ),
    (
        "",
        "namespace Foo.Point\nend Foo.Point\n",
        Of(&["Foo.Foo.Point"]),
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
        Of(&["Foo.more"]),
    ),
    (
        "theorem last : shown + 1 = 7",
        "theorem last : 7 = shown + 1",
        Of(&["Foo.last"]),
    ),
    (
        "theorem last : shown + 1 = 7 := by simp [shown, hidden]",
        "",
        Of(&["Foo.last"]),
    ),
    (
        "theorem last : shown + 1 = 7 := by simp [shown, hidden]",
        "theorem more : shown + 1 = 7 := by simp [shown, hidden]",
        Of(&["Foo.last"]),
    ),
    // another proof: by the same axioms, one that isn't `rfl` any more, by which the theorem is another one for `simp`, and by other axioms; and another statement
    (
        "theorem last : shown + 1 = 7 := by simp [shown, hidden]",
        "theorem last : shown + 1 = 7 := id (by simp [shown, hidden])",
        Proofs(&["Foo.last"]),
    ),
    (
        "protected theorem Point.zero : (⟨0, 0⟩ : Point).x = 0 := rfl",
        "protected theorem Point.zero : (⟨0, 0⟩ : Point).x = 0 := by simp",
        Of(&["Foo.Point.zero"]),
    ),
    (
        "theorem last : shown + 1 = 7 := by simp [shown, hidden]",
        "theorem last : shown + 1 = 7 := by have := Classical.em True; simp [shown, hidden]",
        Of(&["Foo.last"]),
    ),
    (
        "theorem last : shown + 1 = 7 := by simp [shown, hidden]",
        "theorem last : 7 = 7 := rfl",
        Of(&["Foo.last"]),
    ),
    ("a.x + b.x, a.y", "b.x + a.x, a.y", Of(&["Foo.add"])),
    (
        "hidden : Nat := 5",
        "hidden : Nat := 2 + 3",
        Of(&["_private.M.0.Foo.hidden.eq_1"]),
    ),
    (
        "def small : Nat := 1",
        "def small : Nat := 2",
        Of(&["Foo.small"]),
    ),
    ("/-- Add. -/", "/-- Sum. -/", Of(&["Foo.add"])),
    ("/-- Add. -/\n", "", Of(&["Foo.add"])),
    // (each part of the module is elsewhere in memory)
    ("/-- Add. -/", "/-- LONG -/", Of(&["Foo.add"])),
    ("protected theorem", "theorem", Of(&["Foo.Point.zero"])),
    ("def small", "@[reducible] def small", Of(&["Foo.small"])),
    ("def add (", "@[inline] def add (", Of(&["Foo.add"])),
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
        Of(&["Foo.one"]),
    ),
    // an attribute alone, on what's there: each is asked by the declaration's name
    (
        "",
        "attribute [export foo_small] small\n",
        Of(&["Foo.small"]),
    ),
    (
        "",
        "attribute [extern \"foo_small\"] small\n",
        Of(&["Foo.small"]),
    ),
    (
        "",
        "attribute [deprecated shown (since := \"2026-01-01\")] small\n",
        Of(&["Foo.small"]),
    ),
    (
        "",
        "attribute [implemented_by shown] small\n",
        Of(&["Foo.small"]),
    ),
    (
        "",
        "@[match_pattern] abbrev one : Nat := 1\n",
        Of(&["Foo.one"]),
    ),
    ("", "attribute [nospecialize] add\n", Of(&["Foo.add"])),
    (
        "",
        "class Own (α : Type) : Prop where\n  is : True\n",
        Of(&["Foo.Own", "Foo.Own.is", "Foo.Own.mk"]),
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
fn said(files: &Files, view: View) -> BTreeMap<(String, String), Vec<u64>> {
    let mut all: BTreeMap<(String, String), Vec<u64>> = BTreeMap::new();
    let mut part = 0;
    for img in files.images() {
        let mut seen = HashMap::new();
        for p in img.parts() {
            part += 1;
            // (what an `import` in the module system gets is neither the server's part nor the private one)
            let end = p.path().to_string_lossy();
            if view == View::Plain && [".server", ".private"].iter().any(|e| end.ends_with(e)) {
                continue;
            }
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
                let name = || img.name_string(*n).unwrap();
                // (a theorem's data has what it states, the proof, and the names of its block)
                let c = img.obj(*c).unwrap();
                let data = img.obj(c.field(0).unwrap()).unwrap();
                let is_theorem = c.tag() == 2;
                let parts = (0..data.num_objs()).filter(|i| !(is_theorem && *i == 1));
                let parts = parts.map(|i| content(img, data.field(i).unwrap(), &mut seen));
                let mut h = DefaultHasher::new();
                (c.tag(), data.scalars(), parts.collect::<Vec<_>>()).hash(&mut h);
                say("constants", name(), h.finish());
                if is_theorem {
                    let proof = content(img, data.field(1).unwrap(), &mut seen);
                    say("proofs", name(), proof);
                }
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

/// spec 043 FR34: each table that official Lean registers itself is in one of the three lists, and these have no other but Lake's. (Of one that's in none nobody knows how it's read, and
/// then no module above an edit is left as it is, whatever its run asked: so it was on lean-4.33.1 and lean-4.34.1 on Dec 30, 2026, whose Lean calls a table otherwise than 4.36.0's.)
#[test]
fn every_table_of_lean_s_is_in_a_list() {
    let dir = std::env::temp_dir().join(format!("slean-pack-tables-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let text = "import Lean\nopen Lean\nrun_meta for e in ← persistentEnvExtensionsRef.get do IO.println s!\"table {e.name}\"\n";
    std::fs::write(dir.join("M.lean"), text).unwrap();
    let out = std::process::Command::new(sysroot().join("bin").join("lean"))
        .current_dir(&dir)
        .env("LEAN_SYSROOT", sysroot())
        .arg("M.lean")
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    let said = String::from_utf8(out.stdout).unwrap();
    let there: BTreeSet<&str> = said
        .lines()
        .filter_map(|l| l.strip_prefix("table "))
        .collect();
    assert!(there.len() > 100, "{said}");
    let by_name = changes::BY_NAME.iter().map(|(name, ..)| name.text());
    let others = changes::ITS_OWN.iter().chain(changes::UNNOTED);
    let known: BTreeSet<&str> = by_name.chain(others.map(|t| t.text())).collect();
    let unknown: Vec<_> = there.difference(&known).copied().collect();
    let gone = known.difference(&there).copied();
    let gone: Vec<_> = gone.filter(|t| !t.starts_with("Lake.")).collect();
    // (`main` wants none in either. Here these stand in no list, and so no module above an edit is left as it is.)
    let missing = [
        "Lean.Elab.Tactic.Do.Internal.VCGen.frameProcExt",
        "Lean.Meta.Tactic.BVDecide.bvNormalizeSimprocExt",
    ];
    assert_eq!(unknown, missing, "tables of Lean's in no list");
    let later = [
        "Lean.Elab.Tactic.VCGen.frameProcExt",
        "Lean.Linter.CodeQuality.packageCheckExt",
        "Lean.Linter.codeQualityLogExt",
        "Lean.Meta.Grind.homoExt",
        "Lean.Meta.Grind.homoPredExt",
        "Lean.Meta.Grind.homoSourceTypesExt",
    ];
    assert_eq!(gone, later, "in a list, and no table of Lean's");
}

/// Whether the comparison says that the table is read by a name.
fn is_by_name(table: &str) -> bool {
    let mut all = changes::BY_NAME.iter().map(|t| t.0);
    ["constants", "proofs", "extra"].contains(&table) || all.any(|t| t.text() == table)
}

/// Asserts that `changed` is what differs between `old` and `new` for who has that much of them, each by its name. An error stands for something
/// that isn't told by a name; or for a name that isn't one any more, as its hash is another's.
fn assert_is_what_differs(
    [old, new]: [&Files; 2],
    view: View,
    changed: &Result<Changed, String>,
    what: &str,
) {
    let (was, is) = (said(old, view), said(new, view));
    let keys: BTreeSet<_> = was.keys().chain(is.keys()).collect();
    let unnoted: Vec<_> = changes::UNNOTED.iter().map(|t| t.text()).collect();
    let (mut names, mut tables): (BTreeSet<&str>, BTreeSet<&str>) = Default::default();
    let (mut spaces, mut moved, mut others) = (BTreeSet::new(), BTreeSet::new(), Vec::new());
    // (by which code that names it runs otherwise: a constant that's there or gone, a function's name, its code)
    let mut codes = BTreeSet::new();
    let mut proofs = BTreeSet::new();
    for k in keys.into_iter().filter(|k| was.get(*k) != is.get(*k)) {
        let table = k.0.split(' ').next().unwrap();
        if !["constants", "proofs", "extra", ""].contains(&table) {
            tables.insert(table);
        }
        match table {
            _ if table.is_empty() || unnoted.contains(&table) => others.push(k),
            // (whoever is given something of it says so)
            _ if !is_by_name(table) => {}
            _ if k.1.is_empty() => others.push(k),
            _ if table.ends_with("namespacesExt") => _ = spaces.insert(k.1.as_str()),
            "Lean.declRangeExt" => _ = moved.insert(k.1.as_str()),
            // (where its constant says something else, too, that's told)
            "proofs" => {
                let of = (k.0.replace("proofs", "constants"), k.1.clone());
                if was.get(&of) == is.get(&of) {
                    proofs.insert(k.1.as_str());
                }
            }
            _ => {
                let is_there = |all: &BTreeMap<_, _>| all.contains_key(k);
                let is_run = match table {
                    "constants" => is_there(&was) != is_there(&is),
                    table => {
                        let of_code = changes::BY_NAME.iter().filter(|t| t.2 == As::Code);
                        table == "extra" || of_code.map(|t| t.0.text()).any(|t| t == table)
                    }
                };
                names.insert(k.1.as_str());
                if is_run {
                    codes.insert(k.1.as_str());
                }
            }
        }
    }
    let changed = match changed {
        Err(why) => return assert!(!(others.is_empty() && tables.is_empty()), "{what}: {why}"),
        Ok(changed) => changed,
    };
    assert!(others.is_empty(), "{what}: {others:?}");
    let set = |names: &changes::Names| -> BTreeSet<String> { names.values().cloned().collect() };
    let own = |names: &BTreeSet<&str>| -> BTreeSet<String> {
        names.iter().map(|n| n.to_string()).collect()
    };
    let ends = changed.names.values().filter_map(|n| {
        let end = n.rsplit('.').next().unwrap();
        let word = !end.bytes().all(|b| b.is_ascii_digit());
        word.then(|| slean_base::hash::string_hash(end.as_bytes()))
    });
    assert_eq!(set(&changed.names), own(&names), "{what}");
    let its = |(hash, name): (&u64, &String)| changed.codes.contains(hash).then(|| name.clone());
    assert_eq!(
        changed
            .names
            .iter()
            .filter_map(its)
            .collect::<BTreeSet<_>>(),
        own(&codes),
        "{what}"
    );
    assert!(
        changed
            .codes
            .iter()
            .all(|hash| changed.names.contains_key(hash)),
        "{what}"
    );
    assert_eq!(set(&changed.proofs), own(&proofs), "{what}");
    assert_eq!(set(&changed.spaces), own(&spaces), "{what}");
    assert_eq!(set(&changed.moved), own(&moved), "{what}");
    assert_eq!(set(&changed.tables), own(&tables), "{what}");
    assert_eq!(changed.ends, ends.collect(), "{what}");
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

/// spec 043 FR34: an edit is told by the names of which the module says something else then, and one that changes more than that is no such one, in
/// files of the module system and without.
#[test]
fn an_edit_is_told_by_the_names_that_it_changes() {
    let dir = std::env::temp_dir().join(format!("slean-changes-{}", std::process::id()));
    let compare = |old: &Files, new: &Files, what: &str| {
        let packs = [old, new].map(|files| files.pack(&dir).unwrap());
        let steps = changes::steps(&packs[0], &packs[1]).unwrap();
        for (view, step) in View::EACH.into_iter().zip(&steps) {
            assert_is_what_differs([old, new], view, step, &format!("{view:?}, {what}"));
        }
        let [_, all] = steps;
        assert_eq!(changes::compare(&packs[0], &packs[1]).unwrap(), all);
        all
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
                (Otherwise(is), Err(why)) => {
                    assert!(
                        why.split(':').next().unwrap().ends_with(is),
                        "{what}: {why}"
                    );
                }
                (Proofs(names), Ok(changed)) => {
                    let its: Vec<&str> = changed.proofs.values().map(String::as_str).collect();
                    assert_eq!((its, changed.names.len()), (names.to_vec(), 0), "{what}");
                }
                (Of(names), Ok(changed)) => {
                    let its = changed.names.values().chain(changed.spaces.values());
                    let its: BTreeSet<&str> = its.map(String::as_str).collect();
                    let has = |n: &&str| its.iter().any(|is| is.ends_with(*n));
                    assert!(names.iter().all(has), "{what}: {its:?}");
                }
                (_, step) => panic!("{what}: {step:?}"),
            }
        });
        // what's below another declaration, or above it
        let more = "theorem more : 1 + 1 = 2 := rfl\n";
        each(MOVED, |i, (its, name)| {
            let build =
                |k: &str, body: &str| build(&dir.join(format!("{k}{i}")), &text(module, body));
            let old = build("old", its);
            let what = format!("module {module}: {its}");
            let below = compare(&old, &build("below", &format!("{more}{its}")), &what).unwrap();
            let mut told = below.names.values().chain(below.proofs.values());
            let has = told.any(|n| n.ends_with(name));
            assert!(has, "{what}, {name}: {below:?}");
            let above = compare(&old, &build("above", &format!("{its}{more}")), &what).unwrap();
            for names in [&above.names, &above.moved] {
                assert!(names.values().eq(["Foo.more"]), "{above:?}");
            }
        });
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR50: what stands in Lake's traces for one of a module's official files is another number exactly if that file says something else, or one of those that
/// everybody sees who sees it: by the files of official Lean, each edit's beside those before it. So an edit within a proof leaves what everybody sees as it was.
#[test]
fn what_stands_for_a_file_changes_with_what_it_says() {
    use slean_base::part::Part;
    let dir = std::env::temp_dir().join(format!("slean-sums-{}", std::process::id()));
    // What each file says, together with those that whoever sees it sees, by a reader of its own.
    let says = |files: &Files| -> Vec<(Part, u64)> {
        let mut own = Vec::new();
        for img in files.images() {
            let mut seen = HashMap::new();
            for part in img.parts() {
                let which = Part::split(part.path().to_str().unwrap()).unwrap().1;
                own.push((which, content(img, part.root(), &mut seen)));
            }
        }
        let shown = [
            Part::Olean,
            Part::IrSig,
            Part::Ir,
            Part::Server,
            Part::Private,
        ];
        let mut all = DefaultHasher::new();
        let mut said = Vec::new();
        for which in shown {
            if let Some((_, h)) = own.iter().find(|(part, _)| *part == which) {
                h.hash(&mut all);
                said.push((which, all.finish()));
            }
        }
        said
    };
    let sums = |files: &Files| adapter::part_hashes(&files.pack(&dir).unwrap()).unwrap();
    for module in [true, false] {
        let its =
            |i: usize, body: &str| build(&dir.join(format!("{module}-{i}")), &text(module, body));
        let old = its(EDITS.len(), MODULE);
        let (was, summed) = (says(&old), sums(&old));
        assert_eq!(was.len(), if module { 5 } else { 1 });
        let left = std::sync::Mutex::new(BTreeMap::<String, usize>::new());
        each(EDITS, |i, (from, to, _)| {
            let new = match from.is_empty() {
                true => format!("{MODULE}{to}"),
                false => MODULE.replacen(from, to, 1),
            };
            let new = its(i, &new);
            let (is, sums) = (says(&new), sums(&new));
            for (((part, was), (_, is)), (which, sum)) in was.iter().zip(&is).zip(&sums) {
                assert_eq!(part, which);
                let (_, before) = summed.iter().find(|(p, _)| p == part).unwrap();
                assert_eq!(was == is, before == sum, "{from:?} -> {to:?}: {part:?}");
                if was == is {
                    *left.lock().unwrap().entry(format!("{part:?}")).or_default() += 1;
                }
            }
            assert_eq!(sums.len(), summed.len());
        });
        // (comments and edits within a proof; one outside of the module system says all of it to everybody)
        let left = left.into_inner().unwrap();
        assert!(left["Olean"] >= if module { 8 } else { 1 }, "{left:?}");
    }
    let _ = std::fs::remove_dir_all(dir);
}

/// spec 043 FR34: another entry in a table that's in none of the lists of Lean's own, so a program's, is told by the table alone: whoever is given something of it
/// says so.
#[test]
fn an_entry_of_a_program_s_table_is_told_by_the_table() {
    let dir = std::env::temp_dir().join(format!("slean-programs-{}", std::process::id()));
    let of = |name: &str, more: &str| {
        let its = "({ protectedExt with name := `mine } : TagDeclarationExtension)";
        let puts = "persistentEnvExtensionsRef.modify fun all => all.push";
        let puts = format!("unsafe def put : IO Unit := {puts} (unsafeCast {its})");
        let text = format!("import Lean\nopen Lean\n{puts}\nrun_cmd (unsafe put : IO Unit)\n");
        build(&dir.join(name), &(text + more))
    };
    let none = of("none", "theorem X.a : True := trivial\n");
    let one = of(
        "one",
        "theorem X.a : True := trivial\nprotected theorem X.b : True := trivial\n",
    );
    let other = of("other", "protected theorem X.a : True := trivial\n");
    for (old, new, names) in [
        (&none, &one, &["X.b"]),
        (&one, &none, &["X.b"]),
        (&none, &other, &["X.a"]),
    ] {
        let packs = [old, new].map(|files| files.pack(&dir).unwrap());
        let changed = changes::compare(&packs[0], &packs[1]).unwrap();
        assert_is_what_differs([old, new], View::All, &changed, &format!("{names:?}"));
        let changed = changed.unwrap();
        assert!(changed.tables.values().any(|t| t == "mine"), "{changed:?}");
        assert!(changed.names.values().eq(names), "{changed:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 043 FR34 (proofs/ChangedNames.lean: `Asks.closed`): whoever asks a package's pack is told of each function that a module of it has the code of,
/// helpers of the compiler's among them, in files of the module system and without.
#[test]
fn a_package_s_functions_are_known_as_its_own() {
    use slean_pack::index::{Index, IrIndex};
    let dir = std::env::temp_dir().join(format!("slean-theirs-{}", std::process::id()));
    for module in [false, true] {
        let its = build(&dir, &text(module, MODULE)).pack(&dir).unwrap();
        let package = Pack::of_bytes(slean_pack::merge::package(&[&its]).unwrap()).unwrap();
        let constants = Index::of(&package).unwrap();
        let functions = IrIndex::of(&package).unwrap();
        let beside = changes::functions_beside(&package).unwrap();
        let calls = slean_pack::calls::calls_in(&its).unwrap();
        let with_code: BTreeSet<u64> = calls.into_iter().map(|(_, by)| by).collect();
        let is_constant = |f: &u64| constants.has(*f).unwrap();
        let is_function = |f: &u64| functions.has(*f).unwrap();
        let is_its = |f: &u64| is_constant(f) || is_function(f) || beside.contains(f);
        assert!(with_code.iter().all(is_its), "module {module}");
        assert!(with_code.iter().any(is_constant) && !with_code.iter().all(is_constant));
        assert_eq!(beside.is_empty(), module);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 043 FR34 (proofs/ChangedNames.lean: `Asks.names_all`): which functions a package's code names, asked of them alone, is what the calls of all its
/// functions say.
#[test]
fn what_a_package_s_code_names_is_known_of_any_function() {
    use slean_pack::calls::{calls_in, named_in};
    let dir = std::env::temp_dir().join(format!("slean-named-{}", std::process::id()));
    let mut random = Random::new(5);
    for module in [false, true] {
        let its = build(&dir, &text(module, MODULE)).pack(&dir).unwrap();
        let package = Pack::of_bytes(slean_pack::merge::package(&[&its]).unwrap()).unwrap();
        let calls = calls_in(&its).unwrap();
        let named: BTreeSet<u64> = calls.iter().map(|(named, _)| *named).collect();
        let by: BTreeSet<u64> = calls.iter().map(|(_, by)| *by).collect();
        // (what stands beside a function is no name of its code's, and a function's own name is one)
        let in_code = named_in(&package, &named).unwrap();
        assert!(in_code.is_subset(&named) && in_code.len() > 20, "{module}");
        let beside = |f: &u64| {
            let mut its = calls.iter().filter(|(named, _)| named == f);
            its.all(|(f, by)| {
                slean_base::names::hash(*by, slean_base::names::Part::Str("_boxed")) == *f
            })
        };
        assert!(named.difference(&in_code).all(beside), "{module}");
        assert!(
            named_in(&package, &by).unwrap().is_superset(&by),
            "{module}"
        );
        for _ in 0..20 {
            let some: BTreeSet<u64> = (named.iter().copied())
                .chain([random.bits()])
                .filter(|_| random.chance(1, 5))
                .collect();
            let expected: BTreeSet<u64> = some.intersection(&in_code).copied().collect();
            assert_eq!(named_in(&package, &some).unwrap(), expected, "{module}");
        }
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

/// spec 043 FR34: a value changed anywhere in a module's files is told of, by the name whose it is or as one that no name tells.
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
            for _ in 0..40 {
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
                let Ok(steps) = changes::steps(&was, &is) else {
                    continue;
                };
                if is.content_id == was.content_id {
                    continue;
                }
                let what = format!("module {module}, IR {ir}, part {part}, {place}");
                for (view, step) in View::EACH.into_iter().zip(&steps) {
                    assert_is_what_differs([&old, &new], view, step, &format!("{view:?}, {what}"));
                }
                told.fetch_add(1, Ordering::Relaxed);
            }
        });
        let told = told.into_inner();
        assert!(told > 100, "module {module}: {told}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
