//! spec 017 FR83: a constant's terms, made when somebody first reads them: its type, its value and a recursor's rules. How a process makes
//! them is settled once in it, so each test starts the ignored test that it's about in a process of its own.

use crate::env_pack_read::{core_pack_of, difference, fp, own_pack, read_in, read_or_not};
use lean_obj::graph::{Node, Walk, node};
use lean_obj::{LArray, LString, Obj, Value as _};
use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoView, ConstantValApi as _, DefinitionValApi as _, OpaqueValApi as _,
    QuotValApi, RecursorRuleApi as _, RecursorValApi as _, TheoremValApi as _,
};
use lean_types::lean::environment::ModuleDataApi as _;
use lean_types::prelude::*;
use slean_kernel_lean::nbe_bridge::read_both_ways;
use std::path::{Path, PathBuf};

/// Terms with text and numbers in them, binders of all kinds, `let`s, projections, metadata and levels of each form.
const MODULES: [(&str, &str); 4] = [
    ("Init.Prelude", "Init/Prelude"),
    ("Init.Core", "Init/Core"),
    ("Init.Data.Nat.Lemmas", "Init/Data/Nat/Lemmas"),
    ("Init.Data.BitVec.Lemmas", "Init/Data/BitVec/Lemmas"),
];

/// A directory with [`MODULES`], for the test `name`: a library's file of them all, or each one's own.
struct Packed(PathBuf);

impl Packed {
    fn new(name: &str) -> Option<Packed> {
        let dir = Packed::empty(name);
        core_pack_of(&dir.0, &MODULES)?;
        Some(dir)
    }

    /// The same modules in a file of each one's own, as a build has them.
    fn own(name: &str) -> Option<Packed> {
        let dir = Packed::empty(name);
        MODULES
            .iter()
            .all(|(m, rel)| own_pack(&dir.0, m, rel).is_some())
            .then_some(dir)
    }

    fn empty(name: &str) -> Packed {
        let dir = std::env::temp_dir().join(format!("slean-late-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        Packed(dir)
    }

    /// The files of the directory `dir` that have the modules.
    fn files(dir: &Path) -> Vec<PathBuf> {
        let core = dir.join(slean_pack::install::CORE);
        let own = MODULES.map(|(_, rel)| dir.join(format!("{rel}.slean")));
        std::iter::once(core)
            .chain(own)
            .filter(|f| f.is_file())
            .collect()
    }

    /// Runs the ignored test `child` of this file in a process of its own that has the pack in its directory, with
    /// `SLEAN_DEBUG=debug`, `first` having been done by the shell: its exit code, and what it said.
    fn run(&self, child: &str, debug: &str, first: &str) -> (Option<i32>, String) {
        let program = std::env::current_exe().expect("the test binary");
        let out = std::process::Command::new("sh")
            .args(["-c", &format!("{first} exec \"$0\" \"$@\"")])
            .arg(program)
            .arg(format!("env_late_terms::{child}"))
            .args(["--exact", "--ignored", "--nocapture", "--test-threads=1"])
            .current_dir(&self.0)
            .env("SLEAN_DEBUG", debug)
            .env("SLEAN_LOG", "env-loader")
            .output()
            .expect("the child test ran");
        let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
        (out.status.code(), said.into_owned())
    }
}

impl Drop for Packed {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The constants of the pack in the process's directory, module by module. (Of a test's program nobody says otherwise that it's
/// slean's own.)
fn constants() -> Vec<ConstantInfo> {
    if !Path::new("a program of the user's").exists() {
        slean_os::late::in_sleans_own_program();
    }
    // (as if the system gave such ones, as those of other machines do)
    #[cfg(target_os = "linux")]
    if let Some(pages) = std::env::var("PAGES_OF").ok().and_then(|n| n.parse().ok()) {
        slean_pages::with_pages_of(pages);
    }
    let mut all = Vec::new();
    for (m, _) in MODULES {
        for part in read_in(Path::new("."), m, false, usize::MAX).iter() {
            all.extend(part.fst().constants().iter().cloned());
        }
    }
    all
}

/// Those of stock Lean's own files, in the same order.
fn in_leans_files() -> Vec<ConstantInfo> {
    let lib = slean_test_env::stock_lean().unwrap().join("lib/lean");
    let mut all = Vec::new();
    for (_, rel) in MODULES {
        let ends = ["olean", "olean.server", "olean.private"];
        let files = ends.map(|end| lib.join(format!("{rel}.{end}")));
        let files = files.iter().filter(|f| f.is_file()).map(|f| fp(f));
        let files = LArray::from_vec(files.collect());
        let parts = slean_lean::env::module_data::read_module_data_parts(&files).unwrap();
        for part in parts.iter() {
            all.extend(part.fst().constants().iter().cloned());
        }
    }
    all
}

/// The terms of `c`: its type, then its value or the right sides of its rules.
fn terms(c: &ConstantInfo) -> Vec<&Obj> {
    use ConstantInfoView as V;
    let (c, others) = match c.view() {
        V::AxiomInfo { val } => (val.to_constant_val(), vec![]),
        V::QuotInfo { val } => (val.to_constant_val(), vec![]),
        V::InductInfo { val } => (val.to_constant_val(), vec![]),
        V::CtorInfo { val } => (val.to_constant_val(), vec![]),
        V::DefnInfo { val } => (val.to_constant_val(), vec![val.value().as_obj()]),
        V::ThmInfo { val } => (val.to_constant_val(), vec![val.value().as_obj()]),
        V::OpaqueInfo { val } => (val.to_constant_val(), vec![val.value().as_obj()]),
        V::RecInfo { val } => {
            let rules = val.rules().iter().map(|r| r.rhs().as_obj());
            (val.to_constant_val(), rules.collect())
        }
    };
    let ty = std::iter::once(c.r#type().as_obj());
    ty.chain(others).collect()
}

/// Whether each term of `c`, or any of them, was left for later. (No look at it: a copy of one would be one, as it counts who has the
/// object.)
fn all_late(c: &ConstantInfo) -> bool {
    terms(c).iter().all(|t| slean_os::late::is_late(t.addr()))
}
fn any_late(c: &ConstantInfo) -> bool {
    terms(c).iter().any(|t| slean_os::late::is_late(t.addr()))
}

/// `f` with a stack for the deepest of terms.
fn with_stack<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    slean_base::sync::scope(|s| {
        let b = slean_base::thread::Builder::new().stack_size(1 << 30);
        b.spawn_scoped(s, f).unwrap().join().unwrap()
    })
}

/// Every constant of four of Lean's modules, its terms made at the first look at them, is the one in stock Lean's own file: each object of
/// it, with every word that it says of itself. So it is where the pages are made many at a time, and where none is left for later: as the
/// process's addresses are limited, or the size of its files.
#[test]
fn a_term_made_at_the_first_look_is_leans() {
    let (Some(packed), Some(own)) = (Packed::new("same"), Packed::own("same-own")) else {
        return;
    };
    let limited = "made at the import: the system or a limit of the user's (ulimit -v, ulimit -f)";
    let nobody = "made at the import: nobody may answer for a read";
    // (pages as the systems of other machines give them)
    let larger = ["16384", "65536"].map(|n| format!("export PAGES_OF={n};"));
    let late = "made when they're read";
    for (packed, first) in [
        (&own, ""),
        (&own, &larger[0]),
        (&packed, &larger[0]),
        (&packed, &larger[1]),
    ] {
        for debug in ["", "terms-together"] {
            let (code, said) = packed.run("child_compares", debug, first);
            let what = format!("{:?} {debug} {first} {code:?}: {said}", packed.0);
            let all_late = said.contains("all late: true, none late: false");
            assert!(code == Some(0) && said.contains(late) && all_late, "{what}");
        }
    }
    for (debug, first, how, all_late) in [
        ("", "", late, true),
        ("terms-together", "", late, true),
        (
            "terms-now",
            "",
            "made at the import: SLEAN_DEBUG=terms-now",
            false,
        ),
        // (the system gives memory at other addresses then)
        ("", "ulimit -s unlimited;", late, true),
        // (whoever starts a program can have the signal blocked in it, or ignored)
        (
            "",
            "exec env --block-signal=SEGV \"$0\" \"$@\";",
            nobody,
            false,
        ),
        (
            "",
            "exec env --ignore-signal=SEGV \"$0\" \"$@\";",
            nobody,
            false,
        ),
        ("", "ulimit -v 40000000;", limited, false),
        ("", "ulimit -f 2000;", limited, false),
    ] {
        let (code, said) = packed.run("child_compares", debug, first);
        let what = format!("{debug} {first} {code:?}: {said}");
        assert!(code == Some(0) && said.contains(how), "{what}");
        assert!(
            said.contains(&format!("all late: {all_late}, none late: {}", !all_late)),
            "{what}"
        );
    }
}

#[test]
#[ignore = "a_term_made_at_the_first_look_is_leans starts it"]
fn child_compares() {
    with_stack(|| {
        let (ours, theirs) = (constants(), in_leans_files());
        assert_eq!(ours.len(), theirs.len());
        assert!(ours.len() > 1000, "{} constants", ours.len());
        let (all, any) = (ours.iter().all(all_late), ours.iter().any(any_late));
        assert_eq!(slean_pages::made(), 0, "nobody has looked");
        let mut same = std::collections::HashSet::new();
        for (i, (ours, theirs)) in ours.iter().zip(&theirs).enumerate() {
            let differs = difference(ours.as_obj(), theirs.as_obj(), &mut same);
            assert_eq!(differs, None, "constant {i}");
        }
        println!(
            "all late: {all}, none late: {}, {} objects",
            !any,
            same.len()
        );
    });
}

/// spec 017 FR83: a process that builds one module after the other makes what everybody sees of a module's own file with its constants, and leaves theorems' proofs and what's private
/// until somebody reads it. Each is stock Lean's. (Lean's library, one file for all of its modules, stays late there, too.)
#[test]
fn what_everybody_sees_is_made_at_the_import_where_modules_are_built() {
    let (Some(own), Some(packed)) = (Packed::own("built"), Packed::new("built-library")) else {
        return;
    };
    let (code, said) = own.run("child_builds_modules", "", "");
    assert!(
        code == Some(0) && said.contains("proofs, and what importers don't see,"),
        "{said}"
    );
    let (code, said) = packed.run("child_builds_modules", "", "");
    assert!(
        code == Some(0) && said.contains("types and values of"),
        "{said}"
    );
}

#[test]
#[ignore = "what_everybody_sees_is_made_at_the_import_where_modules_are_built starts it"]
fn child_builds_modules() {
    with_stack(|| {
        slean_os::late::in_sleans_own_program();
        slean_rt::session::enable();
        let is_library = Path::new(slean_pack::install::CORE).is_file();
        let is_late = |t: &Obj| slean_os::late::is_late(t.addr());
        let (mut all, mut proofs, mut there) = (Vec::new(), [0; 2], 0);
        for (m, _) in MODULES {
            for (i, part) in read_in(Path::new("."), m, false, usize::MAX)
                .iter()
                .enumerate()
            {
                for c in part.fst().constants().iter() {
                    let (terms, is_theorem) = (
                        terms(c),
                        matches!(c.view(), ConstantInfoView::ThmInfo { .. }),
                    );
                    if is_library {
                        assert!(all_late(c));
                    } else if is_theorem {
                        // (`trivial` and the like may stand in a statement, too)
                        proofs[usize::from(is_late(terms[1]))] += 1;
                    } else if i == 0 {
                        assert!(!any_late(c), "what everybody sees");
                        there += terms.len();
                    }
                    all.push(c.clone());
                }
            }
        }
        let [made, late] = proofs;
        assert!(
            is_library || late > 1000 && there > 1000 && made < late / 10,
            "{proofs:?} proofs, {there} others"
        );
        let (theirs, mut same) = (in_leans_files(), std::collections::HashSet::new());
        assert_eq!(all.len(), theirs.len());
        for (i, (ours, theirs)) in all.iter().zip(&theirs).enumerate() {
            let differs = difference(ours.as_obj(), theirs.as_obj(), &mut same);
            assert_eq!(differs, None, "constant {i}");
        }
    });
}

/// spec 017 FR54, FR83: a constant of each kind, whose terms have a term of every kind in them, which stock Lean wrote, is what stock Lean's
/// file has: each object, with every word of its own. It's so where they're made at the first look, a page at a time and many, and where
/// they're made at the import. And so are the entries of its extensions, with every kind of object in them. (`past`: names with numbers past 64
/// bits in them, which leave nothing of a pack for later.)
#[test]
fn every_kind_of_term_is_leans() {
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    for past in [false, true] {
        let name = if past { "past" } else { "kinds" };
        let dir = std::env::temp_dir().join(format!("slean-late-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let packed = Packed(dir);
        // (by another name than the module's: its own file would be read, and not the pack)
        let olean = packed.0.join("stock.olean");
        let out = std::process::Command::new(stock.join("bin/lean"))
            .args(["--run", "env_late_terms.lean"])
            .arg(&olean)
            .arg(if past { "yes" } else { "no" })
            .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/unit"))
            .env("LEAN_SYSROOT", &stock)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let image = slean_olean::image::Image::open_module(&olean).unwrap();
        let module: slean_base::names::Name = slean_base::names::printed("Odd").collect();
        let pack = slean_pack::adapter::module_pack(&module, &image, None, Vec::new()).unwrap();
        let pack = slean_pack::raw::Pack::of_bytes(pack).unwrap();
        has_every_kind(&pack, past);
        let bytes = slean_pack::merge::package(&[&pack]).unwrap();
        std::fs::write(packed.0.join(slean_pack::install::CORE), bytes).unwrap();
        for (debug, late) in [("", !past), ("terms-together", !past), ("terms-now", false)] {
            let (code, said) = packed.run("child_compares_every_kind", debug, "");
            let how = format!("late: {late}");
            assert!(
                code == Some(0) && said.contains(&how),
                "{name} {debug}: {said}"
            );
        }
    }
}

/// A pack made for [`every_kind_of_term_is_leans`] has each kind of row that there is, so that none is left out unseen.
fn has_every_kind(pack: &slean_pack::raw::Pack, past: bool) {
    use slean_term::{ExprView as E, LevelView as L, NameNumber, NameView as N, NatValue};
    let t = slean_pack::terms::TermTables::of(pack).unwrap();
    let mut seen = std::collections::BTreeSet::new();
    let mut lists = std::collections::BTreeSet::new();
    for id in 0..t.n_exprs {
        seen.insert(match t.expr(id).unwrap() {
            E::BVar(_) => "bvar",
            E::FVar(_) => "fvar",
            E::MVar(_) => "mvar",
            E::Sort(_) => "sort",
            E::Const(_, ls) => {
                lists.insert(t.levels(ls.0).unwrap().len());
                "const"
            }
            E::App(..) => "app",
            E::Lam(_, _, _, b) => ["lam 0", "lam 1", "lam 2", "lam 3"][b as usize],
            E::Pi(_, _, _, b) => ["pi 0", "pi 1", "pi 2", "pi 3"][b as usize],
            E::Let(_, _, _, _, nondep) => ["let", "have"][usize::from(nondep)],
            E::Nat(NatValue::Small(n)) if n >> 63 == 0 => "a number",
            E::Nat(NatValue::Small(_)) => "a number from 2^63 on",
            E::Nat(NatValue::Big(_)) => "a number from 2^64 on",
            E::Str(_) => "a text",
            E::MData(..) => "mdata",
            E::Proj(..) => "proj",
        });
    }
    for id in 0..t.n_levels {
        seen.insert(match t.level(id).unwrap() {
            L::Zero => "level zero",
            L::Succ(_) => "level succ",
            L::Max(..) => "level max",
            L::IMax(..) => "level imax",
            L::Param(_) => "level param",
            L::MVar(_) => "level mvar",
        });
    }
    for id in 0..t.n_names {
        seen.insert(match t.name(id).unwrap() {
            N::Anonymous => "no name",
            N::Str(..) => "a name's text",
            N::Num(_, NameNumber::Small(n)) if n >> 63 == 0 => "a name's number",
            N::Num(_, NameNumber::Small(_)) => "a name's number from 2^63 on",
            N::Num(_, NameNumber::Big(_)) => "a name's number from 2^64 on",
        });
    }
    let mut all = std::collections::BTreeSet::from([
        "bvar",
        "fvar",
        "mvar",
        "sort",
        "const",
        "app",
        "lam 0",
        "lam 1",
        "lam 2",
        "lam 3",
        "pi 0",
        "pi 1",
        "pi 2",
        "pi 3",
        "let",
        "have",
        "a number",
        "a number from 2^63 on",
        "a number from 2^64 on",
        "a text",
        "mdata",
        "proj",
        "level zero",
        "level succ",
        "level max",
        "level imax",
        "level param",
        "level mvar",
        "no name",
        "a name's text",
        "a name's number",
        "a name's number from 2^63 on",
    ]);
    if past {
        all.insert("a name's number from 2^64 on");
    }
    assert_eq!(seen, all);
    // (a cell with others before it and after it, too)
    assert!((0..=3).all(|n| lists.contains(&n)), "{lists:?}");
}

#[test]
#[ignore = "every_kind_of_term_is_leans starts it"]
fn child_compares_every_kind() {
    with_stack(|| {
        slean_os::late::in_sleans_own_program();
        let ours = read_in(Path::new("."), "Odd", false, usize::MAX);
        let files = LArray::from_vec(vec![fp(Path::new("stock.olean"))]);
        let theirs = slean_lean::env::module_data::read_module_data_parts(&files).unwrap();
        let [ours, theirs] = [&ours, &theirs].map(|parts| parts.get(0).unwrap().fst().clone());
        let entries = [&ours, &theirs].map(|m| m.entries().clone());
        assert_eq!(entries[0].len(), 17);
        for (ours, theirs) in entries[0].iter().zip(entries[1].iter()) {
            let mut same = std::collections::HashSet::new();
            let differs = difference(ours.as_obj(), theirs.as_obj(), &mut same);
            assert_eq!(differs, None, "{}", ours.fst());
        }
        let [ours, theirs] = [ours, theirs].map(|m| m.constants().clone());
        // (a constant's kind is its constructor)
        let kinds: Vec<_> = ours.iter().map(|c| c.as_obj().tag()).collect();
        assert_eq!(kinds, (0..8).map(Some).collect::<Vec<_>>());
        let (all, any) = (ours.iter().all(all_late), ours.iter().any(any_late));
        assert_eq!(all, any);
        println!("late: {all}");
        // (as the kernel reads them: first by their rows, where nobody has read them yet)
        let each: Vec<ConstantInfo> = ours.iter().cloned().collect();
        let [by_rows, by_objects] = read_both_ways(&each, || assert_eq!(slean_pages::made(), 0));
        assert_eq!(by_rows, by_objects);
        assert_eq!(ours.len(), theirs.len());
        for (ours, theirs) in ours.iter().zip(theirs.iter()) {
            // (each by itself: what two of them share is looked at in both)
            let mut same = std::collections::HashSet::new();
            assert_eq!(difference(ours.as_obj(), theirs.as_obj(), &mut same), None);
            assert!(same.len() > 500, "{} objects", same.len());
        }
    });
}

/// spec 017 FR72: where a process has native code, which reads objects without telling anybody, what the extensions of a module have is there for it from the import on and made at the first look: the names
/// that the module has, and each extension's entries, as stock Lean's own file has them, each object with every word of its own. slean's own code asks the file for one entry of them and makes none, and gets the one
/// that the array has. So it is in a library's file and in a module's own, and where the process's addresses are limited, so that all is made at once.
#[test]
fn what_extensions_have_is_leans_where_native_code_runs() {
    let (Some(packed), Some(own)) = (Packed::new("native"), Packed::own("native-own")) else {
        return;
    };
    for (packed, first, late) in [
        (&packed, "", true),
        (&own, "", true),
        (&packed, "ulimit -v 40000000;", false),
    ] {
        let (code, said) = packed.run("child_reads_what_extensions_have", "", first);
        let is_late = said.contains(&format!("late: {late}"));
        assert!(code == Some(0) && is_late, "{:?} {first}: {said}", packed.0);
    }
}

#[test]
#[ignore = "what_extensions_have_is_leans_where_native_code_runs starts it"]
fn child_reads_what_extensions_have() {
    use slean_lean::env::pack_read::{deferred_entry, entries_len, has_name, is_deferred_marker};
    with_stack(|| {
        slean_os::late::in_sleans_own_program();
        slean_base::natives::note_foreign_code();
        let is_late = |o: &Obj| slean_os::late::is_late(o.addr());
        let lib = slean_test_env::stock_lean().unwrap().join("lib/lean");
        let (mut arrays, mut late, mut alone) = (0, 0, 0);
        let mut same = std::collections::HashSet::new();
        for (m, rel) in MODULES {
            let ours = read_in(Path::new("."), m, false, usize::MAX);
            let files = ["olean", "olean.server", "olean.private"]
                .map(|end| lib.join(format!("{rel}.{end}")));
            let files = files.iter().filter(|f| f.is_file()).map(|f| fp(f));
            let files = LArray::from_vec(files.collect());
            let theirs = slean_lean::env::module_data::read_module_data_parts(&files).unwrap();
            assert_eq!(ours.len(), theirs.len());
            for (ours, theirs) in ours.iter().zip(theirs.iter()) {
                let (ours, theirs) = (ours.fst(), theirs.fst());
                // (one after the other as an import does: an element that nobody has read is no object yet)
                let places = |its: &Obj| LArray::<Obj>::cast_ref(its).len();
                assert_eq!(ours.entries().len(), theirs.entries().len());
                for (ours, theirs) in ours.entries().iter().zip(theirs.entries().iter()) {
                    let (its, leans) = (ours.snd(), theirs.snd());
                    // SAFETY: (`snd` borrows: nobody reads the array for that)
                    let array = its.as_obj();
                    arrays += usize::from(!leans.is_empty());
                    if is_late(array) {
                        late += 1;
                        let made = slean_pages::made();
                        assert!(!is_deferred_marker(its), "it's there for whoever reads it");
                        assert_eq!(entries_len(its), leans.len());
                        // (the first one that has a name, asked for by it)
                        let names = leans.iter().filter(|e| {
                            e.ctor().is_some_and(|c| {
                                c.num_objs() > 1
                                    && c.field(0).ctor().is_some_and(|n| n.scalar_size() == 8)
                            })
                        });
                        for leans in names.take(3) {
                            let name = lean_types::init::prelude::Name::cast_ref(
                                leans.ctor().expect("a pair").field(0),
                            );
                            if let Some(Some(one)) = deferred_entry(its, name) {
                                assert!(is_late(&one) && has_name(its, name));
                                alone += 1;
                                let found = || {
                                    LArray::<Obj>::cast_ref(array)
                                        .iter()
                                        .any(|e| e.ptr_eq(&one))
                                };
                                assert_eq!(
                                    slean_pages::made(),
                                    made,
                                    "one entry of {}",
                                    ours.fst()
                                );
                                assert!(found(), "one entry of {}", ours.fst());
                                break;
                            }
                        }
                    }
                    let differs = difference(array, leans.as_obj(), &mut same);
                    assert_eq!(differs, None, "{m}, {}", ours.fst());
                    assert_eq!(places(array), leans.len());
                }
                let names = [ours.const_names(), theirs.const_names()]
                    .map(|its| its.as_obj().clone_unread());
                assert_eq!(difference(&names[0], &names[1], &mut same), None, "{m}");
            }
        }
        println!(
            "late: {}, {late} of {arrays} arrays, {alone} entries alone",
            late > 0
        );
        assert!(
            late == 0 || late + 20 > arrays && alone > 20,
            "{late}, {arrays}, {alone}"
        );
    });
}

/// spec 014 FR95: the kernel reads the terms of a constant that nobody has read yet by the rows of its file, a library's or a module's own: they come back from its store as stock
/// Lean's, and no page is made for them. (Every kind of term: [`every_kind_of_term_is_leans`].)
#[test]
fn the_kernel_reads_by_rows_what_leans_file_has() {
    for packed in [Packed::new("kernel"), Packed::own("kernel-own")] {
        let (code, said) = packed.unwrap().run("child_reads_for_the_kernel", "", "");
        assert_eq!(code, Some(0), "{said}");
    }
}

#[test]
#[ignore = "started by the_kernel_reads_by_rows_what_leans_file_has, in a process of its own"]
fn child_reads_for_the_kernel() {
    with_stack(|| {
        let (ours, theirs) = (constants(), in_leans_files());
        assert_eq!(ours.len(), theirs.len());
        let mut back = Vec::new();
        slean_kernel_lean::nbe_bridge::there_and_back(ours.iter(), |_, _, c| {
            back.push(c.expect("terms that a store holds").1);
        });
        assert_eq!(slean_pages::made(), 0);
        let mut same = std::collections::HashSet::new();
        for (i, (back, theirs)) in back.iter().zip(&theirs).enumerate() {
            // (by what it says: the object of a large number has another size in a file than one that the process makes)
            let back = back.as_ref().expect("a constant of Lean's");
            assert!(crate::kernel_codec::same(back, theirs, &mut same), "{i}");
        }
    });
}

/// Whether a constant's type is a constant of some name, as an import asks of each parser, macro and elaborator: what stock Lean's own file says, for each constant of four of Lean's modules and
/// every name that one of them has for its type. It's asked of the row that the type is made of, and no page is made for it.
#[test]
fn what_a_type_is_is_asked_of_its_row() {
    for packed in [Packed::new("asks"), Packed::own("asks-own")] {
        let (code, said) = packed.unwrap().run("child_asks_types", "", "");
        assert_eq!(code, Some(0), "{said}");
    }
}

#[test]
#[ignore = "started by what_a_type_is_is_asked_of_its_row, in a process of its own"]
fn child_asks_types() {
    use lean_types::init::prelude::Name;
    use lean_types::lean::expr::ExprView;
    use slean_lean::data::vocab::declaration::{ci_type, type_is};
    let (ours, theirs) = (constants(), in_leans_files());
    assert_eq!(ours.len(), theirs.len());
    let late = ours.iter().filter(|c| any_late(c)).count();
    assert!(
        late * 2 > ours.len() || cfg!(not(target_os = "linux")),
        "{late} of {}",
        ours.len()
    );
    let head = |c: &ConstantInfo| match ci_type(c).view() {
        ExprView::Const { decl_name, .. } => Some(decl_name.clone()),
        _ => None,
    };
    let mut names: Vec<Name> = theirs.iter().filter_map(head).collect();
    names.sort_by_key(|n| n.to_string());
    names.dedup();
    assert!(names.len() > 20, "{}", names.len());
    names.push(Name::anonymous());
    let made = slean_pages::made();
    for (ours, theirs) in ours.iter().zip(&theirs) {
        let head = head(theirs);
        for n in &names {
            assert_eq!(type_is(ours, n), head.as_ref() == Some(n), "{n}");
        }
    }
    assert_eq!(slean_pages::made(), made);
}

/// Many threads that look at all the terms at once, each beginning elsewhere, see the same ones: stock Lean's.
#[test]
fn many_threads_make_the_same_terms() {
    let Some(packed) = Packed::new("threads") else {
        return;
    };
    for debug in ["", "terms-together"] {
        let (code, said) = packed.run("child_reads_on_many_threads", debug, "");
        assert_eq!(code, Some(0), "{debug}: {said}");
    }
}

#[test]
#[ignore = "many_threads_make_the_same_terms starts it"]
fn child_reads_on_many_threads() {
    const THREADS: usize = 24;
    let digests = |all: &[ConstantInfo], thread: usize| {
        let all: Vec<&Obj> = all.iter().flat_map(terms).collect();
        let from = thread * all.len() / THREADS;
        let mut walk = Walk::new(usize::MAX).in_memory();
        let mut digests = vec![None; all.len()];
        for i in (from..all.len()).chain(0..from) {
            // (none of one with a number from 2^63 on in it)
            digests[i] = walk.fingerprint(&all[i]);
        }
        assert!(digests.iter().flatten().count() > all.len() / 10 * 9);
        digests
    };
    let want = with_stack(|| digests(&in_leans_files(), 0));
    let all_there = std::sync::Barrier::new(THREADS);
    slean_base::sync::scope(|s| {
        for t in 0..THREADS {
            let (want, all_there) = (&want, &all_there);
            let b = slean_base::thread::Builder::new().stack_size(1 << 30);
            b.spawn_scoped(s, move || {
                let all = constants();
                assert!(all.iter().all(all_late));
                all_there.wait();
                assert!(digests(&all, t) == *want, "thread {t}");
            })
            .unwrap();
        }
    });
}

/// A text that a term has can be given to the system as soon as somebody has its address: a read of what isn't there yet is an error
/// there, and no signal.
#[test]
fn a_text_can_be_written_by_whoever_has_it() {
    let Some(packed) = Packed::new("texts") else {
        return;
    };
    let (code, said) = packed.run("child_writes_texts", "", "");
    assert_eq!(code, Some(0), "{said}");
}

#[test]
#[ignore = "a_text_can_be_written_by_whoever_has_it starts it"]
fn child_writes_texts() {
    use std::io::Write as _;
    with_stack(|| {
        let mut file = std::fs::File::create("texts").unwrap();
        let (mut seen, mut want) = (std::collections::HashSet::new(), Vec::new());
        for c in constants() {
            let mut todo: Vec<Obj> = terms(&c).into_iter().cloned().collect();
            while let Some(o) = todo.pop() {
                if o.unbox().is_some() || !seen.insert(o.addr()) {
                    continue;
                }
                if o.is_string() {
                    let text = LString::cast_ref(&o).as_str().as_bytes();
                    // (`write` with the text's own address)
                    file.write_all(text).unwrap();
                    want.extend_from_slice(text);
                } else if let Node::Ctor { fields, .. } = node(&o) {
                    todo.extend(fields.iter().cloned());
                }
            }
        }
        assert!(want.len() > 10_000 && std::fs::read("texts").unwrap() == want);
    });
}

/// The file is another one by the time that a term is read: with the same bytes (a second name for it, or another file in its place) every term is there; with others the
/// process ends, and says which file it was. Of a module's own nothing is read by then, whatever becomes of it.
#[test]
fn a_changed_file_ends_the_process_that_reads_on() {
    for (own, name) in [(false, "changed"), (true, "changed-own")] {
        let packed = if own {
            Packed::own(name)
        } else {
            Packed::new(name)
        };
        let Some(packed) = packed else {
            return;
        };
        for change in ["link", "replaced", "touched", "stored"] {
            std::fs::write(packed.0.join("change"), change).unwrap();
            let (code, said) = packed.run("child_reads_after_a_change", "", "");
            let well = own || change != "stored";
            let ends = "core.slean': it has changed since it was read";
            assert_eq!(
                (code, said.contains(ends)),
                (Some(if well { 0 } else { 1 }), !well),
                "{name} {change}: {said}"
            );
        }
    }
}

#[test]
#[ignore = "a_changed_file_ends_the_process_that_reads_on starts it"]
fn child_reads_after_a_change() {
    with_stack(|| {
        let all = constants();
        assert!(all.iter().all(all_late) && slean_pages::made() == 0);
        let files = Packed::files(Path::new("."));
        let bytes: Vec<_> = files.iter().map(|f| std::fs::read(f).unwrap()).collect();
        // (a step of the clock that dates changes)
        std::thread::sleep(std::time::Duration::from_millis(20));
        for (file, bytes) in files.iter().zip(&bytes) {
            match &std::fs::read_to_string("change").unwrap()[..] {
                "link" => std::fs::hard_link(file, file.with_extension("another")).unwrap(),
                "replaced" => {
                    std::fs::write("new", b"another").unwrap();
                    std::fs::rename("new", file).unwrap();
                }
                "touched" => std::fs::write(file, bytes).unwrap(),
                _ => {
                    // (a byte of each thousand: some of each table)
                    let other = bytes
                        .chunks(1000)
                        .flat_map(|b| [&[!b[0]], &b[1..]].concat());
                    std::fs::write(file, other.collect::<Vec<u8>>()).unwrap();
                }
            }
        }
        let theirs = in_leans_files();
        let mut same = std::collections::HashSet::new();
        for (ours, theirs) in all.iter().zip(&theirs) {
            assert_eq!(difference(ours.as_obj(), theirs.as_obj(), &mut same), None);
        }
        // (the files as they were, for the next one)
        for (file, bytes) in files.iter().zip(&bytes) {
            std::fs::write(file, bytes).unwrap();
        }
    });
}

/// C code can close each descriptor of the process by its number, as a daemon does that has just begun, and another file can have that number then. It can limit how long the process's files get. Every term is there
/// all the same, and nothing is written into a file that isn't slean's. The file that the terms are made of is opened again by its name: where another one is there by then the process ends, and says which file it was.
#[test]
#[cfg(unix)]
fn terms_are_made_once_the_process_has_closed_its_files() {
    let (Some(packed), Some(own)) = (Packed::new("closed"), Packed::own("closed-own")) else {
        return;
    };
    for (packed, change, ends) in [
        (&packed, "closes", false),
        (&packed, "limits", false),
        (&packed, "closes replaced", true),
        (&own, "closes", false),
        (&own, "closes replaced", false),
    ] {
        std::fs::write(packed.0.join("change"), change).unwrap();
        let (code, said) = packed.run("child_closes_its_files", "", "");
        let what = said.contains("core.slean': it has changed since it was read");
        let want = (Some(i32::from(ends)), ends);
        assert_eq!((code, what), want, "{:?} {change}: {said}", packed.0);
    }
}

#[test]
#[cfg(unix)]
#[ignore = "terms_are_made_once_the_process_has_closed_its_files starts it"]
fn child_closes_its_files() {
    with_stack(|| {
        let change = std::fs::read_to_string("change").unwrap();
        // (what this reads of stock Lean's files is there before, and nothing else of the process's own is open then)
        let (theirs, ours) = (in_leans_files(), constants());
        assert!(ours.iter().all(all_late));
        assert_eq!(slean_pages::made(), 0, "nobody has looked");
        if change.contains("replaced") {
            for file in Packed::files(Path::new(".")) {
                std::fs::write("new", b"another").unwrap();
                std::fs::rename("new", file).unwrap();
            }
        }
        std::fs::write("mine", b"mine").unwrap();
        const MOST: libc::rlim_t = 1 << 12;
        let mut mine = Vec::new();
        // SAFETY: numbers of descriptors, whoever has them, and a plain C struct.
        unsafe {
            if change.contains("closes") {
                (3..MOST as i32).for_each(|fd| _ = libc::close(fd));
                // (as many as there are likely to have been before)
                mine.extend((0..64).map(|_| libc::open(c"mine".as_ptr(), libc::O_RDWR)));
            } else {
                let limit = libc::rlimit {
                    rlim_cur: MOST,
                    rlim_max: MOST,
                };
                assert_eq!(libc::setrlimit(libc::RLIMIT_FSIZE, &limit), 0);
            }
        }
        let mut same = std::collections::HashSet::new();
        for (i, (ours, theirs)) in ours.iter().zip(&theirs).enumerate() {
            let differs = difference(ours.as_obj(), theirs.as_obj(), &mut same);
            assert_eq!(differs, None, "constant {i}");
        }
        assert!(slean_pages::made() > 0);
        assert_eq!(std::fs::read("mine").unwrap(), b"mine");
        // SAFETY: descriptors of this test's own.
        mine.iter().for_each(|fd| unsafe { _ = libc::close(*fd) });
    });
}

/// A library of the user's that has a signal handler of its own, or blocks signals on its threads, finds every term there, and its
/// handler is given what isn't slean's.
#[test]
fn a_library_with_a_signal_handler_finds_every_term() {
    let Some(packed) = Packed::new("library") else {
        return;
    };
    // (`own`: takes the handler as it's loaded, and hands on what it doesn't know. `number`: the same by the system call's number, so that
    // nothing in its file tells. `blocks`: a thread with every signal blocked, `holds` and `sets` by the C library's older calls. `loads`:
    // has no handler, and loads `keeps` later, which takes it and hands nothing on)
    let c = r#"#define _GNU_SOURCE
#include <dlfcn.h>
#include <pthread.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <unistd.h>
static struct sigaction before;
int handled;
static char *own_page;
static void mine(int n, siginfo_t *i, void *c) {
  if ((char *)i->si_addr == (char *)16) { handled++; _Exit(handled == 1 ? 77 : 78); }
#ifdef KEEPS
  _Exit(79);
#endif
  if (before.sa_flags & SA_SIGINFO) before.sa_sigaction(n, i, c);
  else { signal(n, SIG_DFL); }
}
#if defined(BY_NUMBER) && defined(__x86_64__)
// (what a handler goes back by: the system has that on ARM)
extern void goes_back(void);
__asm__(".text\n.local goes_back\ngoes_back: mov $15, %eax\nsyscall\n");
#endif
static void take(void) {
  struct sigaction a; memset(&a, 0, sizeof a);
  a.sa_sigaction = mine; a.sa_flags = SA_SIGINFO | SA_ONSTACK;
#ifdef BY_NUMBER
  struct { void *to; unsigned long flags; void (*back)(void); unsigned long mask; } its = {mine, a.sa_flags, 0, 0}, was;
#ifdef __x86_64__
  its.flags |= 0x04000000; its.back = goes_back;
#endif
  syscall(SYS_rt_sigaction, SIGSEGV, &its, &was, sizeof its.mask);
  before.sa_sigaction = was.to; before.sa_flags = was.flags;
#else
  sigaction(SIGSEGV, &a, &before);
#endif
}
#if !defined(BLOCKS) && !defined(HOLDS) && !defined(SETS) && !defined(LOADS)
__attribute__((constructor)) static void start(void) { take(); }
#endif
static void (*job)(void *); static void *with;
static void *thread(void *x) { job(with); return x; }
void on_a_thread(void (*f)(void *), void *x) {
  job = f; with = x; pthread_t t;
#ifdef LOADS
  if (!dlopen("./libkeeps.so", RTLD_NOW)) _Exit(80);
#endif
#ifdef BLOCKS
  sigset_t all, was; sigfillset(&all); pthread_sigmask(SIG_SETMASK, &all, &was);
#endif
#ifdef HOLDS
  sighold(SIGSEGV);
#endif
#ifdef SETS
  int mask = sigsetmask(-1);
#endif
  pthread_create(&t, 0, thread, 0);
#ifdef HOLDS
  sigrelse(SIGSEGV);
#endif
#ifdef SETS
  sigsetmask(mask);
#endif
#ifdef BLOCKS
  pthread_sigmask(SIG_SETMASK, &was, 0);
#endif
  pthread_join(t, 0);
}
"#;
    std::fs::write(packed.0.join("own.c"), c).unwrap();
    for (name, with) in [
        ("own", ""),
        ("number", "-DBY_NUMBER"),
        ("blocks", "-DBLOCKS"),
        ("holds", "-DHOLDS"),
        ("sets", "-DSETS"),
        ("keeps", "-DKEEPS"),
        ("loads", "-DLOADS"),
    ] {
        let mut cc = std::process::Command::new("cc");
        cc.args(["-shared", "-fPIC", "-O1", "-w", "own.c", "-o"]);
        cc.arg(format!("lib{name}.so"))
            .args((!with.is_empty()).then_some(with));
        let done = cc
            .args(["-ldl", "-lpthread"])
            .current_dir(&packed.0)
            .status();
        assert!(done.expect("a C compiler").success());
        for end in ["reads", "crashes"] {
            std::fs::write(packed.0.join("change"), format!("lib{name}.so {end}")).unwrap();
            let (code, said) = packed.run("child_reads_beside_a_library", "", "");
            // (77: the library's own handler has ended the process, asked for the first time)
            let want = match (name, end) {
                ("blocks" | "holds" | "sets", "crashes") => None,
                (_, "crashes") => Some(77),
                _ => Some(0),
            };
            assert_eq!(code, want, "{name} {end}: {said}");
        }
    }
}

#[test]
#[ignore = "a_library_with_a_signal_handler_finds_every_term starts it"]
fn child_reads_beside_a_library() {
    with_stack(|| {
        let what = std::fs::read_to_string("change").unwrap();
        let (library, end) = what.split_once(' ').unwrap();
        let ours = constants();
        assert!(ours.iter().all(all_late));
        assert_eq!(slean_pages::made(), 0);
        let path = std::path::absolute(library).unwrap();
        let path = std::ffi::CString::new(path.to_str().unwrap()).unwrap();
        slean_os::objects::load(&path, true).unwrap();
        extern "C" fn compare(ours: *mut std::ffi::c_void) {
            // SAFETY: the list that the test gives the library, which waits for this.
            let ours = unsafe { &*(ours as *const Vec<ConstantInfo>) };
            let mut same = std::collections::HashSet::new();
            for (ours, theirs) in ours.iter().zip(&in_leans_files()) {
                let differs = difference(ours.as_obj(), theirs.as_obj(), &mut same);
                assert_eq!(differs, None);
            }
        }
        let run = slean_os::objects::symbol(c"on_a_thread");
        assert!(!run.is_null());
        // SAFETY: the library's function, of this type.
        unsafe {
            type Run = extern "C" fn(extern "C" fn(*mut std::ffi::c_void), *mut std::ffi::c_void);
            let run: Run = std::mem::transmute(run);
            run(compare, (&raw const ours) as *mut std::ffi::c_void);
            if end == "crashes" {
                (16 as *const u64).read_volatile();
            }
        }
        // (what's read from now on is made at the import)
        assert!(terms(&ours[0])[0].ctor().is_some());
    });
}

/// A program that a user compiled, which calls slean's library to import modules, has every term made at the import: nobody can tell
/// there whose signal handlers are whose.
#[test]
fn a_users_program_has_every_term_from_the_start() {
    let Some(packed) = Packed::new("users") else {
        return;
    };
    std::fs::write(packed.0.join("a program of the user's"), "").unwrap();
    let (code, said) = packed.run("child_compares", "", "");
    let how = "made at the import: nobody may answer for a read";
    let none = said.contains("all late: false, none late: true");
    assert!(
        code == Some(0) && none && said.contains(how),
        "{code:?}: {said}"
    );
}

/// A pack that somebody has changed on purpose, and made its ids right again: whoever reads a term of it that can't be ends with
/// the file's name, in the import or later, and no process crashes. And of what can be read the kernel has the same by the rows as by the objects. (Which terms are other ones, but could be, nobody can tell but the
/// kernel: spec 017 FR74.)
#[test]
fn a_changed_pack_with_right_ids_crashes_nobody() {
    let Some(packed) = Packed::new("forged") else {
        return;
    };
    use slean_pack::form::{changed::Apart, layout::Table};
    let path = packed.0.join(slean_pack::install::CORE);
    let whole = Apart::of(&std::fs::read(&path).unwrap()).expect("a file");
    let tables = [
        Table::Expr,
        Table::Expr,
        Table::Expr,
        Table::Name,
        Table::Level,
        Table::Str,
    ];
    let (mut named, mut read) = (0, 0);
    for i in 0..60usize {
        let kind = tables[i % 6];
        let mut other = whole.clone();
        let its = other.pieces_of(kind);
        let mut its: Vec<&mut u8> = other.pieces[its].iter_mut().flatten().collect();
        // (a place that each of the 60 has to itself)
        let at = (its.len() - 1) * (i * 37 % 60) / 60;
        *its[at] ^= 1 << (i % 8) | 0x40;
        let other = other.file();
        std::fs::write(&path, other).unwrap();
        let (code, said) = packed.run("child_reads_all", "", "");
        let ends = said.contains("core.slean'") || said.contains("refused");
        match code {
            Some(0) => read += 1,
            Some(1 | 3) if ends => named += 1,
            _ => panic!("{i} {kind:?}: {code:?}: {said}"),
        }
    }
    println!("{named} ended with the file's name, {read} read other terms");
    assert!(named > 5 && read > 5);
}

#[test]
#[ignore = "a_changed_pack_with_right_ids_crashes_nobody starts it"]
fn child_reads_all() {
    with_stack(|| {
        slean_os::late::in_sleans_own_program();
        let mut walk = Walk::new(usize::MAX).in_memory();
        for (m, _) in MODULES {
            let parts = match read_or_not(Path::new("."), m) {
                Ok(parts) => parts,
                Err(why) => {
                    eprintln!("refused: {why}");
                    std::process::exit(3)
                }
            };
            for part in parts.iter() {
                let its: Vec<ConstantInfo> = part.fst().constants().iter().cloned().collect();
                let [by_rows, by_objects] = read_both_ways(&its, || ());
                assert!(by_rows == by_objects);
                for t in its.iter().flat_map(terms) {
                    walk.fingerprint(t);
                }
            }
        }
    });
}

/// Writing into a term ends the process, as writing into any imported object does (spec 003 FR32), and no write is taken for a look.
#[test]
fn a_write_into_a_term_ends_the_process() {
    let Some(packed) = Packed::new("written") else {
        return;
    };
    for what in ["unread", "read"] {
        std::fs::write(packed.0.join("change"), what).unwrap();
        let (code, said) = packed.run("child_writes_into_a_term", "", "");
        assert!(
            code != Some(0) && !said.contains("still here"),
            "{what}: {said}"
        );
        assert!(
            said.contains("An access that this memory doesn't allow"),
            "{what}: {said}"
        );
    }
}

#[test]
#[ignore = "a_write_into_a_term_ends_the_process starts it"]
fn child_writes_into_a_term() {
    let all = constants();
    let term = terms(&all[0])[0];
    if std::fs::read_to_string("change").unwrap() == "read" {
        assert!(term.ctor().is_some());
    }
    // SAFETY: none: it's what a wrong program does. The system refuses it.
    unsafe { (term.addr() as *mut u64).write_volatile(0) };
    println!("still here");
}
