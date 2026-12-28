//! spec 017 FR83: a constant's terms, made when somebody first reads them: its type, its value and a recursor's rules. How a process makes
//! them is settled once in it, so each test starts the ignored test that it's about in a process of its own.

use crate::env_pack_read::{core_pack_of, difference, fp, read_in, read_or_not};
use lean_obj::graph::{Node, Walk, node};
use lean_obj::{LArray, LString, Obj, Value as _};
use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoView, ConstantValApi as _, DefinitionValApi as _, OpaqueValApi as _,
    QuotValApi, RecursorRuleApi as _, RecursorValApi as _, TheoremValApi as _,
};
use lean_types::lean::environment::ModuleDataApi as _;
use lean_types::prelude::*;
use std::path::{Path, PathBuf};

/// Terms with text and numbers in them, binders of all kinds, `let`s, projections, metadata and levels of each form.
const MODULES: [(&str, &str); 4] = [
    ("Init.Prelude", "Init/Prelude"),
    ("Init.Core", "Init/Core"),
    ("Init.Data.Nat.Lemmas", "Init/Data/Nat/Lemmas"),
    ("Init.Data.BitVec.Lemmas", "Init/Data/BitVec/Lemmas"),
];

/// A directory with a pack of [`MODULES`], for the test `name`.
struct Packed(PathBuf);

impl Packed {
    fn new(name: &str) -> Option<Packed> {
        let dir = std::env::temp_dir().join(format!("slean-late-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        core_pack_of(&dir, &MODULES).map(|_| Packed(dir))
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
    let Some(packed) = Packed::new("same") else {
        return;
    };
    let limited = "made at the import: the system or a limit of the user's (ulimit -v, ulimit -f)";
    let nobody = "made at the import: nobody may answer for a read";
    for (debug, first, how, all_late) in [
        ("terms-late", "", "made when they're read", true),
        (
            "terms-late,terms-together",
            "",
            "made when they're read",
            true,
        ),
        (
            "terms-now",
            "",
            "made at the import: SLEAN_DEBUG=terms-now",
            false,
        ),
        // (the system gives memory at other addresses then)
        (
            "terms-late",
            "ulimit -s unlimited;",
            "made when they're read",
            true,
        ),
        // (whoever starts a program can have the signal blocked in it, or ignored)
        (
            "terms-late",
            "exec env --block-signal=SEGV \"$0\" \"$@\";",
            nobody,
            false,
        ),
        (
            "terms-late",
            "exec env --ignore-signal=SEGV \"$0\" \"$@\";",
            nobody,
            false,
        ),
        ("terms-late", "ulimit -v 40000000;", limited, false),
        ("terms-late", "ulimit -f 2000;", limited, false),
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
        for (debug, late) in [
            ("terms-late", !past),
            ("terms-late,terms-together", !past),
            ("terms-now", false),
        ] {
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
        seen.insert(match t.name(id).unwrap().view() {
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
        assert_eq!(ours.len(), theirs.len());
        for (ours, theirs) in ours.iter().zip(theirs.iter()) {
            // (each by itself: what two of them share is looked at in both)
            let mut same = std::collections::HashSet::new();
            assert_eq!(difference(ours.as_obj(), theirs.as_obj(), &mut same), None);
            assert!(same.len() > 500, "{} objects", same.len());
        }
    });
}

/// Many threads that look at all the terms at once, each beginning elsewhere, see the same ones: stock Lean's.
#[test]
fn many_threads_make_the_same_terms() {
    let Some(packed) = Packed::new("threads") else {
        return;
    };
    for debug in ["terms-late", "terms-late,terms-together"] {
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
    let (code, said) = packed.run("child_writes_texts", "terms-late", "");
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

/// The pack's file is another one by the time that a term is read: with the same bytes (a second name for it, or another file in
/// its place) every term is there; with others the process ends, and says which file it was.
#[test]
fn a_changed_file_ends_the_process_that_reads_on() {
    let Some(packed) = Packed::new("changed") else {
        return;
    };
    for (change, well) in [
        ("link", true),
        ("replaced", true),
        ("touched", true),
        ("stored", false),
    ] {
        std::fs::write(packed.0.join("change"), change).unwrap();
        let (code, said) = packed.run("child_reads_after_a_change", "terms-late", "");
        let ends = "core.slean': it has changed since it was read";
        assert_eq!(
            (code, said.contains(ends)),
            (Some(if well { 0 } else { 1 }), !well),
            "{change}: {said}"
        );
    }
}

#[test]
#[ignore = "a_changed_file_ends_the_process_that_reads_on starts it"]
fn child_reads_after_a_change() {
    with_stack(|| {
        let all = constants();
        let pack = Path::new(slean_pack::install::CORE);
        let bytes = std::fs::read(pack).unwrap();
        // (a step of the clock that dates changes)
        std::thread::sleep(std::time::Duration::from_millis(20));
        match &std::fs::read_to_string("change").unwrap()[..] {
            "link" => std::fs::hard_link(pack, "another-name").unwrap(),
            "replaced" => {
                std::fs::write("new", b"another").unwrap();
                std::fs::rename("new", pack).unwrap();
            }
            "touched" => std::fs::write(pack, &bytes).unwrap(),
            _ => {
                let mut other = bytes.clone();
                let at = other.len() - 1000;
                other[at] ^= 1;
                std::fs::write(pack, other).unwrap();
            }
        }
        let theirs = in_leans_files();
        let mut same = std::collections::HashSet::new();
        for (ours, theirs) in all.iter().zip(&theirs) {
            assert_eq!(difference(ours.as_obj(), theirs.as_obj(), &mut same), None);
        }
        // (the pack as it was, for the next one)
        std::fs::write(pack, &bytes).unwrap();
    });
}

/// A library of the user's that has a signal handler of its own, or blocks signals on its threads, finds every term there, and its
/// handler is given what isn't slean's.
#[test]
fn a_library_with_a_signal_handler_finds_every_term() {
    let Some(packed) = Packed::new("library") else {
        return;
    };
    // (`own`: takes the handler as it's loaded, and hands on what it doesn't know. `late`: takes it when it's asked to, by a name that it
    // looks up, so that nothing in the file tells. `blocks`: a thread with every signal blocked, `holds` and `sets` by the C library's older
    // calls)
    let c = r#"#define _GNU_SOURCE
#include <dlfcn.h>
#include <pthread.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
static struct sigaction before;
int handled;
static char *own_page;
static void mine(int n, siginfo_t *i, void *c) {
  if ((char *)i->si_addr == (char *)16) { handled++; _Exit(handled == 1 ? 77 : 78); }
  if (before.sa_flags & SA_SIGINFO) before.sa_sigaction(n, i, c);
  else { signal(n, SIG_DFL); }
}
static void take(void) {
  struct sigaction a; memset(&a, 0, sizeof a);
  a.sa_sigaction = mine; a.sa_flags = SA_SIGINFO | SA_ONSTACK;
#ifdef LOOKED_UP
  char name[] = "tjhbdujpo"; for (char *p = name; *p; p++) *p -= 1;
  int (*set)(int, const struct sigaction *, struct sigaction *) = dlsym(RTLD_DEFAULT, name);
  set(SIGSEGV, &a, &before);
#else
  sigaction(SIGSEGV, &a, &before);
#endif
}
#if !defined(BLOCKS) && !defined(HOLDS) && !defined(SETS)
__attribute__((constructor)) static void start(void) { take(); }
#endif
static void (*job)(void *); static void *with;
static void *thread(void *x) { job(with); return x; }
void on_a_thread(void (*f)(void *), void *x) {
  job = f; with = x; pthread_t t;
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
        ("looked", "-DLOOKED_UP"),
        ("blocks", "-DBLOCKS"),
        ("holds", "-DHOLDS"),
        ("sets", "-DSETS"),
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
            let (code, said) = packed.run("child_reads_beside_a_library", "terms-late", "");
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
    let (code, said) = packed.run("child_compares", "terms-late", "");
    let how = "made at the import: nobody may answer for a read";
    let none = said.contains("all late: false, none late: true");
    assert!(
        code == Some(0) && none && said.contains(how),
        "{code:?}: {said}"
    );
}

/// A pack that somebody has changed on purpose, and made its ids right again: whoever reads a term of it that can't be ends with
/// the file's name, in the import or later, and no process crashes. (Which terms are other ones, but could be, nobody can tell but the
/// kernel: spec 017 FR74.)
#[test]
fn a_changed_pack_with_right_ids_crashes_nobody() {
    let Some(packed) = Packed::new("forged") else {
        return;
    };
    let path = packed.0.join(slean_pack::install::CORE);
    let bytes = std::fs::read(&path).unwrap();
    let pack = slean_pack::raw::Pack::of_bytes(bytes.clone()).unwrap();
    use slean_pack::format::SectionKind::{Expr, Level, Name, Str};
    let kinds = [Expr, Expr, Expr, Name, Level, Str];
    let sections = |kind| pack.sections.iter().filter(move |s| s.kind == kind);
    let (mut named, mut read) = (0, 0);
    for i in 0..60usize {
        let kind = kinds[i % kinds.len()];
        let mut other = bytes.clone();
        for section in sections(kind) {
            // (a place that each of the 60 has to itself)
            let at = section.range.start + (section.range.len() - 1) * (i * 37 % 60) / 60;
            other[at] ^= 1 << (i % 8) | 0x40;
        }
        std::fs::write(&path, slean_pack::write::sealed_again(other)).unwrap();
        let (code, said) = packed.run("child_reads_all", "terms-late", "");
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

/// The anonymous name is the first row of a pack's names alone: a pack that somebody has changed so that another row says it's that one, its
/// ids right again, is refused. (An import went by what the row says, and gave a scalar; a page goes by the row's number, and had an object
/// of zeros there.)
#[test]
fn the_anonymous_name_is_the_first_row_alone() {
    use slean_term::NameView;
    let Some(packed) = Packed::new("anonymous") else {
        return;
    };
    let path = packed.0.join(slean_pack::install::CORE);
    let mut bytes = std::fs::read(&path).unwrap();
    let pack = slean_pack::raw::Pack::of_bytes(bytes.clone()).unwrap();
    let terms = slean_pack::terms::TermTables::of(&pack).unwrap();
    // (the binders' name `h`, which hundreds of proofs have)
    let is_h = |id: &u32| match terms.name(*id).unwrap().view() {
        NameView::Str(prefix, s) => prefix.0 == 0 && terms.str(s.0).unwrap() == "h",
        _ => false,
    };
    let h = (0..terms.n_names).find(is_h).unwrap() as usize;
    let names =
        |s: &&slean_pack::raw::SectionEntry| s.kind == slean_pack::format::SectionKind::Name;
    let rows = pack.sections.iter().find(names).unwrap().range.start;
    bytes.copy_within(rows..rows + 24, rows + 24 * h);
    std::fs::write(&path, slean_pack::write::sealed_again(bytes)).unwrap();
    for debug in ["terms-now", "terms-late"] {
        let (code, said) = packed.run("child_reads_all", debug, "");
        let ends = said.contains("core.slean'") || said.contains("refused");
        assert!(
            matches!(code, Some(1 | 3)) && ends,
            "{debug}: {code:?}: {said}"
        );
    }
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
                for c in part.fst().constants().iter() {
                    for t in terms(c) {
                        walk.fingerprint(t);
                    }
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
        let (code, said) = packed.run("child_writes_into_a_term", "terms-late", "");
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
