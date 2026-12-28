//! spec 043 FR34: what a module's run asked its imports.
//!
//! An edit changes an answer for a module above only where that one asked for a name of which the edited module says something else now, or
//! asked something that isn't a question about one name (`proofs/ChangedNames.lean`: `kept`). So a run writes down its questions ([`Record`]):
//! every one that's put to an environment's imports comes here, whatever the answer.
//!
//! A run is a session where the process runs several (spec 044), else the process: each has a record of its own. A
//! thread that has told one of a name doesn't tell it again ([`TOLD`]), so that a lookup which finds nothing costs a
//! load and a compare.

use lean_obj::{Obj, Value as _};
use lean_types::computed::name_hash;
use lean_types::init::prelude::{Name, NameView};
use slean_base::observe::Event;
use slean_base::record::{EACH_MODULE, Record};
use slean_base::session_cache::Fresh as _;
use slean_base::sync::Mutex;
use slean_rt_core::session::SessionLocal;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed, Ordering::SeqCst};

/// Whether this process writes records: off, nobody is told of anything.
static ON: AtomicBool = AtomicBool::new(false);
static RECORD: SessionLocal<Mutex<Record>> = SessionLocal::new();

/// How many records were taken: what a thread told of before that isn't in the next one.
static TAKEN: AtomicU64 = AtomicU64::new(0);
/// Something was asked that isn't one run's alone: by a thread that works for none, in a process that has several, or for something that every run is
/// given ([`for_all_runs`]).
static NOBODYS: AtomicBool = AtomicBool::new(false);

/// How many names a thread remembers having told of.
const TOLD_MAX: usize = 1 << 12;

slean_base::session_cache! {
    /// The names that this thread has told its run's record of, by their hashes, each in the slot that it says, since
    /// [`TAKEN`] was what stands beside them.
    static TOLD: std::cell::RefCell<(u64, Vec<u64>)> = std::cell::RefCell::new((0, Vec::new()));
}

/// This process writes records from now on.
pub fn begin() {
    ON.store(true, Relaxed);
}

/// Whether it does.
#[inline]
pub fn on() -> bool {
    ON.load(Relaxed)
}

fn told(f: impl FnOnce(&mut Record)) {
    if slean_rt_core::session::enabled() && !slean_rt_core::session::bound() {
        NOBODYS.store(true, SeqCst);
    }
    RECORD.with(|r| f(&mut r.lock().unwrap_or_else(|e| e.into_inner())));
}

thread_local! {
    /// Whether this thread looks up a name that a function's code has ([`by_code`]).
    static BY_CODE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`): one that's left in the middle of a lookup would leave it so, and what the thread asks next would
    /// be noted by nobody.
    pub fn note { looks_up: cell(BY_CODE) }
}

/// `f`, a lookup of a name in the imports for the interpreter or the compiler of what it runs: the run was given a function that comes to that name, and
/// whoever knows which one ([`code_of`]) knows this. (A lookup alone, which waits for nothing: another task on this thread asks for itself.)
pub fn by_code<T>(f: impl FnOnce() -> T) -> T {
    struct Back(bool);
    impl Drop for Back {
        fn drop(&mut self) {
            BY_CODE.set(self.0);
        }
    }
    if !on() {
        return f();
    }
    let _back = Back(BY_CODE.replace(true));
    f()
}

/// The imports were asked for `n`: a constant or a function of that name, or what a table has for it.
#[inline]
pub fn name(n: &Name) {
    if on() && !BY_CODE.get() && name_told(name_hash(n.as_obj())) {
        slean_base::logln!("asked", "name {}", n);
    }
}

/// Whether it's new to this run's record.
#[cold]
fn name_told(hash: u64) -> bool {
    let before = TOLD.with_fresh(|t| {
        let (since, names) = &mut *t.borrow_mut();
        let taken = TAKEN.load(SeqCst);
        if names.is_empty() || *since != taken {
            // (0 is what a slot says that has none; the one name of that hash is told of each time)
            names.clear();
            names.resize(TOLD_MAX, 0);
            *since = taken;
        }
        let slot = &mut names[hash as usize % TOLD_MAX];
        std::mem::replace(slot, hash) == hash && hash != 0
    });
    let mut is_new = false;
    if !before {
        told(|r| is_new = r.names.insert(hash));
    }
    is_new
}

/// The run is given the function `f` by its name, to run it. What its code names is looked up without a note ([`by_code`]), or not at all, as code
/// compiled just in time is all runs' of the process: `lake build` finds that by the code itself.
pub fn code_of(f: &Name) {
    if on() {
        told(|r| {
            r.codes.insert(name_hash(f.as_obj()));
        });
    }
}

/// The imports were asked for the namespace `n`.
pub fn space(n: &Name) {
    if on() {
        let mut is_new = false;
        told(|r| is_new = r.spaces.insert(name_hash(n.as_obj())));
        if is_new {
            slean_base::logln!("asked", "space {}", n);
        }
    }
}

/// Where the declaration `n` stands was asked for.
pub fn place_of(n: &Name) {
    if on() {
        told(|r| {
            r.places.insert(name_hash(n.as_obj()));
        });
    }
}

/// All names were asked for that end as `n` does.
pub fn all_ending_as(n: &Name) {
    match n.view() {
        NameView::Str { str, .. } => all_ending_in(str.as_str()),
        _ => everything("the names that end in a number"),
    }
}

/// All names were asked for that end in `s`.
pub fn all_ending_in(s: &str) {
    if on() {
        told(|r| {
            r.ends.insert(lean_types::derive::string_hash(s.as_bytes()));
        });
    }
}

/// How many modules a record names that were asked for their part of one table: with one more, it says that each was.
/// (An import asks three tables of every module.)
const FEW_MODULES: usize = 8;

/// The module `module`, by its name's hash, was asked for its part of the table `table`, from its first entry to its
/// last.
pub fn table_of(table: &Name, module: u64) {
    if on() {
        told(|r| {
            let table = name_hash(table.as_obj());
            if r.tables.contains(&(table, EACH_MODULE)) {
                return;
            }
            r.tables.insert((table, module));
            let its = (table, 0)..=(table, EACH_MODULE);
            if module == EACH_MODULE || r.tables.range(its).nth(FEW_MODULES).is_some() {
                r.tables.retain(|&(t, _)| t != table);
                r.tables.insert((table, EACH_MODULE));
            }
        });
    }
}

/// The run asked something that no name answers for, and what's made of the answer is for all runs of the process: nothing can be said of any that ends
/// from now on.
pub fn for_all_runs() {
    if on() {
        NOBODYS.store(true, SeqCst);
    }
}

/// The run went through all that its imports have, or did something else that no name answers for: `why`.
pub fn everything(why: &'static str) {
    if on() {
        told(|r| {
            r.whole.insert(why.into());
        });
    }
}

/// Some command met a limit of heartbeats: how many it takes moves a little from one run to the next.
#[cold]
pub fn met_the_limit() {
    everything("the limit of heartbeats");
}

/// A program was given the count of heartbeats: it's the process's, which counts what every module's import takes.
#[cold]
pub fn counted() {
    everything("the count of heartbeats");
}

/// What the run has asked so far. (An import that other runs are given ready-made keeps it: [`as_well`].)
pub fn so_far() -> Record {
    RECORD.with(|r| r.lock().unwrap_or_else(|e| e.into_inner()).clone())
}

/// The run is given what another one made that had asked `of` for it: it has asked that, too.
pub fn as_well(of: &Record) {
    if on() {
        told(|r| r.add(of));
    }
}

/// What the run has asked so far; it begins anew.
pub fn take() -> Record {
    TAKEN.fetch_add(1, SeqCst);
    PROGRAMS.with(|c| c.store(false, SeqCst));
    if NOBODYS.load(SeqCst) {
        everything("a question that isn't one run's alone");
    }
    let mut its =
        RECORD.with(|r| std::mem::take(&mut *r.lock().unwrap_or_else(|e| e.into_inner())));
    let Record { names, codes, .. } = &mut its;
    names.retain(|name| !codes.contains(name));
    its
}

// ----- What a program reaches outside -----

/// Whether a program may run now for this run ([`programs`]).
static PROGRAMS: SessionLocal<AtomicBool> = SessionLocal::new();

/// The run begins with what stands in its file: its imports, whose initializers are programs, and its commands. Until its
/// record is taken, what it reaches outside Lean is a program's doing, unless slean's own code says otherwise
/// (`observe::own`). That goes on behind the last command: a table's function says what the module's file has of it, and a
/// thunk in the file gets its value as that is written.
pub fn programs() {
    if on() {
        PROGRAMS.with(|c| c.store(true, SeqCst));
    }
}

/// Something outside Lean was reached: `event`, or something of which nothing is known. A file or a variable of the
/// environment is asked for again whenever somebody wants to know whether the run would find the same.
pub fn outside(event: Option<&Event<'_>>) {
    if !on() || !PROGRAMS.with(|c| c.load(SeqCst)) {
        return;
    }
    let file = |path: &[u8], follow, stamp: Option<slean_base::file::FileId>| {
        told(|r| {
            let is = stamp.map(|s| s.words());
            let was = r.files.entry((path.to_vec(), follow)).or_insert(is);
            if *was != is {
                r.whole.insert("a file that changed meanwhile".into());
            }
        });
    };
    match event {
        Some(&Event::Stat {
            path,
            follow,
            stamp,
        }) => file(path, follow, stamp),
        Some(&Event::Read { path, stamp }) => file(path, true, stamp),
        Some(&Event::Env { name, value }) => told(|r| {
            let value = value.map(<[u8]>::to_vec);
            r.env.insert(name.to_vec(), value);
        }),
        // (what's written to the standard output is no question, and it's among the run's messages; where the program
        // lies says which Lean it is)
        Some(Event::Output { .. } | Event::AppPath { .. }) => {}
        _ => everything("something outside Lean"),
    }
}

// ----- The maps that a program was given -----

/// The imports' maps of constants that this run's programs were given (`Environment.constants`), by address: they look
/// names up there themselves, or go through them.
static GIVEN: SessionLocal<Mutex<Vec<usize>>> = SessionLocal::new();

/// A program is given the map that has `imported` for the imports' constants.
pub fn give(imported: &Obj) {
    if on() {
        GIVEN.with(|g| {
            let mut g = g.lock().unwrap_or_else(|e| e.into_inner());
            if !g.contains(&imported.addr()) {
                g.push(imported.addr());
            }
        });
    }
}

/// Whether the map `m` is the imports' part of one that a program was given.
pub fn is_given(m: &Obj) -> bool {
    on() && GIVEN.with(|g| {
        g.lock()
            .unwrap_or_else(|e| e.into_inner())
            .contains(&m.addr())
    })
}

/// A program looked for `n` in the map `m`.
pub fn looked_in(m: &Obj, n: &Obj) {
    if is_given(m) {
        name(Name::cast_ref(n));
    }
}

/// A program goes through the map `m`.
pub fn through(m: &Obj) {
    if is_given(m) {
        everything("a program went through all constants");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_rt_core::session::Session;
    use std::collections::BTreeSet;

    fn name(s: &str) -> Name {
        s.split('.')
            .fold(lean_types::computed::name_anonymous(), |n, s| {
                lean_types::computed::name_str(n, lean_obj::LString::new(s))
            })
    }

    /// spec 043 FR34: each session has a record of its own, on every thread that works for it, and a name that one of
    /// them asked for is told of again in another's.
    #[test]
    fn each_run_has_its_own_record() {
        begin();
        let (a, b) = (Session::new(), Session::new());
        let asks = |names: &'static [&'static str]| {
            move || {
                for n in names {
                    super::name(&name(n));
                    super::name(&name(n));
                }
            }
        };
        a.run(asks(&["Foo.x", "y"])).unwrap();
        b.run(asks(&["y"])).unwrap();
        a.run(|| space(&name("Foo"))).unwrap();
        a.run(|| (0..20).for_each(|m| table_of(&name("table"), m)))
            .unwrap();
        a.run(|| (0..8).for_each(|m| table_of(&name("one"), m)))
            .unwrap();
        let of = |names: &[&str]| -> BTreeSet<u64> {
            names.iter().map(|n| name_hash(name(n).as_obj())).collect()
        };
        let (of_a, of_b) = (a.run(take).unwrap(), b.run(take).unwrap());
        assert_eq!(
            (of_a.names, of_a.spaces),
            (of(&["Foo.x", "y"]), of(&["Foo"]))
        );
        // one table was asked of more modules than a record names
        let [table, one] = ["table", "one"].map(|n| name_hash(name(n).as_obj()));
        let mut tables: BTreeSet<_> = (0..8).map(|m| (one, m)).collect();
        tables.insert((table, EACH_MODULE));
        assert_eq!(of_a.tables, tables);
        assert_eq!((of_b.names, of_b.spaces), (of(&["y"]), of(&[])));
        // one that has been taken begins anew, with the thread's memory of what it told
        a.run(asks(&["y"])).unwrap();
        assert_eq!(a.run(take).unwrap().names, of(&["y"]));
        // what another run asked for a thing that this one is given
        a.run(asks(&["z"])).unwrap();
        let of_z = a.run(so_far).unwrap();
        b.run(move || as_well(&of_z)).unwrap();
        assert_eq!(b.run(take).unwrap(), a.run(take).unwrap());
    }

    /// spec 043 FR34: a name that's looked up for a function's code isn't noted, on that thread and as long as that takes, also where one such lookup
    /// makes another; the function that the run was given is, and its name isn't there twice.
    #[test]
    fn what_a_functions_code_names_is_not_noted() {
        begin();
        let run = Session::new();
        let asks = |n: &str| super::name(&name(n));
        run.run(|| {
            asks("before");
            code_of(&name("f"));
            by_code(|| {
                by_code(|| asks("f.calls"));
                asks("f.calls.too");
                slean_base::sync::scope(|s| {
                    let session =
                        slean_rt_core::session::carry(|| super::name(&name("another.thread")));
                    s.spawn(session);
                });
            });
            let unwound = std::panic::catch_unwind(|| by_code(|| panic!("a lookup that ends so")));
            assert!(unwound.is_err());
            asks("behind");
            asks("f");
        })
        .unwrap();
        let of = |names: &[&str]| -> BTreeSet<u64> {
            names.iter().map(|n| name_hash(name(n).as_obj())).collect()
        };
        let its = run.run(take).unwrap();
        assert_eq!(its.names, of(&["before", "another.thread", "behind"]));
        assert_eq!(its.codes, of(&["f"]));
    }

    /// spec 043 FR34: a limit that was met and the count of heartbeats say that nothing can be said of the run. In a
    /// map of constants that a program was given, a name that it looks for is noted, and whoever goes through it has
    /// asked for all; in any other map neither is.
    #[test]
    fn what_no_name_answers_for_says_so() {
        begin();
        let run = Session::new();
        let after = |f: Box<dyn FnOnce() + Send>| {
            run.run(f).unwrap();
            let it = run.run(take).unwrap();
            (it.names.len(), it.whole.into_iter().collect::<Vec<_>>())
        };
        let nothing = || (0, Vec::new());
        assert_eq!(
            after(Box::new(met_the_limit)).1,
            ["the limit of heartbeats"]
        );
        assert_eq!(after(Box::new(counted)).1, ["the count of heartbeats"]);
        let asks = |given: bool, f: fn(&Obj)| {
            after(Box::new(move || {
                let (its, others) = (name("a.map").into_obj(), name("another").into_obj());
                give(&its);
                f(if given { &its } else { &others });
            }))
        };
        let looks: fn(&Obj) = |m| looked_in(m, name("x").as_obj());
        assert_eq!(asks(true, looks), (1, Vec::new()));
        assert_eq!(asks(false, looks), nothing());
        assert_eq!(
            asks(true, through).1,
            ["a program went through all constants"]
        );
        assert_eq!(asks(false, through), nothing());
        // what's reached outside Lean is a program's from the file's imports on until the record is taken
        let clock = || outside(None);
        assert_eq!(after(Box::new(clock)), nothing());
        let its = || {
            programs();
            outside(None);
        };
        assert_eq!(after(Box::new(its)).1, ["something outside Lean"]);
        assert_eq!(after(Box::new(clock)), nothing());
    }
}
