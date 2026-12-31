//! spec 043 FR34: what a module's run asked its imports.
//!
//! An edit changes an answer for a module above only where that one asked for a name of which the edited module says something else now, or
//! asked something that isn't a question about one name (`proofs/ChangedNames.lean`: `kept`). So a run writes down its questions ([`Record`]):
//! every one that's put to an environment's imports comes here, whatever the answer.
//!
//! A run is a session where the process runs several (spec 044), else the process: each has a record of its own. A
//! thread that has told one of a name doesn't tell it again ([`TOLD`]), so that a lookup which finds nothing costs a
//! load and a compare.

use lean_obj::{Nat, Obj, Value as _};
use lean_types::computed::name_hash;
use lean_types::init::prelude::{Name, NameView};
use slean_base::file::{FileId, Seen};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::observe::Event;
use slean_base::record::{self, Asks, EACH_MODULE, Record};
use slean_base::session_cache::Fresh as _;
use slean_base::sync::Mutex;
use slean_rt_core::session::SessionLocal;
use std::collections::BTreeSet;
use std::path::PathBuf;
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

fn told<R>(f: impl FnOnce(&mut Record) -> R) -> R {
    if slean_rt_core::session::enabled() && !slean_rt_core::session::bound() {
        NOBODYS.store(true, SeqCst);
    }
    RECORD.with(|r| f(&mut r.lock().unwrap_or_else(|e| e.into_inner())))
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

/// The run is given the import's constant `constant`. That is never freed (its count is 0), so it never loses a part, and a program that takes it apart is told of with it
/// (`slean_ir::field_reads`; `raw_fields.rs`: `Notes::OfImports`). Of one that could be freed nobody could say so.
#[inline]
pub(super) fn constant_given(constant: &Obj) {
    if on() && (constant.is_scalar() || constant.rc() != 0) {
        everything("an import whose constants can be freed");
    }
}

/// The run looks into the proof of the theorem whose name has the hash `hash`, or has all of its constant. (Who asks for a theorem's name is told what it states. That
/// one's constant has the proof, too, but who takes that out says so: slean's own code by `TheoremProof::value`, a program's by the watch on that field.)
pub fn proof_of(hash: u64) {
    if on() {
        told(|r| _ = r.proofs.insert(hash));
    }
}

/// The run is given the function whose name has the hash `hash`, to run it. What its code names is looked up without a note ([`by_code`]), or not at all, as code
/// compiled just in time is all runs' of the process: `lake build` finds that by the code itself.
pub fn code_of(hash: u64) {
    if on() {
        told(|r| _ = r.codes.insert(hash));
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
        part_of(name_hash(table.as_obj()), module);
    }
}

fn part_of(table: u64, module: u64) {
    told(|r| {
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

/// The table of a program's whose extension has the index `index` got the modules' entries that they have under the name `table`. (It can be given another name later, or have had one
/// before: what a module has for it goes by each name that it had here.)
pub fn placed(index: usize, table: &Name) {
    if on() {
        let table = name_hash(table.as_obj());
        given(|g| _ = g.placed.entry(index).or_default().insert(table));
    }
}

/// The module `module`, by its name's hash, was asked for its part of the table whose extension has the index `index` ([`placed`]). One that never got any has none.
pub fn placed_table(index: usize, module: u64) {
    if on() {
        let its = given(|g| g.placed.get(&index).cloned());
        its.into_iter()
            .flatten()
            .for_each(|table| part_of(table, module));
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

// ----- What a program may have, by which it's known -----

/// What isn't a question of a name's by itself, but leads to one: a run knows it again where a program has it.
#[derive(Clone, Default)]
struct Given {
    /// The imports' maps of constants that programs were given (`Environment.constants`), by address: they look names up there themselves, or go through
    /// them.
    maps: FxHashSet<usize>,
    /// The counts of heartbeats that slean's own code has taken, among them each that it put into a context of Lean's: whoever reads one of these there has
    /// the process's count.
    counts: FxHashSet<u64>,
    /// The names under which programs' tables got the modules' entries, by their extensions' indices ([`placed`]).
    placed: FxHashMap<usize, BTreeSet<u64>>,
    /// The files that programs opened to read them.
    read: Opened,
}

/// Files that were opened, by the paths that the programs gave: where each is, and which one it was then.
type Opened = FxHashMap<Vec<u8>, (PathBuf, FileId)>;

/// A program reads a file once it has opened it, bit by bit, and `its` says what the file held as it was opened. Whether that's what the program got: each of the files `read` is still the one that it was,
/// and holds that.
fn is_read(read: &Opened, its: &Record) -> bool {
    read.iter().all(|(of, (path, id))| {
        let is = Seen::There(*id);
        let held = record::held(path, is).filter(|_| Seen::at(path, true) == is);
        held.is_some() && held.as_ref() == its.outside.get(&(Asks::Holds, of.clone()))
    })
}

static GIVEN: SessionLocal<Mutex<Given>> = SessionLocal::new();

fn given<R>(f: impl FnOnce(&mut Given) -> R) -> R {
    GIVEN.with(|g| f(&mut g.lock().unwrap_or_else(|e| e.into_inner())))
}

/// Whether `is` says so of what this run's programs were given, or anybody's that works for no run.
fn was_given(is: impl Fn(&Given) -> bool) -> bool {
    let of_process = || {
        let given = GIVEN.of_process();
        is(&given.lock().unwrap_or_else(|e| e.into_inner()))
    };
    on() && (given(|g| is(g)) || of_process())
}

/// slean's own code takes the count of heartbeats: it's `count` now.
pub fn count_taken(count: u64) {
    if on() {
        given(|g| _ = g.counts.insert(count));
    }
}

/// A program reads `value` where a context of Lean's has such a count. A structure of its own can have as many fields, and any number there: nothing in an
/// object says of which type it is. But a number that nobody took for the count is none (`proofs/MovedField.lean`).
pub fn count_read(value: &Obj) {
    let is_number = value.is_scalar() || value.tag() == Some(slean_rt_core::lean::LeanMPZ as u8);
    // (one that's larger than any count is none)
    let count = is_number.then(|| Nat::cast_ref(value).to_u64()).flatten();
    if count.is_some_and(|count| was_given(|g| g.counts.contains(&count))) {
        counted();
    }
}

/// A program is given the map that has `imported` for the imports' constants.
pub fn give(imported: &Obj) {
    if on() {
        given(|g| _ = g.maps.insert(imported.addr()));
    }
}

/// Whether the map `m` is the imports' part of one that a program was given.
pub fn is_given(m: &Obj) -> bool {
    was_given(|g| g.maps.contains(&m.addr()))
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

/// What the run has asked so far and what its programs were given, for an import that other runs are given ready-made ([`as_well`]).
#[derive(Clone, Default)]
pub struct SoFar {
    record: Record,
    given: Given,
}

pub fn so_far() -> SoFar {
    SoFar {
        record: RECORD.with(|r| r.lock().unwrap_or_else(|e| e.into_inner()).clone()),
        given: given(|g| g.clone()),
    }
}

/// What the run has asked outside Lean so far, each question with what stands for the answer. `None` where something was done or asked of which nobody can say it.
pub fn so_far_outside() -> Option<std::collections::BTreeMap<(Asks, Vec<u8>), record::Answer>> {
    RECORD.with(|r| {
        let r = r.lock().unwrap_or_else(|e| e.into_inner());
        r.whole.is_empty().then(|| r.outside.clone())
    })
}

/// The run is given what commands of an earlier one left that had asked `of` for it.
pub fn also(of: &Record) {
    if on() {
        told(|r| r.add(of));
    }
}

/// The run is given what another one made that had asked `of` for it: it has asked that, too, and its programs may find there what that one's were given.
pub fn as_well(of: &SoFar) {
    if on() {
        also(&of.record);
        given(|g| {
            g.maps.extend(&of.given.maps);
            g.counts.extend(&of.given.counts);
            for (index, names) in &of.given.placed {
                g.placed.entry(*index).or_default().extend(names);
            }
            // (one that this run has opened, too, and that was another one then, has two answers in its record)
            g.read.extend(of.given.read.clone());
        });
    }
}

/// What the run has asked so far; it begins anew. (For who has the run: [`Run::takes`].)
fn take() -> Record {
    TAKEN.fetch_add(1, SeqCst);
    PROGRAMS.with(|c| c.store(false, SeqCst));
    if NOBODYS.load(SeqCst) {
        everything("a question that isn't one run's alone");
    }
    given(|g| g.read.clear());
    let mut its =
        RECORD.with(|r| std::mem::take(&mut *r.lock().unwrap_or_else(|e| e.into_inner())));
    let Record { names, codes, .. } = &mut its;
    names.retain(|name| !codes.contains(name));
    its
}

// ----- What a program reaches outside -----

/// Whether a program may run now for this run ([`Run`]).
static PROGRAMS: SessionLocal<AtomicBool> = SessionLocal::new();

/// The run of a file: it begins with what stands there, its imports, whose initializers are programs, and its commands. Until its
/// record is taken, what it reaches outside Lean is a program's doing, unless slean's own code says otherwise
/// (`observe::own`). That goes on behind the last command: a table's function says what the module's file has of it, and a
/// thunk in the file gets its value as that is written.
///
/// A file's own code can elaborate another file (`Lean.Elab.runFrontend`): that one's run is within this one's, and all that it asks this one asks. So nobody
/// but who has a run can take a record, and one within another has none. (Until Dec 30, 2026 such a run with an output of its own took the outer one's:
/// that module stayed as it was above an edit of what it had asked for until then, and `lake build` ended well with a proof of `False`.)
#[must_use = "the run is over as this is dropped"]
pub struct Run {
    is_within: bool,
}

impl Run {
    /// It begins. If that's within another one, nothing can be said of that one any more.
    pub fn begins() -> Run {
        let is_within = PROGRAMS.with(|c| c.swap(true, SeqCst));
        if is_within {
            everything("another file, which its code elaborates");
        }
        Run { is_within }
    }

    /// What it has asked, once its files are there. Of one within another its record says that nothing can be said: whatever it asked is that one's.
    pub fn takes(self) -> Record {
        let is_within = self.is_within;
        // (it's over with this: another one may begin from here on)
        std::mem::forget(self);
        if !is_within {
            let read = given(|g| std::mem::take(&mut g.read));
            let mut its = take();
            if its.whole.is_empty() && !is_read(&read, &its) {
                its.whole.insert(record::CHANGED.into());
            }
            return its;
        }
        let mut its = Record::default();
        its.whole
            .insert("another file's code, which elaborated it".into());
        its
    }
}

impl Drop for Run {
    /// (One that ends without its files has no record, and leaves nothing of it to the next one.)
    fn drop(&mut self) {
        if !self.is_within {
            take();
        }
    }
}

/// A program of the run made a task, or asked if one had ended: what comes of that can go by which thread is first. (Where a program goes by that without a task of its own, by a
/// reference that two proofs write into, say, nobody hears of it.)
pub fn races() {
    if on() && PROGRAMS.with(|c| c.load(SeqCst)) {
        told(|r| r.races = true);
    }
}

/// Something outside Lean was reached: `event`, or something of which nothing is known. What a program asked of a file, a directory or a variable stands in the record with what stands for the answer
/// ([`Record::outside`]): it's asked again whenever somebody wants to know whether the run would be told the same.
pub fn outside(event: Option<&Event<'_>>) {
    if !on() || !PROGRAMS.with(|c| c.load(SeqCst)) {
        return;
    }
    let knows = |what, of: &[u8], answer| told(|r| r.told((what, of.to_vec()), answer));
    // (a name that isn't text nobody would ask for again)
    let path = |of: &[u8]| {
        let of = std::str::from_utf8(of).ok();
        of.map(|of| slean_rt_core::session::resolve(of.as_ref()).unwrap_or_else(|| of.into()))
    };
    match event {
        Some(Event::Read { path: of, is }) => {
            // (nobody reads what a run holds of which nothing can be said any more: one that looks into modules' files opens thousands of them)
            if !told(|r| r.whole.is_empty()) {
                return;
            }
            // (one that it has opened already, and that's still the same file: what it held is noted, and what it holds in the end is asked again)
            let is_noted = |g: &mut Given| {
                let was = g.read.get::<[u8]>(of);
                was.is_some_and(|(_, id)| Seen::There(*id) == *is)
            };
            if given(is_noted) {
                return;
            }
            let held = || {
                let path = path(of)?;
                let held = record::held(&path, *is)?;
                if let Seen::There(id) = *is {
                    given(|g| _ = g.read.insert(of.to_vec(), (path, id)));
                }
                Some(held)
            };
            match held() {
                Some(answer) => knows(Asks::Holds, of, answer),
                None => everything("a file of which nobody can say what it holds"),
            }
        }
        Some(Event::Kind { path, is }) => knows(Asks::Is, path, record::is(*is)),
        Some(Event::Stat { path, follow, is }) => {
            let what = if *follow {
                Asks::Stat
            } else {
                Asks::StatOfLink
            };
            match record::stat(*is) {
                Some(answer) => knows(what, path, answer),
                None => everything("something outside Lean"),
            }
        }
        Some(Event::Accessed { path, follow, at }) => {
            let what = match follow {
                true => Asks::LastRead,
                false => Asks::LastReadOfLink,
            };
            knows(what, path, record::last_read(*at));
        }
        Some(Event::List { path, names }) => knows(Asks::Entries, path, record::entries(*names)),
        Some(Event::RealPath { path, real }) => knows(Asks::Real, path, record::answer(*real)),
        Some(Event::Env { name, value }) => knows(Asks::Variable, name, record::answer(*value)),
        Some(Event::CurrentDir { dir }) => knows(Asks::Directory, b"", record::answer(*dir)),
        // (what's written to the standard output is no question, and it's among the run's messages; where the program
        // lies says which Lean it is)
        Some(Event::Output { .. } | Event::AppPath { .. }) => {}
        _ => everything("something outside Lean"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_rt_core::session::Session;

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

    /// spec 043 FR34: a run that's given an import which another one made knows what that one's programs were given while they made it: a map of the
    /// imports' constants that an extension keeps, and a count of heartbeats in a context that it keeps.
    #[test]
    fn what_programs_were_given_goes_along_with_an_import() {
        use slean_base::buckets::Buckets;
        begin();
        let run = |f: Box<dyn FnOnce() + Send>| {
            let run = Session::new();
            run.run(f).unwrap();
            run
        };
        let map = Buckets::for_capacity(8).unwrap();
        let map = crate::containers::hash_map::raw::empty(map.count());
        let kept = lean_obj::Shared::new(map);
        let asks = |kept: lean_obj::Shared<Obj>| {
            looked_in(kept.get(), name("g").as_obj());
            count_read(Nat::from_u64(7).as_obj());
            take()
        };
        let maker = run(Box::new({
            let kept = kept.clone();
            move || {
                give(kept.get());
                count_taken(7);
            }
        }));
        let so_far = maker.run(so_far).unwrap();
        let g = name_hash(name("g").as_obj());
        let taker = run(Box::new(move || as_well(&so_far)));
        for (who, knows) in [(taker, true), (maker, true), (Session::new(), false)] {
            let kept = kept.clone();
            let its = who.run(move || asks(kept)).unwrap();
            assert_eq!(its.names.contains(&g), knows);
            assert_eq!(!its.whole.is_empty(), knows, "{:?}", its.whole);
        }
        // (another number in the same place is no count)
        let other = run(Box::new(|| {
            count_taken(7);
            for n in [6, 8] {
                count_read(Nat::from_u64(n).as_obj());
            }
        }));
        assert!(other.run(take).unwrap().whole.is_empty());
    }

    /// spec 043 FR34: who's asked for a module's part of a program's table has asked for what the module has under each name that this table got entries by, in this run
    /// or in the one that made its import; and for nothing where it got none.
    #[test]
    fn a_program_s_table_goes_by_the_names_that_it_got_entries_by() {
        begin();
        let (maker, taker) = (Session::new(), Session::new());
        maker
            .run(|| {
                placed(300, &name("mine"));
                placed(300, &name("renamed"));
                placed(301, &name("another"));
            })
            .unwrap();
        let so_far = maker.run(so_far).unwrap();
        taker
            .run(move || {
                as_well(&so_far);
                placed(300, &name("again"));
            })
            .unwrap();
        let asks = |run: &std::sync::Arc<Session>, index: usize, module: u64| {
            run.run(move || placed_table(index, module)).unwrap();
            run.run(take).unwrap().tables
        };
        let of = |names: &[&str], module: u64| -> BTreeSet<_> {
            let its = names.iter().map(|n| (name_hash(name(n).as_obj()), module));
            its.collect()
        };
        assert_eq!(asks(&maker, 300, 7), of(&["mine", "renamed"], 7));
        let all = ["mine", "renamed", "again"];
        assert_eq!(asks(&taker, 300, EACH_MODULE), of(&all, EACH_MODULE));
        assert_eq!(asks(&taker, 302, 7), of(&[], 7));
        assert_eq!(asks(&Session::new(), 300, 7), of(&[], 7));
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
            code_of(name_hash(name("f").as_obj()));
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
            std::mem::forget(Run::begins());
            outside(None);
        };
        assert_eq!(after(Box::new(its)).1, ["something outside Lean"]);
        assert_eq!(after(Box::new(clock)), nothing());
    }

    /// spec 043 FR34: what a program was told outside Lean stands in the record, each question with what stands for its answer. A file that's another one by the end of the run, though it holds the same
    /// again, may have been read as anything, and so may one that a program got another way each time that it asked.
    #[test]
    fn what_was_told_outside_is_what_is_there_in_the_end() {
        begin();
        let dir = std::env::temp_dir().join(format!("slean-asked-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("file");
        let path = file.as_os_str().as_encoded_bytes();
        let write = |text: &str| {
            // (a new file in its place, which no clock is asked to tell from the last one)
            let new = dir.join("new");
            std::fs::write(&new, text).unwrap();
            std::fs::rename(&new, &file).unwrap();
        };
        let opens = || {
            let is = Seen::at(&file, true);
            outside(Some(&Event::Read { path, is }));
        };
        let variable = |says: &str| {
            let (name, value) = (b"V".as_slice(), Some(says.as_bytes()));
            outside(Some(&Event::Env { name, value }));
        };
        let session = Session::new();
        // what a run has asked, and why nothing can be said of it, where the file holds `one` as it begins
        let its = |asks: &(dyn Fn() + Sync)| {
            write("one");
            let run = || {
                let run = Run::begins();
                asks();
                run.takes()
            };
            let its = session.run(run).unwrap();
            (its.outside, Vec::from_iter(its.whole))
        };
        let holds = slean_base::hash::digest(b"one");
        let holds = ((Asks::Holds, path.to_vec()), record::answer(Some(&holds)));
        let twice = || {
            opens();
            variable("a");
            opens();
            variable("a");
        };
        assert_eq!(its(&opens), ([holds].into(), vec![]));
        assert_eq!(its(&twice).1, [""; 0]);
        let another = || {
            opens();
            write("two");
        };
        let the_same_again = || {
            opens();
            write("one");
        };
        let between = || {
            opens();
            write("two");
            opens();
        };
        let two_values = || {
            variable("a");
            variable("b");
        };
        for changed in [
            &another as &(dyn Fn() + Sync),
            &the_same_again,
            &between,
            &two_values,
        ] {
            assert_eq!(its(changed).1, [record::CHANGED]);
        }
        // (the next run begins with none of that)
        let next = || {
            opens();
            write("two");
            Run::begins().takes()
        };
        assert_eq!(session.run(next).unwrap(), Record::default());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 043 FR34: a run in which a program made a task says so, and that's no question; one in which nobody but slean's own code did, or before any program ran, doesn't.
    #[test]
    fn a_program_s_tasks_are_noted_and_ask_nothing() {
        begin();
        let run = Session::new();
        let after = |f: Box<dyn FnOnce() + Send>| {
            run.run(f).unwrap();
            let it = run.run(take).unwrap();
            assert!(it.whole.is_empty(), "{it}");
            it.races
        };
        assert!(!after(Box::new(races)));
        let its = || {
            std::mem::forget(Run::begins());
            races();
        };
        assert!(after(Box::new(its)));
        assert!(!after(Box::new(|| std::mem::forget(Run::begins()))));
    }

    /// spec 043 FR34: a run within another one takes nothing of its record, whether it has files or not, and the outer one's says that nothing can be said of it. One that ends
    /// without its files leaves nothing to the next one, which is within none.
    #[test]
    fn a_run_within_another_takes_no_record() {
        begin();
        let session = Session::new();
        let asks = |n: &str| super::name(&name(n));
        let of = |n: &str| name_hash(name(n).as_obj());
        let its = session.run(|| {
            let run = Run::begins();
            asks("before");
            let within = Run::begins();
            asks("within");
            assert_eq!(
                Vec::from_iter(within.takes().whole),
                ["another file's code, which elaborated it"]
            );
            drop(Run::begins());
            asks("behind");
            run.takes()
        });
        let its = its.unwrap();
        assert_eq!(its.names, ["before", "within", "behind"].map(of).into());
        assert_eq!(
            Vec::from_iter(its.whole),
            ["another file, which its code elaborates"]
        );
        let next = session.run(|| {
            let fails = Run::begins();
            asks("fails");
            drop(fails);
            let run = Run::begins();
            asks("next");
            run.takes()
        });
        let next = next.unwrap();
        assert_eq!((next.names, next.whole.len()), (["next"].map(of).into(), 0));
    }
}
