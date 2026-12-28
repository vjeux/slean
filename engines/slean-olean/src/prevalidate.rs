//! spec 017 FR28: the region files of an import validated ahead of the walk that reads them, when that finds files no earlier
//! process validated (a first import after an install or a build: every region file of the closure is walked once, spec 017 FR22,
//! and the walk did it one file after the other: 11.3 s before the first command of Mathlib's Order/Filter/Basic on a fresh
//! toolchain, where the next run took 0.42 s; elaborator core, Dec 15).
//!
//! slean-olean-abi's reader registers the function that validates a module's region files from disk
//! and records them ([`set_validator`]: its `parts_validate`), and says which files it walks that no earlier process had
//! validated ([`is_new`]). slean-env's import walk hands in the files of the modules that such a module imports ([`was_new`], [`Ahead::submit`]), and reads them
//! afterwards as recorded. Whoever validated a module's files did so in an import of it, which came to those of the modules below it, too: so a warm import hands in
//! nothing, and one with a few new modules what these import.
//!
//! The walk is depth first and learns a module's imports only once it has read the module. So each chain of files is a piece of
//! work (spec 010 FR116) that first hands in those of the modules which its module imports ([`imported_chains`]), and is then
//! validated: the closure is discovered ahead of the walk. A file is walked by one thread: the walk waits for one that somebody is
//! validating, and takes one that nobody has begun itself ([`before_walk`]). When the walk ends, a module missing included, so does
//! all that was handed in for it ([`Ahead`]): what the import leaves of its files is the program's to change (spec 003 FR17).

use crate::archive::path_key;
use slean_base::desks::{self, Kind, Later};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names::Name;
use slean_base::part::Part;
use slean_base::shares::Shares;
use slean_base::sync::{Arc, Mutex, MutexGuard, OnceLock};

/// Validates a chain of region files (a module's `.olean` parts, or its `.ir.sig` then `.ir`), each
/// over the earlier ones, and records the ones that validate.
pub type Validator = fn(&[&str]) -> Result<(), String>;

static VALIDATOR: OnceLock<Validator> = OnceLock::new();

/// Registers the reader's validator (the first registration stays).
pub fn set_validator(f: Validator) {
    let _ = VALIDATOR.set(f);
}

/// The files of this process that no earlier one had validated.
#[derive(Default)]
struct New {
    /// The first file of each chain that somebody has begun, or will, and each file that the reader walked itself, by [`path_key`]: the record has what's right of it. (Each
    /// import asks for each of its modules, and a build has many at once: so in shares, spec 010 FR117.)
    seen: Shares<u128, ()>,
    chains: Mutex<Chains>,
}

/// (None in most processes: nothing is new there.)
static NEW: OnceLock<New> = OnceLock::new();

fn key(path: &str) -> u128 {
    path_key(path.as_bytes())
}

/// The reader walks the region file `path`, which no earlier process had validated.
pub fn is_new(path: &str) {
    let new = NEW.get_or_init(Default::default);
    new.seen.insert(key(path), ());
}

/// Whether that's so of the first of a module's files, or it was handed in.
pub fn was_new(path: &str) -> bool {
    NEW.get()
        .is_some_and(|new| new.seen.get(&key(path)).is_some())
}

/// Where an import's walk finds the first of a module's `.olean` files.
pub type Finder = dyn Fn(&Name) -> Option<std::path::PathBuf> + Send + Sync;

/// The modules that the module of `olean` imports. The file is read with the decoder, whose every access is bounds
/// checked: one not validated yet gives no imports when malformed, and the walk's own read of it
/// refuses it (spec 017 FR22).
fn imported(olean: &str) -> Vec<Name> {
    let names = || {
        let part = crate::image::Part::open(std::path::Path::new(olean)).ok()?;
        let img = crate::image::Image::from_parts(vec![part]).ok()?;
        let data = crate::module::ModuleData::read(&img, img.root()).ok()?;
        crate::closure::imports_of(&img, &data).ok()
    };
    names().unwrap_or_default()
}

/// The chains of region files of the modules the module of `olean` imports, as the walk finds
/// them on the search path (the `.olean`, then its `.server` and `.private` parts that exist; the
/// `.ir.sig` then the `.ir`), but for those that `known` says are known.
pub fn imported_chains(
    find: &Finder,
    olean: &str,
    known: impl Fn(&Name) -> bool,
) -> Vec<Vec<String>> {
    let mut names = imported(olean);
    names.retain(|m| !known(m));
    let text = |p: &std::path::Path| p.to_string_lossy().into_owned();
    let mut chains = Vec::new();
    for m in names {
        let Some(o) = find(&m) else {
            continue;
        };
        let data = Part::DATA.map(|p| p.beside(&o));
        chains.push(
            data.iter()
                .filter(|p| p.is_file())
                .map(|p| text(p))
                .collect(),
        );
        let ir: Vec<String> = Part::CODE
            .map(|p| p.beside(&o))
            .into_iter()
            .take_while(|p| p.is_file())
            .map(|p| text(&p))
            .collect();
        if !ir.is_empty() {
            chains.push(ir);
        }
    }
    chains
}

/// Region files that are validated together, handed in.
struct Chain {
    files: Arc<[String]>,
    its: Later<()>,
}

/// What was handed in for the walks under way, by whichever.
#[derive(Default)]
struct Chains {
    /// The chain that each file is in.
    of: FxHashMap<String, (Arc<Chain>, Arc<Walk>)>,
    /// How many were, by all of them.
    count: u64,
}

impl New {
    fn chains(&self) -> MutexGuard<'_, Chains> {
        self.chains.lock().unwrap_or_else(|e| e.into_inner())
    }
}

/// An import's walk. Once this is dropped, however the walk ended, nobody reads a file that was handed in for it any more: what nobody has begun is given up, and what
/// somebody is at waited for.
#[derive(Default)]
pub struct Ahead(Arc<Walk>);

#[derive(Default)]
struct Walk {
    /// How it finds the files of a module, made for the first that comes.
    finder: OnceLock<Box<Finder>>,
    its: Mutex<Its>,
}

#[derive(Default)]
struct Its {
    chains: Vec<Arc<Chain>>,
    /// The modules that its modules import, whose files were looked for: most are imported by many.
    looked_for: FxHashSet<Name>,
    is_over: bool,
}

impl Ahead {
    /// Hands in the chains of region files `chains` to be validated ahead of the walk. `finder`: how that finds the files of the modules which these modules import.
    pub fn submit<F>(&self, chains: Vec<Vec<String>>, finder: impl FnOnce() -> F)
    where
        F: Fn(&Name) -> Option<std::path::PathBuf> + Send + Sync + 'static,
    {
        if VALIDATOR.get().is_some() {
            self.0.finder.get_or_init(|| Box::new(finder()));
            self.0.hands_in(chains);
        }
    }
}

impl Drop for Ahead {
    fn drop(&mut self) {
        let its = {
            let mut its = self.0.its();
            its.is_over = true;
            std::mem::take(&mut its.chains)
        };
        its.iter().for_each(|chain| chain.ends());
    }
}

impl Walk {
    fn its(&self) -> MutexGuard<'_, Its> {
        self.its.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Each once a process, by its first file.
    fn hands_in(self: &Arc<Walk>, all: Vec<Vec<String>>) {
        let new = NEW.get_or_init(Default::default);
        // (the walk goes depth first, and comes to the first of them next)
        for files in all.into_iter().rev() {
            let Some(first) = files.first().map(|f| key(f)) else {
                continue;
            };
            let chain = {
                let mut chains = new.chains();
                if new.seen.insert(first, ()).is_some() {
                    continue;
                }
                chains.count += 1;
                let files: Arc<[String]> = files.into();
                let (walk, of) = (self.clone(), files.clone());
                // (so what was handed in last it comes to first)
                let kind = Kind::ranked(chains.count).ahead();
                let its = desks::later(kind, move || walk.validates(&of));
                let chain = Arc::new(Chain { files, its });
                for f in chain.files.iter() {
                    let its = (chain.clone(), self.clone());
                    chains.of.insert(f.clone(), its);
                }
                chain
            };
            let mut its = self.its();
            if its.is_over {
                // (the walk's end didn't see it, and waits for whoever hands it in)
                drop(its);
                chain.ends();
            } else {
                its.chains.push(chain);
            }
        }
    }

    /// The files of the modules that the module of `files` imports, for others to take while these are validated. (Its imports are read once more for that: only for somebody.)
    fn hands_in_what_it_imports(self: &Arc<Walk>, files: &[String]) {
        if !desks::is_anybody_free() {
            return;
        }
        let known = |m: &Name| !self.its().looked_for.insert(m.clone());
        if Part::Olean.is(files[0].as_ref())
            && let Some(find) = self.finder.get()
        {
            self.hands_in(imported_chains(find, &files[0], known));
        }
    }

    fn validates(self: &Arc<Walk>, files: &[String]) {
        self.hands_in_what_it_imports(files);
        if let Some(f) = VALIDATOR.get() {
            let files: Vec<&str> = files.iter().map(String::as_str).collect();
            // A chain that does not validate is refused again by the import's own read, with its
            // message: nothing to report here.
            let _ = f(&files);
        }
    }
}

impl Chain {
    /// Its walk is over: nobody begins it any more, whoever is at it is waited for, and nobody finds it here.
    fn ends(&self) {
        let is_unread = self.its.gives_up();
        let new = NEW.get_or_init(Default::default);
        let mut chains = new.chains();
        for f in self.files.iter() {
            chains.of.remove(f);
        }
        if is_unread {
            // (for a later walk)
            new.seen.remove(&key(&self.files[0]));
        }
    }
}

/// spec 017 FR28: before the import walk walks the region file `path` itself (no record of it). `true`: somebody has validated its chain meanwhile, and the record may
/// have it now; one who's at it is waited for. `false`: the walk validates it as it reads it, and nobody else begins to.
pub fn before_walk(path: &str) -> bool {
    let its = |new: &New| new.chains().of.get(path).cloned();
    let Some((chain, walk)) = NEW.get().and_then(its) else {
        return false;
    };
    // (one that's over is of a walk that a stopped session left in the middle, which never ends: nothing more is handed in for it)
    let is_the_walk_s = !chain.its.is_over() && chain.its.gives_up();
    if is_the_walk_s {
        walk.hands_in_what_it_imports(&chain.files);
    }
    !is_the_walk_s
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static AT_IT: AtomicUsize = AtomicUsize::new(0);
    static VALIDATED: Mutex<Vec<String>> = Mutex::new(Vec::new());
    /// The files whose chains wait here until they're let go.
    static HELD: Mutex<Vec<String>> = Mutex::new(Vec::new());

    fn validates(files: &[&str]) -> Result<(), String> {
        AT_IT.fetch_add(1, Ordering::SeqCst);
        VALIDATED.lock().unwrap().push(files[0].into());
        while HELD.lock().unwrap().iter().any(|f| f == files[0]) {
            std::thread::yield_now();
        }
        AT_IT.fetch_sub(1, Ordering::SeqCst);
        Ok(())
    }

    fn times(file: &str) -> usize {
        let all = VALIDATED.lock().unwrap();
        all.iter().filter(|f| *f == file).count()
    }

    fn is_held(file: &str) -> bool {
        HELD.lock().unwrap().iter().any(|f| f == file)
    }

    /// `f`, while the chain of `file` is let go a little later: whether it was by the time that `f` returned.
    fn waits_for<R>(file: &str, f: impl FnOnce() -> R) -> (R, bool) {
        slean_base::sync::scope(|s| {
            let go = s.spawn(|| {
                std::thread::sleep(std::time::Duration::from_micros(300));
                HELD.lock().unwrap().retain(|f| f != file);
            });
            let r = f();
            let let_go = !is_held(file);
            go.join().unwrap();
            (r, let_go)
        })
    }

    fn nothing_found() -> impl Fn(&Name) -> Option<std::path::PathBuf> {
        |_| None
    }

    /// spec 017 FR28: the walk goes depth first, so it comes to the first of what a module imports next, and that's begun first. And one whose run was stopped in the
    /// middle of its walk, which never ends, gets nothing more: whoever comes to a file of its reads that himself.
    #[test]
    fn the_first_of_them_is_begun_first() {
        // (in a process of its own: it goes by how many threads there are, and by what none of the other tests hands in)
        let alone = slean_base::env::SLEAN_INTERNAL_TEST_ALONE;
        if !alone.is_set() {
            let me = "prevalidate::tests::the_first_of_them_is_begun_first";
            let mut c = std::process::Command::new(std::env::current_exe().unwrap());
            c.args(["--exact", me, "--nocapture", "--test-threads=1"]);
            let out = c.env(alone.name, "1").output().unwrap();
            let said = [out.stdout, out.stderr].map(|o| String::from_utf8_lossy(&o).into_owned());
            let is_right = out.status.success() && said[0].contains("running 1 test");
            assert!(is_right, "{}", said.concat());
            return;
        }
        set_validator(validates);
        slean_base::concurrency::set_budget(2);
        let hold = |file: &str| HELD.lock().unwrap().push(file.into());
        let lets_go = |file: &str| HELD.lock().unwrap().retain(|f| f != file);
        let until = |is_so: &dyn Fn() -> bool| {
            let from = std::time::Instant::now();
            while !is_so() {
                assert!(from.elapsed().as_secs() < 60, "nobody comes");
                std::thread::yield_now();
            }
        };
        // (the one other thread is at something until all are there)
        hold("first");
        let ahead = Ahead::default();
        ahead.submit(vec![vec!["first".into()]], nothing_found);
        until(&|| times("first") == 1);
        let names = ["a", "b", "c", "d"];
        ahead.submit(names.map(|n| vec![n.into()]).into(), nothing_found);
        lets_go("first");
        until(&|| times("d") == 1);
        assert_eq!(VALIDATED.lock().unwrap()[1..], names);
        drop(ahead);
        // a run that's stopped while its walk has one that nobody has begun
        hold("held");
        let run = desks::Run::new(|| None);
        let before = desks::in_run(Some(run.clone()));
        let ahead = Ahead::default();
        ahead.submit(vec![vec!["held".into()]], nothing_found);
        // (the one other thread is at that before there's the next one, which it would take first)
        until(&|| times("held") == 1);
        ahead.submit(vec![vec!["left".into()]], nothing_found);
        desks::in_run(before);
        run.is_lost();
        let of = |file: &str| NEW.get().unwrap().chains().of.get(file).cloned();
        let (chain, walk) = of("left").expect("its walk hasn't ended");
        assert!(chain.its.is_over());
        assert!(
            before_walk("left"),
            "whoever comes looks into the record, and then reads it"
        );
        assert_eq!(walk.its().chains.len(), 2);
        lets_go("held");
        drop(ahead);
        assert!(of("left").is_none());
    }

    /// spec 017 FR28, spec 003 FR17: a file is walked by one thread, whoever comes to it first, and the import walk waits for one that another is at.
    /// Once the walk has ended nobody reads a file of its, and one that nobody had begun can be validated for a later walk.
    #[test]
    fn a_file_is_walked_once_and_by_nobody_after_the_end() {
        set_validator(validates);
        // (another thread is there, however few processors there are)
        slean_base::concurrency::set_budget(slean_base::concurrency::budget().max(2));
        let begun = |file: &str| {
            let from = std::time::Instant::now();
            while times(file) == 0 {
                assert!(from.elapsed().as_secs() < 60, "nobody began {file}");
                std::thread::yield_now();
            }
        };
        for round in 0..200 {
            let ahead = Ahead::default();
            let name = |i: usize| format!("{round}-{i}.ir");
            let (held, second, all) = (name(0), name(1), 3 + round % 40);
            let chain = |i: usize| vec![name(i), name(i) + "+"];
            // (one is held at a time: with two threads there's one besides this one)
            HELD.lock().unwrap().push(second.clone());
            ahead.submit((1..all).map(chain).collect(), nothing_found);
            // the walk comes to the last one first, by its second file: somebody has done it, or it's the walk's
            let last = name(all - 1);
            let by_another = before_walk(&(last.clone() + "+"));
            // then to one that somebody is at
            begun(&second);
            let (by_that, let_go) = waits_for(&second, || before_walk(&second));
            assert!(by_that && let_go, "the walk went on under a reader");
            assert!(!before_walk("not handed in"));
            // and it ends while one is held, that it found last
            HELD.lock().unwrap().push(held.clone());
            ahead.submit(vec![chain(0)], nothing_found);
            begun(&held);
            let ((), let_go) = waits_for(&held, || drop(ahead));
            assert!(let_go, "the walk ended under a reader");
            assert_eq!(AT_IT.load(Ordering::SeqCst), 0);
            let after = VALIDATED.lock().unwrap().len();
            std::thread::sleep(std::time::Duration::from_micros(200));
            let now = VALIDATED.lock().unwrap().len();
            assert_eq!(now, after, "one was begun after the end");
            let each = (0..all).map(|i| times(&name(i)));
            assert!(each.clone().all(|n| n <= 1));
            assert_eq!(times(&last), usize::from(by_another), "twice, or by nobody");
            assert!(!before_walk(&last), "known after the end");
            // one that nobody had come to is validated for the next walk
            let is_done = |i: &usize| times(&name(*i)) == 1 || *i == all - 1;
            let left: Vec<usize> = (0..all).filter(|i| !is_done(i)).collect();
            let next = Ahead::default();
            next.submit((0..all).map(chain).collect(), nothing_found);
            left.iter().for_each(|i| begun(&name(*i)));
            drop(next);
            assert!((0..all).all(|i| is_done(&i)));
        }
    }
}
