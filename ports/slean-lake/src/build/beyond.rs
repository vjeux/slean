//! spec 031 FR150: what a module imports beyond its source.
//!
//! A module's own code can put another import into its environment, by `importModules` and `setEnv`: then its files name modules that its source doesn't
//! (spec 014 FR99). Lake goes by the sources. So where one of those modules changes, stock Lake leaves this one and all above it as they were, and theorems
//! of the old one stand beside the new one.
//!
//! Here Lake asks a module's files which imports they name, each time that it has made them, and of files that it finds as another Lake left them. Where one
//! isn't its source's, the build is done once more ([`Known::again`]). From then on the module's `input` job gives a header that has these imports, too
//! ([`header`]), and everything goes by that: traces, setups, the order of the build, and what Lake says of circles. A note in the package's build directory
//! has them for later builds, as those of this very text of the source.
//!
//! The build comes to an end: what one command has found only gets more from pass to pass, and there are only so many modules.

#![forbid(unsafe_code)]

use crate::build::fetch;
use crate::build::job_m::{JobM, Store};
use crate::config::config_target::Finds;
use crate::plan::obs;
use crate::util::elog::Failed;
use lean_obj::external::{ExternalClass, ExternalValue};
use lean_obj::{LArray, Obj, Shared, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::lean::setup::{Import, ImportApi as _, ModuleHeader, ModuleHeaderApi as _};
use lean_types::names::{kept, object};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names;
use slean_base::part::Part;
use slean_base::shares::Shares;
use slean_base::sync::{Arc, LazyLock, Mutex, MutexGuard};
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};

/// The directory of these notes in a package's build directory, a file for each module that has one.
const DIR: &str = "slean-imports";

/// An import: the module, and whether it's by `import all`, `public import` and `meta import`.
type Imported = (names::Name, [bool; 3]);

/// A module, by its package's key and its name.
type Which = [names::Name; 2];

/// Lake's hash of the text of a source.
type Source = u64;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

fn which(m: &Obj) -> Which {
    [field(field(field(m, 0), 0), 2), field(m, 1)].map(|name| kept(Name::cast_ref(name)))
}

/// The directory of the notes of the module `m`'s package.
fn notes_beside(m: &Obj) -> PathBuf {
    let build = crate::config::package::build_dir(crate::config::module::module_pkg(m));
    PathBuf::from(build.to_string().as_str()).join(DIR)
}

/// What the note of a module is called there.
fn file_of([_, name]: &Which) -> String {
    slean_base::hash::hex(&slean_base::hash::digest(name.to_string().as_bytes()))
}

/// Those of `wants` that none of `has` gives, with all that it's asked for.
fn beyond(has: &[Imported], wants: &[Imported]) -> Vec<Imported> {
    // (a library's own root imports thousands)
    let mut there: FxHashMap<&names::Name, Vec<[bool; 3]>> = FxHashMap::default();
    for (module, how) in has {
        there.entry(module).or_default().push(*how);
    }
    let gives = |has: &[bool; 3], wants: &[bool; 3]| has.iter().zip(wants).all(|(h, w)| *h || !w);
    let is_new = |(module, wants): &&Imported| {
        let its = there.get(module);
        !its.is_some_and(|its| its.iter().any(|has| gives(has, wants)))
    };
    wants.iter().filter(is_new).cloned().collect()
}

// ----- What's written down of a module -----

/// `imports`, as those of a module of the text `source`.
fn written(source: Source, imports: &[Imported]) -> String {
    let mut all = format!("{source:016x}\n");
    for (module, how) in imports {
        let how = how.map(|is| if is { '1' } else { '0' });
        all.extend(how);
        all.push_str(&format!(" {module}\n"));
    }
    all
}

/// What [`written`] has written of that text; none of another one, or where it's no such note.
fn read(note: &str, source: Source) -> Option<Vec<Imported>> {
    let mut lines = note.lines();
    if lines.next()? != format!("{source:016x}") {
        return None;
    }
    let import = |line: &str| {
        let (how, module) = line.split_once(' ')?;
        let is = |c: u8| matches!(c, b'0' | b'1').then_some(c == b'1');
        let [all, exported, meta] = how.as_bytes() else {
            return None;
        };
        let how = [is(*all)?, is(*exported)?, is(*meta)?];
        Some((names::read(module)?.into_iter().collect(), how))
    };
    lines.map(import).collect()
}

// ----- What a build knows -----

/// What modules' files import besides, by the module, and by the text that it was found with.
type Found = FxHashMap<(Which, Source), Vec<Imported>>;

/// What one command has found, over all passes of its build: each only gets more, and so the build ends.
#[derive(Default)]
pub(crate) struct Known {
    found: Mutex<Found>,
    /// The notes of earlier commands that don't count any more ([`Known::again`]). Each goes, or says something else, once its module is made.
    gone: Mutex<FxHashSet<PathBuf>>,
}

/// A module whose header has more than its source.
struct Noted {
    module: Shared<Obj>,
    more: Vec<Imported>,
    /// The modules of the workspace that each of those leads to.
    leads_to: Vec<Vec<Shared<Obj>>>,
    /// The note that says so, if it isn't this command's own word.
    note: Option<PathBuf>,
}

impl Noted {
    /// Whether the build of `store` is done with the module itself: it's there with what the note says, and that doesn't change any more. (A facet of a user's can be on a circle beside it.)
    fn is_done(&self, store: &Store) -> bool {
        use crate::build::{infos, job_monad};
        let job = fetch::job_for(store, &infos::module_lean_arts(self.module.get().clone()));
        job.filter(job_monad::is_done).is_some_and(|job| {
            let result = job_monad::wait(job);
            result.ctor().expect("a JobResult").tag() == 0
        })
    }

    /// Whether the build of `store` has failed for what it has more: one of that can't be built, or none of the workspace's modules is that one, or several are.
    fn is_in_the_way(&self, store: &Store) -> bool {
        use crate::build::infos;
        let fails =
            |m: &Shared<Obj>| has_failed(store, &infos::module_export_info(m.get().clone()));
        let isnt_one = |its: &Vec<Shared<Obj>>| its.len() != 1;
        self.leads_to.iter().flatten().any(fails)
            || self.leads_to.iter().any(isnt_one)
                && has_failed(store, &infos::module_import_info(self.module.get().clone()))
    }
}

/// Whether the job of `info` has failed in the build of `store`. (Not where it may build nothing.)
fn has_failed(store: &Store, info: &Obj) -> bool {
    use crate::build::{job_basic, job_monad};
    let job = fetch::job_for(store, info).filter(job_monad::is_done);
    job.is_some_and(|job| {
        let result = job_monad::wait(job);
        let result = result.ctor().expect("a JobResult");
        let (_, wants_rebuild) = job_basic::state_flags(result.field(1));
        result.tag() == 1 && !wants_rebuild
    })
}

/// What one pass knows; kept in its store.
#[derive(Default)]
pub(crate) struct Pass {
    known: Arc<Known>,
    /// What was known as it began, and which notes didn't count any more: what's found since counts from the next one on.
    before: Found,
    gone: FxHashSet<PathBuf>,
    /// The notes that each package has, by their directory: asked once.
    there: Shares<PathBuf, Arc<FxHashSet<OsString>>>,
    noted: Shares<Which, Arc<Noted>>,
    /// Whether it has found an import that nobody knew of.
    has_found: AtomicBool,
    /// The modules on a circle that Lake has met.
    circle: Mutex<Vec<Which>>,
}

impl ExternalValue for Pass {}

impl Pass {
    fn new(known: Arc<Known>) -> Pass {
        let before = lock(&known.found).clone();
        let gone = lock(&known.gone).clone();
        Pass {
            known,
            before,
            gone,
            ..Pass::default()
        }
    }

    fn class() -> ExternalClass<Pass> {
        static CLASS: LazyLock<ExternalClass<Pass>> = LazyLock::new(ExternalClass::of);
        *CLASS
    }

    /// The notes in the directory `dir`.
    fn notes_in(&self, dir: PathBuf) -> Arc<FxHashSet<OsString>> {
        self.there.get(&dir).unwrap_or_else(|| {
            // (without the directory there's none)
            let all = obs::read_dir_names(&dir).unwrap_or_default();
            let all = Arc::new(all.into_iter().collect());
            self.there.change(dir, |its| its.or_insert(all).clone())
        })
    }

    /// What the files of the module `m`, whose source is `source`, import besides, as far as anybody knows, and the note that says so.
    fn asks(&self, m: &Obj, source: Source) -> Option<(Which, Vec<Imported>, Option<PathBuf>)> {
        // (asked of each module of a build, and hardly any has one)
        let dir = notes_beside(m);
        let notes = self.notes_in(dir.clone());
        if self.before.is_empty() && notes.is_empty() {
            return None;
        }
        let its = (which(m), source);
        if let Some(more) = self.before.get(&its) {
            return Some((its.0, more.clone(), None));
        }
        let file = file_of(&its.0);
        if !notes.contains(OsStr::new(&file)) {
            return None;
        }
        let note = dir.join(file);
        if self.gone.contains(&note) {
            return None;
        }
        let more = read(&obs::read_to_string(&note).ok()?, source)?;
        Some((its.0, more, Some(note)))
    }
}

/// Whether anybody has a note of what the module `m`'s files import besides, of whatever text of its source.
pub(crate) fn is_noted(store: &Store, m: &Obj) -> bool {
    of(store, |pass| {
        let its = which(m);
        let notes = pass.notes_in(notes_beside(m));
        notes.contains(OsStr::new(&file_of(&its)))
            || pass.before.keys().any(|(module, _)| *module == its)
    })
}

/// The pass whose store is `store`, in its object.
fn pass_in(store: &Store, known: impl FnOnce() -> Arc<Known>) -> Obj {
    fetch::kept_in(store, "beyond", || Pass::class().wrap(Pass::new(known())))
}

/// What the pass whose store is `store` knows.
fn of<R>(store: &Store, f: impl FnOnce(&Pass) -> R) -> R {
    let pass = pass_in(store, Arc::default);
    f(Pass::class().get(&pass).expect("a build's pass"))
}

impl Known {
    /// A pass begins, in the empty store `store`. Whoever has what this gives can ask of the pass once the store has gone ([`Known::again`]).
    pub(crate) fn begins(self: &Arc<Known>, store: &Store) -> Obj {
        pass_in(store, || self.clone())
    }

    /// Whether the build is to be done once more, as its `pass` in `store` has found an import that it didn't know of; or as a module has a note of an earlier
    /// command, and Lake has met a circle on which it is, or can't build what the note names, and so isn't done with it. That note doesn't count any more: what the module imported
    /// besides can have come of another module's code, which is another by now. If it does so still, it's found again, or the module says itself what's missing.
    pub(crate) fn again(pass: &Obj, store: &Store) -> bool {
        let pass = Pass::class().get(pass).expect("a build's pass");
        let circle = lock(&pass.circle).clone();
        // (Before Lean v4.35 a job doesn't say that it was canceled. So whoever waited for a module that this pass has ended has failed as if it couldn't be built, and the next pass tells.)
        let has_found = pass.has_found.load(Ordering::SeqCst);
        let mut gone = Vec::new();
        // order: they're sorted below
        pass.noted.for_each(|m, noted| {
            if let Some(note) = &noted.note
                && (circle.contains(m) || !has_found && noted.is_in_the_way(store))
                && !noted.is_done(store)
                && lock(&pass.known.gone).insert(note.clone())
            {
                gone.push(format!(
                    "warning: {}: imported {} besides what its source says, in an earlier build. Built again without that.",
                    m[1],
                    said(&noted.more)
                ));
            }
        });
        gone.sort();
        for says in &gone {
            slean_base::eprintln!("{says}");
        }
        !gone.is_empty() || has_found
    }
}

/// The modules of `imports`, for a message.
fn said(imports: &[Imported]) -> String {
    let mut all: Vec<String> = Vec::new();
    for (module, _) in imports {
        let its = format!("`{module}`");
        if !all.contains(&its) {
            all.push(its);
        }
    }
    all.join(", ")
}

/// Lake has met a circle, on which the targets `keys` are.
pub(crate) fn note_circle<'a>(store: &Store, keys: impl Iterator<Item = &'a Obj>) {
    let module = |key: &Obj| {
        let facet = key.ctor().filter(|key| key.tag() == 4)?;
        let module = facet.field(0).ctor().filter(|of| of.tag() == 2)?;
        Some([0, 1].map(|i| kept(Name::cast_ref(module.field(i)))))
    };
    let modules: Vec<Which> = keys.filter_map(module).collect();
    of(store, |pass| lock(&pass.circle).extend(modules));
}

/// The module called `name`, of the package with the key `package`, imports itself.
pub(crate) fn note_itself(store: &Store, package: &Name, name: &Name) {
    of(store, |pass| {
        lock(&pass.circle).push([kept(package), kept(name)]);
    });
}

/// The header of the module `m`, whose source is `source` and says `header`: with what the module's files import besides.
pub(crate) fn header(
    (store, ctx): (&Store, &Obj),
    m: &Obj,
    source: Source,
    header: ModuleHeader,
) -> ModuleHeader {
    of(store, |pass| {
        let Some((its, more, note)) = pass.asks(m, source) else {
            return header;
        };
        let import = |(module, [all, exported, meta]): &Imported| {
            Import::mk(object(module), *all, *exported, *meta)
        };
        let all = header.imports().iter().cloned();
        let all: Vec<Import> = all.chain(more.iter().map(import)).collect();
        let finds = Finds::of(field(ctx, 1));
        let own = object(&its[0]);
        let of_import = |(module, _): &Imported| {
            let its = finds.imported(&object(module), Some(&own));
            its.iter().cloned().map(Shared::new).collect()
        };
        let noted = Noted {
            module: Shared::new(m.clone()),
            leads_to: more.iter().map(of_import).collect(),
            more,
            note,
        };
        pass.noted.insert(its, Arc::new(noted));
        ModuleHeader::mk(LArray::from_vec(all), header.is_module())
    })
}

// ----- What a module's files say -----

/// The imports that the pack at `path` names, of the module `of` a package's, or of its own.
fn in_pack(path: &Path, of: Option<&names::Name>) -> Option<Vec<Imported>> {
    let pack = slean_pack::install::open(path).ok()?;
    let row = match of {
        Some(name) => slean_pack::held::row_of(&pack, name).ok()??,
        None => 0,
    };
    // not a Lean exception: a pack that nobody can read
    let row = pack.modules().ok()?.get(row).ok()?;
    slean_pack::adapter::imports_in(&pack, row.imports).ok()
}

/// Those that the `.olean` file `olean` names.
fn in_file(olean: &Path) -> Option<Vec<Imported>> {
    let img = slean_olean::Image::open_chain(&[olean]).ok()?;
    let all = slean_olean::module::import_statements(&img, img.root()).ok()?;
    let import = |i: slean_olean::Import| {
        let module = img.name(i.module).ok()?;
        Some((module, [i.import_all, i.is_exported, i.is_meta]))
    };
    all.into_iter().map(import).collect()
}

/// Whether the files of the module `m` that have just been made import more than its header says (`presetup` has what that does): `made` is its pack, if it's to be one. Then the
/// module isn't up to date, and its job ends ([`ends`]).
pub(crate) fn is_found(
    jm: &mut JobM<'_>,
    (m, presetup): (&Obj, &Obj),
    made: Option<&Path>,
) -> Result<bool, Failed> {
    let said = match made {
        Some(pack) => {
            let said = in_pack(pack, None);
            slean_pack::install::let_go(pack);
            said
        }
        None => in_file(&olean_of(m)),
    };
    match said {
        Some(said) => finds(jm, (m, presetup), &said, true),
        None => Err(jm
            .log
            .error("nobody can read what the module's new files import")),
    }
}

/// The same of a module that's up to date by its trace, with the artifacts `arts`. (Of a pack of its own that's known: this slean has made it, and asked then.)
pub(crate) fn is_found_there(
    jm: &mut JobM<'_>,
    (m, presetup): (&Obj, &Obj),
    arts: &Obj,
) -> Result<bool, Failed> {
    let first = field(field(arts, 0), 1);
    let first = FilePath::cast_ref(first).to_string();
    let first = Path::new(first.as_str());
    let said = if !Part::Slean.is(first) {
        in_file(first)
    } else if first.ends_with(slean_pack::cdn::install::PACK_FILE) {
        in_pack(first, Some(&kept(Name::cast_ref(field(m, 1)))))
    } else {
        return Ok(false);
    };
    // (files that can't be read are for `lean` to say so)
    said.map_or(Ok(false), |said| finds(jm, (m, presetup), &said, false))
}

fn olean_of(m: &Obj) -> PathBuf {
    let olean = crate::config::module::file(m, Part::Olean);
    PathBuf::from(olean.to_string().as_str())
}

/// Whether `import` leads to a module of Lean's own library: a trace has Lean itself.
fn is_leans(jm: &JobM<'_>, m: &Obj, (module, _): &Imported) -> bool {
    use crate::build::{native_slean::names_of, nobodys};
    let (ws, own) = (field(jm.ctx, 1), field(field(field(m, 0), 0), 2));
    let (module, own) = (object(module), Name::cast_ref(own));
    let built = Finds::of(ws).imported(&module, Some(own));
    built.is_empty() && nobodys::is_leans(&module, (ws, &names_of(jm.store())))
}

/// Whether the module `m`, whose files name the imports `named`, has another header than these say: it lacks one, or (`is_new`: the files have just been made) an earlier build's note says
/// too much. Then the next pass knows better, and so do later builds, by the module's note.
fn finds(
    jm: &mut JobM<'_>,
    (m, presetup): (&Obj, &Obj),
    named: &[Imported],
    is_new: bool,
) -> Result<bool, Failed> {
    // (`directImports`: before Lean v4.36 there's no `irSigTrace` in front of it)
    let header = LArray::<Obj>::cast_ref(field(presetup, 3)).iter();
    let has = header.map(|import| {
        let i = Import::cast_ref(field(import, 0));
        let how = [i.import_all(), i.is_exported(), i.is_meta()];
        (kept(i.module()), how)
    });
    let has: Vec<Imported> = has.collect();
    let mut new = beyond(&has, named);
    new.retain(|import| !is_leans(jm, m, import));
    // (asked of each module, and as a rule there's none)
    let has_gone = of(jm.store(), |pass| !pass.gone.is_empty());
    if new.is_empty() && !is_new && !has_gone {
        return Ok(false);
    }
    let its = which(m);
    let note = notes_beside(m).join(file_of(&its));
    let (noted, is_gone) = of(jm.store(), |pass| {
        (pass.noted.get(&its), pass.gone.contains(&note))
    });
    // (the source's own stand first)
    let before = noted.as_ref().map_or(&[][..], |noted| &noted.more);
    let mut now = beyond(&has[..has.len() - before.len()], named);
    now.retain(|import| !is_leans(jm, m, import));
    let gone = beyond(&now, before);
    // (what this very command has found stays, or it might never end)
    let is_own = noted.as_ref().is_none_or(|noted| noted.note.is_none());
    if new.is_empty() && (is_own || gone.is_empty() || !is_new) {
        if is_gone && noted.is_none() {
            // (the module is there without what that says)
            obs::mutate("remove", &note);
            let _ = std::fs::remove_file(&note);
        }
        return Ok(false);
    }
    let source = crate::build::module_imports::source_read(jm, m)?;
    of(jm.store(), |pass| {
        let mut found = lock(&pass.known.found);
        let all = found.entry((its.clone(), source)).or_default();
        all.extend(beyond(all, &now));
        now = all.clone();
        pass.has_found.store(true, Ordering::SeqCst);
    });
    let says = written(source, &now);
    obs::mutate("write", &note);
    // (where nobody can write it, each later build finds the same)
    let _ = match now.is_empty() || read(&says, source).as_ref() != Some(&now) {
        true => std::fs::remove_file(&note),
        false => slean_base::replace::replace_file(&note, says.as_bytes()),
    };
    let what = match new.is_empty() {
        false => format!(
            "imports {} besides what its source says, and is built again behind that",
            said(&new)
        ),
        true => format!(
            "imports {} besides what its source says no more, and is built again without that",
            said(&gone)
        ),
    };
    // (all that its job says: whatever the module said, it says again)
    jm.log.cut(0);
    jm.log.push(crate::util::elog::INFO, &what);
    Ok(true)
}

/// The end of the job of a module that [`is_found`] is right of: none of those above it begins.
pub(crate) fn ends(jm: &JobM<'_>) -> Failed {
    Failed(jm.log.pos())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn import(module: &str, how: [bool; 3]) -> Imported {
        (names::read(module).unwrap().into_iter().collect(), how)
    }

    /// spec 031 FR150: a note says of the text that it was written for what was written, and nothing of another one; what's no note says nothing.
    #[test]
    fn a_note_is_of_one_text() {
        let all = [
            import("A.B", [true, false, false]),
            import("«a b».«C.D»", [false, true, true]),
        ];
        let note = written(7, &all);
        assert_eq!(read(&note, 7).unwrap(), all);
        assert_eq!(read(&note, 8), None);
        for bad in ["", "0", "0000000000000007\n12 A", "0000000000000007\n100"] {
            assert_eq!(read(bad, 7), None, "{bad}");
        }
    }

    /// spec 031 FR150: an import is the source's if the source has it with all that it's asked for.
    #[test]
    fn what_is_beyond_a_source() {
        let public = import("A", [false, true, false]);
        let all = import("A", [true, false, false]);
        let other = import("B", [false, false, false]);
        let less = import("A", [false, false, false]);
        assert_eq!(beyond(std::slice::from_ref(&public), &[less.clone()]), []);
        let wants = [public.clone(), all.clone(), other.clone()];
        assert_eq!(beyond(&[public], &wants), [all, other]);
    }
}
