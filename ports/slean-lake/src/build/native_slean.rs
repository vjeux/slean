//! spec 017 FR45: Lake's own module build in native mode (the default: not `SLEAN_PACK=0`), on
//! [`crate::slean_files`]: a module is built as its
//! own `.slean` and found where `lean` finds it (its own `.slean`, or the pack that an install left in
//! its library directory); its artifacts are that file, hashed as its parts (the `.olean` files' bytes), so
//! that the traces are Lake's and importers' `--setup` names the file in Lake's shape.

use crate::build::kept::Known;
use crate::build::lake_workers::setup::Setup;
use crate::build::module_hash::{ModuleHash, PartHash};
use crate::config::module as md;
use crate::slean_files::{self, Held};
use lean_obj::{LString, Obj};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};
use slean_base::file::{FileId, Place};
use slean_base::names::Name;
use slean_base::part::Part;
use slean_base::sync::{Arc, OnceLock};
use slean_base::toolchain::Toolchain;
use slean_pack::changes::View;
use slean_pack::grown::Seen;
use std::collections::HashMap;
use std::path::{Path, PathBuf};

/// Whether this process builds natively.
pub fn enabled() -> bool {
    static E: OnceLock<bool> = OnceLock::new();
    // With this slean's `lean` only: stock Lean's cannot write `.slean` files.
    *E.get_or_init(|| toolchain().is_some_and(|t| slean_files::from_env_for(&t)))
}

fn path(f: &FilePath) -> PathBuf {
    PathBuf::from(f.to_string().as_str())
}

/// The toolchain whose `lean` builds the modules (asked once: spec 031 FR85 step 2.1, `held` asks for
/// every module three times a build).
pub(crate) fn toolchain() -> Option<Toolchain> {
    static IT: OnceLock<Option<Toolchain>> = OnceLock::new();
    IT.get_or_init(|| crate::config::install_path::lean_root(None))
        .clone()
}

/// Whether the modules this process builds are this slean's (spec 017 FR73): the `lean` it builds with is
/// its own ([`Toolchain::is_own`]), whether that writes packs or, under `SLEAN_PACK=0`, `.olean` files.
pub fn own_lean() -> bool {
    static E: OnceLock<bool> = OnceLock::new();
    *E.get_or_init(|| toolchain().is_some_and(|t| t.is_own()))
}

/// The module whose `.olean` is `olean`, under its library directory `lib`.
fn module_at(lib: &Path, olean: &Path) -> Option<Name> {
    slean_base::modname::of_path(&olean.strip_prefix(lib).ok()?.with_extension(""))
}

/// The pack that module `m` is in, in native mode (`slean_pack::held`), and its name: as `lean` reads it from its package's
/// library directory, and never from another one's, whose modules may have the same names.
pub fn held(m: &Obj) -> Option<(Held, Name)> {
    if !enabled() {
        return None;
    }
    let lib = path(&crate::config::package::lean_lib_dir(md::module_pkg(m)));
    let olean = path(&md::olean_file(m.clone()));
    let name = module_at(&lib, &olean)?;
    Some((slean_pack::held::find(&lib, &name)?, name))
}

/// spec 017 DEC-12: module `m`, whose outputs were removed, out of the package pack holding it, if one
/// does (`slean_pack::held::hide`).
pub fn hide(m: &Obj) -> std::io::Result<()> {
    built_into(m);
    let lib = path(&crate::config::package::lean_lib_dir(md::module_pkg(m)));
    match module_at(&lib, &path(&md::olean_file(m.clone()))) {
        Some(name) => slean_files::hide(&lib, &name),
        None => Ok(()),
    }
}

/// This process builds module `m`, or puts it there from Lake's artifact cache ([`ended_well`]).
pub fn built_into(m: &Obj) {
    let lib = path(&crate::config::package::lean_lib_dir(md::module_pkg(m)));
    let mut into = BUILT_INTO.lock().unwrap_or_else(|e| e.into_inner());
    into.insert(lib);
}

/// The packages' directories of modules that this process builds modules into ([`ended_well`]).
static BUILT_INTO: slean_base::sync::Mutex<std::collections::BTreeSet<PathBuf>> =
    slean_base::sync::Mutex::new(std::collections::BTreeSet::new());

/// spec 017 FR73: the build ended well, so what another slean made of whole packages goes where this one built modules. (Not
/// before: whoever stops the first build after an upgrade and goes back finds what was there.)
pub(super) fn ended_well() {
    let into = std::mem::take(&mut *BUILT_INTO.lock().unwrap_or_else(|e| e.into_inner()));
    for dir in into {
        slean_pack::held::remove_others(&dir);
    }
}

/// The `.slean` path `lean -o` writes module `m` to in native mode, in place of its `.olean`.
pub fn output_file(olean: &FilePath) -> FilePath {
    slean_lean::data::util::path::part_beside(olean, Part::Slean)
}

/// Module `m`'s own `.slean` is about to go ([`slean_pack::install::let_go`]). (Lake before v4.36.0 has just read there which hashes a
/// build that fails is to leave.)
pub fn let_go(m: &Obj) {
    slean_pack::install::let_go(&path(&output_file(&md::olean_file(m.clone()))));
}

/// What an earlier build may have left of the module whose first `.olean` file would be `olean`, and its setup file `setup`,
/// which a native build removes before it writes the module's `.slean`: the files of the `parts` that this will hold, and
/// what stock Lake wrote of its builds. While one of these is there, the `.slean` isn't the module
/// (`slean_pack::held::own_by`).
pub fn left_of_before(olean: &FilePath, setup: &FilePath, parts: &[Part]) -> Vec<PathBuf> {
    let (olean, setup) = (path(olean), path(setup));
    let mut files = vec![Part::Trace.beside(&olean), setup];
    for part in parts {
        let file = part.beside(&olean);
        files.push(file.with_added_extension("hash"));
        files.push(file);
    }
    files
}

/// spec 043 FR34: where a copy of the module's own pack `own` is while it's made anew, for its comparison with the new one. It stays there if it isn't
/// made: the next build that makes it takes that one.
pub(crate) fn last_of(own: &Path) -> PathBuf {
    own.with_added_extension("last")
}

/// The module's own pack as a build made it that ended well: `own`, whose trace, which would be at `trace`, is there; else the copy.
pub(crate) fn last_made(own: &Path, trace: &Path) -> PathBuf {
    match crate::build::common::is_recorded(trace) && own.is_file() {
        true => own.to_path_buf(),
        false => last_of(own),
    }
}

/// spec 043 FR39: whether somebody has edited the module, whose own pack `last` was when it was built last: its trace names no input with the hash `source`, which its text has
/// now. (Where only modules below it are others, or its options are, nothing that its commands left can be given back.)
fn is_edited(last: &Path, trace: &Path, source: u64) -> bool {
    let is_named = || {
        let text = slean_pack::lake_traces::trace_in(last, trace)?;
        let saved = crate::build::common::saved(&text)?;
        Some(crate::build::common::has_input(&saved, source))
    };
    is_named() == Some(false)
}

/// What becomes of what there is of a module whose turn has come to be built ([`goes`]).
pub(crate) enum Went {
    /// It has no outputs any more, in a pack or in files of its own: that's what its build begins with.
    Gone(Gone),
    /// The module is its own `.slean`, which is this file, and stays as it is.
    Stays(Place),
}

/// spec 017 DEC-12, FR77: a module that has no outputs any more.
pub(crate) struct Gone {
    /// Whether it was in a pack before.
    pub(crate) was_there: bool,
    /// The file that was its own pack, and stands there still, as none.
    left: Option<Place>,
}

impl Gone {
    /// The module wasn't made: what's left of the file goes, by the file itself, so never what another build has put in its place since. (Windows keeps it as long as somebody has it mapped.)
    pub(crate) fn stays_gone(&self, m: &Obj) {
        let own = path(&output_file(&md::olean_file(m.clone())));
        let there = std::fs::File::options().write(true).open(&own).ok();
        let is_it = |file: &std::fs::File| {
            let place = slean_olean::file::place_of(file).ok()?;
            (Some(place) == self.left).then_some(())
        };
        if let Some(file) = there.filter(|file| is_it(file).is_some()) {
            crate::plan::obs::mutate("write", &own);
            let _ = file.set_len(0);
        }
    }
}

/// spec 017 FR77: the module `m`, whose trace would be at `trace`, has no outputs from now on; but if it's its own `.slean`, and what its trace says, with which file that is, is something that
/// `stays` takes, it's left as it is. What goes is the very file that was looked at, by one byte in it, never what's at the path by then: another build may have put its own there
/// meanwhile, and that's looked at in its turn.
pub(crate) fn goes(
    m: &Obj,
    trace: &Path,
    stays: impl Fn(&str, Place) -> bool,
) -> Result<Went, IoError> {
    use slean_olean::file::{place_at, place_of};
    use slean_pack::lake_traces::{Ended, end, own_key, written_elsewhere};
    let own = path(&output_file(&md::olean_file(m.clone())));
    let failed =
        |e: std::io::Error| IoError::user_error(LString::new(&format!("{}: {e}", own.display())));
    let open = |writes| std::fs::File::options().read(true).write(writes).open(&own);
    let last = crate::build::kept::is_on().then(|| last_of(&own));
    let mut was_there = false;
    // (each round has another file, which another build has put there since)
    let (is_to_be_replaced, left) = loop {
        // (what this process knows of the module's records may be from before)
        written_elsewhere(trace);
        // (what a link leads to is somebody else's: only the link goes)
        let is_a_link = std::fs::symlink_metadata(&own).is_ok_and(|md| md.is_symlink());
        let old = open(!is_a_link).or_else(|_| open(false));
        // (asked once the file is open: what another build puts there from now on is another file, and looked at in its turn)
        let there = held(m).map(|(held, _)| held);
        was_there |= there.is_some();
        let old = match old {
            Ok(old) => old,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && !is_a_link => {
                break (false, None);
            }
            // (nobody may look at it, or it leads nowhere)
            Err(_) => break (true, None),
        };
        let place = place_of(&old).map_err(failed)?;
        // (stock Lake may have taken the module over since: then the file is no version of it, whatever it says)
        let is_it = matches!(there, Some(Held::Own(_)));
        let stays = |says: &str| is_it && stays(says, place);
        // (a package with directories of its own has its records in files: FR60)
        let is_beside = own_key(trace).is_none();
        let beside = is_beside.then(|| crate::plan::obs::read_to_string(trace));
        let is_kept = beside.is_some_and(|says| says.is_ok_and(|says| stays(&says)));
        let last = last.as_deref().filter(|_| is_it);
        let ended = match is_kept {
            true => Ended::Stays,
            false => end(old, (&own, trace, last), stays).map_err(failed)?,
        };
        let place = match ended {
            Ended::Stays => return Ok(Went::Stays(place)),
            Ended::Is(place) => place,
            Ended::Cannot => place,
        };
        match (ended, place_at(&own)) {
            (_, Ok(now)) if now != place => {}
            (Ended::Cannot, Ok(_)) => break (true, None),
            _ => break (false, Some(place)),
        }
    };
    if is_to_be_replaced {
        // (by one that holds nothing, in one step: whoever looks finds none meanwhile, also where its package's pack has the module)
        crate::plan::obs::mutate("write", &own);
        slean_pack::install::let_go(&own);
        slean_base::replace::replace_file(&own, b"").map_err(failed)?;
        written_elsewhere(trace);
    }
    crate::build::module_misc::clear_output_files(m)?;
    hide(m).map_err(failed)?;
    Ok(Went::Gone(Gone { was_there, left }))
}

/// For whoever reads module `m`, whose own `.slean` is there: where its setup file is, unless they look there anyway
/// (`slean_pack::held::setup_at`).
pub fn say_where_the_setup_is(m: &Obj) -> std::io::Result<()> {
    let (olean, setup) = (md::olean_file(m.clone()), md::setup_file(m.clone()));
    let Some((file, says)) = slean_pack::held::setup_at(&path(&olean), &path(&setup)) else {
        return Ok(());
    };
    if crate::plan::obs::read_to_string(&file).is_ok_and(|said| said == says) {
        return Ok(());
    }
    crate::plan::obs::create_dir_all(file.parent().unwrap_or(&file))?;
    crate::plan::obs::mutate("write", &file);
    slean_base::replace::replace_file(&file, says.as_bytes())
}

/// The hashes of the parts ([`Part::LEVELS`]) of module `m`, held at `held`, as Lake's `u64` hashes. A module's own pack
/// says them itself; where the build believes nothing that's written down (`trust` is false: `lake build --rehash`), all of it is read
/// first, and they're worked out again. For a module of
/// its package's pack they are in the trace that the install wrote with it; where that doesn't say them, the parts are made from the pack, and
/// hashed. (Of a package's
/// pack a module's record is believed by `--rehash` too: its modules are one file with one content id.)
pub(crate) fn part_hashes(
    names: &Names,
    m: &Obj,
    held: &Held,
    trust: bool,
) -> Result<HashMap<Part, PartHash>, String> {
    let of = |(p, h)| (p, PartHash::new(h));
    let pack = match held {
        Held::Own(pack) => {
            let (hashes, id) = match trust {
                true => {
                    let none = || format!("{}: no module's own pack", pack.display());
                    slean_pack::held::part_hashes_of(pack).ok_or_else(none)?
                }
                false => slean_pack::held::part_hashes_looked_at(pack)?,
            };
            let hashes: HashMap<Part, PartHash> = hashes.into_iter().map(of).collect();
            names.name(pack, Some(id), Of::Module(seen(hashes.iter())));
            return Ok(hashes);
        }
        Held::Package(pack, _) => pack,
    };
    // (another install may put its own there meanwhile)
    let id = || {
        slean_pack::install::open(pack)
            .ok()
            .map(|p| p.key().content_id())
    };
    let before = id();
    let recorded = recorded_part_hashes(&path(&md::trace_file(m.clone())));
    let one = before.filter(|before| id() == Some(*before));
    names.name(pack, one, Of::Package);
    if let Some(recorded) = recorded {
        return Ok(recorded);
    }
    let files = slean_pack::held::module_files(held)?;
    let hash = |(p, b): (Part, Vec<u8>)| of((p, crate::build::trace::of_bytes(&b)));
    Ok(files.into_iter().map(hash).collect())
}

/// spec 017 FR88: the pack at a place whose hashes the traces of a build name; or a module's files, where it's in none ([`Of::Files`]): `pack` is the first of them then,
/// and `id` stands for the hashes.
pub(crate) struct Named {
    pub(crate) pack: PathBuf,
    pub(crate) id: [u8; 32],
    /// Whose: of a module's own pack, what each kind of importer sees of the module, as Lake's traces say it ([`Seen`]).
    pub(crate) of: Of,
    /// What the build knows of it besides (spec 043 FR34).
    pub(crate) known: Known,
}

impl Named {
    pub(crate) fn new(pack: &Path, id: [u8; 32], of: Of) -> Arc<Named> {
        let (pack, known) = (pack.to_owned(), Known::default());
        Arc::new(Named {
            pack,
            id,
            of,
            known,
        })
    }
}

pub(crate) enum Of {
    Module([Seen; 2]),
    /// A package's, or one that nobody in the workspace builds.
    Package,
    /// It's no pack: a module in files of Lean's own (Mathlib from its cache, or what official Lake has built here), and what each kind of importer sees of these.
    Files(Vec<File>, [Seen; 2]),
}

/// One of the files of Lean's own that a module is in.
pub(crate) struct File {
    pub(crate) part: Part,
    pub(crate) path: PathBuf,
    /// Lake's hash of it, which the build's traces name.
    hash: PartHash,
    /// Which file that is, and what a run says that has read it, once somebody asks.
    is: OnceLock<Option<(FileId, Read)>>,
}

impl File {
    pub(crate) fn of(part: Part, path: PathBuf, hash: u64) -> File {
        File {
            part,
            path,
            hash: PartHash::new(hash),
            is: OnceLock::new(),
        }
    }

    /// Which file it is, if that's the one of its hash still, by what Lake goes by: the `.hash` beside it, or its name in Lake's artifact cache; and what a run says that
    /// has read it. (Whoever builds a module takes its `.hash` away before the file is another, and writes it last: so what this says is the hash of the file that was
    /// there both before it was read and after.)
    fn is(&self) -> Option<&(FileId, Read)> {
        let is = || {
            let id = FileId::at(&self.path, true)?;
            let beside = format!("{}.hash", self.path.display());
            let named = || {
                let (name, _) = Part::split(self.path.file_name()?.to_str()?)?;
                u64::from_str_radix(name, 16).ok()
            };
            let says = crate::build::common::load_hash_file(&beside).or_else(named);
            let read = slean_pack::made_of::file(&self.path, &id);
            let is_still = FileId::at(&self.path, true).as_ref() == Some(&id);
            (is_still && says == Some(self.hash.lake())).then_some((id, read))
        };
        self.is.get_or_init(is).as_ref()
    }

    pub(crate) fn is_asked(&self) -> bool {
        self.is.get().is_some()
    }

    /// Whether that one is there now.
    pub(crate) fn is_there(&self) -> bool {
        (self.is()).is_some_and(|(id, _)| FileId::at(&self.path, true).as_ref() == Some(id))
    }

    /// What a run says that has read it ([`slean_pack::made_of::MadeOf::packs`]).
    pub(crate) fn as_read(&self) -> Option<Read> {
        self.is().map(|(_, read)| *read)
    }

    fn is_as(&self, other: &File) -> bool {
        (self.part, &self.path, self.hash.lake()) == (other.part, &other.path, other.hash.lake())
    }
}

/// What a run says that it has read: at which place, and what.
pub(crate) type Read = (slean_pack::made_of::Place, [u8; 32]);

fn of_what(named: &Option<Arc<Named>>) -> Option<&Of> {
    named.as_ref().map(|named| &named.of)
}

/// spec 017 FR88: the packs that the traces of a build name, by their places ([`slean_pack::made_of::place`]); none where they name two at one
/// place. A module in files of Lean's own is at the place of the first ([`Of::Files`]). The build's store has it: one process can build several times, and
/// of the pack that another of its builds named at a place this one's traces say nothing.
#[derive(Default)]
pub(crate) struct Names(
    slean_base::sync::RwLock<
        std::collections::BTreeMap<slean_pack::made_of::Place, Option<Arc<Named>>>,
    >,
);

impl lean_obj::external::ExternalValue for Names {}

/// The [`Names`] of the build whose store is `store`, in the object that has them there.
pub(crate) fn names_of(store: &crate::build::job_m::Store) -> NamesOf {
    let new = || names_class().wrap(Names::default());
    NamesOf(crate::build::fetch::kept_in(store, "named", new))
}

fn names_class() -> lean_obj::external::ExternalClass<Names> {
    use lean_obj::external::ExternalClass;
    static CLASS: slean_base::sync::LazyLock<ExternalClass<Names>> =
        slean_base::sync::LazyLock::new(ExternalClass::of);
    *CLASS
}

pub(crate) struct NamesOf(Obj);

impl std::ops::Deref for NamesOf {
    type Target = Names;

    fn deref(&self) -> &Names {
        names_class().get(&self.0).expect("a build's names")
    }
}

/// What an importer of a module sees of it whose files have these hashes: Lake's hash of them (`Module.computeMetaExportInfo`: the trace of
/// `importArts (meta)`, whose files an importer in the module system may see, and that of `importAllArts`).
pub(crate) fn seen<'a>(parts: impl Iterator<Item = (&'a Part, &'a PartHash)> + Clone) -> [Seen; 2] {
    let nil =
        crate::build::trace::fields(&crate::build::trace::build_trace_nil(LString::new(""))).3;
    View::EACH.map(|view| {
        let of = |file: &Part| parts.clone().find(|(part, _)| *part == file);
        let hashes = view
            .files()
            .iter()
            .filter_map(|file| Some(of(file)?.1.lake()));
        hashes.fold(nil, crate::build::trace::mix)
    })
}

impl Names {
    /// The traces of the build name the pack `id` at `pack`. Where they have named another one there, which another build has replaced since, an
    /// importer's trace may name either: then neither is the one that it names.
    pub(crate) fn name(&self, pack: &Path, id: Option<[u8; 32]>, of: Of) {
        let place = slean_pack::made_of::place(pack);
        let is = |named: &Option<Arc<Named>>| named.as_ref().map(|named| named.id) == id;
        // (most are there already: each of a build's jobs asks for some)
        let all = self.0.read().unwrap_or_else(|e| e.into_inner());
        if all.get(&place).is_some_and(is) {
            return;
        }
        drop(all);
        let new = || id.map(|id| Named::new(pack, id, of));
        let mut all = self.0.write().unwrap_or_else(|e| e.into_inner());
        let Some(named) = all.get_mut(&place) else {
            all.insert(place, new());
            return;
        };
        if is(named) {
            return;
        }
        // (a module's code can be named after the rest of it: `leanir` makes that later)
        let (was, new) = (named.take(), new());
        let has = |all: &Option<Arc<Named>>, some: &Option<Arc<Named>>| {
            let (Some(Of::Files(all, _)), Some(Of::Files(some, _))) = (of_what(all), of_what(some))
            else {
                return false;
            };
            some.iter().all(|file| all.iter().any(|x| x.is_as(file)))
        };
        *named = match () {
            () if has(&new, &was) => new,
            () if has(&was, &new) => was,
            () => None,
        };
    }

    /// They name a module by `files` of Lean's own, the first of which is its main one: an importer that has read a pack in their place, which another build has made
    /// since, or another file, has read something else.
    pub(crate) fn name_files(&self, files: Vec<File>) {
        let mut all = Vec::new();
        for file in &files {
            all.push(file.part.level().expect("a part that an importer reads"));
            all.extend(file.hash.lake().to_le_bytes());
        }
        let id = slean_base::hash::digest(&all);
        let main = files.first().expect("a module has one").path.clone();
        let seen = seen(files.iter().map(|file| (&file.part, &file.hash)));
        self.name(&main, Some(id), Of::Files(files, seen));
    }

    /// The build has made the pack `id` at `pack`: that's the one that its traces name from now on.
    pub(crate) fn name_made(&self, pack: &Path, id: [u8; 32], seen: [Seen; 2]) {
        let new = Named::new(pack, id, Of::Module(seen));
        let mut all = self.0.write().unwrap_or_else(|e| e.into_inner());
        all.insert(slean_pack::made_of::place(pack), Some(new));
    }

    /// Whether each of the packs `read` is the one that the traces of the build name, where they name any. (Of a file that's no pack a trace has the hash alone, as official
    /// Lake's: who builds in between is as with that one. Its record isn't kept then, `kept.rs`: `has_all`.)
    pub(crate) fn are(&self, read: &[Read]) -> bool {
        let all = self.0.read().unwrap_or_else(|e| e.into_inner());
        let is = |named: &Option<Arc<Named>>, id: &[u8; 32]| {
            named.as_ref().is_some_and(|named| named.id == *id)
        };
        read.iter()
            .all(|(place, id)| all.get(place).is_none_or(|named| is(named, id)))
    }

    /// The pack at `pack` that the traces of the build name, if they name one.
    pub(crate) fn at(&self, pack: &Path) -> Option<Arc<Named>> {
        let all = self.0.read().unwrap_or_else(|e| e.into_inner());
        all.get(&slean_pack::made_of::place(pack))?.clone()
    }
}

/// spec 017 FR88: a module's pack in the making, under a name that nobody else has: gone with this unless it was put in its place.
pub(crate) struct Making {
    pub(crate) made: PathBuf,
    pub(crate) own: PathBuf,
    /// The setup that `lean` is given.
    setup: OnceLock<Arc<Setup>>,
    /// The `lean` that makes it, its arguments and the variables that it's given.
    by: OnceLock<By>,
    /// `lean` has said what's wrong with the module.
    refused: OnceLock<()>,
    /// spec 043 FR39: the module's own pack as it was built last, with what its commands left, where somebody has edited it since.
    commands: OnceLock<PathBuf>,
}

/// A command: the program, its arguments, and the variables that it's given; and how many modules besides those of Lean's library it imports.
type By = (String, Vec<String>, Vec<(String, String)>, u64);

/// The directories in which this process has looked for what builds that were stopped have left ([`slean_pack::made_of::clear`]).
static CLEARED: slean_base::sync::Mutex<std::collections::BTreeSet<PathBuf>> =
    slean_base::sync::Mutex::new(std::collections::BTreeSet::new());

/// Removes what builds that were stopped have left in the directory `dir`, once in this process.
pub(crate) fn clear_once(dir: &Path) {
    let mut cleared = CLEARED.lock().unwrap_or_else(|e| e.into_inner());
    if cleared.insert(dir.to_owned()) {
        slean_pack::made_of::clear(dir);
    }
}

impl Making {
    pub(crate) fn of(m: &Obj) -> Making {
        let own = path(&output_file(&md::olean_file(m.clone())));
        let made = slean_base::replace::beside(&own);
        let setup = OnceLock::new();
        if let Some(dir) = own.parent() {
            clear_once(dir);
        }
        Making {
            made,
            own,
            setup,
            by: OnceLock::new(),
            refused: OnceLock::new(),
            commands: OnceLock::new(),
        }
    }

    /// The one of the module `m` ahead of its turn (spec 031 FR151): in the package's library directory itself, for the module's own may not be there yet. None where that one isn't, either.
    pub(crate) fn early(m: &Obj) -> Option<Making> {
        let dir = path(&crate::config::package::lean_lib_dir(md::module_pkg(m)));
        let own = path(&output_file(&md::olean_file(m.clone())));
        let made = slean_base::replace::beside(&dir.join(own.file_name()?));
        clear_once(&dir);
        dir.is_dir().then(|| Making {
            made,
            own,
            setup: OnceLock::new(),
            by: OnceLock::new(),
            refused: OnceLock::new(),
            commands: OnceLock::new(),
        })
    }

    /// The module made once more as this one was, under another name; none where nobody knows by what it was made.
    pub(crate) fn again(&self) -> Option<Making> {
        let ((lean, args, env), imports) = self.by()?;
        let made = slean_base::replace::beside(&self.own);
        let its = |(name, value): &(String, String)| match name
            == slean_base::env::SLEAN_INTERNAL_MADE_AT.name
        {
            true => Some((name.clone(), made.to_str()?.to_string())),
            false => Some((name.clone(), value.clone())),
        };
        let env = env.iter().map(its).collect::<Option<Vec<_>>>()?;
        let by = (lean.to_string(), args.to_vec(), env, imports);
        Some(Making {
            made,
            own: self.own.clone(),
            setup: self.setup.clone(),
            by: OnceLock::from(by),
            refused: OnceLock::new(),
            commands: OnceLock::new(),
        })
    }

    /// The module's `lean` is given what its commands left when it was built last, if somebody is editing it: its text has the hash `source` now. (`was_there`: the module, which its
    /// last build made then, and which has `gone` since. One that ended with an error has left them of the text that it had.)
    pub(crate) fn has_commands(&self, trace: &Path, source: u64, was_there: bool) {
        let last = last_of(&self.own);
        if last.is_file() && (!was_there || is_edited(&last, trace, source)) {
            let _ = self.commands.set(last);
        }
    }

    pub(crate) fn commands(&self) -> Option<&Path> {
        self.commands.get().map(PathBuf::as_path)
    }

    /// It's made by the program `lean`, with the arguments `args` and the variables `env`, and imports so many modules besides those of Lean's library.
    pub(crate) fn is_run_by(
        &self,
        (lean, args, env): (&str, &[String], &[(&str, String)]),
        imports: u64,
    ) {
        let env = env
            .iter()
            .map(|(name, value)| (name.to_string(), value.clone()));
        let _ = (self.by).set((lean.to_string(), args.to_vec(), env.collect(), imports));
    }

    /// By what it's made, and how many modules it imports.
    #[allow(clippy::type_complexity)]
    pub(crate) fn by(&self) -> Option<((&str, &[String], &[(String, String)]), u64)> {
        let (lean, args, env, imports) = self.by.get()?;
        Some(((lean, args, env), *imports))
    }

    /// Puts a copy of the pack in the module's place, without a trace, for `leanir`, which runs before that's known.
    pub(crate) fn is_seen(&self) -> std::io::Result<()> {
        crate::plan::obs::mutate("write", &self.own);
        slean_pack::install::let_go(&self.own);
        slean_base::replace::replace_with(&self.own, |part| {
            std::fs::copy(&self.made, part).map(drop)
        })
    }

    /// `lean` is given the setup `setup`.
    pub(crate) fn has_setup(&self, setup: &Arc<Setup>) {
        let _ = self.setup.set(setup.clone());
    }

    /// The setup that `lean` is given.
    pub(crate) fn setup(&self) -> Option<&Setup> {
        self.setup.get().map(|setup| &**setup)
    }

    /// The module's `lean` has ended with errors that it found in the module.
    pub(crate) fn refuse(&self) {
        let _ = self.refused.set(());
    }

    /// Whether it has. (A run that a signal ended, or that couldn't start, says nothing of the module.)
    pub(crate) fn is_refused(&self) -> bool {
        self.refused.get().is_some()
    }

    /// Whether `given` is what the module's `lean` is to be given: this setup, and a source whose text has the hash `source`.
    pub(crate) fn is_given(&self, given: slean_pack::made_of::Given, source: u64) -> bool {
        given.source == source && self.setup().is_some_and(|setup| setup.is_what(given.setup))
    }
}

impl Drop for Making {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.made);
    }
}

/// The hashes of a module's parts as the trace in the file `trace` records them, among its outputs (`o`, `rs`, `r`).
fn recorded_part_hashes(trace: &Path) -> Option<HashMap<Part, PartHash>> {
    let outputs = crate::build::common::recorded_outputs(trace)?;
    let parts = PartHash::of_outputs(&outputs, &["rs", "r"])?;
    Some(parts.into_iter().collect())
}

/// spec 017 FR45: module `m`'s own `.slean`, when it is held in its own file (not in a store,
/// which a CDN install fills).
pub fn own_file(m: &Obj) -> Option<PathBuf> {
    match held(m)?.0 {
        Held::Own(p) => Some(p),
        Held::Package(..) => None,
    }
}

/// spec 031 FR60 (DIFFERENCES.md: Lake's artifact cache holds `.slean` files): the artifact cache's
/// copy, in its artifact directory `dir`, of a module held in its own `.slean`: named by the hash of
/// the whole module, so that each version of it has a file of its own, and by the slean build that
/// wrote it (spec 031 FR128), whose pack another build may not read.
pub fn cached_file(dir: &Path, module: &ModuleHash) -> PathBuf {
    let stem = format!("{module}.{}", slean_ir::jit::aot::build_id());
    Part::Slean.at(dir.join(stem))
}

/// `held`'s path as Lean's `FilePath`.
pub fn held_file(held: &Held) -> FilePath {
    FilePath::mk(LString::new(held.path().to_string_lossy().as_ref()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR88: a module was made of what its trace names if it has read the pack that this build's traces name at each place. Where
    /// they have named two, another build's among them, it's neither, until this build makes one itself. What an earlier build of the process
    /// named says nothing of this one's.
    #[test]
    fn a_pack_that_two_builds_made_is_none_that_a_trace_names() {
        use lean_obj::Value as _;
        let at = |m: &str| PathBuf::from(format!("/slean-named/{m}.slean"));
        let read = |m: &str, id: u8| (slean_pack::made_of::place(&at(m)), [id; 32]);
        let stores = [(); 2].map(|()| lean_obj::monad::LeanRef::alloc(Obj::boxed(1)));
        let of = |n: usize| names_of(crate::build::job_m::Store::cast_ref(stores[n].as_obj()));
        let name = |m: &str, id: u8| of(0).name(&at(m), Some([id; 32]), Of::Module([id.into(); 2]));
        name("A", 1);
        name("A", 1);
        name("B", 2);
        assert!(of(0).are(&[read("A", 1), read("B", 2)]));
        assert!(!of(0).are(&[read("A", 1), read("B", 1)]));
        assert!(of(0).are(&[read("C", 7)]), "no trace names one there");
        let file = |part: Part, hash| File::of(part, part.beside(&at("D")), hash);
        of(0).name_files(vec![file(Part::Olean, 4)]);
        assert!(!of(0).are(&[read("D", 4)]), "they name `.olean` files");
        // (its code comes later, and says nothing against the rest; another hash of one of them does)
        of(0).name_files(vec![file(Part::Olean, 4), file(Part::Ir, 5)]);
        let many = || match of_what(&of(0).at(&at("D"))) {
            Some(Of::Files(files, _)) => files.len(),
            _ => 0,
        };
        assert_eq!(many(), 2);
        of(0).name_files(vec![file(Part::Olean, 4)]);
        assert_eq!(many(), 2);
        of(0).name_files(vec![file(Part::Olean, 6)]);
        assert!(of(0).at(&at("D")).is_none());
        name("A", 3);
        assert!(!of(0).are(&[read("A", 1)]) && !of(0).are(&[read("A", 3)]));
        name("A", 3);
        assert!(
            !of(0).are(&[read("A", 3)]),
            "an importer may have the other one"
        );
        of(0).name_made(&at("A"), [4; 32], [4; 2]);
        assert!(of(0).are(&[read("A", 4)]));
        of(1).name(&at("A"), Some([5; 32]), Of::Package);
        assert!(of(1).are(&[read("A", 5), read("B", 1)]) && !of(1).are(&[read("A", 4)]));
        assert!(of(0).are(&[read("A", 4)]) && of(0).at(&at("A")).unwrap().id == [4; 32]);
    }

    /// spec 043 FR34: what an importer sees of a module is what Lake's trace of the files says that it's given. (The numbers are Lean's:
    /// `Hash.nil`, which is 1723, and `Hash.mix`, asked of stock Lean 4.36.0 for the parts 1 to 5.)
    #[test]
    fn an_importer_sees_what_its_trace_names() {
        let hashes = [1, 2, 3, 4, 5].map(PartHash::new);
        let of = |parts: &[Part]| {
            let of = |p: &Part| (*p, hashes[usize::from(p.level().unwrap())]);
            let all: HashMap<Part, PartHash> = parts.iter().map(of).collect();
            seen(all.iter())
        };
        assert_eq!(
            of(&Part::LEVELS),
            [8702123783867401044, 8515801037659562260]
        );
        let [plain, all] = of(&[Part::Olean]);
        assert_eq!([plain, all], [15435744648069887450; 2]);
    }

    /// spec 031 FR60: two versions of a module with one public part and other private parts are two
    /// files of the artifact cache: named by the `.olean` part alone, the second was never saved and
    /// the first was restored in its place.
    #[test]
    fn cached_slean_files_are_named_by_all_their_parts() {
        let dir = Path::new("/c/artifacts");
        let version = |private: u64| {
            let outputs = format!(
                r#"{{"m":true,"o":["3e6e28f822f4d526.olean","0d41fd905f605c9f.olean.server",
                "{private:016x}.olean.private"],"rs":"a3ffc5d8d85b838c.ir.sig","r":"fca1cdad70b82118.ir",
                "i":"78d3bc6922cd13a4.ilean"}}"#
            );
            let outputs = crate::build::common::json_of(&outputs).unwrap();
            cached_file(dir, &ModuleHash::of_outputs(&outputs).unwrap())
        };
        assert_eq!(
            version(0x8b05),
            dir.join(format!(
                "3e6e28f822f4d526-0d41fd905f605c9f-0000000000008b05-a3ffc5d8d85b838c-\
                 fca1cdad70b82118-78d3bc6922cd13a4.{}.slean",
                slean_ir::jit::aot::build_id()
            ))
        );
        assert_ne!(version(0x8b05), version(0x8b06));
    }

    /// spec 017 FR45: the part hashes of a module of its package's pack are those that its trace records, and none are
    /// where there's no trace, another slean's (spec 017 FR73), or something else in its place.
    #[test]
    fn a_trace_says_the_hashes_of_its_module_s_parts() {
        let dir = std::env::temp_dir().join(format!("slean-parts-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let f = dir.join("M.trace");
        let trace = |outputs: &str| {
            format!(
                r#"{{"schemaVersion":"2025-09-10","depHash":"0000000000000009","inputs":[],"outputs":{outputs},
                "log":[],"synthetic":false}}"#
            )
        };
        assert!(recorded_part_hashes(&f).is_none(), "no trace");
        let good = trace(
            r#"{"m":true,"o":["0000000000000001.olean","0000000000000002.olean.server","0000000000000003.olean.private"],
            "rs":"0000000000000004.ir.sig","r":"0000000000000005.ir","i":"0000000000000006.ilean"}"#,
        );
        std::fs::write(&f, &good).unwrap();
        let p = recorded_part_hashes(&f).expect("recorded");
        for (part, n) in Part::LEVELS.into_iter().zip(1..) {
            assert_eq!(p[&part].lake(), n, "{part:?}");
        }
        assert_eq!(p.len(), 5);
        for other in [
            good.replacen('{', &format!("{{\"slean\": \"{}\",\n ", "0".repeat(32)), 1),
            trace("null"),
            trace(r#"{"o":["1.olean"]}"#),
            "9".into(),
            "{".into(),
        ] {
            std::fs::write(&f, &other).unwrap();
            assert!(recorded_part_hashes(&f).is_none(), "{other}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
