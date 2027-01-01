//! spec 017 DEC-10, FR60: Lake's records of the modules a pack holds (each module's build trace,
//! `.trace`, and its artifacts' hashes, `.hash`) kept in the pack instead of
//! files of their own: a Mathlib install leaves 72,936 fewer files. They stand behind the pack's pieces ([`crate::form::behind`]), and aren't
//! part of what the pack is. A module's own has them once Lake has built the module ([`fill_pack`]); an object of the CDN's comes with those of
//! every package it holds (spec 035 FR22).
//!
//! slean-lake reads and writes a record ([`get`], [`put`], [`clear`]) through the pack holding its
//! module: the module's own `.slean` when it was built here, else its package's CDN pack. A
//! module of no pack (`.olean` files: `SLEAN_PACK=0`, DEC-10 item 5) keeps Lake's files.
//!
//! The bytes: [`MAGIC`], the number of records, then each record (its key, its
//! modification time and its bytes) in key order. Behind that a module's own pack may have what slean's Lake writes down for itself
//! ([`crate::grown`]). **Both together have one checksum ([`crate::form::behind`]), and that's what a reader goes by** ([`read_whole`]): the system can end a write
//! between two pages when the process is stopped, and then the new records stand before the old rest.
//! A key is the record's path relative to its package's build directory
//! (`lib/lean/A/B.trace`, `ir/A/B.c.hash`), behind its package's name and a `/` in a package pack.
//! Bytes that are cut short, or of another layout, hold no record: their modules are built again.

use crate::form::behind::{self, Behind};
use crate::grown::{Grown, Hashes, Kept};
use crate::held::{Own, own_by};
use slean_base::file::time_of;
use slean_base::part::Part;
use slean_base::shares::Shares;
use slean_base::sync::{Arc, RwLock};
use slean_olean::file::Version;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// The records' first bytes (their layout's version in the last).
pub const MAGIC: [u8; 8] = *b"SLNTRCS2";

/// One record: its bytes and modification time (seconds and nanoseconds since the epoch).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub data: Vec<u8>,
    pub mtime: (i64, u32),
}

/// Records by key.
pub type Records = BTreeMap<String, Record>;

/// Whether a file of a build directory is one of Lake's records (a trace, a hash).
pub fn is_record_path(rel: &str) -> bool {
    rel.ends_with(".trace") || rel.ends_with(".hash")
}

/// Whether the record at `rel` is of what a module's own pack holds, and so is in that pack: the trace of the module's build,
/// and the hashes of its `.olean` files and of its `.ilean`. What else Lake makes of a module are files, its C, its objects and
/// the code that `leanir` makes, and so are their records, beside them.
///
/// (Until Dec 23, 2026 the pack had these too. A pack is replaced as a whole: one that came back out of Lake's artifact cache
/// said of the object on the disk what had been true of another one, and a program kept the code of an edit that had been
/// taken back; or it said nothing of it, and each `lake build` compiled every object again.)
fn is_own(rel: &str) -> bool {
    match rel.strip_suffix(".hash").map(Part::split) {
        Some(Some((_, part))) => Part::DATA.contains(&part) || part == Part::Ilean,
        Some(None) => false,
        None => rel.starts_with("lib/lean/") && Part::Trace.is(rel.as_ref()),
    }
}

/// The bytes of `records`.
pub fn encode(records: &Records) -> Vec<u8> {
    let size: usize = records
        .iter()
        .map(|(k, r)| 4 + k.len() + 12 + 4 + r.data.len())
        .sum();
    let mut out = Vec::with_capacity(8 + 8 + size);
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&(records.len() as u64).to_le_bytes());
    for (k, r) in records {
        out.extend_from_slice(&(k.len() as u32).to_le_bytes());
        out.extend_from_slice(k.as_bytes());
        out.extend_from_slice(&r.mtime.0.to_le_bytes());
        out.extend_from_slice(&r.mtime.1.to_le_bytes());
        out.extend_from_slice(&(r.data.len() as u32).to_le_bytes());
        out.extend_from_slice(&r.data);
    }
    out
}

/// The records in `b`, and what stands behind them: what slean's own `lake build` writes down of a module ([`crate::grown::Kept`]). (Whether they're whole says the
/// checksum of both.) What a module's `lean` has left there for its Lake ([`crate::made_of`]) is neither.
fn parse(b: &[u8]) -> Option<(Records, &[u8])> {
    if b.starts_with(crate::made_of::HEAD) {
        return Some((Records::new(), &[]));
    }
    if b.get(..8)? != MAGIC {
        return None;
    }
    let mut at: usize = 8;
    let mut take = |n: usize| -> Option<&[u8]> {
        let s = b.get(at..at.checked_add(n)?)?;
        at += n;
        Some(s)
    };
    let u32_of = |s: &[u8]| u32::from_le_bytes(s.try_into().expect("4 bytes")) as usize;
    let count = u64::from_le_bytes(take(8)?.try_into().ok()?);
    let mut records = Records::new();
    for _ in 0..count {
        let klen = u32_of(take(4)?);
        let key = std::str::from_utf8(take(klen)?).ok()?.to_string();
        let sec = i64::from_le_bytes(take(8)?.try_into().ok()?);
        let nsec = u32::from_le_bytes(take(4)?.try_into().ok()?);
        let dlen = u32_of(take(4)?);
        let data = take(dlen)?.to_vec();
        records.insert(
            key,
            Record {
                data,
                mtime: (sec, nsec),
            },
        );
    }
    Some((records, &b[at..]))
}

/// `bytes` without what Lake keeps in a module's pack, its times above all. Two builds of one module
/// have the same (spec 040 FR9), and so has one that Lake has written nothing into yet.
pub fn without_lake_records(bytes: Vec<u8>) -> Vec<u8> {
    behind::without(bytes).unwrap_or_else(|no_pack| no_pack)
}

/// The records in what stands behind a pack's pieces, `its`, and what's behind them: none where somebody is writing them, or was stopped at it.
fn traces_of(its: Behind) -> Option<(Records, Vec<u8>)> {
    match its {
        Behind::Nothing => Some(Default::default()),
        Behind::Part => None,
        Behind::Whole(its) => parse(&its).map(|(records, behind)| (records, behind.to_vec())),
    }
}

/// [`traces_of`] the pack `f`. `None` of what's no pack.
fn traces_in(f: &std::fs::File) -> Option<Option<(Records, Vec<u8>)>> {
    Some(traces_of(behind::of(f).ok()??))
}

/// The pack at `path`, to read and to fill.
fn to_fill(path: &Path) -> std::io::Result<std::fs::File> {
    std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(path)
}

/// `bytes` written behind the pieces of the pack `f`, in the place of what was there.
fn fill(f: &std::fs::File, bytes: &[u8]) -> std::io::Result<()> {
    match behind::write(f, bytes)? {
        true => Ok(()),
        false => Err(std::io::Error::other("no pack, which could have records")),
    }
}

/// The records in the pack at `path`; `None` when it is no pack.
pub fn read_pack(path: &Path) -> Option<Records> {
    read_whole(path).map(|(records, _)| records)
}

/// The records in the pack at `path`, and what stands behind them: both as one process has written them, together. `None` when it's no pack; none of either where a write of
/// them was cut short.
pub(crate) fn read_whole(path: &Path) -> Option<(Records, Vec<u8>)> {
    let read = || traces_in(&slean_base::observe::open(path).ok()?);
    match read()? {
        Some(all) => Some(all),
        // Another process is writing them, or one was stopped at it: then there is none.
        None => {
            let _filled = lock(path, true);
            read().map(Option::unwrap_or_default)
        }
    }
}

/// spec 017 FR50: Lake's hashes of the official files of the module whose own pack is at `path`, as the last build wrote them there; of which pack, they say.
pub fn hashes_in(path: &Path) -> Option<Hashes> {
    Kept::hashes_of(&read_whole(path)?.1)
}

/// The pack at `path` locked against the other processes that fill its records, or `shared` with those that read them, as long
/// as the file is open; against none where the file system has no locks.
fn lock(path: &Path, shared: bool) -> Option<std::fs::File> {
    let pack = to_fill(path).ok()?;
    slean_base::sync::lock_file(&pack, shared).ok()?;
    Some(pack)
}

/// `records` written into the pack at `path`, in place.
pub fn fill_pack(path: &Path, records: &Records) -> Result<(), String> {
    fill_with(path, records, &[])
}

/// [`fill_pack`], with `behind` behind the records.
fn fill_with(path: &Path, records: &Records, behind: &[u8]) -> Result<(), String> {
    let bytes = [&encode(records), behind].concat();
    let filled = to_fill(path).and_then(|f| fill(&f, &bytes));
    filled.map_err(|e| format!("{}: {e}", path.display()))
}

// ----- slean-lake's records, by the pack holding them -----

/// The pack holding a record, and its key there.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum Holder {
    /// The module's own `.slean` (built here): its records are written.
    Own(PathBuf),
    /// Its package's CDN pack: read only.
    Package(PathBuf),
}

/// A pack's records as this process last read or wrote them, by the pack's path. (All threads of a build come here for each module's, and each for its own: spec 010 FR117.)
static PACKS: Shares<PathBuf, (Option<Version>, Cell)> = Shares::new();

/// A package pack's by the version of its file, too: a CDN install links one package pack into every
/// package it holds, read once. (A module's own `.slean`, written again by a build, is not shared.)
static BY_FILE: Shares<Version, Cell> = Shares::new();

/// What a module's own files say of the packs that may hold it, by its own `.slean`'s path.
static OWN: Shares<PathBuf, Own> = Shares::new();

/// (Read by all threads of a build at once, a package's for each of its modules.)
type Cell = Arc<RwLock<State>>;

/// What a pack's cell knows.
enum State {
    Unread,
    /// It's no pack.
    None,
    /// Its records, and of a module's own pack whether the module has stayed as it was, by what stood behind them then ([`Kept::stayed_of`]).
    Held(Records, Option<u64>),
}

impl From<Option<(Records, Vec<u8>)>> for State {
    fn from(r: Option<(Records, Vec<u8>)>) -> State {
        let held =
            |(records, behind): (Records, Vec<u8>)| State::Held(records, Kept::stayed_of(&behind));
        r.map_or(State::None, held)
    }
}

/// The build directory of a record's path, its package's name and its path in the build directory
/// ([`slean_base::layout::in_build`]).
fn split(path: &Path) -> Option<(PathBuf, String, String)> {
    split_if(path, is_record_path)
}

/// [`split`] for a file of the build directory that `accept` takes (by its path there).
pub(crate) fn split_if(path: &Path, accept: fn(&str) -> bool) -> Option<(PathBuf, String, String)> {
    let found = slean_base::layout::in_build(path)?;
    accept(&found.file).then_some((found.build, found.package, found.file))
}

/// The module that `rel` is a file of, or Lake's record of one (`lib/lean/A/B.trace`, `ir/A/B.c.hash`: `A/B`).
/// A package may say `leanLibDir := "lib/lean/"`, and its files are at `lib/lean//A/B.trace` then: the module's path begins
/// with no slash, since a directory that's joined with it would be left for the root of the disk.
pub(crate) fn module_of(rel: &str) -> Option<&str> {
    let file = rel
        .strip_prefix("lib/lean/")
        .or_else(|| rel.strip_prefix("ir/"))?;
    Part::module_of(file.trim_start_matches('/'))
}

/// spec 017 DEC-10: the packs that may hold the files of module `module` (`A/B`) of the build
/// directory `build`, in the order they're asked (the records' [`holder`], the `.ilean` files'
/// [`crate::ilean`]): the module's own `.slean`, then the package's CDN pack, `cdn.package.slean`.
pub(crate) fn packs_of(build: &Path, module: &str) -> [Holder; 2] {
    let lib = build.join("lib").join("lean");
    [
        Holder::Own(Part::Slean.at(lib.join(module))),
        Holder::Package(lib.join(crate::cdn::install::PACK_FILE)),
    ]
}

/// The pack holding the record at `path`, and its key there: the module's own `.slean` when the
/// module is that and the record is of what it holds ([`is_own`]), else the CDN's `cdn.package.slean`. None when the module is its `.olean` files (`crate::held::own_by`): the records of
/// the build that wrote those are files too. (Read from the `.slean` an earlier build of slean's had
/// left, they said that stock Lake's later files were up to date with that build's source, Dec 21.)
fn holder(path: &Path) -> Option<(Holder, String)> {
    let (build, pkg, rel) = split(path)?;
    let module = module_of(&rel)?;
    for h in packs_of(&build, module) {
        match h {
            Holder::Own(own) => match own_files(&own) {
                Own::Pack(own) => {
                    let has_it = is_own(&rel) && records_of(&own, Whose::Own).is_some();
                    return has_it.then_some((Holder::Own(own), rel));
                }
                Own::Files | Own::Nothing | Own::Other(_) => return None,
                Own::Unsaid => {}
            },
            Holder::Package(pack) => {
                if records_of(&pack, Whose::Shared).is_some() {
                    return Some((Holder::Package(pack), format!("{pkg}/{rel}")));
                }
            }
        }
    }
    None
}

/// What the files of the module whose own `.slean` would be `own` say of the packs that may hold it,
/// asked once until its records are written again ([`write`]).
fn own_files(own: &Path) -> Own {
    OWN.get(own).unwrap_or_else(|| {
        let says = own_by(&Part::Olean.beside(own), &crate::held::Observed);
        OWN.insert(own.to_path_buf(), says.clone());
        says
    })
}

/// spec 017 FR73: whether the module of the record at `path` is its own `.slean`, which a slean with another
/// number made: to Lake, a module without outputs.
pub fn another_s(path: &Path) -> bool {
    let own = split(path).and_then(|(build, _, rel)| {
        let module = module_of(&rel)?;
        Some(Part::Slean.at(build.join("lib/lean").join(module)))
    });
    own.is_some_and(|own| matches!(own_files(&own), Own::Other(_)))
}

/// Whose pack's records are asked for ([`records_of`]).
#[derive(Clone, Copy, PartialEq)]
enum Whose {
    /// A module's own.
    Own,
    /// A package's, as this process saw it first at its path.
    Shared,
    /// A package's, as it is now.
    Now,
}

/// The cell of a pack's records, read on first use (once for the links of one package's file), if it's a pack.
fn records_of(pack: &Path, whose: Whose) -> Option<Cell> {
    let known = PACKS.get(pack);
    let version = match (whose, &known) {
        (Whose::Own, _) | (Whose::Shared, Some(_)) => None,
        _ => slean_olean::file::version(pack).ok(),
    };
    let cell = match known {
        Some((of, cell)) if whose != Whose::Now || of == version => cell,
        known => {
            if let Some((Some(before), _)) = known {
                BY_FILE.remove(&before);
            }
            let new = || Arc::new(RwLock::new(State::Unread));
            let cell = match version {
                Some(v) => BY_FILE.change(v, |its| its.or_insert_with(new).clone()),
                None => new(),
            };
            // (another thread may have come for it meanwhile: then both go by that one's)
            PACKS.change(pack.to_path_buf(), |its| {
                let its = its.or_insert_with(|| (version, cell.clone()));
                if its.0 != version {
                    *its = (version, cell);
                }
                its.1.clone()
            })
        }
    };
    let is_a_pack = |state: &State| match state {
        State::Unread => None,
        State::None => Some(false),
        State::Held(..) => Some(true),
    };
    let known = is_a_pack(&cell.read().unwrap_or_else(|e| e.into_inner()));
    let is_a_pack = known.or_else(|| {
        let mut state = cell.write().unwrap_or_else(|e| e.into_inner());
        if matches!(*state, State::Unread) {
            // Read under the cell's lock: the links of one file read it once.
            *state = read_whole(pack).into();
        }
        is_a_pack(&state)
    });
    (is_a_pack == Some(true)).then_some(cell)
}

/// Has the module's own pack at `own` read again at its next use, and which of the module's files say
/// what it is asked again.
fn read_again(own: &Path) {
    OWN.remove(own);
    if let Some((_, cell)) = PACKS.get(own) {
        *cell.write().unwrap_or_else(|e| e.into_inner()) = State::Unread;
    }
}

/// The files of the module of the record at `path` were written by another process (`leantar`): what is known of
/// them here is asked again.
pub fn written_elsewhere(path: &Path) {
    if let Some((build, _, rel)) = split(path)
        && let Some(module) = module_of(&rel)
        && let [Holder::Own(own), ..] = packs_of(&build, module)
    {
        read_again(&own);
    }
}

impl Holder {
    fn whose(&self) -> Whose {
        match self {
            Holder::Own(_) => Whose::Own,
            Holder::Package(_) => Whose::Shared,
        }
    }
}

fn path_of(h: &Holder) -> &Path {
    match h {
        Holder::Own(p) | Holder::Package(p) => p,
    }
}

/// The record at `path` when a pack holds its module (`None` also when the pack holds no such
/// record: Lake's own file is read only for a module that no pack holds).
pub fn get(path: &Path) -> Option<Record> {
    let (h, key) = holder(path)?;
    let cell = records_of(path_of(&h), h.whose())?;
    let state = cell.read().unwrap_or_else(|e| e.into_inner());
    let r = match &*state {
        State::Held(r, _) => r.get(&key).cloned(),
        _ => None,
    };
    drop(state);
    // A record written for a module a package's pack holds (read only) is Lake's file ([`put`]):
    // read there once it is newer than the pack's.
    if matches!(h, Holder::Package(_))
        && let Ok(meta) = slean_base::observe::metadata(path)
        && r.as_ref()
            .is_none_or(|r| slean_base::file::written_at(&meta) > r.mtime)
    {
        return None;
    }
    r
}

/// [`get`] as the packs are now. This process knows what it read or wrote, which is all of it in
/// Lake; a process that outlives a build (a REPL, a file's worker) asks here.
pub fn get_now(path: &Path) -> Option<Record> {
    let (build, pkg, rel) = split(path)?;
    for h in packs_of(&build, module_of(&rel)?) {
        match h {
            // (whoever records what a build looks at hears of it, as of any other look at a module's files)
            Holder::Own(own) => match own_by(&Part::Olean.beside(&own), &crate::held::Observed) {
                Own::Pack(own) if is_own(&rel) => return read_pack(&own)?.remove(&rel),
                Own::Pack(_) => return None,
                Own::Files | Own::Nothing | Own::Other(_) => return None,
                Own::Unsaid => {}
            },
            Holder::Package(pack) => {
                if let Some(cell) = records_of(&pack, Whose::Now) {
                    return match &*cell.read().unwrap_or_else(|e| e.into_inner()) {
                        State::Held(r, _) => r.get(&format!("{pkg}/{rel}")).cloned(),
                        _ => None,
                    };
                }
            }
        }
    }
    None
}

/// `data` written as the record at `path` into its module's own `.slean`, in place: whether it
/// was (a module that isn't its own `.slean` keeps Lake's file).
pub fn put(path: &Path, data: &[u8]) -> bool {
    write(
        path,
        Some(Record {
            data: data.to_vec(),
            mtime: time_of(std::time::SystemTime::now()),
        }),
    )
}

/// The record at `path` cleared: from its module's own `.slean`, in place, or, for a module its
/// package's CDN pack holds (read only), nothing to clear there (a build of the module writes
/// its own `.slean`, which holds its records from then on). Whether a pack holds it; a file of
/// its own Lake left is removed either way.
pub fn clear(path: &Path) -> bool {
    write(path, None)
}

/// The records are read, changed and written with the pack's one cell locked, and its file against
/// other processes: those of a module may be written at once, by two builds, each into the pack that
/// holds them all.
fn write(path: &Path, record: Option<Record>) -> bool {
    // The module's own `.slean` may have been written again since it was read (a build).
    if let Some((build, _, rel)) = split(path)
        && let Some(module) = module_of(&rel)
    {
        read_again(&Part::Slean.at(build.join("lib/lean").join(module)));
    }
    let Some((h, key)) = holder(path) else {
        return false;
    };
    // A package's CDN pack is read only: a record written for one of its modules is Lake's file.
    if matches!(h, Holder::Package(_)) && record.is_some() {
        return false;
    }
    if slean_base::observe::symlink_metadata(path).is_ok() {
        slean_base::observe::mutate("remove", path);
        let _ = std::fs::remove_file(path);
    }
    let Holder::Own(pack) = &h else {
        return true;
    };
    let Some(cell) = records_of(pack, Whose::Own) else {
        return false;
    };
    let mut state = cell.write().unwrap_or_else(|e| e.into_inner());
    let _alone = lock(pack, false);
    // (as they are now, and nobody else changes them: of what isn't whole there's nothing to keep)
    let now = slean_base::observe::open(pack).ok();
    let mut now = now
        .and_then(|f| traces_in(&f))
        .map(Option::unwrap_or_default);
    if let Some((records, behind)) = &mut now {
        match record {
            Some(rec) => records.insert(key, rec),
            None => records.remove(&key),
        };
        slean_base::observe::mutate("write", pack);
        if let Err(e) = fill_with(pack, records, behind) {
            slean_base::eprintln!("warning: {e}");
            now = None;
        }
    }
    let is_there = now.is_some();
    *state = now.into();
    is_there
}

/// The key of the record at `path` in the pack that is its module, if it's one that such a pack has ([`is_own`]): none in a
/// package with directories of its own, whose records are Lake's files ([`slean_base::layout::in_build`]).
pub fn own_key(path: &Path) -> Option<String> {
    let (_, _, rel) = split(path)?;
    (module_of(&rel).is_some() && is_own(&rel)).then_some(rel)
}

/// spec 031 FR139: the module's pack `from` copied to the new file `to`, which is to take the place of the module's own. From the start it has
/// `records` as Lake's, each by its path ([`own_key`]) and what it says, and none of those at `without`; and `kept` ([`fill_new`]).
pub fn copy_with(
    from: &Path,
    to: &Path,
    records: &[(PathBuf, String)],
    without: &[PathBuf],
    kept: &Kept,
) -> std::io::Result<()> {
    // (the bytes alone: a file of a cache that nobody may write is one that nobody could fill)
    let mut copy = std::fs::File::create_new(to)?;
    std::io::copy(&mut slean_base::observe::open(from)?, &mut copy)?;
    drop(copy);
    fill_new(to, records, without, kept)
}

/// Gives the module's pack `pack`, which nobody else has yet, `records` as Lake's, each by its path and what it says, and none of
/// those at `without`; and `kept`, what slean's own Lake writes down of the module. (Nothing where it's no pack.)
pub fn fill_new(
    pack: &Path,
    records: &[(PathBuf, String)],
    without: &[PathBuf],
    kept: &Kept,
) -> std::io::Result<()> {
    let Some(mut now) = read_pack(pack) else {
        return Ok(());
    };
    for key in without.iter().filter_map(|path| own_key(path)) {
        now.remove(&key);
    }
    let mtime = time_of(std::time::SystemTime::now());
    for (path, says) in records {
        let data = says.clone().into_bytes();
        now.extend(own_key(path).map(|key| (key, Record { data, mtime })));
    }
    fill_with(pack, &now, &kept.to_bytes()).map_err(std::io::Error::other)
}

/// What a module's own pack says of the module, as it was read, all of it at once.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Written {
    /// What its trace says.
    pub trace: Vec<u8>,
    /// What slean's Lake has written down ([`Kept::to_bytes`]).
    behind: Vec<u8>,
}

/// spec 043 FR34: what the pack at `own`, a module's own, says of the module, and what slean's Lake has written down of it there:
/// none where the module's trace, which would be at `trace`, is a file of its own ([`own_key`]), and none where that pack isn't the module any more (`crate::held::own_by`):
/// stock Lake has built it since, or taken it from its cache, and leaves the pack there. (It's asked now: another process may have done so since this one
/// asked.)
pub fn kept_in(own: &Path, trace: &Path) -> Option<(Written, Kept)> {
    if !is_the_module(own) {
        return None;
    }
    let (mut records, behind) = read_whole(own)?;
    let trace = records.remove(&own_key(trace)?)?.data;
    let kept = Kept::from_bytes(&behind)?;
    Some((Written { trace, behind }, kept))
}

/// spec 043 FR34: a module's trace, by its path, as [`get`] gives it, and whether the module has stayed as it was since its last run ([`Kept::stayed`]), then with the last find that this
/// run knew of ([`Kept::finds`]): both of one read. A trace that's a file, or a package's, is of a module that never stays.
pub fn trace_of(path: &Path) -> Option<(Record, Option<u64>)> {
    let (Holder::Own(own), key) = holder(path)? else {
        return Some((get(path)?, None));
    };
    let cell = records_of(&own, Whose::Own)?;
    let state = cell.read().unwrap_or_else(|e| e.into_inner());
    match &*state {
        State::Held(r, stayed) => Some((r.get(&key)?.clone(), *stayed)),
        _ => None,
    }
}

/// What the module's own pack at `own` has as the module's trace, whose place is `trace`.
pub fn trace_in(own: &Path, trace: &Path) -> Option<Vec<u8>> {
    let (mut records, _) = read_whole(own)?;
    Some(records.remove(&own_key(trace)?)?.data)
}

/// spec 043 FR34: which versions there were of the module whose own pack is at `own`, as [`kept_in`] has them.
pub fn grown_in(own: &Path, trace: &Path) -> Option<Grown> {
    let (records, behind) = read_whole(own)?;
    records.get(&own_key(trace)?)?;
    Kept::grown_of(&behind)
}

/// spec 043 FR34: the module whose own pack is at `own`, and of which that says `was`, is right with other imports, too: its trace, at `trace`, says `says`
/// from now on, and it's one that stayed as it was ([`Kept::stayed`]). Whether that's so: not where another build has put its own there, though it has the same trace: what its
/// run asked, and which find it knew of, is another's then, and this one hasn't decided by that.
///
/// All of it is done to one file, which `own` still has to lead to in the end; and that has to be the module then: stock Lake may have built it meanwhile.
pub fn put_trace(own: &Path, trace: &Path, was: &Written, says: String) -> std::io::Result<bool> {
    let Some(key) = own_key(trace) else {
        return Ok(false);
    };
    let f = to_fill(own)?;
    slean_base::sync::lock_file(&f, false)?;
    let Some((mut records, behind)) = traces_in(&f).flatten() else {
        return Ok(false);
    };
    let is_it = behind == was.behind;
    let Some(behind) = Kept::once_it_stayed(&behind).filter(|_| is_it) else {
        return Ok(false);
    };
    match records.get_mut(&key) {
        Some(record) if record.data == was.trace => {
            *record = Record {
                data: says.into_bytes(),
                mtime: time_of(std::time::SystemTime::now()),
            };
        }
        _ => return Ok(false),
    }
    slean_base::observe::mutate("write", own);
    let filled = fill(&f, &[encode(&records), behind].concat());
    // (compared while it's open: the number of a file that's gone can be another one's)
    let is_there = filled.and_then(|()| {
        let is = slean_olean::file::place_of(&f)?;
        Ok(slean_olean::file::place_at(own).is_ok_and(|at| at == is))
    });
    // The file's lock goes before anybody is told: who reads a pack's records holds what the process knows of them, and may wait for that lock.
    drop(f);
    written_elsewhere(trace);
    Ok(is_there? && is_the_module(own))
}

/// What [`end`] writes over a pack's first byte.
const ENDED: u8 = b'-';

/// Whether a file that begins with `head` is a pack that [`end`] has ended.
pub(crate) fn is_ended(head: &[u8]) -> bool {
    let first = &crate::form::layout::MAGIC[..1];
    let was = |rest: &[u8]| crate::raw::is_pack(&[first, rest].concat());
    head.strip_prefix(&[ENDED]).is_some_and(was)
}

/// What [`end`] came to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ended {
    /// The file is no module any more. It's this one, asked behind the write: that moves the date at which it was made where a file system has none and says the
    /// last write's (wine, some network drives).
    Is(slean_base::file::Place),
    /// It's to stay, by what its trace says.
    Stays,
    /// It can't be ended: nobody may write to it, or somebody else has it by another name.
    Cannot,
}

/// spec 017 FR77: the module whose own pack is the file `old`, which stood at `own`, has no outputs from now on ([`Own::Nothing`]), unless its trace, by its path `trace`, says something that
/// `stays` takes: nobody writes another one there meanwhile ([`put_trace`]). That's one byte, the first, of the very file: what another build has put in its place since is the module as
/// before, and whoever has read the head of this one reads on. One with a trace, which a build that ended well has made, is copied to `last` before. (A file that's no pack is none as before.)
pub fn end(
    old: std::fs::File,
    (own, trace, last): (&Path, &Path, Option<&Path>),
    stays: impl FnOnce(&str) -> bool,
) -> std::io::Result<Ended> {
    use slean_olean::file::place_of;
    use std::io::{Seek, Write};
    // (one that holds nothing is none already)
    if old.metadata()?.len() == 0 {
        return Ok(Ended::Is(place_of(&old)?));
    }
    // (against none where the file system has no locks)
    let _ = slean_base::sync::lock_file(&old, false);
    let says = own_key(trace).and_then(|key| Some(traces_in(&old)??.0.remove(&key)?.data));
    if let Some(says) = says {
        if stays(&String::from_utf8_lossy(&says)) {
            return Ok(Ended::Stays);
        }
        // (without it the module's versions begin anew: spec 043 FR34)
        let copy = |last: &Path| -> std::io::Result<()> {
            slean_base::observe::mutate("write", last);
            let mut new = slean_base::replace::New::at(last)?;
            // (on Windows a read by position moves the file's cursor)
            let mut all = &old;
            all.rewind()?;
            std::io::copy(&mut all, &mut *new)?;
            new.put()
        };
        let _ = last.map(copy);
    }
    if slean_os::files::has_other_names(&old).unwrap_or(true) {
        return Ok(Ended::Cannot);
    }
    slean_base::observe::mutate("write", own);
    let mut at = &old;
    let is_done = at.rewind().and_then(|()| at.write_all(&[ENDED]));
    let place = place_of(&old)?;
    // (the file's lock goes before anybody is told: [`put_trace`])
    drop(old);
    written_elsewhere(trace);
    Ok(is_done.map_or(Ended::Cannot, |()| Ended::Is(place)))
}

/// Whether the pack `own` is the module that it's named for, as all lies there now.
fn is_the_module(own: &Path) -> bool {
    matches!(
        own_by(&Part::Olean.beside(own), &crate::held::Observed),
        Own::Pack(_)
    )
}

/// spec 031 FR139: whether the module's own pack `own` is what [`copy_with`] makes of `from` with `records`: the same bytes but for Lake's
/// records, and each of these there, as `same` tells it of what it says and what it is to say. One read of the file answers all of it.
pub fn is_copy_with(
    from: &Path,
    own: &Path,
    records: &[(PathBuf, String)],
    same: impl Fn(&str, &str) -> bool,
) -> bool {
    let Ok(there) = slean_base::observe::read(own) else {
        return false;
    };
    let held = records_in(&there);
    let has = |(path, says): &(PathBuf, String)| {
        let record = held
            .as_ref()
            .zip(own_key(path))
            .and_then(|(held, key)| held.get(&key));
        let said = record.and_then(|r| std::str::from_utf8(&r.data).ok());
        said.is_some_and(|said| same(said, says))
    };
    records.iter().all(has)
        && slean_base::observe::read(from)
            .is_ok_and(|from| without_lake_records(from) == without_lake_records(there))
}

/// The records in the pack `bytes`: none where somebody is writing them, or in what's no pack.
fn records_in(bytes: &[u8]) -> Option<Records> {
    traces_of(behind::of_bytes(bytes)?).map(|(records, _)| records)
}

/// Every record the packs under `dir` hold, at the path Lake would have written it as a file:
/// each package pack's records of its own package, and each module pack's, which stand for all of
/// its module's (spec 031 FR117); for tools comparing builds (`xtask lake-slean-check`).
pub fn records_under(dir: &Path) -> BTreeMap<PathBuf, Record> {
    let mut packs = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let p = e.path();
            if e.file_type().is_ok_and(|t| t.is_dir()) {
                if e.file_name() != ".git" {
                    stack.push(p);
                }
            } else if Part::Slean.is(&p) {
                packs.push(p);
            }
        }
    }
    packs.sort();
    let mut out = BTreeMap::new();
    // The package packs first: a module's own pack stands for all of its module's records.
    let (package, own): (Vec<_>, Vec<_>) = packs.into_iter().partition(|p| {
        p.file_name()
            .is_some_and(|n| n == crate::cdn::install::PACK_FILE)
    });
    for p in package {
        let Some((build, pkg, _)) = split(&Part::Trace.beside(&p)) else {
            continue;
        };
        for (key, r) in read_pack(&p).unwrap_or_default() {
            if let Some(rel) = key.strip_prefix(&format!("{pkg}/")) {
                out.insert(build.join(rel), r);
            }
        }
    }
    for p in own {
        let Some((build, _, rel)) = split(&Part::Trace.beside(&p)) else {
            continue;
        };
        let (Some(module), Some(records)) = (module_of(&rel), read_pack(&p)) else {
            continue;
        };
        let module = module.to_string();
        out.retain(|path: &PathBuf, _| {
            path.strip_prefix(&build)
                .ok()
                .and_then(|r| r.to_str())
                .and_then(module_of)
                != Some(module.as_str())
        });
        for (key, r) in records {
            out.insert(build.join(key), r);
        }
    }
    out
}

/// Forgets the packs under `dir`, as a process that starts now: another test's stay.
#[cfg(test)]
fn forget(dir: &Path) {
    let (mut own, mut packs) = (vec![], vec![]);
    OWN.for_each(|pack, _| own.push(pack.clone()));
    PACKS.for_each(|pack, _| packs.push(pack.clone()));
    let is_below = |pack: &PathBuf| pack.starts_with(dir);
    own.iter()
        .filter(|pack| is_below(pack))
        .for_each(|pack| _ = OWN.remove(pack));
    for pack in packs.iter().filter(|pack| is_below(pack)) {
        if let Some((Some(version), _)) = PACKS.remove(pack) {
            BY_FILE.remove(&version);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::held::Now;
    use slean_base::name;

    /// Whether a pack holds the module of the record at `path`: its record is read there,
    /// never from a file of its own.
    fn held(path: &Path) -> bool {
        holder(path).is_some()
    }

    fn rec(data: &[u8], mtime: (i64, u32)) -> Record {
        Record {
            data: data.to_vec(),
            mtime,
        }
    }

    /// spec 017 FR60: records come back from their bytes, in key order; bytes that are cut short, or of another layout, hold none.
    #[test]
    fn records_round_trip_and_damaged_bytes_hold_none() {
        let mut records = Records::new();
        records.insert("lib/lean/A/B.trace".into(), rec(b"{}", (1_700_000_000, 5)));
        records.insert(
            "lib/lean/A/B.olean.hash".into(),
            rec(b"0123456789abcdef", (-3, 999_999_999)),
        );
        records.insert("ir/A/B.c.hash".into(), rec(b"", (0, 0)));
        let b = encode(&records);
        assert_eq!(parse(&b), Some((records, &[][..])));
        assert!((0..b.len()).all(|n| parse(&b[..n]).is_none()), "cut short");
        let mut other = b;
        other[7] = b'1';
        assert_eq!(parse(&other), None, "another layout");
        assert!(is_record_path("lib/lean/A.trace") && is_record_path("ir/A.c.hash"));
        assert!(!is_record_path("lib/lean/A.ilean") && !is_record_path("lib/lean/A.slean"));
        assert_eq!(
            // (Windows counts a time in 100 ns)
            time_of(std::time::UNIX_EPOCH - std::time::Duration::new(3, 100)),
            (-4, 999_999_900)
        );
        assert_eq!(module_of("lib/lean/A/B.olean.server.hash"), Some("A/B"));
        assert_eq!(module_of("ir/A/B.c.hash"), Some("A/B"));
        assert_eq!(module_of("lib/lean/Top.trace"), Some("Top"));
        assert_eq!(module_of("lib/lean//A/B.trace"), Some("A/B"));
        assert_eq!(module_of("lib/libFoo.a.trace"), None, "no module's");
    }

    /// spec 017 FR60, spec 043 FR34: a write behind a module's pack that a stop cut short anywhere leaves the module's records and what's written down behind them as they were
    /// before or as they are to be, both of one write, or neither: never the new trace of one that stayed with the mark that it ran, though each of the two is whole there.
    #[test]
    fn a_write_that_was_cut_short_leaves_nothing() {
        let dir = std::env::temp_dir().join(format!("slean-cut-short-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let p = dir.join("A.slean");
        let pack = module_pack_bytes();
        std::fs::write(&p, &pack).unwrap();
        let key = "lib/lean/A.trace".to_string();
        let kept = Kept {
            finds: 3,
            grown: Some(Grown::found(1, [1, 1])),
            ..Kept::default()
        };
        let fill = |says: &str, behind: &[u8]| {
            let records = Records::from([(key.clone(), rec(says.as_bytes(), (1, 0)))]);
            fill_with(&p, &records, behind).unwrap();
            std::fs::read(&p).unwrap()
        };
        let ran = kept.to_bytes();
        let stayed = Kept::once_it_stayed(&ran).unwrap();
        // (the new inputs' trace is another one, of the same length, longer, or shorter)
        for says in [r#"{"of": "2"}"#, r#"{"of": "2", "longer": 1}"#, "{}"] {
            let old = fill(r#"{"of": "1"}"#, &ran);
            let new = fill(says, &stayed);
            let of = |bytes: &[u8]| {
                std::fs::write(&p, bytes).unwrap();
                read_whole(&p).unwrap()
            };
            let (before, after) = (of(&old), of(&new));
            assert_eq!(Kept::stayed_of(&before.1), None);
            assert_eq!(Kept::stayed_of(&after.1), Some(3));
            // (it's one write, from the end of the pack's pieces on)
            let mut torn = 0;
            for end in pack.len()..=new.len() {
                let mut cut = new[..end].to_vec();
                cut.extend(old.iter().skip(end));
                let is = of(&cut);
                assert!(
                    is == before || is == after || is == Default::default(),
                    "{end}: {is:?}"
                );
                assert!(is == after || end < new.len());
                // (as they'd be read by whoever doesn't ask the checksum)
                let by_itself = cut.get(pack.len() + 20..).and_then(parse);
                torn += usize::from(by_itself.is_some_and(|(records, behind)| {
                    records == after.0 && Kept::stayed_of(behind).is_none()
                }));
            }
            assert_eq!(torn > 0, says.len() == r#"{"of": "1"}"#.len());
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 017 FR45: the record of a module whose last component has a `.` of its own is that
    /// module's (its own `.slean` holds it), whatever kind of file it is.
    #[test]
    fn a_record_s_module_keeps_a_last_component_with_a_dot() {
        for (rel, module) in [
            ("lib/lean/Fc/Arxiv/2607.27197.trace", "Fc/Arxiv/2607.27197"),
            (
                "lib/lean/Fc/Arxiv/2607.27197.olean.server.hash",
                "Fc/Arxiv/2607.27197",
            ),
            ("ir/Fc/Arxiv/2607.27197.c.o.export", "Fc/Arxiv/2607.27197"),
            (
                "lib/lean/Fc/ErdosProblems/103.ilean.hash",
                "Fc/ErdosProblems/103",
            ),
        ] {
            assert_eq!(module_of(rel), Some(module), "{rel}");
        }
    }

    /// Bytes that don't pack.
    fn mark() -> [u8; 100] {
        std::array::from_fn(|i| (i as u32 + 1).wrapping_mul(0x9E37_79B1).to_le_bytes()[2])
    }

    /// A module's pack with [`mark`] in it, as its C.
    fn module_pack_bytes() -> Vec<u8> {
        crate::adapter::empty_module(&name!("M").into(), vec![crate::c_text::section(&mark())])
    }

    /// spec 017 FR77, DEC-12: a module whose pack is ended has no outputs, whoever asks, and whoever had the file reads on. One that its trace keeps, one that another build has put in its place
    /// since, and one that somebody else has by another name stay what they are.
    #[test]
    fn a_pack_that_is_ended_is_no_module() {
        let d = std::env::temp_dir().join(format!("slean-pack-ended-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join("pkg/.lake/build/lib/lean");
        std::fs::create_dir_all(&lib).unwrap();
        let at = |name: &str| lib.join(name);
        let (own, trace, last) = (at("M.slean"), at("M.trace"), at("M.slean.last"));
        let is = || own_by(&at("M.olean"), &Now);
        let is_the_pack = || is() == Own::Pack(own.clone());
        // (what compares the files of two builds tells such a one from a damaged one: spec 040 FR52)
        let says_none = || crate::held::says_none(&own);
        let read = |path: &Path| std::fs::read(path).unwrap();
        let open = |writes| {
            let file = std::fs::File::options().read(true).write(writes).open(&own);
            file.unwrap()
        };
        let ends = |old, stays: bool| {
            end(old, (&own, &trace, Some(&last)), |says| {
                says == "{}" && stays
            })
            .unwrap()
        };
        std::fs::write(&own, module_pack_bytes()).unwrap();
        assert!(put(&trace, b"{}"));
        let bytes = read(&own);
        assert_eq!(ends(open(true), true), Ended::Stays);
        assert!(is_the_pack() && read(&own) == bytes && !last.exists());
        assert!(!says_none());
        // (which file it is, whoever ends it gets as it is behind that: the one that's there, unless another build has put its own there)
        let place = |path: &Path| slean_olean::file::place_at(path).unwrap();
        // Another build's takes its place while this one has the old one in its hands. (In two steps: not every disk of Windows' has a file replaced that's open.)
        let (old, moved) = (open(true), at("Old.slean"));
        std::fs::rename(&own, &moved).unwrap();
        std::fs::write(&own, &bytes).unwrap();
        assert_eq!(ends(old, false), Ended::Is(place(&moved)));
        assert!(!crate::raw::is_pack(&read(&moved)) && place(&moved) != place(&own));
        assert!(is_the_pack() && read(&own) == bytes);
        assert_eq!(read(&last), bytes);
        // The one that's there.
        let had = crate::install::open(&own).unwrap();
        assert!(get(&trace).is_some());
        assert_eq!(ends(open(true), false), Ended::Is(place(&own)));
        assert_eq!(is(), Own::Nothing);
        assert!(says_none());
        assert!(get(&trace).is_none() && get_now(&trace).is_none());
        assert!(crate::install::open(&own).is_err() && !crate::install::is_whole(&own));
        assert!(had.is_what_it_says());
        // (once more: nothing's left to do, and what was copied stays)
        assert_eq!(ends(open(true), false), Ended::Is(place(&own)));
        assert!(is() == Own::Nothing && read(&last) == bytes);
        for (holds, none) in [
            (&b""[..], true),
            (b"-", false),
            (b"-LEANPK", false),
            (b"no pack's", false),
        ] {
            std::fs::write(&own, holds).unwrap();
            assert!(is() == Own::Nothing && says_none() == none);
        }
        // One that has another name, or that nobody may write to, can only be removed.
        std::fs::write(&own, &bytes).unwrap();
        let other = at("Other.slean");
        std::fs::hard_link(&own, &other).unwrap();
        assert_eq!(ends(open(true), false), Ended::Cannot);
        assert!(is_the_pack() && read(&other) == bytes);
        std::fs::remove_file(&other).unwrap();
        assert_eq!(ends(open(false), false), Ended::Cannot);
        assert!(is_the_pack() && read(&own) == bytes);
        drop(had);
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 017 FR69: a module's C is a part of its pack: Lake's records, written again and again behind it, leave it as it is.
    /// A module without C has none, and a package's pack says nobody's.
    #[test]
    fn a_module_s_c_stays_as_it_is_under_lake_s_records() {
        let d = std::env::temp_dir().join(format!("slean-pack-c-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let pack = |name: &str, c: Option<&[u8]>| {
            let its = c.map(crate::c_text::section).into_iter().collect();
            let path = d.join(name);
            std::fs::write(&path, crate::adapter::empty_module(&name!("M").into(), its)).unwrap();
            path
        };
        let (with, without) = (pack("A.slean", Some(b"int a;\n")), pack("B.slean", None));
        let c = |p: &Path| crate::c_text::of(p);
        let of_package = d.join("package.slean");
        let its = crate::install::open(&with).unwrap();
        std::fs::write(&of_package, crate::merge::package(&[&its]).unwrap()).unwrap();
        assert!(c(&with).is_some() && crate::c_text::id(&with).is_some());
        assert!(c(&of_package).is_none() && crate::c_text::id(&of_package).is_none());
        for n in [1000, 3, 50] {
            let records: Records = (0..n)
                .map(|i| (format!("lib/lean/{i}.trace"), rec(&[i as u8; 40], (i, 0))))
                .collect();
            for p in [&with, &without] {
                fill_pack(p, &records).unwrap();
                assert_eq!(read_pack(p), Some(records.clone()));
            }
            assert_eq!(c(&with).as_deref(), Some(&b"int a;\n"[..]));
            assert_eq!(c(&without), None);
        }
        assert_eq!(c(&d.join("none.slean")), None);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 040 FR11: two builds of a module are compared without what Lake keeps in its pack, whose
    /// traces hold times and messages, and with everything else: another byte of a piece shows. What
    /// is no pack is compared whole.
    #[test]
    fn two_builds_of_a_module_differ_only_in_lakes_records() {
        let d = std::env::temp_dir().join(format!("slean-pack-builds-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let p = d.join("M.slean");
        std::fs::write(&p, module_pack_bytes()).unwrap();
        let built = |trace: &[u8], at: (i64, u32)| {
            let mut records = Records::new();
            records.insert("lib/lean/M.trace".into(), rec(trace, at));
            fill_pack(&p, &records).unwrap();
            std::fs::read(&p).unwrap()
        };
        let first = built(b"{\"log\": []}", (5, 6));
        let second = built(b"{\"log\": [], \"took\": 21}", (7, 8));
        assert_ne!(first, second);
        let without = |pack: &[u8]| without_lake_records(pack.to_vec());
        assert_eq!(without(&first), without(&second));
        assert_eq!(
            without(&module_pack_bytes()),
            without(&first),
            "nothing written yet"
        );
        let mut other = second.clone();
        let at = other.windows(100).position(|w| w == mark()).unwrap();
        other[at] ^= 8;
        assert_ne!(without(&other), without(&second));
        assert_eq!(without(b"no pack"), b"no pack");
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 017 DEC-10 item 4, FR60: Lake's records are no part of what a module's pack is: written behind it, and again fewer of them, they leave the pack
    /// and its identity as they were, and are read back, whatever is left behind them of longer ones. Of ones that were cut short, or that are being
    /// written, nothing is read; what stands there of the module's `lean` ([`crate::made_of`]) is no record.
    #[test]
    fn records_behind_a_pack_are_no_part_of_it() {
        let d = std::env::temp_dir().join(format!("slean-pack-slot-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let p = d.join("M.slean");
        let bytes = module_pack_bytes();
        let id = |b: Vec<u8>| crate::raw::Pack::of_bytes(b).unwrap().content_id;
        std::fs::write(&p, &bytes).unwrap();
        assert_eq!(read_pack(&p), Some(Records::new()), "none yet");
        let mut records = Records::new();
        records.insert("lib/lean/M.trace".into(), rec(b"{\"x\": 1}", (5, 6)));
        let hash = rec(b"0123456789abcdef", (5, 6));
        records.insert("lib/lean/M.olean.hash".into(), hash);
        for _ in 0..2 {
            fill_pack(&p, &records).unwrap();
            assert_eq!(read_pack(&p), Some(records.clone()));
            let after = std::fs::read(&p).unwrap();
            // (its length, its checksum, and itself)
            assert_eq!(after.len(), bytes.len() + 20 + encode(&records).len());
            let left = [&after[..], b"of a longer one"].concat();
            assert_eq!(records_in(&left), Some(records.clone()));
            assert_eq!(after[..bytes.len()], bytes[..]);
            assert_eq!(id(after.clone()), id(bytes.clone()));
            assert_eq!(records_in(&after), Some(records.clone()));
            for cut in [bytes.len() + 1, bytes.len() + 21, after.len() - 1] {
                std::fs::write(&p, &after[..cut]).unwrap();
                assert_eq!(read_pack(&p), Some(Records::new()), "{cut}");
                assert_eq!(records_in(&after[..cut]), None);
            }
            for at in bytes.len()..after.len() {
                let mut other = after.clone();
                other[at] ^= 1;
                assert_eq!(records_in(&other), None, "{at}");
            }
            std::fs::write(&p, &after).unwrap();
            records.remove("lib/lean/M.trace");
        }
        let given = crate::made_of::Given {
            source: 1,
            setup: Some([2; 32]),
        };
        let made = crate::made_of::with(bytes, given, std::iter::empty()).unwrap();
        std::fs::write(&p, made).unwrap();
        assert_eq!(read_pack(&p), Some(Records::new()));
        // (what's no pack has none, and gets none)
        std::fs::write(&p, "no pack").unwrap();
        assert_eq!(read_pack(&p), None);
        assert!(fill_pack(&p, &Records::new()).is_err());
        assert_eq!(std::fs::read(&p).unwrap(), b"no pack");
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 017 FR60, spec 031 FR117: a record is read from its module's own `.slean` when it has
    /// one, else from its package's CDN pack (under the package's name); written and cleared in
    /// the own `.slean` (removing a file Lake left); a module of no pack keeps Lake's
    /// files.
    #[test]
    fn records_are_read_and_written_through_the_pack_holding_their_module() {
        let d = std::env::temp_dir().join(format!("slean-pack-traces-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let build = d.join("ws/.lake/packages/dep/.lake/build");
        let lib = build.join("lib/lean");
        std::fs::create_dir_all(lib.join("A")).unwrap();
        let package = lib.join(crate::cdn::install::PACK_FILE);
        std::fs::write(&package, module_pack_bytes()).unwrap();
        let mut held_records = Records::new();
        held_records.insert("dep/lib/lean/A/B.trace".into(), rec(b"cdn", (1, 0)));
        held_records.insert("dep/lib/lean/A/C.trace".into(), rec(b"cdn c", (1, 0)));
        fill_pack(&package, &held_records).unwrap();
        forget(&d);
        let b_trace = lib.join("A/B.trace");
        assert_eq!(get(&b_trace).map(|r| r.data), Some(b"cdn".to_vec()));
        assert!(held(&b_trace));
        assert!(get(&lib.join("A/B.olean.hash")).is_none(), "none held");
        // Read only: nothing written into the package pack; a clear removes Lake's file.
        assert!(!put(&lib.join("A/C.olean.hash"), b"0123456789abcdef"));
        std::fs::write(lib.join("A/C.olean.hash"), b"left").unwrap();
        assert!(clear(&lib.join("A/C.olean.hash")));
        assert!(!lib.join("A/C.olean.hash").exists());
        // Built here: its own `.slean` holds its records from then on.
        std::fs::write(lib.join("A/B.slean"), module_pack_bytes()).unwrap();
        std::fs::write(lib.join("A/B.olean.hash"), b"left behind").unwrap();
        assert!(put(&b_trace, b"built"));
        assert!(put(&lib.join("A/B.olean.hash"), b"fedcba9876543210"));
        assert!(!lib.join("A/B.olean.hash").exists(), "Lake's file removed");
        assert_eq!(get(&b_trace).map(|r| r.data), Some(b"built".to_vec()));
        forget(&d);
        let own = read_pack(&lib.join("A/B.slean")).unwrap();
        assert_eq!(
            own.keys().collect::<Vec<_>>(),
            ["lib/lean/A/B.olean.hash", "lib/lean/A/B.trace"]
        );
        assert!(clear(&lib.join("A/B.olean.hash")));
        assert!(get(&lib.join("A/B.olean.hash")).is_none());
        // As files: the package pack's records of its package, but those of a module with a pack
        // of its own, whose records stand for all of its module's.
        let files: Vec<(PathBuf, Vec<u8>)> = records_under(&d)
            .into_iter()
            .map(|(p, r)| (p, r.data))
            .collect();
        assert_eq!(
            files,
            [
                (lib.join("A/B.trace"), b"built".to_vec()),
                (lib.join("A/C.trace"), b"cdn c".to_vec()),
            ]
        );
        // Built again as `.olean` files, by stock Lake: its records are files, not those of the build
        // before, in its own `.slean`.
        std::fs::write(lib.join("A/B.olean"), b"stock Lean's").unwrap();
        std::fs::write(&b_trace, b"stock Lake's").unwrap();
        forget(&d);
        assert!(!held(&b_trace) && get(&b_trace).is_none());
        assert!(!put(&b_trace, b"built") && !clear(&b_trace));
        assert_eq!(std::fs::read(&b_trace).unwrap(), b"stock Lake's");
        // A module of no pack (the root package's, `.olean` files): Lake's files.
        let root = d.join("ws/.lake/build/lib/lean");
        std::fs::create_dir_all(&root).unwrap();
        assert!(!held(&root.join("R.trace")) && !put(&root.join("R.trace"), b"{}"));
        // A module whose own `.slean` is one that an earlier slean wrote: Lake's files.
        let old = [&b"SLEANPK\x01"[..], &[0; 200]].concat();
        std::fs::write(lib.join("A/D.slean"), old).unwrap();
        assert!(!held(&lib.join("A/D.trace")) && !put(&lib.join("A/D.trace"), b"{}"));
        forget(&d);
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 031 FR139: a module's pack out of Lake's artifact cache is copied with the records of the build that puts it there: those
    /// replace what the cached one says, what is to be without is, the others and every other section stay; the cached one stays
    /// as it was. A file that's there already isn't written over, and what's no pack is copied as it is.
    #[test]
    fn a_pack_is_copied_with_other_records() {
        let d = std::env::temp_dir().join(format!("slean-pack-copied-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join("ws/.lake/build/lib/lean");
        std::fs::create_dir_all(&lib).unwrap();
        let (cached, copy) = (d.join("cached.slean"), lib.join("M.slean.part"));
        std::fs::write(&cached, module_pack_bytes()).unwrap();
        let mut first = Records::new();
        first.insert("lib/lean/M.trace".into(), rec(b"the first build's", (1, 0)));
        first.insert("lib/lean/M.olean.hash".into(), rec(b"old", (1, 0)));
        first.insert("lib/lean/M.ilean.hash".into(), rec(b"kept", (1, 0)));
        fill_pack(&cached, &first).unwrap();
        let before = std::fs::read(&cached).unwrap();
        let trace = (lib.join("M.trace"), "this build's".to_string());
        // (a record that no pack has: Lake's file)
        let apart = (d.join("elsewhere/M.trace"), "no record".to_string());
        assert_eq!(
            (own_key(&trace.0).as_deref(), own_key(&apart.0)),
            (Some("lib/lean/M.trace"), None)
        );
        let nothing = Kept::default();
        let without = [lib.join("M.olean.hash")];
        copy_with(&cached, &copy, &[trace, apart], &without, &nothing).unwrap();
        let now = read_pack(&copy).unwrap();
        let says: Vec<_> = (now.iter())
            .map(|(key, r)| (key.as_str(), r.data.as_slice()))
            .collect();
        let kept: &[u8] = b"kept";
        assert_eq!(
            says,
            [
                ("lib/lean/M.ilean.hash", kept),
                ("lib/lean/M.trace", b"this build's")
            ]
        );
        assert!(
            now["lib/lean/M.trace"].mtime > (1, 0),
            "when it was put there"
        );
        let own = lib.join("M.slean");
        std::fs::copy(&copy, &own).unwrap();
        let is = |says: &str| {
            let records = [(lib.join("M.trace"), says.to_string())];
            is_copy_with(&cached, &own, &records, |said, says| said == says)
        };
        assert!(is("this build's") && !is("another's"));
        let of_none = [(d.join("elsewhere/M.trace"), "no record".to_string())];
        assert!(!is_copy_with(&cached, &own, &of_none, |_, _| true));
        let mut other = std::fs::read(&own).unwrap();
        let at = other.windows(100).position(|w| w == mark()).unwrap();
        other[at] ^= 8;
        std::fs::write(&own, other).unwrap();
        assert!(!is("this build's"), "another module's bytes");
        assert!(!is_copy_with(&cached, &lib.join("N.slean"), &[], |_, _| {
            true
        }));
        assert_eq!(std::fs::read(&cached).unwrap(), before);
        assert_eq!(
            without_lake_records(std::fs::read(&copy).unwrap()),
            without_lake_records(before)
        );
        assert!(
            copy_with(&cached, &copy, &[], &[], &nothing).is_err(),
            "it's there"
        );
        let (bare, there) = (d.join("bare.slean"), lib.join("N.slean.part"));
        std::fs::write(&bare, "no pack").unwrap();
        copy_with(&bare, &there, &[], &[], &nothing).unwrap();
        assert_eq!(std::fs::read(&there).unwrap(), b"no pack");
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 017 FR60: what Lake knows of a module's files lies beside them, as stock Lake's, whatever the module's own pack
    /// says of them: that may have been true of others. Of what the pack holds, it has the records itself.
    #[test]
    fn a_file_s_record_is_beside_it() {
        let d = std::env::temp_dir().join(format!("slean-pack-beside-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let build = d.join("ws/.lake/build");
        std::fs::create_dir_all(build.join("lib/lean/A")).unwrap();
        let pack = build.join("lib/lean/A/B.slean");
        std::fs::write(&pack, module_pack_bytes()).unwrap();
        let of_files = [
            "ir/A/B.c.hash",
            "ir/A/B.c.trace",
            "ir/A/B.c.o.export.hash",
            "ir/A/B.c.o.export.trace",
            "ir/A/B.c.o.noexport.trace",
            "ir/A/B.bc.o.hash",
            "ir/A/B.ltar.trace",
            "lib/lean/A/B.ir.hash",
            "lib/lean/A/B.ir.sig.hash",
            "lib/lean/A/B.ir.trace",
        ];
        let records = of_files.map(|f| (f.to_string(), rec(b"another's", (1, 0))));
        fill_pack(&pack, &Records::from(records)).unwrap();
        for f in of_files {
            let f = build.join(f);
            assert!(get(&f).is_none() && get_now(&f).is_none(), "{f:?}");
            assert!(!put(&f, b"its own") && !clear(&f), "{f:?}");
        }
        for f in ["trace", "olean.hash", "olean.private.hash", "ilean.hash"] {
            let f = build.join(format!("lib/lean/A/B.{f}"));
            assert!(put(&f, b"its own"), "{f:?}");
            assert_eq!(get_now(&f).map(|r| r.data), Some(b"its own".to_vec()));
            assert!(clear(&f) && get(&f).is_none(), "{f:?}");
        }
        forget(&d);
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 011 FR33: a process that outlives a build finds a package's records as its pack is now ([`get_now`]):
    /// those of another file at its path, though it has the size and the modification time of the one before, and
    /// those filled in since. Lake goes by what it saw first ([`get`]). Red first: whoever had asked once had
    /// the first file's for good.
    #[test]
    fn a_packages_records_are_those_of_its_file_now() {
        let d = std::env::temp_dir().join(format!("slean-pack-now-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join("dep/.lake/build/lib/lean");
        std::fs::create_dir_all(&lib).unwrap();
        let package = lib.join(crate::cdn::install::PACK_FILE);
        let pack = |data: &[u8]| {
            let mut records = Records::new();
            records.insert("dep/lib/lean/A.trace".into(), rec(data, (1, 0)));
            let part = d.join("part");
            std::fs::write(&part, module_pack_bytes()).unwrap();
            fill_pack(&part, &records).unwrap();
            let f = std::fs::File::options().write(true).open(&part).unwrap();
            f.set_modified(std::time::UNIX_EPOCH).unwrap();
            std::fs::rename(&part, &package).unwrap();
        };
        let trace = lib.join("A.trace");
        let now = || get_now(&trace).map(|r| r.data);
        pack(b"one");
        forget(&d);
        assert_eq!(get(&trace).map(|r| r.data), Some(b"one".to_vec()));
        assert_eq!(now(), Some(b"one".to_vec()));
        pack(b"two");
        assert_eq!(get(&trace).map(|r| r.data), Some(b"one".to_vec()));
        assert_eq!(now(), Some(b"two".to_vec()));
        fill_pack(&package, &Records::new()).unwrap();
        assert_eq!(now(), None);
        std::fs::remove_file(&package).unwrap();
        assert_eq!(now(), None);
        forget(&d);
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 010 FR117, spec 017 FR60: all threads of a build ask for the records of their own modules at once, of modules of their own and of a package's, whose file several packages have: each gets its
    /// own, and a package's pack is read once, by whichever path they come.
    #[test]
    fn many_threads_ask_for_the_records_of_many_modules() {
        const MODULES: usize = 200;
        let d = std::env::temp_dir().join(format!("slean-pack-many-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = |package: &str| d.join(package).join(".lake/build/lib/lean");
        let packages = ["one", "two", "three"];
        let mut records = Records::new();
        for (package, m) in packages
            .iter()
            .flat_map(|p| (0..MODULES).map(move |m| (p, m)))
        {
            let says = format!("{package} {m}");
            let key = format!("{package}/lib/lean/M{m}.trace");
            records.insert(key, rec(says.as_bytes(), (1, 0)));
        }
        let first = lib(packages[0]).join(crate::cdn::install::PACK_FILE);
        for package in packages {
            std::fs::create_dir_all(lib(package)).unwrap();
            if package == packages[0] {
                std::fs::write(&first, module_pack_bytes()).unwrap();
                fill_pack(&first, &records).unwrap();
            } else {
                let its = lib(package).join(crate::cdn::install::PACK_FILE);
                std::fs::hard_link(&first, its).unwrap();
            }
            // (every fifth one was built here)
            for m in (0..MODULES).step_by(5) {
                let own = lib(package).join(format!("M{m}.slean"));
                std::fs::write(&own, module_pack_bytes()).unwrap();
                let mut its = Records::new();
                let says = format!("own {package} {m}");
                let key = format!("lib/lean/M{m}.trace");
                its.insert(key, rec(says.as_bytes(), (1, 0)));
                fill_pack(&own, &its).unwrap();
            }
        }
        forget(&d);
        slean_base::sync::scope(|s| {
            for t in 0..16 {
                let lib = &lib;
                s.spawn(move || {
                    for i in 0..3 * MODULES {
                        let i = (i * 7 + t) % (3 * MODULES);
                        let (package, m) = (packages[i % 3], i / 3);
                        let own = if m.is_multiple_of(5) { "own " } else { "" };
                        let is = get(&lib(package).join(format!("M{m}.trace"))).unwrap();
                        assert_eq!(is.data, format!("{own}{package} {m}").into_bytes());
                    }
                });
            }
        });
        let cell = |package: &str| {
            let pack = lib(package).join(crate::cdn::install::PACK_FILE);
            records_of(&pack, Whose::Shared).unwrap()
        };
        let [one, two, three] = packages.map(cell);
        assert!(Arc::ptr_eq(&one, &two) && Arc::ptr_eq(&one, &three));
        forget(&d);
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 017 FR60: the records written at once into the pack that holds them all, by the threads of
    /// two processes, are all there, at every moment. Red first: each writer read the pack's records and
    /// wrote them back with its own; one lost the other's, or the section's bytes were one's and its
    /// directory entry the other's, which holds no record, and Lake built the module again.
    #[test]
    fn records_written_at_once_are_all_there() {
        const WRITER: &str = "RECORDS_WRITER";
        const ROUNDS: usize = 200;
        let records = [
            ["lib/lean/A.trace", "lib/lean/A.olean.hash"],
            ["lib/lean/A.olean.private.hash", "lib/lean/A.ilean.hash"],
        ];
        if let Ok(what) = std::env::var(WRITER) {
            let (process, build) = what.split_once(':').unwrap();
            let build = Path::new(build);
            let pack = build.join("lib/lean/A.slean");
            slean_base::sync::scope(|s| {
                for key in records[process.parse::<usize>().unwrap()] {
                    let pack = &pack;
                    s.spawn(move || {
                        for round in 0..ROUNDS {
                            let data = round.to_string().repeat(1 + round % 50).into_bytes();
                            assert!(put(&build.join(key), &data), "{key}, round {round}");
                            let there = read_pack(pack).unwrap().remove(key).map(|r| r.data);
                            assert_eq!(there, Some(data), "{key}, round {round}");
                        }
                    });
                }
            });
            return;
        }
        let d = std::env::temp_dir().join(format!("slean-pack-at-once-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let build = d.join("ws/.lake/build");
        std::fs::create_dir_all(build.join("lib/lean")).unwrap();
        std::fs::write(build.join("lib/lean/A.slean"), module_pack_bytes()).unwrap();
        let writers: Vec<_> = (0..records.len())
            .map(|i| {
                std::process::Command::new(std::env::current_exe().unwrap())
                    .args([
                        "--exact",
                        "lake_traces::tests::records_written_at_once_are_all_there",
                    ])
                    .env(WRITER, format!("{i}:{}", build.display()))
                    .stdout(std::process::Stdio::piped())
                    .stderr(std::process::Stdio::piped())
                    .spawn()
                    .unwrap()
            })
            .collect();
        for w in writers {
            let w = w.wait_with_output().unwrap();
            assert!(w.status.success(), "{}", String::from_utf8_lossy(&w.stdout));
        }
        let there = read_pack(&build.join("lib/lean/A.slean")).unwrap();
        let mut keys = records.concat();
        keys.sort_unstable();
        assert_eq!(there.keys().collect::<Vec<_>>(), keys);
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 017 FR60: `without_lake_records` leaves out what Lake wrote behind a module's pack, and nothing else: of what is no pack, nothing.
    #[test]
    fn a_pack_without_lake_s_records_is_the_pack() {
        let d = std::env::temp_dir().join(format!("slean-payload-end-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let (pack, its) = (d.join("A.slean"), module_pack_bytes());
        std::fs::write(&pack, &its).unwrap();
        for trace in [&[1u8; 5000][..], b"{}"] {
            let records = [("lib/lean/A.trace".to_string(), rec(trace, (1, 0)))].into();
            fill_pack(&pack, &records).unwrap();
            let now = std::fs::read(&pack).unwrap();
            assert!(now.len() > its.len() + trace.len());
            assert!(without_lake_records(now) == its);
        }
        assert_eq!(without_lake_records(b"no pack".to_vec()), b"no pack");
        let _ = std::fs::remove_dir_all(&d);
    }
}
