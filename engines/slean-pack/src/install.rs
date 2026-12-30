//! A pack where it is read (spec 017 FR52, DEC-9's decision 2): a pack shipped in its compact
//! encoding (a release's core, a CDN's package pack) becomes its raw pack once, the first time it
//! is read. [`open`] does that, and is the one way to a pack in a file for all who read one: an import, a compiled
//! program, `leanchecker`, Lake. It is unpacked in place: written to a temporary file beside it, then renamed over it,
//! so that a reader sees the compact file or the raw one, never a part of either (concurrent first
//! reads each write the same bytes, the same content id). Where its directory cannot be written
//! (a read-only toolchain), the raw pack goes to a cache ([`Cache::Packs`]) under its content id instead,
//! where that cannot be written either, to a directory of the user's own for temporary files, and
//! with nowhere to write at all, into the process's memory (Linux).
//! Both the compact pack and the raw one it decodes to are mapped, never read into the process's
//! memory (FR67): the raw pack is written through a mapping of its temporary file.
//!
//! **A raw copy is believed by its seal alone** (spec 003 FR14): the seal says what this user's slean unpacked it from
//! and which bytes it had then. A copy without one, or that holds something else by now, is unpacked again. A name and a
//! header say nothing: whoever can write to the cache can write those too.

use crate::compact;
use crate::format::{DIR_ENTRY_LEN, HEADER_LEN};
use crate::raw::{self, Backing, Pack};
use slean_base::Cache;
use slean_base::file::Place;
use slean_base::open_cache::OpenCache;
use slean_base::part::Part;
use slean_base::replace::New;
use slean_olean::archive::WritableMap;
use slean_olean::file::{self, Opened, Version};
use slean_olean::seal::{self, Key};
use std::fmt;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Why a pack can't be read.
#[derive(Debug)]
pub enum Error {
    /// The file could not be read, or no raw copy made anywhere.
    Io(PathBuf, io::Error),
    /// Its compact encoding does not decode (corrupt, or not what it says it is).
    Compact(PathBuf, compact::Error),
    /// It's no pack, or not one that this slean reads.
    Pack(PathBuf, raw::Error),
    /// spec 017 FR79: what an install brings, in a directory that isn't a package's: whose modules it stands for there,
    /// nobody can say.
    Place(PathBuf),
}

impl Error {
    /// What is wrong with the pack's header or its directory, compact or raw; `None` for anything else.
    pub fn of_pack(&self) -> Option<&raw::Error> {
        match self {
            Error::Pack(_, e) | Error::Compact(_, compact::Error::Pack(e)) => Some(e),
            Error::Io(..) | Error::Compact(..) | Error::Place(_) => None,
        }
    }

    /// The file that can't be read.
    pub fn path(&self) -> &Path {
        match self {
            Error::Io(p, _) | Error::Compact(p, _) | Error::Pack(p, _) | Error::Place(p) => p,
        }
    }

    /// What is wrong, without the path.
    pub fn what(&self) -> &dyn fmt::Display {
        match self {
            Error::Io(_, e) => e,
            Error::Compact(_, e) => e,
            Error::Pack(_, e) => e,
            Error::Place(_) => {
                &"it holds the modules of packages, and this is no package's directory (`<package>/.lake/build/lib/lean`)"
            }
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.path().display(), self.what())
    }
}

impl std::error::Error for Error {}

/// The Lean core's package pack in a toolchain's `lib/lean`: compact in a release archive, raw once
/// installed or first read.
pub const CORE: &str = slean_base::part::CORE_PACK;

/// The raw pack for a path: the file there, or the raw copy of the compact pack there.
#[derive(Clone)]
struct Raw {
    /// Which file is at the pack's path: what a process keeps of a pack goes by it ([`crate::raw::Key`]).
    at: Place,
    /// What is read.
    raw: Arc<Opened>,
    /// Whether it's believed without a look at all of it: a raw copy, by its seal, or as this process has just made it.
    sealed: bool,
}

impl Raw {
    /// The file at the pack's path, raw itself.
    fn itself(file: Opened) -> Raw {
        Raw {
            at: file.place(),
            raw: Arc::new(file),
            sealed: false,
        }
    }

    /// `copy`, the raw copy of the compact pack `file`.
    fn copy(file: &Opened, copy: Opened) -> Raw {
        Raw {
            at: file.place(),
            raw: Arc::new(copy),
            sealed: true,
        }
    }

    /// The pack, its header and directory checked, and that it holds what its content id names: the one that the process has
    /// of this version of the file, while somebody has it or it's among the [`KEPT`] asked for last.
    fn pack(&self, path: &Path) -> Result<Arc<Pack>, Arc<Error>> {
        PACKS.get_or_open((self.at, self.raw.number()), (), || {
            let map = self.raw.mapped();
            let map = map.map_err(|e| Error::Io(path.to_path_buf(), e))?;
            let bad = |e| Error::Pack(path.to_path_buf(), e);
            let pack = Pack::of_file(map, self.at).map_err(bad)?;
            match self.sealed {
                true => Ok(pack.from_file(&self.raw)),
                false if is_whole(&self.raw, &pack) => {
                    Ok(pack.from_file(&self.raw).in_itself(&self.raw))
                }
                false => Err(bad(raw::Error::Altered))?,
            }
        })
    }
}

/// spec 017 FR74: whether the pack `pack`, all of the file `file`, holds what its content id names: found out once for each
/// version of the file, and recorded for this user's other processes as a region found valid is (FR22), by an identity that
/// tells of later changes. (Reading all of it takes 0.3 s a gigabyte on one thread.)
fn is_whole(file: &Opened, pack: &Pack) -> bool {
    use slean_olean::valid_cache::{NO_DIGEST, Policy, known, note};
    let lasting = file.told().lasts();
    let id = file.id();
    if lasting && known(&id, Policy::WHOLE) {
        return true;
    }
    #[cfg(test)]
    READS.with(|n| n.set(n.get() + 1));
    let whole = pack.is_what_it_says();
    if whole && lasting {
        note(&id, Policy::WHOLE, &NO_DIGEST);
    }
    whole
}

#[cfg(test)]
thread_local! {
    /// How many packs this thread has read whole ([`is_whole`]).
    static READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many packs stay open that nobody has: whoever reads one again soon, the next module's code or its records, finds
/// it.
const KEPT: usize = 8;

/// The packs that the process has open, by which file and version each is.
static PACKS: OpenCache<(Place, Version), (), Pack, Arc<Error>> = OpenCache::new(KEPT);

/// The pack that this process has just put at `path`, once the kernel, where it can, says that nobody changes it any more: it
/// changed in the present step of the clock, which is over in some milliseconds.
fn settled(path: &Path) -> Result<(Opened, Option<Claims>), Error> {
    let mut found = look(path)?;
    for _ in 0..20 {
        if found.0.told() != file::Told::Changing {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(2));
        found = look(path)?;
    }
    Ok(found)
}

/// spec 017 FR77: from now on the pack in the file at `path` is open for those alone who have it. Whoever removes the file, or
/// puts another in its place, says so first: some of Windows' disks keep a mapped file's name after it was removed, and let
/// nobody replace it.
pub fn let_go(path: &Path) {
    crate::ilean::let_go(path);
    if let Ok(its) = file::place_at(path) {
        PACKS.let_go(|pack| pack.is_at(its));
    }
}

/// The pack in the file at `path`: **the one way to it.** It's raw, a compact one unpacked where it is read ([`self`]),
/// its header and its directory are checked, and that it holds what its content id names ([`is_whole`]). As long as the file is the same version ([`file::open`]) and somebody
/// has the pack, whoever opens it gets that one, by this path or by another one that leads there; so what is made of a
/// pack can be kept by which pack it is ([`Pack::key`]). (Of a raw one that the process has, one look at the file says it: [`file::known_at`]. A compact one is known by the version of its raw copy.)
pub fn open(path: &Path) -> Result<Arc<Pack>, Arc<Error>> {
    match file::known_at(path).and_then(|known| PACKS.get(&known, &())) {
        Some(pack) => Ok(pack),
        None => open_with(path, &[&cache, &temporary]),
    }
}

/// The file that [`open`] reads for `path`: the one there, or the raw copy of the compact pack there, wherever that is. For
/// what a pack has besides its modules ([`crate::lake_traces`]).
pub(crate) fn raw_file(path: &Path) -> Result<Arc<Opened>, Error> {
    Ok(raw_of(path, &[&cache, &temporary])?.raw)
}

/// [`open`] with `homes` in the place of the cache and the temporary files.
fn open_with(path: &Path, homes: Homes<'_>) -> Result<Arc<Pack>, Arc<Error>> {
    let mut again = false;
    loop {
        let pack = raw_of(path, homes)?.pack(path);
        // (Lake writes a module's records into its pack in place: a file that has grown since it was mapped)
        let cut = |e: &Arc<Error>| matches!(&**e, Error::Pack(_, raw::Error::Truncated(_)));
        if again || !pack.as_ref().is_err_and(cut) {
            return pack;
        }
        again = true;
    }
}

/// Whether the pack at `path` is a compact one.
pub fn is_compact_file(path: &Path) -> Result<bool, Error> {
    Ok(look(path)?.1.is_some())
}

/// A directory for raw copies, and the key that seals them there, made when there is none.
struct Home {
    dir: PathBuf,
    key: fn(&Path) -> Result<Key, String>,
}

/// Each a [`Home`], asked for only where the pack itself is not raw.
type Homes<'a> = &'a [&'a dyn Fn() -> Option<Home>];

fn cache() -> Option<Home> {
    let dir = Cache::Packs.dir()?;
    Some(Home {
        dir,
        key: |_| Cache::Packs.key(),
    })
}

fn temporary() -> Option<Home> {
    let dir = slean_olean::archive::own_temp_dir(Cache::Packs)?;
    // (its own secret: there may be no home to have one in)
    Some(Home {
        dir,
        key: |dir| Cache::Packs.key_in(dir),
    })
}

/// A compact pack as it says it is, its header and directory: they name each raw section by its kind, its length and
/// its hash. Whether that's true, only unpacking it says.
struct Claims(Vec<u8>);

impl Claims {
    /// The name of a raw copy of it: its content id.
    fn name(&self) -> String {
        Part::Slean.name(&hex(&self.0[48..80]))
    }

    fn source(&self) -> Source {
        let digest = slean_base::hash::digest(&self.0);
        Source(format!(
            "the compact pack {}",
            slean_base::hash::hex(&digest)
        ))
    }
}

/// What a raw pack was unpacked from, as its seal says it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Source(String);

impl Source {
    /// The CDN's object of the digest `digest`, whose pack has the content id that begins with `id`, both in hexadecimal.
    pub(crate) fn object(digest: &str, id: &str) -> Source {
        Source(format!("the object {digest} of {id}"))
    }

    /// As a line of a seal.
    pub(crate) fn line(&self) -> &String {
        &self.0
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// The file at `path`, and what it claims to be when it's a compact pack.
///
/// One that is long enough for a pack and doesn't begin as one is an error, found without a mapping of it. Each import asks this of every
/// module's `.ir` file, a stock toolchain's in most projects; and as a mapping goes away, every processor that runs another of the
/// process's threads is interrupted.
fn look(path: &Path) -> Result<(Opened, Option<Claims>), Error> {
    let at = |e| Error::Io(path.to_path_buf(), e);
    let file = file::open(path).map_err(at)?;
    let mut head = vec![0u8; HEADER_LEN];
    let claims = match file.read_whole_at(&mut head, 0) {
        Ok(()) if !raw::is_pack(&head) => {
            return Err(Error::Pack(path.to_path_buf(), raw::Error::no_pack()));
        }
        Ok(()) if compact::is_compact(&head) => Some(claims(&file, head).map_err(at)?),
        // Shorter than a header: not a pack, which its reader reports.
        Err(e) if e.kind() != io::ErrorKind::UnexpectedEof => return Err(at(e)),
        _ => None,
    };
    Ok((file, claims))
}

/// What the compact pack `file`, whose header is `head`, claims to be.
fn claims(file: &Opened, mut head: Vec<u8>) -> io::Result<Claims> {
    let sections = u32::from_le_bytes(head[84..88].try_into().expect("4 bytes"));
    // (no pack has as many, or a directory that its file ends in: one that says so doesn't open)
    let end = file.id().size().min(1 << 30) as usize;
    let end = end.min(HEADER_LEN + sections.min(1 << 10) as usize * DIR_ENTRY_LEN);
    head.resize(end.max(HEADER_LEN), 0);
    file.read_whole_at(&mut head[HEADER_LEN..], HEADER_LEN as u64)?;
    Ok(Claims(head))
}

/// The raw pack for `path`, unpacked if it's not there yet.
fn raw_of(path: &Path, homes: Homes<'_>) -> Result<Raw, Error> {
    if let Ok(raw) = find(path, homes)? {
        return Ok(raw);
    }
    // One first read at a time unpacks it: concurrent first reads (a release's tests starting
    // together, a build's workers) each decoded the pack, a gigabyte and seconds of CPU each, and
    // could run the machine out of memory; the others wait for the lock, then find it raw. With no
    // lock to take (nowhere writable), each unpacks.
    let _lock = unpack_lock(path, homes);
    match find(path, homes)? {
        Ok(raw) => Ok(raw),
        Err((file, claims)) => {
            let raw = unpack(path, &file, &claims, homes)?;
            // (open before the others of this process find the file: what was just unpacked needn't be read again)
            let _ = raw.pack(path);
            Ok(raw)
        }
    }
}

/// The raw pack for `path` that is there already: the file itself, or a copy that slean made before ([`kept`]); else the
/// compact pack.
fn find(path: &Path, homes: Homes<'_>) -> Result<Result<Raw, (Opened, Claims)>, Error> {
    let (file, claims) = look(path)?;
    let Some(claims) = claims else {
        return Ok(Ok(Raw::itself(file)));
    };
    let mut homes = homes.iter().filter_map(|home| home());
    match homes.find_map(|home| kept(&home, &claims)) {
        Some(copy) => Ok(Ok(Raw::copy(&file, copy))),
        None => Ok(Err((file, claims))),
    }
}

/// The raw copies that this process knows to be right, each by its version, and what they were unpacked from.
fn found() -> slean_base::sync::MutexGuard<'static, Vec<(Version, Source)>> {
    static FOUND: slean_base::sync::Mutex<Vec<(Version, Source)>> =
        slean_base::sync::Mutex::new(Vec::new());
    FOUND.lock().unwrap_or_else(|e| e.into_inner())
}

/// The raw copy in `home` of the compact pack `claims`, when this user's slean unpacked it from that one and it holds what
/// it held then (spec 003 FR14). Where a file's version doesn't tell of every change ([`file::Told`]), that takes a
/// read of all of it, once a process.
fn kept(home: &Home, claims: &Claims) -> Option<Opened> {
    let copy = home.dir.join(claims.name());
    let file = file::open(&copy).ok()?;
    let this = (file.number(), claims.source());
    if !found().contains(&this) {
        let key = (home.key)(&home.dir).ok()?;
        seal::known(&key, &copy, &file, std::slice::from_ref(&this.1.0)).ok()?;
        slean_base::cache::mark_used(&copy);
        found().push(this);
    }
    Some(file)
}

/// The lock a first read of the pack at `path` holds while it unpacks it: `.<name>.lock` beside
/// it, else in the first of `homes` that can be written; `None` when none can.
fn unpack_lock(path: &Path, homes: Homes<'_>) -> Option<std::fs::File> {
    let name = path.file_name()?.to_string_lossy().into_owned();
    let take = |dir: &Path| -> Option<std::fs::File> {
        let f = std::fs::OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(dir.join(format!(".{name}.lock")))
            .ok()?;
        slean_base::sync::lock_file(&f, false).ok()?;
        Some(f)
    };
    path.parent().and_then(take).or_else(|| {
        homes.iter().find_map(|home| {
            let dir = home()?.dir;
            std::fs::create_dir_all(&dir).ok()?;
            take(&dir)
        })
    })
}

/// Why [`unpack_into`] made no raw pack.
#[derive(Debug)]
pub(crate) enum Unpack {
    /// The compact pack does not decode.
    Decode(compact::Error),
    /// Its raw file could not be made, mapped, synced or renamed into place.
    Io(io::Error),
}

/// The compact pack `file` at `path` unpacked: in place, into one of `homes` or into memory.
fn unpack(path: &Path, file: &Opened, claims: &Claims, homes: Homes<'_>) -> Result<Raw, Error> {
    let io = |e| Error::Io(path.to_path_buf(), e);
    let bytes: Backing = file.mapped().map_err(io)?;
    let (made, failed) = match unpack_into(path, &bytes, false) {
        Ok(made) => (Some(made), None),
        Err(Unpack::Decode(e)) => return Err(Error::Compact(path.to_path_buf(), e)),
        Err(Unpack::Io(e)) => (None, Some(e)),
    };
    // (where it couldn't be, another first read may have renamed its own raw pack over it meanwhile)
    if let Ok((now, None)) = settled(path) {
        // What came out was compared with its content id. That's enough for this process where nobody can say what becomes of the file. Where the
        // kernel can, it's read once more, and recorded for the user's other processes: of what came before, nobody would have told.
        let sealed = made == Some(now.place()) && now.told() == file::Told::None;
        return Ok(Raw {
            sealed,
            ..Raw::itself(now)
        });
    }
    for home in homes.iter().filter_map(|home| home()) {
        let _ = std::fs::create_dir_all(&home.dir);
        // (where nothing can be sealed, a copy would be made again by each process that reads the pack)
        let Ok(key) = (home.key)(&home.dir) else {
            continue;
        };
        let copy = home.dir.join(claims.name());
        match unpack_into(&copy, &bytes, true) {
            Ok(made) => {
                if let Some(kept) = keep(&key, &copy, claims, made) {
                    // (a copy that goes is made again when it's asked for)
                    Cache::Packs.trim(&home.dir, &[&copy]);
                    return Ok(Raw::copy(file, kept));
                }
            }
            Err(Unpack::Decode(e)) => return Err(Error::Compact(path.to_path_buf(), e)),
            // (the next place, then)
            Err(Unpack::Io(_)) => {}
        }
    }
    #[cfg(target_os = "linux")]
    match in_memory(file, claims, &bytes) {
        Ok(raw) => return Ok(raw),
        Err(Unpack::Decode(e)) => return Err(Error::Compact(path.to_path_buf(), e)),
        Err(Unpack::Io(_)) => {}
    }
    // The pack's own place: what a user can mend.
    Err(io(
        failed.unwrap_or_else(|| io::ErrorKind::ResourceBusy.into())
    ))
}

/// spec 017 FR52, FR67: the compact pack `bytes` decoded into a new file beside `dest`, through a shared mapping of it,
/// and put in its place once all of it is on the disk (synced through the handle that wrote it: Windows flushes no handle
/// opened only to read, "Access is denied"). Which file it is. A `private` one nobody but the user can write to, from the
/// start: what is sealed is what was unpacked, whoever else can write to its directory.
fn unpack_into(dest: &Path, bytes: &Backing, private: bool) -> Result<Place, Unpack> {
    let new = match private {
        true => New::private(dest),
        false => New::at(dest),
    };
    let new = new.map_err(Unpack::Io)?;
    let raw = decode_into(bytes, &new, false)?;
    raw.flush().map_err(Unpack::Io)?;
    drop(raw);
    let place = new.metadata().and_then(|md| file::place_of(&new, &md));
    let place = place.map_err(Unpack::Io)?;
    new.put_on_disk().map_err(Unpack::Io)?;
    Ok(place)
}

/// spec 017 FR67: the compact pack `bytes` decoded into the new file `file` through a shared mapping of it, and what it says
/// it holds compared with what came out ([`compact::decode_into_file`]): the raw pack's gigabytes are the page cache's, not
/// the process's memory. With `slots`, laid out with its DEC-10 slots. The mapping outlives the handle.
pub(crate) fn decode_into(
    bytes: &Backing,
    file: &std::fs::File,
    slots: bool,
) -> Result<WritableMap, Unpack> {
    compact::decode_into_file(bytes.clone(), file, slots).map_err(|e| match e {
        compact::Error::Output(e) => Unpack::Io(e),
        e => Unpack::Decode(e),
    })
}

/// Seals the raw copy at `copy` of the compact pack `claims`, the file `made` that this process has just unpacked from it,
/// for whoever asks next ([`kept`]); `None` when another file is there by now.
fn keep(key: &Key, copy: &Path, claims: &Claims, made: Place) -> Option<Opened> {
    // (settled: its seal names this version for the next process only where the kernel tells of later changes)
    let (file, _) = settled(copy).ok()?;
    if file.place() != made {
        return None;
    }
    let source = claims.source();
    if let Ok(digest) = file.digest() {
        seal::note(key, copy, &file, &digest, std::slice::from_ref(&source.0));
    }
    // (this process knows it without the seal, should that not be written)
    found().push((file.number(), source));
    Some(file)
}

/// The compact pack `file`, whose bytes are `bytes`, decoded into this process's memory, once: a file that
/// only this process can open, as long as it lives.
#[cfg(target_os = "linux")]
fn in_memory(file: &Opened, claims: &Claims, bytes: &Backing) -> Result<Raw, Unpack> {
    use std::os::fd::AsRawFd as _;
    static KEPT: slean_base::sync::Mutex<Vec<(Source, Raw)>> =
        slean_base::sync::Mutex::new(Vec::new());
    let mut kept = KEPT.lock().unwrap_or_else(|e| e.into_inner());
    let at = file.place();
    if let Some((_, raw)) = kept.iter().find(|(of, _)| *of == claims.source()) {
        return Ok(Raw { at, ..raw.clone() });
    }
    let made = slean_olean::archive::memory_file().map_err(Unpack::Io)?;
    decode_into(bytes, &made, false)?;
    let path = PathBuf::from(format!("/proc/self/fd/{}", made.as_raw_fd()));
    let raw = Raw::copy(file, file::open(&path).map_err(Unpack::Io)?);
    kept.push((claims.source(), raw.clone()));
    Ok(raw)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::format::{Profile, Ref, value_kind};
    use crate::tables::ValueTable;
    use crate::write;

    fn sample() -> Vec<u8> {
        sample_of(1)
    }

    /// A pack of two values, the number `n` in one.
    fn sample_of(n: u64) -> Vec<u8> {
        let mut v = ValueTable::default();
        let a = v
            .intern(value_kind::CTOR, 0, &[Ref::Scalar(n), Ref::Scalar(2)], &[])
            .unwrap();
        v.intern(
            value_kind::ARRAY,
            0,
            &[Ref::Value(a), Ref::Value(a)],
            &[3; 9],
        )
        .unwrap();
        let sections: Vec<write::Section> =
            write::value_sections(&v).unwrap().into_iter().collect();
        write::to_bytes(Profile::Package, "lean v4.36.0", &sections).0
    }

    fn compact_of(raw: &[u8]) -> Vec<u8> {
        compact::encode(&Pack::of_bytes(raw.to_vec()).unwrap(), 3).unwrap()
    }

    fn scratch(name: &str) -> PathBuf {
        let d =
            std::env::temp_dir().join(format!("slean-pack-install-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// The directory `dir` for raw copies, sealed with a key of the test's own: another one for each `KEY`.
    fn home<const KEY: u8>(dir: &Path) -> Option<Home> {
        Some(Home {
            dir: dir.to_path_buf(),
            key: |_| Ok([KEY; 32]),
        })
    }

    /// What is read of the pack at `path`.
    fn read(path: &Path, homes: Homes<'_>) -> Result<Vec<u8>, Arc<Error>> {
        open_with(path, homes).map(|pack| pack.bytes().to_vec())
    }

    /// spec 017 FR84: a file that doesn't begin as a pack is none by its first bytes: it isn't mapped, and what's said of it is what its
    /// reader says. One that is shorter than a pack's header is told by its length.
    #[test]
    #[cfg(target_os = "linux")]
    fn a_file_that_begins_as_no_pack_is_not_mapped() {
        let d = scratch("no-pack");
        let homes: Homes<'_> = &[&|| None];
        let mapped = |path: &Path| {
            let map = std::fs::read_to_string("/proc/self/maps").unwrap();
            map.contains(&*path.canonicalize().unwrap().to_string_lossy())
        };
        for (name, bytes) in [
            ("M.ir", vec![b'o'; HEADER_LEN]),
            ("Big.ir", vec![0; 1 << 20]),
            ("Short.ir", vec![b'o'; HEADER_LEN - 1]),
        ] {
            let path = d.join(name);
            std::fs::write(&path, &bytes).unwrap();
            let held = file::open(&path).unwrap().mapped().unwrap();
            let its_reader = Pack::of_bytes(held.to_vec()).err().unwrap();
            drop(held);
            let said = read(&path, homes).unwrap_err();
            assert_eq!(said.of_pack(), Some(&its_reader), "{name}");
            let is_long = bytes.len() >= HEADER_LEN;
            assert_eq!(look(&path).is_err(), is_long, "{name}");
            assert!(!mapped(&path));
        }
        let pack = d.join("P.slean");
        std::fs::write(&pack, sample()).unwrap();
        let open = open_with(&pack, homes).unwrap();
        assert!(mapped(&pack), "a pack is");
        drop(open);
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 017 FR52: a compact pack read for the first time is unpacked in place, byte for byte
    /// its raw pack, and read as it is from then on; a raw pack is read as it is.
    #[test]
    fn a_compact_pack_is_unpacked_once_in_place() {
        let d = scratch("in-place");
        let raw = sample();
        let file = d.join("core.slean");
        std::fs::write(&file, compact_of(&raw)).unwrap();
        assert_eq!(read(&file, &[]).unwrap(), raw);
        assert_eq!(std::fs::read(&file).unwrap(), raw);
        // Raw from then on: read as it is.
        let place = file::open(&file).unwrap().place();
        let again = raw_of(&file, &[]).unwrap();
        assert_eq!((again.at, again.raw.place()), (place, place));
        assert_eq!(read(&file, &[]).unwrap(), raw);
        // No temporary file left beside it (its lock stays).
        let left: Vec<_> = std::fs::read_dir(&d)
            .unwrap()
            .flatten()
            .map(|e| e.file_name())
            .collect();
        assert!(
            left.iter().all(|n| !n.to_string_lossy().ends_with(".part")),
            "{left:?}"
        );
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR54: a pack in a file is opened once for all who read it, by its path or another that leads to the
    /// file, and is the same one while somebody has it: Lake's records written into it make it another version of the
    /// same pack. A file put in its place is another pack, though it holds the same.
    #[test]
    fn a_pack_in_a_file_is_opened_once() {
        let d = scratch("once");
        let raw = sample();
        let (file, link, next) = (d.join("P.slean"), d.join("link.slean"), d.join("next"));
        crate::lake_traces::write_with_slots(&raw, &file).unwrap();
        std::fs::hard_link(&file, &link).unwrap();
        let before = open(&file).unwrap();
        // (Lake writes a module's records into its pack in place)
        let record = crate::lake_traces::Record {
            data: vec![b'x'; 9000],
            mtime: (1_700_000_000, 0),
        };
        let records = [("M.trace".to_string(), record)].into_iter().collect();
        crate::lake_traces::fill_pack(&file, &records).unwrap();
        let one = open(&file).unwrap();
        assert!(!Arc::ptr_eq(&one, &before));
        assert_eq!(one.key(), before.key());
        assert_eq!(one.bytes(), std::fs::read(&file).unwrap());
        assert!(one.bytes().len() > before.bytes().len() + 9000);
        // (a file that was just written may still change, and is another version each time then)
        let end = std::time::Instant::now() + std::time::Duration::from_secs(30);
        while !Arc::ptr_eq(&open(&file).unwrap(), &open(&link).unwrap()) {
            assert!(std::time::Instant::now() < end, "two for one file");
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
        let two = open(&file).unwrap();
        assert_eq!(two.key(), one.key());
        std::fs::write(&next, &raw).unwrap();
        std::fs::rename(&next, &file).unwrap();
        let other = open(&file).unwrap();
        assert!(!Arc::ptr_eq(&other, &two));
        assert_ne!(other.key(), two.key());
        assert_eq!(other.content_id, two.content_id);
        // What it says is no pack, or is cut short, is an error with the path once.
        std::fs::write(&next, &raw[..raw.len() - 64]).unwrap();
        let said = open(&next).err().unwrap().to_string();
        assert_eq!(said, format!("{}: pack truncated: section", next.display()));
        std::fs::write(&next, b"no pack").unwrap();
        assert!(matches!(
            &*open(&next).err().unwrap(),
            Error::Pack(_, raw::Error::Truncated(_))
        ));
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR74: a pack in a file opens only if it holds what its content id names, whichever byte of it is another; Lake's
    /// records, which it says nothing of, may be others. Once it was found so it isn't read again, while its file is the same
    /// version.
    #[test]
    fn a_pack_whose_contents_are_others_does_not_open() {
        let d = scratch("altered");
        let raw = sample();
        let (file, next) = (d.join("P.slean"), d.join("next"));
        let put = |b: &[u8]| {
            std::fs::write(&next, b).unwrap();
            std::fs::rename(&next, &file).unwrap();
        };
        let altered = |file: &Path| {
            let e = open(file).err();
            e.is_some_and(|e| e.of_pack() == Some(&raw::Error::Altered))
        };
        put(&raw);
        assert!(open(&file).is_ok());
        let sections = Pack::of_bytes(raw.clone()).unwrap().sections;
        for s in sections.iter().filter(|s| !s.range.is_empty()) {
            let mut b = raw.clone();
            b[s.range.end - 1] ^= 1;
            put(&b);
            assert!(altered(&file), "{:?}", s.kind);
        }
        let mut b = raw.clone();
        b[48] ^= 1;
        put(&b);
        assert!(altered(&file), "another's id");
        let said = open(&file).err().unwrap().to_string();
        assert!(
            said.ends_with("its contents are not those that its content id names"),
            "{said}"
        );

        // Lake's records are no part of what it names.
        crate::lake_traces::write_with_slots(&raw, &file).unwrap();
        let record = crate::lake_traces::Record {
            data: vec![b'x'; 9000],
            mtime: (1_700_000_000, 0),
        };
        let records = [("M.trace".to_string(), record)].into_iter().collect();
        crate::lake_traces::fill_pack(&file, &records).unwrap();
        assert!(open(&file).is_ok());

        // Found out once: from then on what is recorded of the file answers, for as long as it has its identity. (One that was
        // just written may still change, and isn't recorded.)
        std::thread::sleep(slean_base::file::SETTLED + std::time::Duration::from_millis(100));
        let opened = file::open(&file).unwrap();
        let pack = open(&file).unwrap();
        assert!(is_whole(&opened, &pack));
        use slean_olean::valid_cache::{Policy, known};
        assert!(known(&opened.id(), Policy::WHOLE));
        assert!(!known(&opened.id(), Policy::DATA), "it is no region");
        let _ = std::fs::remove_dir_all(&d);
    }

    /// The directories whose files the tests of a pack that was just written go through: the temporary one, and one in memory where
    /// there's one (Linux), whose files nobody can say of whether somebody writes them.
    fn directories(name: &str) -> Vec<PathBuf> {
        let mut all = vec![scratch(name)];
        let memory = Path::new("/dev/shm");
        if cfg!(target_os = "linux") && memory.is_dir() {
            let d = memory.join(format!("slean-pack-install-{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&d);
            std::fs::create_dir_all(&d).unwrap();
            all.push(d);
        }
        all
    }

    /// How often this thread has read a pack whole since it was asked last.
    fn reads() -> usize {
        READS.with(|n| n.replace(0))
    }

    /// spec 017 FR74: where nobody can say whether a pack's file is still written, one that was written a moment ago is one pack however often it's
    /// opened, mapped once and read whole once. Where the kernel says that somebody has it open for writing it's read whole each time, and
    /// once more when nobody has. Written over in place it's another, by its content id where nothing else tells.
    #[test]
    fn a_pack_that_was_just_written_is_read_whole_once() {
        let mut says = Vec::new();
        for d in directories("fresh") {
            let file = d.join("P.slean");
            std::fs::write(&file, sample()).unwrap();
            let writer = || std::fs::File::options().append(true).open(&file).unwrap();
            let writes = writer();
            let told = file::open(&file).unwrap().told();
            reads();
            let first = open(&file).unwrap();
            for _ in 0..5 {
                let again = open(&file).unwrap();
                assert_eq!(Arc::ptr_eq(&first, &again), told == file::Told::None);
            }
            let each = match told {
                file::Told::None => 1,
                file::Told::Changing => 6,
                told => panic!("{told:?}, though it's open for writing"),
            };
            assert_eq!(reads(), each, "{told:?}");
            drop(writes);
            // (a child that another test starts may have it open a moment longer)
            let (settled, _) = settled(&file).unwrap();
            assert_ne!(settled.told(), file::Told::Changing);
            let last = open(&file).unwrap();
            assert!(Arc::ptr_eq(&last, &open(&file).unwrap()));
            assert_eq!(reads(), each / 6, "{told:?}, once nobody writes it");

            // Another one of the same length in its place, whatever time the file says it was written at.
            let when = std::fs::metadata(&file).unwrap().modified().unwrap();
            std::fs::write(&file, sample_of(3)).unwrap();
            writer().set_modified(when).unwrap();
            assert_ne!(open(&file).unwrap().content_id, first.content_id);
            says.push(told);
            let _ = std::fs::remove_dir_all(&d);
        }
        assert!(says.contains(&file::Told::None) || !Path::new("/dev/shm").is_dir());
    }

    /// spec 017 FR74: a byte stored into a pack through a mapping of its file, whose page isn't written back yet, leaves the file the identity
    /// that it had. Where the kernel says that somebody has it mapped so, the pack is refused at the next time that it's opened, also when it was
    /// stored after the pack was read last and nobody has the mapping any more. (perf-snapshot, Dec 25, 2026: the pack that the process had was given.)
    #[cfg(target_os = "linux")]
    #[test]
    fn a_byte_stored_through_a_mapping_is_seen() {
        let d = scratch("stored");
        let raw = sample();
        let at = Pack::of_bytes(raw.clone()).unwrap().sections;
        let at = at.iter().rfind(|s| !s.range.is_empty()).unwrap().range.end - 1;
        let file = d.join("P.slean");
        std::fs::write(&file, &raw).unwrap();
        let writes = std::fs::File::options()
            .read(true)
            .write(true)
            .open(&file)
            .unwrap();
        let mut map = slean_olean::archive::map_writable(&writes).unwrap();
        // (past the clock's step)
        std::thread::sleep(std::time::Duration::from_millis(25));
        let id = || slean_base::file::FileId::at(&file, true).unwrap();
        let says = file::open(&file).unwrap().told() == file::Told::Changing;
        for held in [true, false] {
            // (a store is dated where the page was written back before it, which the system does when it likes: then it's tried again)
            let unseen = (0..100).find_map(|_| {
                map[at] = raw[at];
                let (was, right) = (id(), open(&file).unwrap());
                map[at] = raw[at] ^ 1;
                (id() == was).then_some(right)
            });
            let right = unseen.expect("each store was dated");
            if held {
                assert_eq!(open(&file).is_err(), says);
                assert!(!right.is_what_it_says(), "its mapping shows the file");
            }
        }
        drop((map, writes));
        let _ = settled(&file).unwrap();
        assert_eq!(open(&file).is_err(), says);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR74: a compact pack that this process unpacks in its place is one pack from then on. Where the file's identity will tell of later
    /// changes it's read whole once, and that's recorded for the user's other processes; elsewhere it isn't read. The raw copy of one whose
    /// directory can't be written isn't read whole either: its seal says what it holds.
    #[test]
    fn what_a_process_unpacks_it_reads_whole_once_at_most() {
        // (often: whether the file changed in the present step of the clock is chance)
        let each = directories("unpacked").into_iter();
        for (d, n) in each.flat_map(|d| (0..20).map(move |n| (d.clone(), n))) {
            std::fs::create_dir_all(&d).unwrap();
            let packed = d.join("C.slean");
            std::fs::write(&packed, compact_of(&sample_of(500 + n))).unwrap();
            reads();
            let unpacked = open(&packed).unwrap();
            for _ in 0..5 {
                assert!(Arc::ptr_eq(&unpacked, &open(&packed).unwrap()));
            }
            assert!(!is_compact_file(&packed).unwrap());
            let now = file::open(&packed).unwrap();
            let lasts = now.told().lasts();
            assert_eq!(reads(), usize::from(lasts), "{:?}", now.told());
            use slean_olean::valid_cache::{Policy, known};
            assert_eq!(known(&now.id(), Policy::WHOLE), lasts);
            let _ = std::fs::remove_dir_all(&d);
        }
    }

    /// See [`what_a_process_unpacks_it_reads_whole_once_at_most`].
    #[cfg(target_os = "linux")]
    #[test]
    fn a_raw_copy_is_not_read_whole_for_its_content_id() {
        use std::os::fd::AsRawFd as _;
        // (often: whether the copy changed in the present step of the clock is chance)
        let d = scratch("copied");
        let cache = d.join("cache");
        let homes: Homes<'_> = &[&|| home::<1>(&cache)];
        for n in 0..20 {
            // (in a directory where nobody can make a file, so that it's never unpacked in place)
            let packed = d.join(format!("{n}.slean"));
            std::fs::write(&packed, compact_of(&sample_of(700 + n))).unwrap();
            let held = std::fs::File::open(&packed).unwrap();
            let path = PathBuf::from(format!("/proc/self/fd/{}", held.as_raw_fd()));
            reads();
            let first = open_with(&path, homes).unwrap();
            for _ in 0..5 {
                assert!(Arc::ptr_eq(&first, &open_with(&path, homes).unwrap()));
            }
            assert!(is_compact_file(&path).unwrap(), "left as it is");
            assert_eq!(reads(), 0);
        }
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR52, FR67: an unpacked pack is written through a mapping of its new file and
    /// synced through the one handle that made it, then renamed over the file it replaces, leaving
    /// nothing beside it. Windows refuses to flush a handle opened only to read (os error 5): every
    /// first read of a release's compact core failed there, the by-itself import smoke of
    /// `release verify` (Dec 18).
    #[test]
    fn an_unpacked_pack_is_synced_through_its_writing_handle() {
        let d = scratch("write-into");
        let dest = d.join("p.slean");
        let raw = sample();
        let compact = compact_of(&raw);
        std::fs::write(&dest, &compact).unwrap();
        let bytes: Backing = Arc::new(compact);
        assert!(unpack_into(&dest, &bytes, false).is_ok());
        assert_eq!(std::fs::read(&dest).unwrap(), raw);
        assert_eq!(std::fs::read_dir(&d).unwrap().count(), 1);
        // A pack that does not decode leaves the file it would replace, and nothing beside it.
        let broken: Backing = Arc::new(b"not a pack at all".to_vec());
        assert!(matches!(
            unpack_into(&dest, &broken, false),
            Err(Unpack::Decode(_))
        ));
        assert_eq!(std::fs::read(&dest).unwrap(), raw);
        assert_eq!(std::fs::read_dir(&d).unwrap().count(), 1);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR52: concurrent first reads of a compact pack (threads here, processes alike: each
    /// takes the lock on its own descriptor) all get the raw pack, byte for byte, one of them
    /// unpacking it while the others wait, and leave no temporary file.
    #[test]
    fn concurrent_first_reads_unpack_it_once() {
        let d = scratch("concurrent");
        let raw = sample();
        let file = d.join("core.slean");
        std::fs::write(&file, compact_of(&raw)).unwrap();
        let got: Vec<Vec<u8>> = slean_base::sync::scope(|s| {
            let hs: Vec<_> = (0..8)
                .map(|_| s.spawn(|| read(&file, &[]).unwrap()))
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        assert!(got.iter().all(|b| b == &raw));
        assert_eq!(std::fs::read(&file).unwrap(), raw);
        let left: Vec<_> = std::fs::read_dir(&d)
            .unwrap()
            .flatten()
            .map(|e| e.file_name())
            .collect();
        assert!(
            left.iter().all(|n| !n.to_string_lossy().ends_with(".part")),
            "{left:?}"
        );
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR52: a compact pack another process made raw since this read looked at it (concurrent
    /// first reads, each renaming its raw pack over the file) is taken as it is there.
    #[test]
    fn a_pack_made_raw_meanwhile_is_read_as_it_is() {
        let d = scratch("raced");
        let raw = sample();
        let path = d.join("core.slean");
        std::fs::write(&path, compact_of(&raw)).unwrap();
        let (seen, claims) = look(&path).unwrap();
        std::fs::write(d.join("raw"), &raw).unwrap();
        std::fs::rename(d.join("raw"), &path).unwrap();
        // (what it saw is still open, and is unpacked over the raw pack: the same bytes)
        let got = unpack(&path, &seen, &claims.unwrap(), &[]).unwrap();
        assert_eq!(&got.raw.mapped().unwrap()[..], raw);
        assert_eq!(read(&path, &[]).unwrap(), raw);
        assert_eq!(std::fs::read_dir(&d).unwrap().count(), 1);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR77: a pack that's let go of is mapped no more once nobody has it, though it was read a moment ago.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_pack_let_go_of_is_mapped_no_more() {
        let d = scratch("let-go");
        let path = d.join("M.slean");
        std::fs::write(&path, sample()).unwrap();
        let mapped = || {
            let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
            maps.lines().any(|l| l.ends_with(path.to_str().unwrap()))
        };
        let pack = open(&path).unwrap();
        let_go(&path);
        assert!(mapped(), "somebody has it");
        drop(pack);
        assert!(!mapped());
        drop(open(&path).unwrap());
        let_go(&path);
        assert!(!mapped());
        std::fs::remove_dir_all(&d).unwrap();
        let_go(&path);
    }

    /// spec 017 FR52: a compact pack in a directory that cannot be written is unpacked into the first
    /// place that can, under its content id, once, and into memory where there is none; a corrupt
    /// one is an error and is left as it is.
    #[cfg(unix)]
    #[test]
    fn a_read_only_or_corrupt_compact_pack() {
        use std::os::unix::fs::PermissionsExt;
        let d = scratch("read-only");
        let (tc, cache) = (d.join("toolchain"), d.join("cache"));
        std::fs::create_dir_all(&tc).unwrap();
        let raw = sample();
        let c = compact_of(&raw);
        let file = tc.join("core.slean");
        std::fs::write(&file, &c).unwrap();
        std::fs::set_permissions(&tc, std::fs::Permissions::from_mode(0o555)).unwrap();
        // A user who may write anywhere (root) unpacks in place: nothing more to check then.
        if std::fs::write(tc.join("probe"), b"").is_err() {
            // (first a cache that cannot be written either)
            let (none, dir) = (|| None, || home::<1>(&tc.join("cache")));
            let writable = || home::<1>(&cache);
            let homes: Homes<'_> = &[&none, &dir, &writable];
            let got = raw_of(&file, homes).unwrap();
            assert_eq!(&got.raw.mapped().unwrap()[..], raw);
            assert_eq!(got.at, file::open(&file).unwrap().place());
            let copy = cache.join(look(&file).unwrap().1.unwrap().name());
            assert_eq!(got.raw.place(), file::open(&copy).unwrap().place());
            assert_eq!(
                std::fs::read(&file).unwrap(),
                c,
                "the compact file left as it is"
            );
            // The copy is found again, without a decode.
            let again = raw_of(&file, homes).unwrap();
            assert_eq!(again.raw.place(), got.raw.place());
            // With nowhere to write, one in memory on Linux, the same for every read.
            let nowhere = || raw_of(&file, &[&none, &dir]);
            if cfg!(target_os = "linux") {
                let got = nowhere().unwrap();
                assert_eq!(&got.raw.mapped().unwrap()[..], raw);
                assert_eq!(nowhere().unwrap().raw.place(), got.raw.place());
            } else {
                assert!(matches!(nowhere(), Err(Error::Io(p, _)) if p == file));
            }
        }
        std::fs::set_permissions(&tc, std::fs::Permissions::from_mode(0o755)).unwrap();
        let bad = d.join("bad.slean");
        let mut b = c.clone();
        let n = b.len();
        b[n / 2] ^= 0x5a;
        std::fs::write(&bad, &b).unwrap();
        if compact::decode(&b).is_err() {
            assert!(matches!(raw_of(&bad, &[]), Err(Error::Compact(..))));
            assert_eq!(std::fs::read(&bad).unwrap(), b);
        }
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 007 FR9: the raw copies of the toolchains used before go once a new one comes to more than all may be, the oldest
    /// first; the new one stays.
    #[cfg(target_os = "linux")]
    #[test]
    fn raw_copies_are_kept_within_what_they_may_be() {
        use std::os::fd::AsRawFd as _;
        let d = scratch("kept-within");
        let cache = d.join("cache");
        std::fs::create_dir_all(&cache).unwrap();
        let most = Cache::Packs.most().unwrap();
        // (a third of it each, with nothing on the disk)
        for hours in 1..=4 {
            let old = std::fs::File::create(cache.join(format!("{hours}.slean"))).unwrap();
            old.set_len(most / 3).unwrap();
            let used = std::time::Duration::from_secs(hours * 3600);
            old.set_modified(std::time::SystemTime::now() - used)
                .unwrap();
        }
        // (in a directory where nobody can make a file, so that it's never unpacked in place)
        std::fs::write(d.join("core.slean"), compact_of(&sample())).unwrap();
        let file = std::fs::File::open(d.join("core.slean")).unwrap();
        let path = PathBuf::from(format!("/proc/self/fd/{}", file.as_raw_fd()));
        assert_eq!(read(&path, &[&|| home::<1>(&cache)]).unwrap(), sample());
        let left = |hours: u64| cache.join(format!("{hours}.slean")).exists();
        assert_eq!([1, 2, 3, 4].map(left), [true, true, false, false]);
        let copy = cache.join(look(&path).unwrap().1.unwrap().name());
        assert!(copy.exists() && seal::seal_path(&copy).exists());
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR52, spec 003 FR14: the raw copy of a compact pack is read only while it is what this user's slean unpacked
    /// from that one: not with a byte changed, in place and with its time put back or in another file, nor without its
    /// seal, nor with one that another key made (a cache brought from another machine), nor the copy of a pack with this
    /// one's content id and other records of Lake's. The pack is unpacked again then, and the copy is sealed. A pack put
    /// in its place that says it is this one, and isn't, gets an error, not this one's copy.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_raw_copy_is_believed_by_its_seal_alone() {
        use std::os::fd::AsRawFd as _;
        let d = scratch("sealed");
        let raw = sample();
        // (in a directory where nobody can make a file, so that it's never unpacked in place)
        let at = |name: &str, raw: &[u8]| {
            std::fs::write(d.join(name), compact_of(raw)).unwrap();
            let file = std::fs::File::open(d.join(name)).unwrap();
            let path = PathBuf::from(format!("/proc/self/fd/{}", file.as_raw_fd()));
            (file, path)
        };
        let (_held, path) = at("core.slean", &raw);
        let mine = || {
            home::<1>(&std::env::temp_dir().join(format!(
                "slean-pack-install-sealed-{}/cache",
                std::process::id()
            )))
        };
        let get = |path: &Path| read(path, &[&mine]).unwrap();
        assert_eq!(get(&path), raw);
        let copy = d.join("cache").join(look(&path).unwrap().1.unwrap().name());
        assert_eq!(std::fs::read(&copy).unwrap(), raw);
        let place = || file::open(&copy).unwrap().place();
        let first = place();
        assert_eq!(get(&path), raw);
        assert_eq!(place(), first, "found, not unpacked again");
        let mode = std::os::unix::fs::MetadataExt::mode(&std::fs::metadata(&copy).unwrap());
        assert_eq!(mode & 0o777, 0o600, "the user's own");
        // The same but for a byte of its last section: its header, its directory and its content id are the right one's.
        let mut other = raw.clone();
        *other.last_mut().unwrap() ^= 1;
        let replaced = || {
            std::fs::write(d.join("other"), &other).unwrap();
            std::fs::rename(d.join("other"), &copy).unwrap();
        };
        let harms: [(&str, &dyn Fn()); 4] = [
            ("in place", &|| slean_test_env::store_over(&copy, &other)),
            ("replaced", &replaced),
            ("unsealed", &|| {
                std::fs::remove_file(seal::seal_path(&copy)).unwrap();
            }),
            ("another's key", &|| {
                replaced();
                let said = [
                    seal::holds(&slean_base::hash::digest(&other)),
                    look(&path).unwrap().1.unwrap().source().0,
                ];
                seal::seal(&[2; 32], &copy, &said).unwrap();
            }),
        ];
        for (harm, does) in harms {
            does();
            assert_eq!(get(&path), raw, "{harm}");
            assert_eq!(std::fs::read(&copy).unwrap(), raw, "{harm}: unpacked again");
        }
        let records = (crate::format::SectionKind::LakeTraces, 1, &b"records"[..]);
        let more = crate::cdn::install::with_trailing(&raw, &[records]).unwrap();
        let (_held, with_records) = at("more.slean", &more);
        assert_eq!(
            look(&with_records).unwrap().1.unwrap().name(),
            copy.file_name().unwrap().to_str().unwrap()
        );
        assert_eq!(get(&with_records), more);
        assert_eq!(get(&path), raw);
        // Another pack, whose header has the first one's content id.
        let mut says = compact_of(&sample_of(7));
        says[48..80].copy_from_slice(&raw[48..80]);
        std::fs::write(d.join("says.slean"), &says).unwrap();
        let held = std::fs::File::open(d.join("says.slean")).unwrap();
        let says = PathBuf::from(format!("/proc/self/fd/{}", held.as_raw_fd()));
        let name = |path: &Path| look(path).unwrap().1.unwrap().name();
        assert_eq!(name(&says), name(&path));
        assert!(read(&says, &[&mine]).is_err());
        assert_eq!(get(&path), raw);
        // Where nothing can be sealed, no copy is made: the next place has it, for the next reader too.
        std::fs::remove_file(&copy).unwrap();
        let none = d.join("none");
        let keyless = || {
            Some(Home {
                dir: none.clone(),
                key: |_| Err("no key".into()),
            })
        };
        let homes: Homes<'_> = &[&keyless, &mine];
        assert_eq!(read(&path, homes).unwrap(), raw);
        assert!(!none.join(name(&path)).exists());
        let made = place();
        assert_eq!(read(&path, homes).unwrap(), raw);
        assert_eq!(place(), made, "found, not unpacked again");
        let _ = std::fs::remove_dir_all(&d);
    }
}
