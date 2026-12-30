//! spec 011 FR32: the one way to open a file that something is made of and kept: [`open`]. It says which version of the
//! file that is, by a number that no other version ever has, so that whoever keeps what they made of a file keeps it
//! under that number, and compares nothing. What a version is known by is slean-base's `file::FileId`; whether that
//! tells of every change, the kernel says ([`told`]).

// System calls: files' leases, their numbers on Windows.
#![allow(unsafe_code)]

use crate::archive::{ReadOnlyMap, map_file};
#[cfg(target_os = "linux")]
use slean_base::file::Time;
use slean_base::file::{FileId, Place};
use slean_base::sync::{Arc, Mutex, RwLock, Weak};
use std::collections::HashMap;
use std::io;
#[cfg(target_os = "linux")]
use std::os::unix::io::{AsRawFd as _, RawFd};
use std::path::Path;

/// Which version of which file: a number that only [`open`] gives, and never gives again.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Version(u64);

/// A file as it was when it was opened.
///
/// It keeps the file open for as long as it lives, and nothing else does: a process that reads thousands of files has
/// no descriptor for each. It's read by position alone: where the open file's cursor stands, no system says the same
/// ([`read_at`]). (On Windows a pack's header was read by the cursor, behind the first 4 KiB that [`open`] had read by then:
/// a release's packed core was taken for a raw pack, and nothing could be imported.)
pub struct Opened {
    file: std::fs::File,
    held: Arc<Held>,
}

/// Which version of which file one is, without the file open: whether a path still leads to it is asked by [`Known::is_at`].
#[derive(Clone)]
pub struct Known(Arc<Held>);

impl Known {
    /// Whether [`open`] would open this version at `path` now, by one look at what is there: where the file's identity tells of every change
    /// ([`Told::All`]), [`open`] goes by that alone, too. A no says nothing: [`open`] has to be asked. (An `open` for each module of each import
    /// took 3 us on a quiet machine and 55 with 80 threads doing the same, a `stat` one, Dec 28.)
    pub fn is_at(&self, path: &Path) -> bool {
        let is_it = |id, place| (self.0.is_all(id) && self.0.place == place).then_some(());
        is_now(path, is_it).is_some()
    }
}

impl Held {
    /// Whether this is the version of its file that has the identity `id` now, which tells of every change.
    fn is_all(&self, id: FileId) -> bool {
        self.told == Told::All && self.id == id
    }
}

/// What `known` says of what's at `path` now, by one look at it. Where it says something, that's in the place of opening the file: who records what a build reads hears of one
/// that's read.
fn is_now<T>(path: &Path, known: impl FnOnce(FileId, Place) -> Option<T>) -> Option<T> {
    let md = slean_base::observe::metadata(path).ok()?;
    let id = FileId::of(&md);
    let known = known(id, Place::of(&md)?)?;
    slean_base::observe::is_known(path, id);
    Some(known)
}

/// The version that [`open`] would give at `path` now, and which file that is, where one look at what is there says it ([`Known::is_at`], of the versions that this process
/// has opened). None says nothing: [`open`] has to be asked. (To open a file takes a place in the process's table of open files, for which all its threads stand in line. A `lake build`
/// over Mathlib opened one file eight times for each of 9,000 modules: 21 s of the processors' time, Dec 29.)
pub fn known_at(path: &Path) -> Option<(Place, Version)> {
    is_now(path, |id, place| {
        let opened = OPENED.read().unwrap_or_else(|e| e.into_inner());
        let held = opened.as_ref()?.get(&place)?;
        held.is_all(id).then_some((place, held.number))
    })
}

/// Which version of the file is at `path` ([`Opened::number`]).
pub fn version(path: &Path) -> io::Result<Version> {
    match known_at(path) {
        Some((_, version)) => Ok(version),
        None => Ok(open(path)?.number()),
    }
}

/// What a process knows of the version of a file that it opened last.
struct Held {
    id: FileId,
    told: Told,
    place: Place,
    /// The hash of how the file begins, where its identity doesn't tell all.
    start: Option<slean_base::hash::Digest>,
    number: Version,
    /// The process's mapping of this version, while somebody has it.
    map: Arc<Mutex<Weak<ReadOnlyMap>>>,
}

/// How much of a file's start is compared where its identity doesn't tell all: a pack's whole header, whose content id
/// is a hash of the rest, and its directory, with a hash of each section (slean-pack opens none whose directory ends later).
pub const START: usize = 4096;

/// The versions that [`open`] gave last, by their files: at most [`FILES`], whatever a process that stays opens. One
/// that's forgotten gets another number, and what was made of it is made again.
static OPENED: RwLock<Option<HashMap<Place, Arc<Held>>>> = RwLock::new(None);

/// More than Mathlib and all it's built on have.
const FILES: usize = 1 << 17;

/// The file at `path` (absolute, or from the process's directory), opened to read. It has the number that it had when
/// it was opened before, by this path or another one that leads to it, for as long as it's the same version:
///
/// - where the kernel can say it, always ([`Told::All`]: the user's own files on ext4, XFS and btrfs);
/// - elsewhere (a Mac, a Docker image's overlay, tmpfs, another user's file), unless its identity or its first 4 KiB are
///   others, also in the seconds after it was written. That leaves out a program that stores into the file through a mapping, or
///   writes it in the same step of the clock that dates its changes, and keeps its start.
///
/// One of which the kernel says that it may be changing ([`Told::Changing`]) is another each time that it's opened, and none of those is kept.
/// (Until Dec 25, 2026 every file had another number each time in its first three seconds where the kernel says nothing: a `lean`
/// that had just unpacked Lean's library there mapped it anew, and read all of it, at each of the many times that it opened it.)
pub fn open(path: &Path) -> io::Result<Opened> {
    let file = slean_base::observe::open(path)?;
    let md = file.metadata()?;
    let (id, place) = (FileId::of(&md), place_of(&file, &md)?);
    let known = |opened: &Option<HashMap<Place, Arc<Held>>>| {
        let held = opened.as_ref()?.get(&place)?;
        (held.id == id).then(|| held.clone())
    };
    let same = |held: Arc<Held>| {
        let start = held.start.as_ref().map(|_| start_of(&file)).transpose()?;
        io::Result::Ok((start == held.start).then_some(held))
    };
    // (what is told of a file that was just written may be more by now)
    let held = known(&OPENED.read().unwrap_or_else(|e| e.into_inner())).filter(|h| h.told.lasts());
    if let Some(held) = held.map(same).transpose()?.flatten() {
        return Ok(Opened { file, held });
    }
    slean_base::toolchain::note_another_s_module(path);
    // Asked before anything of the file is read, so that it holds for what is.
    let told = told(path, &id);
    let start = (told != Told::All).then(|| start_of(&file)).transpose()?;
    let version = |before: Option<Arc<Held>>| {
        static NUMBERS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let (number, map) = match before {
            Some(held) => (held.number, held.map.clone()),
            None => {
                let nth = NUMBERS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                (Version(nth), Arc::default())
            }
        };
        Arc::new(Held {
            id,
            told,
            place,
            start,
            number,
            map,
        })
    };
    if told == Told::Changing {
        let held = version(None);
        return Ok(Opened { file, held });
    }
    let mut opened = OPENED.write().unwrap_or_else(|e| e.into_inner());
    // (opened before: what is told of it may be more by now, or another thread has just opened it)
    let held = match known(&opened).filter(|h| h.start == start) {
        Some(held) if held.told == told => held,
        before => {
            let held = version(before);
            let opened = opened.get_or_insert_default();
            if opened.len() >= FILES {
                opened.clear();
            }
            opened.insert(place, held.clone());
            held
        }
    };
    Ok(Opened { file, held })
}

/// The hash of the first [`START`] bytes of `file`, or of all of a shorter one; of none of a directory.
fn start_of(file: &std::fs::File) -> io::Result<slean_base::hash::Digest> {
    let mut start = [0; START];
    let mut n = 0;
    while n < START {
        match read_at(file, &mut start[n..], n as u64) {
            Ok(0) => break,
            Ok(k) => n += k,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) if e.kind() == io::ErrorKind::IsADirectory => break,
            Err(e) => return Err(e),
        }
    }
    Ok(slean_base::hash::digest(&start[..n]))
}

/// Reads `file` from `at` on, wherever its cursor stands. Windows moves that behind what was read, Linux leaves it; in a debug
/// build it's moved everywhere, so that Linux's tests see who goes by it.
pub(crate) fn read_at(file: &std::fs::File, to: &mut [u8], at: u64) -> io::Result<usize> {
    #[cfg(windows)]
    return read_in_place(file, to, at);
    #[cfg(unix)]
    {
        let n = std::os::unix::fs::FileExt::read_at(file, to, at)?;
        if cfg!(debug_assertions) {
            io::Seek::seek(&mut &*file, io::SeekFrom::Start(at + n as u64))?;
        }
        Ok(n)
    }
}

/// Fills `to` with what `file` holds from `at` on, wherever its cursor stands; an error (`UnexpectedEof`) where it ends
/// before.
pub fn read_whole_at(file: &std::fs::File, to: &mut [u8], at: u64) -> io::Result<()> {
    let mut n = 0;
    while n < to.len() {
        match read_at(file, &mut to[n..], at + n as u64) {
            Ok(0) => return Err(io::ErrorKind::UnexpectedEof.into()),
            Ok(k) => n += k,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

impl Opened {
    /// Fills `to` with what it holds from `at` on: [`read_whole_at`].
    pub fn read_whole_at(&self, to: &mut [u8], at: u64) -> io::Result<()> {
        read_whole_at(&self.file, to, at)
    }

    /// Whether all that it holds is on the disk by now.
    pub fn is_on_disk(&self) -> bool {
        self.file.sync_data().is_ok()
    }

    /// What it was when it was opened.
    pub fn id(&self) -> FileId {
        self.held.id
    }

    /// What its identity told of its later changes, before anything of it was read.
    pub fn told(&self) -> Told {
        self.held.told
    }

    /// What it is by now: another one than [`Opened::id`] once something was changed.
    pub fn id_now(&self) -> io::Result<FileId> {
        Ok(FileId::of(&self.file.metadata()?))
    }

    /// And what that tells of its later changes ([`told_of`]): asked by a descriptor of its own, which is closed again ([`told`] says
    /// why), without anything from the heap. (The file's path may lead to another one by now.)
    pub fn told_now(&self) -> io::Result<(FileId, Told)> {
        #[cfg(target_os = "linux")]
        {
            use std::io::Write as _;
            use std::os::fd::FromRawFd as _;
            let mut path = [0; 40];
            write!(&mut path[..39], "/proc/self/fd/{}", self.file.as_raw_fd())?;
            // SAFETY: a NUL-terminated path; the new descriptor is the file's alone.
            let file = unsafe {
                let fd = libc::open(path.as_ptr().cast(), libc::O_RDONLY | libc::O_CLOEXEC);
                match fd < 0 {
                    true => return Err(io::Error::last_os_error()),
                    false => std::fs::File::from_raw_fd(fd),
                }
            };
            told_of(&file)
        }
        #[cfg(not(target_os = "linux"))]
        told_of(&self.file)
    }

    /// Which file it is, whatever is written into it since.
    pub fn place(&self) -> Place {
        self.held.place
    }

    /// Which version it is.
    pub fn number(&self) -> Version {
        self.held.number
    }

    /// The same, for whoever keeps what was made of it and not the file.
    pub fn known(&self) -> Known {
        Known(self.held.clone())
    }

    /// All of it mapped read-only: the one mapping of this version that the process has. An error for an empty file.
    pub fn mapped(&self) -> io::Result<Arc<ReadOnlyMap>> {
        let mut held = self.held.map.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(map) = held.upgrade() {
            return Ok(map);
        }
        let map = Arc::new(map_file(&self.file, self.held.place)?);
        *held = Arc::downgrade(&map);
        Ok(map)
    }

    /// What stands for all that it holds ([`slean_base::hash::digest`]), of it mapped: on threads where it's big.
    pub fn digest(&self) -> io::Result<slean_base::hash::Digest> {
        Ok(slean_base::hash::digest(&self.mapped()?))
    }
}

/// Which file `path` leads to.
pub fn place_at(path: &Path) -> io::Result<Place> {
    let md = slean_base::observe::metadata(path)?;
    match Place::of(&md) {
        Some(place) => Ok(place),
        None => place_of(&std::fs::File::open(path)?, &md),
    }
}

/// Whether `a` and `b` lead to one file.
pub fn same_file(a: &Path, b: &Path) -> bool {
    match (place_at(a), place_at(b)) {
        (Ok(a), Ok(b)) => a == b,
        _ => false,
    }
}

/// Which file the open file `file` is, of the metadata `md`.
pub fn place_of(file: &std::fs::File, md: &std::fs::Metadata) -> io::Result<Place> {
    #[cfg(unix)]
    {
        let _ = file;
        Place::of(md).ok_or_else(|| io::ErrorKind::Unsupported.into())
    }
    #[cfg(windows)]
    {
        let (volume, number) = numbers_of(file)?;
        Ok(Place::numbered(volume, number, md))
    }
}

/// The open file `file`'s volume and its number there.
#[cfg(windows)]
fn numbers_of(file: &std::fs::File) -> io::Result<(u64, u64)> {
    use std::os::windows::io::AsRawHandle as _;
    use windows_sys::Win32::Storage::FileSystem::{
        BY_HANDLE_FILE_INFORMATION, GetFileInformationByHandle,
    };
    let mut info = std::mem::MaybeUninit::<BY_HANDLE_FILE_INFORMATION>::zeroed();
    // SAFETY: the handle is open for the call, and the call writes the structure it is given; all of its
    // fields are integers, which zeros are values of.
    let info = unsafe {
        if GetFileInformationByHandle(file.as_raw_handle(), info.as_mut_ptr()) == 0 {
            return Err(io::Error::last_os_error());
        }
        info.assume_init()
    };
    let number = u64::from(info.nFileIndexHigh) << 32 | u64::from(info.nFileIndexLow);
    Ok((u64::from(info.dwVolumeSerialNumber), number))
}

/// What a file's identity ([`FileId`]) tells of the changes made to it from now on ([`told`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Told {
    /// All: it has another after any, so that the file holds what it holds now for as long as it has
    /// this one.
    All,
    /// Most: it changed a while ago last, but somebody may be writing it, or a later change may not be
    /// dated. Enough for what is recorded of the file for other processes, which have nothing else to go
    /// by; what this process knows of its bytes goes by the bytes.
    Most,
    /// Nothing: it changed a moment ago, and nobody can say whether that was all.
    None,
    /// It may be changing. The kernel says so: somebody has it open for writing, or mapped so, or it changed in the present
    /// step of the clock that dates its changes. Or it couldn't be asked. The next change may leave the identity as it is.
    Changing,
}

impl Told {
    /// Whether the identity will stand for the file as it is now, in this process and for others.
    pub fn lasts(self) -> bool {
        matches!(self, Told::All | Told::Most)
    }
}

/// spec 011 FR32: what the identity `id` of the file `path` tells of its later changes. Asked before
/// the file's bytes are read, it holds for them.
///
/// The times of a file alone can't say that it holds what it held. A write has the time it began at, and
/// may go on for seconds after. A store through a memory mapping has the time of the first one to its page
/// since that was last written back. The kernel can say it, on Linux and some file systems ([`leases_tell`]):
/// it grants a read lease on a file only while no process has it open for writing, or mapped so that stores
/// reach it (such a mapping keeps it open), and dates the first change after by a clock whose present
/// step is past the file's last change. The lease of another user's file is refused.
///
/// It takes 4 us a file: the file is opened for it and closed again. (Asked by the descriptor that a
/// mapping was made of, the kernel kept its record of who asked for as long as the mapping, and the
/// one measured refuses the 256th.)
pub fn told(path: &Path, id: &FileId) -> Told {
    match std::fs::File::open(path).and_then(|file| told_of(&file)) {
        Ok((now, told)) if now == *id => told,
        // (another file by now, or nobody was asked: there may be no descriptor left for it)
        _ => Told::Changing,
    }
}

/// The identity of the open file `file`, which nobody has mapped by it, and what that tells ([`told`]).
pub fn told_of(file: &std::fs::File) -> io::Result<(FileId, Told)> {
    let now = std::time::SystemTime::now();
    #[cfg(target_os = "linux")]
    let step = clock_step();
    let id = FileId::of(&file.metadata()?);
    #[cfg(target_os = "linux")]
    if leases_tell(file.as_raw_fd()) {
        match lease(file) {
            Some(true) if id.changed_before(step) => return Ok((id, Told::All)),
            Some(_) => return Ok((id, Told::Changing)),
            None => {}
        }
    }
    let told = match id.settled(now) {
        true => Told::Most,
        false => Told::None,
    };
    Ok((id, told))
}

/// Whether [`told`] may ever say of the open file `file`, of the metadata `md`, that its identity tells all: on
/// another file system, or of another user's file, the kernel won't.
pub fn may_tell_all(file: &std::fs::File, md: &std::fs::Metadata) -> bool {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::MetadataExt as _;
        // SAFETY: `geteuid` reads the process's user.
        let me = unsafe { libc::geteuid() };
        (md.uid() == me || me == 0) && leases_tell(file.as_raw_fd())
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (file, md);
        false
    }
}

/// Whether, on the file system that the open file `fd` is on, a read lease says that nobody can change a
/// file, by a descriptor or a mapping, and the change time dates every change after ([`told`]).
///
/// Not an overlay, though it grants leases: a mapping keeps the file below it open, not its own, so
/// that a program that closed the file goes on writing through its mapping, and the stores to a page that is
/// not written back yet are not dated. Nor tmpfs, which never writes a page back, and dates its first store
/// alone. (soundness-redteam, Dec 22, 2026: on both, the kernel accepted `x = 111` where the module's file
/// said 211 by then.) Everywhere else nothing was measured: a file is known by its bytes.
#[cfg(target_os = "linux")]
fn leases_tell(fd: RawFd) -> bool {
    const EXT: u64 = 0xef53;
    const XFS: u64 = 0x5846_5342;
    const BTRFS: u64 = 0x9123_683e;
    // SAFETY: a plain structure, which `fstatfs` fills before it returns 0.
    let kind = unsafe {
        let mut fs: libc::statfs = std::mem::zeroed();
        (libc::fstatfs(fd, &mut fs) == 0).then_some(fs.f_type as u64)
    };
    matches!(kind, Some(EXT | XFS | BTRFS))
}

/// The present step (seconds, nanoseconds) of the clock Linux dates changes by, which moves once a
/// tick.
#[cfg(target_os = "linux")]
fn clock_step() -> Time {
    let mut t = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: `t` is the calling thread's, written by the call; as it was made, if that fails.
    unsafe { libc::clock_gettime(libc::CLOCK_REALTIME_COARSE, &mut t) };
    (t.tv_sec as i64, t.tv_nsec as u32)
}

/// Whether nobody can write the file that `file`, open for reading, is of: the kernel grants a read
/// lease on it, given back at once. `None`: it doesn't say (another user's file). Whoever opens the
/// file for writing meanwhile waits those microseconds; this process would be sent a signal, one that
/// does nothing by itself.
#[cfg(target_os = "linux")]
fn lease(file: &std::fs::File) -> Option<bool> {
    use libc::c_int;
    /// Linux's, the same everywhere (`fcntl.h`).
    const F_SETSIG: c_int = 10;
    // SAFETY: `fcntl` on the caller's descriptor, with integers.
    let ask = |what: c_int, arg: c_int| unsafe { libc::fcntl(file.as_raw_fd(), what, arg) } == 0;
    // (without it, SIGIO, which ends the process)
    if !ask(F_SETSIG, libc::SIGURG) {
        return None;
    }
    if ask(libc::F_SETLEASE, c_int::from(libc::F_RDLCK)) {
        return ask(libc::F_SETLEASE, c_int::from(libc::F_UNLCK)).then_some(true);
    }
    let refused = std::io::Error::last_os_error().kind();
    (refused == std::io::ErrorKind::WouldBlock).then_some(false)
}

/// Waits until nobody can write the file at `path`, once its writer is closed here: a child that another
/// test's thread is just starting has all that this process had open or mapped, until it runs its program.
#[cfg(all(test, target_os = "linux"))]
fn until_closed(path: &Path) {
    let end = std::time::Instant::now() + std::time::Duration::from_secs(30);
    while lease(&std::fs::File::open(path).unwrap()) == Some(false) {
        assert!(
            std::time::Instant::now() < end,
            "{}: still open",
            path.display()
        );
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
}

/// Windows reads a file at a place by moving its cursor there, and leaves it behind what was read. It's put back where it
/// stood: whoever opened the file reads it from its start by it ([`Opened::file`]).
#[cfg(windows)]
fn read_in_place(mut file: &std::fs::File, to: &mut [u8], at: u64) -> io::Result<usize> {
    use std::io::{Seek as _, SeekFrom};
    let stood = file.stream_position()?;
    let read = std::os::windows::fs::FileExt::seek_read(file, to, at);
    file.seek(SeekFrom::Start(stood))?;
    read
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    fn file(name: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!("slean-open-{name}-{}", std::process::id()))
    }

    /// spec 011 FR32: a file opened again has the number it had, and is mapped once; written again, with the size
    /// and the time it had, or replaced, it has another, and what was mapped stays what was replaced.
    #[test]
    fn a_version_of_a_file_has_a_number_of_its_own() {
        let path = file("number");
        std::fs::write(&path, "one").unwrap();
        #[cfg(target_os = "linux")]
        until_closed(&path);
        // past the clock's step, and settled where the kernel says nothing
        std::thread::sleep(Duration::from_millis(3200));
        let one = open(&path).unwrap();
        assert!(one.told().lasts());
        let again = open(&path).unwrap();
        assert_eq!((again.number(), again.id()), (one.number(), one.id()));
        let map = one.mapped().unwrap();
        assert!(Arc::ptr_eq(&map, &again.mapped().unwrap()));
        let written = slean_base::file::written(&std::fs::metadata(&path).unwrap()).unwrap();
        std::fs::write(&path, "two").unwrap();
        let f = std::fs::File::options().write(true).open(&path).unwrap();
        f.set_modified(written).unwrap();
        drop(f);
        let two = open(&path).unwrap();
        assert_ne!(two.number(), one.number(), "other bytes, the old time");
        assert_eq!(two.place(), one.place(), "in the same file");
        assert_eq!(&two.mapped().unwrap()[..], b"two");
        let next = file("number-next");
        std::fs::write(&next, "six").unwrap();
        let of_two = two.mapped().unwrap();
        std::fs::rename(&next, &path).unwrap();
        let three = open(&path).unwrap();
        assert_ne!(three.number(), two.number());
        assert_ne!(three.place(), two.place());
        assert_eq!(&three.mapped().unwrap()[..], b"six");
        assert_eq!(&of_two[..], b"two");
        std::fs::remove_file(&path).unwrap();
        assert!(open(&path).is_err());
        std::fs::write(&path, "").unwrap();
        assert!(open(&path).unwrap().mapped().is_err(), "nothing to map");
        std::fs::remove_file(&path).unwrap();
    }

    /// spec 011 FR32, spec 044 FR22: one look says that a path leads to the version that was opened there, where the kernel said that the
    /// file's identity tells of every change: not once it was written in place, of the same length and with its old time, nor replaced, nor
    /// gone; and never of a file that somebody has open to write.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_look_says_whether_a_path_leads_to_the_version_that_was_opened() {
        let (path, link) = (file("look"), file("look-link"));
        std::fs::write(&path, "one").unwrap();
        let writes = std::fs::File::options().write(true).open(&path).unwrap();
        std::thread::sleep(Duration::from_millis(20));
        let opened = open(&path).unwrap();
        assert!(!opened.known().is_at(&path), "somebody may be writing it");
        drop(writes);
        until_closed(&path);
        let one = open(&path).unwrap();
        if one.told() != Told::All {
            // (a file system that nobody can say it of: it's opened each time)
            assert!(!one.known().is_at(&path));
            std::fs::remove_file(&path).unwrap();
            return;
        }
        let known = one.known();
        drop(one);
        std::fs::hard_link(&path, &link).unwrap();
        // (a link more changes the file: it's opened again, and is another version)
        assert!(!known.is_at(&path));
        std::thread::sleep(Duration::from_millis(20));
        let known = open(&path).unwrap().known();
        assert!(known.is_at(&path) && known.is_at(&link), "by each name");
        std::fs::remove_file(&link).unwrap();
        assert!(!known.is_at(&link));
        std::thread::sleep(Duration::from_millis(20));
        let known = open(&path).unwrap().known();
        assert!(known.is_at(&path));
        let written = slean_base::file::written(&std::fs::metadata(&path).unwrap()).unwrap();
        let f = std::fs::File::options().write(true).open(&path).unwrap();
        write_at_start(&f, b"two");
        f.set_modified(written).unwrap();
        drop(f);
        assert!(!known.is_at(&path), "other bytes, the old length and time");
        until_closed(&path);
        std::thread::sleep(Duration::from_millis(20));
        let known = open(&path).unwrap().known();
        assert!(known.is_at(&path));
        let next = file("look-next");
        std::fs::write(&next, "two").unwrap();
        std::fs::rename(&next, &path).unwrap();
        assert!(!known.is_at(&path), "another file with the same bytes");
        std::fs::remove_file(&path).unwrap();
        assert!(!known.is_at(&path));
    }

    /// spec 011 FR33: one look at a path says the version that opening it would say, or nothing: the one that the process has opened, by each of its names; none of a file that it hasn't, that
    /// has changed since, that's another one now or none; and none while somebody has it open to write, or where nobody can say what becomes of it.
    #[test]
    fn a_look_says_what_opening_a_file_would() {
        let (path, link) = (file("known"), file("known-link"));
        let settles = |path: &Path| {
            #[cfg(target_os = "linux")]
            until_closed(path);
            let _ = path;
            std::thread::sleep(Duration::from_millis(20));
        };
        // what a look says and, right behind it, what opening says
        let both = |path: &Path| {
            let look = known_at(path);
            let opened = open(path).ok().map(|f| (f.place(), f.number(), f.told()));
            if let Some(look) = look {
                let (place, number, _) = opened.unwrap();
                assert_eq!(look, (place, number));
            }
            // (one that may be changing is another each time)
            let stays = opened.filter(|(.., told)| *told != Told::Changing);
            assert!(stays.is_none_or(|(_, number, _)| version(path).unwrap() == number));
            assert_eq!(version(path).is_ok(), opened.is_some());
            (look.is_some(), opened.map(|(.., told)| told))
        };
        std::fs::write(&path, "one").unwrap();
        std::fs::hard_link(&path, &link).unwrap();
        settles(&path);
        assert!(!both(&path).0, "nobody has opened it");
        let (known, told) = both(&path);
        assert_eq!(known, told == Some(Told::All));
        assert_eq!(both(&link).0, known, "by its other name");
        let one = version(&path).unwrap();
        let written = slean_base::file::written(&std::fs::metadata(&path).unwrap()).unwrap();
        let writes = std::fs::File::options().write(true).open(&path).unwrap();
        std::io::Write::write_all(&mut &writes, b"two").unwrap();
        writes.set_modified(written).unwrap();
        assert!(!both(&path).0, "other bytes, the old length and time");
        assert!(!both(&path).0, "and somebody may go on writing");
        drop(writes);
        settles(&path);
        assert_ne!(version(&path).unwrap(), one);
        assert_eq!(both(&link).0, known);
        std::fs::remove_file(&path).unwrap();
        std::fs::write(&path, "two").unwrap();
        assert!(!both(&path).0, "another file with the same bytes");
        std::fs::remove_file(&path).unwrap();
        assert_eq!(both(&path), (false, None));
        std::fs::remove_file(&link).unwrap();
    }

    /// `bytes` stored where `file` begins.
    #[cfg(target_os = "linux")]
    fn write_at_start(file: &std::fs::File, bytes: &[u8]) {
        std::os::unix::fs::FileExt::write_all_at(file, bytes, 0).unwrap();
    }

    /// spec 017 FR52: what an open file holds is read by its place, whatever was read of it before, by whoever opened it
    /// too: Windows leaves the cursor behind each such read, and so does a debug build elsewhere.
    #[test]
    fn an_open_file_is_read_by_place() {
        let path = file("place");
        let bytes: Vec<u8> = (0..2 * START).map(|i| (i % 251) as u8).collect();
        std::fs::write(&path, &bytes).unwrap();
        let file = open(&path).unwrap();
        for (at, n) in [(0, 128), (START, START), (5, 0), (0, 2 * START), (7, 9)] {
            let mut to = vec![0; n];
            file.read_whole_at(&mut to, at as u64).unwrap();
            assert_eq!(to, bytes[at..at + n]);
        }
        let past = file.read_whole_at(&mut [0; 2], 2 * START as u64 - 1);
        assert_eq!(past.unwrap_err().kind(), io::ErrorKind::UnexpectedEof);
        use std::io::Seek as _;
        let stands = (&file.file).stream_position().unwrap();
        assert!(stands > 0 || !cfg!(debug_assertions), "left at the start");
        std::fs::remove_file(&path).unwrap();
    }

    /// spec 011 FR32: a file that somebody has open to write has another number each time it's opened.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_file_being_written_is_no_version_twice() {
        let path = file("written");
        std::fs::write(&path, "one").unwrap();
        let writer = std::fs::File::options().write(true).open(&path).unwrap();
        if leases_tell(std::fs::File::open(&path).unwrap().as_raw_fd()) {
            std::thread::sleep(Duration::from_millis(1100));
            let (a, b) = (open(&path).unwrap(), open(&path).unwrap());
            assert_eq!((a.told(), a.id()), (Told::Changing, b.id()));
            assert_ne!(a.number(), b.number());
        }
        drop(writer);
        std::fs::remove_file(&path).unwrap();
    }

    /// spec 011 FR33: where nobody can say whether a file is still written it's one version from the start, mapped once, and what is
    /// told of it is more once some seconds have passed. Written anew in its place it's another at once, if its start is.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_new_file_is_one_version_where_nobody_can_say() {
        let dir = Path::new("/dev/shm");
        if !dir.is_dir() || leases_tell(std::fs::File::open(dir).unwrap().as_raw_fd()) {
            return;
        }
        let path = dir.join(format!("slean-new-{}", std::process::id()));
        std::fs::write(&path, [7; 9000]).unwrap();
        let one = open(&path).unwrap();
        assert_eq!(one.told(), Told::None);
        let map = one.mapped().unwrap();
        let two = open(&path).unwrap();
        assert_eq!((two.number(), two.told()), (one.number(), Told::None));
        assert!(Arc::ptr_eq(&two.mapped().unwrap(), &map));
        std::thread::sleep(Duration::from_millis(3200));
        let three = open(&path).unwrap();
        assert_eq!((three.number(), three.told()), (one.number(), Told::Most));
        assert!(Arc::ptr_eq(&three.mapped().unwrap(), &map));
        // (whatever its times say)
        let when = std::fs::metadata(&path).unwrap().modified().unwrap();
        std::fs::write(&path, [8; 9000]).unwrap();
        std::fs::File::options()
            .write(true)
            .open(&path)
            .unwrap()
            .set_modified(when)
            .unwrap();
        assert_ne!(open(&path).unwrap().number(), one.number());
        std::fs::remove_file(&path).unwrap();
    }

    /// spec 011 FR33: a file that the kernel couldn't be asked about, since the process has no descriptor left to ask with, may be changing:
    /// with a byte stored into it through a mapping in between, two versions, though its identity and its start stay. (perf-snapshot,
    /// Dec 25, 2026.) It's asked in a process of its own, which gives its descriptors away.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_file_that_nobody_was_asked_about_is_no_version_twice() {
        let name = "file::tests::a_file_that_nobody_was_asked_about_is_no_version_twice";
        // (the process of its own is told by its name for the file, a second filter that no test's name has)
        let of = |arg: String| arg.strip_prefix("file=").map(str::to_owned);
        let Some(path) = std::env::args().find_map(of) else {
            let path = file("asked");
            std::fs::write(&path, [7; 9000]).unwrap();
            let own = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", name])
                .arg(format!("file={}", path.display()))
                .output()
                .unwrap();
            std::fs::remove_file(&path).unwrap();
            let said = String::from_utf8_lossy(&own.stdout);
            assert!(own.status.success() && said.contains("1 passed"), "{said}");
            return;
        };
        let path = Path::new(&path);
        let writes = std::fs::File::options()
            .read(true)
            .write(true)
            .open(path)
            .unwrap();
        // SAFETY: a file of this test's own.
        let mut map = unsafe { memmap2::MmapMut::map_mut(&writes) }.unwrap();
        let few = libc::rlimit {
            rlim_cur: 64,
            rlim_max: 64,
        };
        // SAFETY: lowers this process's own limit.
        assert_eq!(unsafe { libc::setrlimit(libc::RLIMIT_NOFILE, &few) }, 0);
        // (one is left: enough to open the file, and not to ask about it)
        let mut taken = Vec::new();
        while let Ok(another) = writes.try_clone() {
            taken.push(another);
        }
        taken.pop();
        let read = |opened: &Opened| {
            let mut byte = [0];
            opened.read_whole_at(&mut byte, 8000).unwrap();
            byte[0]
        };
        // (a store is dated where the page was written back before it, which the system does when it likes: then it's tried again)
        let mut tries = (0..100).map(|_| {
            [7, 8].map(|byte| {
                map[8000] = byte;
                let opened = open(path).unwrap();
                (opened.id(), read(&opened), opened.number())
            })
        });
        let [one, two] = tries
            .find(|[one, two]| one.0 == two.0)
            .expect("each store was dated");
        assert_eq!((one.1, two.1), (7, 8));
        assert_ne!(one.2, two.2);
    }

    /// spec 011 FR32: where a file's identity doesn't tell all, its start does: on tmpfs, a store through a mapping that
    /// read the page first is not dated. Its whole header is another pack's then.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_start_stored_over_is_another_version_where_nothing_dates_it() {
        let dir = Path::new("/dev/shm");
        if !dir.is_dir() || leases_tell(std::fs::File::open(dir).unwrap().as_raw_fd()) {
            return;
        }
        let path = dir.join(format!("slean-open-{}", std::process::id()));
        std::fs::write(&path, [7; 9000]).unwrap();
        let f = std::fs::File::options().read(true).write(true).open(&path);
        let f = f.unwrap();
        // SAFETY: a file of this test's own.
        let mut map = unsafe { memmap2::MmapMut::map_mut(&f) }.unwrap();
        // (read first: the page is in the mapping, and the store finds it there)
        assert_eq!(map[100], 7);
        std::thread::sleep(Duration::from_millis(3200));
        let one = open(&path).unwrap();
        assert_eq!(one.told(), Told::Most);
        assert_eq!(open(&path).unwrap().number(), one.number());
        map[100] = 8;
        let two = open(&path).unwrap();
        assert_eq!(
            two.id(),
            one.id(),
            "the store is dated by now: change this test"
        );
        assert_ne!(two.number(), one.number());
        std::fs::remove_file(&path).unwrap();
    }

    /// Two paths to one file, and two files of the same bytes.
    #[test]
    fn links_lead_to_one_file() {
        let (a, b, c) = (file("link-a"), file("link-b"), file("link-c"));
        for f in [&a, &c] {
            std::fs::write(f, "same").unwrap();
        }
        let _ = std::fs::remove_file(&b);
        std::fs::hard_link(&a, &b).unwrap();
        assert!(same_file(&a, &b) && !same_file(&a, &c));
        std::thread::sleep(Duration::from_millis(3200));
        let number = |p| open(p).unwrap().number();
        assert_eq!(number(&a), number(&b));
        assert_ne!(number(&a), number(&c));
        std::fs::remove_file(&c).unwrap();
        assert!(!same_file(&a, &c));
        for f in [&a, &b] {
            std::fs::remove_file(f).unwrap();
        }
    }

    /// spec 011 FR32: a file's identity tells all of its later changes only while nobody can write it, by a
    /// descriptor or a mapping, where the kernel says so.
    #[test]
    #[cfg(target_os = "linux")]
    fn an_identity_tells_all_only_while_nobody_can_write_the_file() {
        use std::io::Write as _;
        let path = std::env::temp_dir().join(format!("slean-told-{}", std::process::id()));
        std::fs::write(&path, [7; 4096]).unwrap();
        let told_now = || {
            let id = FileId::at(&path, true).unwrap();
            (told(&path, &id), id)
        };
        if !leases_tell(std::fs::File::open(&path).unwrap().as_raw_fd()) {
            assert_eq!(told_now().0, Told::None, "just written");
            return std::fs::remove_file(&path).unwrap();
        }
        // past the clock's step
        std::thread::sleep(std::time::Duration::from_millis(1100));
        let (told, id) = told_now();
        assert_eq!(told, Told::All);
        let mut writer = std::fs::File::options().write(true).open(&path).unwrap();
        assert_eq!(told_now(), (Told::Changing, id), "open for writing");
        writer.write_all(&[8]).unwrap();
        drop(writer);
        assert_ne!(told_now().1, id, "written: another identity");
        std::thread::sleep(std::time::Duration::from_millis(1100));
        let (told, id) = told_now();
        assert_eq!(told, Told::All);
        assert_eq!(
            super::told(&path, &FileId::default()),
            Told::Changing,
            "another"
        );
        // nothing is left of the lease: a writer that would not wait is let in
        use std::os::unix::fs::OpenOptionsExt as _;
        std::fs::File::options()
            .write(true)
            .custom_flags(libc::O_NONBLOCK)
            .open(&path)
            .expect("no lease left");
        // through a mapping
        let writer = std::fs::File::options()
            .read(true)
            .write(true)
            .open(&path)
            .unwrap();
        // SAFETY: a file of this test's own.
        let mut map = unsafe { memmap2::MmapMut::map_mut(&writer) }.unwrap();
        drop(writer);
        map[0] = 9;
        assert_ne!(told_now().1, id, "stored: another identity");
        // which keeps the file open for writing, though the program closed it
        std::thread::sleep(std::time::Duration::from_millis(1100));
        assert_eq!(told_now().0, Told::Changing, "mapped for writing");
        drop(map);
        super::until_closed(&path);
        assert_eq!(told_now().0, Told::All);
        std::fs::remove_file(&path).unwrap();
    }

    /// spec 011 FR32: a file whose lease is refused (another user's: the toolchain's in a container), and one
    /// on a file system that isn't known to date every change (an overlay, `/proc`), never tells all.
    #[test]
    #[cfg(target_os = "linux")]
    fn no_identity_tells_all_without_a_lease() {
        for name in ["/proc/self/limits", "/etc/passwd", "/usr/bin/env"] {
            let file = std::fs::File::open(name).unwrap();
            let id = FileId::of(&file.metadata().unwrap());
            if !leases_tell(file.as_raw_fd()) || lease(&file).is_none() {
                assert_ne!(told(Path::new(name), &id), Told::All, "{name}");
            }
        }
    }
}
