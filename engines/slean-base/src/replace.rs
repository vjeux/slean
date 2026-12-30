//! spec 017 FR77: the one way to write a file whole under its name: as a new file beside it ([`New`]), renamed into place
//! once all of it is there. A reader finds the file before or the new one, never a part of one; and a file that is open
//! or mapped somewhere stays what it was, which slean's checks of what a file holds go by (spec 011 FR32).

use std::ffi::OsString;
use std::fs::File;
use std::hash::{BuildHasher as _, RandomState};
use std::io;
use std::path::{Path, PathBuf};

/// A name beside `path` for one write of it, to be renamed into place. Each write has its own, so that several threads
/// (the modules a build runs at once) or processes may write the same file at once, the last rename winning; with one
/// name per process, one thread's rename took the file another was about to rename (spec 015 FR21: "writing the native
/// imports: No such file or directory"; spec 017 FR69: "failed to write E.c"). No other process ever has it either,
/// whatever its number: in a container the first one is 1 each time, and may find what a killed one left, or share the
/// directory with one that's writing. It fits wherever the file's own name does (spec 031 FR131).
pub fn beside(path: &Path) -> PathBuf {
    use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
    static WRITES: AtomicU64 = AtomicU64::new(0);
    static OURS: crate::sync::OnceLock<RandomState> = crate::sync::OnceLock::new();
    let ours = OURS.get_or_init(RandomState::new);
    let mut part = start(path);
    part.push(end(ours, std::process::id(), WRITES.fetch_add(1, Relaxed)));
    path.with_file_name(part)
}

/// How the name ends for the write `n` of the process `process`, for which the system drew `ours`. (A fork of it has the
/// same, and another number.)
fn end(ours: &RandomState, process: u32, n: u64) -> String {
    format!(".{:016x}.part", ours.hash_one((process, n)))
}

/// The most bytes of a file's name that [`beside`] keeps: a name on disk may have 255, and what it adds has 22.
const KEPT: usize = 255 - 22;

/// How the names that [`beside`] gives for `path` start: the file's name, cut when it is a long one.
fn start(path: &Path) -> OsString {
    let name = path.file_name().unwrap_or_default();
    if name.len() <= KEPT {
        return name.to_owned();
    }
    let name = name.to_string_lossy();
    name[..name.floor_char_boundary(KEPT)].to_owned().into()
}

/// Whether `name` is one that [`beside`] gives, for whatever file: a list of a directory's files leaves it out.
pub fn is_part(name: &str) -> bool {
    name.ends_with(".part")
}

/// The start of the name `part`, up to the dot before what [`beside`] draws, if it's one that [`beside`] gives: the name of the file that it's for,
/// or how that one starts when it's a long one.
pub fn is_for(part: &str) -> Option<&str> {
    let (start, drawn) = part
        .strip_suffix(".part")?
        .split_at_checked(part.len().checked_sub(255 - KEPT)?)?;
    let drawn = drawn.strip_prefix('.')?;
    let is_drawn = drawn
        .bytes()
        .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
    is_drawn.then_some(start)
}

/// Whether `part` is a name that [`beside`] gives for `path`.
pub fn is_beside(part: &Path, path: &Path) -> bool {
    let name = part.file_name().unwrap_or_default().as_encoded_bytes();
    let ends = |rest: &[u8]| rest.len() == 255 - KEPT && rest.ends_with(b".part");
    part.parent() == path.parent()
        && name
            .strip_prefix(start(path).as_encoded_bytes())
            .is_some_and(ends)
}

/// Puts at `path` what was made whole under another name on the same file system: a file or a link in place of the one
/// there, one that nobody may write to ([`is_not_written_any_more`]) as any other, or a directory where there's none, or an empty one.
pub fn place(made: &Path, path: &Path) -> io::Result<()> {
    slean_os::files::rename(made, path)
}

/// Nobody writes to the file at `path` any more, whichever of its names they have. (It can be removed as any other, and replaced: [`place`].)
pub fn is_not_written_any_more(path: &Path) -> io::Result<()> {
    let mut may = std::fs::metadata(path)?.permissions();
    may.set_readonly(true);
    std::fs::set_permissions(path, may)
}

/// A file in the making, by its name beside the one it's to be: gone with this unless it was put in place.
struct Part {
    part: PathBuf,
    path: PathBuf,
}

impl Part {
    fn of(path: &Path) -> Part {
        Part {
            part: beside(path),
            path: path.to_owned(),
        }
    }

    fn put(self) -> io::Result<()> {
        place(&self.part, &self.path)
    }
}

impl Drop for Part {
    fn drop(&mut self) {
        // (put in place it has this name no more, but for a link to the very file that stands there, which the system
        // leaves as it is)
        let _ = std::fs::remove_file(&self.part);
    }
}

/// A new file that is to stand at a path: empty and open to read and write, under a name of its own ([`beside`]).
/// [`New::put`] puts it there, in place of the file that is there by then. Dropped before that it's gone, and nothing has
/// changed.
pub struct New {
    // (dropped in this order: Windows removes and renames no file that is open here)
    file: File,
    part: Part,
}

impl New {
    /// One that is to stand at `path`, in a directory that is there.
    pub fn at(path: &Path) -> io::Result<New> {
        New::made(path, File::options())
    }

    /// The same, for its user alone to read.
    pub fn private(path: &Path) -> io::Result<New> {
        let mut how = File::options();
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::mode(&mut how, 0o600);
        New::made(path, how)
    }

    fn made(path: &Path, mut how: std::fs::OpenOptions) -> io::Result<New> {
        let part = Part::of(path);
        let file = how.read(true).write(true).create_new(true);
        let file = file.open(&part.part)?;
        Ok(New { file, part })
    }

    /// Where it's to stand.
    pub fn path(&self) -> &Path {
        &self.part.path
    }

    /// Puts it in place.
    pub fn put(self) -> io::Result<()> {
        let New { file, part } = self;
        drop(file);
        part.put()
    }

    /// It's written whole: closed, to be put in place later ([`Written::put`]). What makes many files before it puts the
    /// first in place has none of them open.
    pub fn written(self) -> Written {
        let New { file, part } = self;
        drop(file);
        Written(part)
    }

    /// Puts it in place, with all of it on the disk before, unless a file stands there by then: where several make one at
    /// once, the first that's put there stays, and whoever read it has read the one that everybody has.
    pub fn put_first(self) -> io::Result<()> {
        self.file.sync_all()?;
        let New { file, part } = self;
        drop(file);
        match std::fs::hard_link(&part.part, &part.path) {
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => Ok(()),
            linked => linked,
        }
    }
}

/// A new file that's written whole and closed ([`New::written`]), but not in place. Dropped before that it's gone.
pub struct Written(Part);

impl Written {
    /// Where it's to stand.
    pub fn path(&self) -> &Path {
        &self.0.path
    }

    /// Puts it in place.
    pub fn put(self) -> io::Result<()> {
        self.0.put()
    }
}

impl std::ops::Deref for New {
    type Target = File;
    fn deref(&self) -> &File {
        &self.file
    }
}

impl std::ops::DerefMut for New {
    fn deref_mut(&mut self) -> &mut File {
        &mut self.file
    }
}

/// Makes the directory that the file at `path` is to stand in, when it's missing.
fn directory_of(path: &Path) -> io::Result<()> {
    match path.parent().filter(|d| !d.as_os_str().is_empty()) {
        Some(dir) => std::fs::create_dir_all(dir),
        None => Ok(()),
    }
}

/// `bytes` written as the file at `path` ([`New`]), whose directory is made when it's missing.
pub fn replace_file(path: &Path, bytes: &[u8]) -> io::Result<()> {
    directory_of(path)?;
    let mut new = New::at(path)?;
    io::Write::write_all(&mut *new, bytes)?;
    new.put()
}

/// [`place`], where the system may refuse to: Windows lets nobody replace a library that a program runs with. One that stands there with the same bytes, as another build
/// has made it, is as good, and stays.
pub fn place_or_same(made: &Path, path: &Path) -> io::Result<()> {
    let bytes = |file: &Path| std::fs::read(file).ok();
    let is_same = || bytes(made).is_some_and(|new| bytes(path) == Some(new));
    place(made, path).or_else(|e| is_same().then_some(()).ok_or(e))
}

/// The file `made` put at `path` ([`replace_file`]), unless one with the same bytes stands there, which stays: Windows lets nobody replace
/// a library that a program runs with.
pub fn replace_other(made: &Path, path: &Path) -> io::Result<()> {
    let bytes = std::fs::read(made)?;
    let is_there = || std::fs::read(path).is_ok_and(|there| there == bytes);
    match is_there() {
        true => Ok(()),
        // (somebody else may have put it there since, and a program may run with it already)
        false => replace_file(path, &bytes).or_else(|e| is_there().then_some(()).ok_or(e)),
    }
}

/// The file that `write` makes under the name it's given, put at `path` as a [`New`] one is, its directory made when it's
/// missing: a copy, or what another program writes.
pub fn replace_with(path: &Path, write: impl FnOnce(&Path) -> io::Result<()>) -> io::Result<()> {
    directory_of(path)?;
    let part = Part::of(path);
    write(&part.part)?;
    part.put()
}

#[cfg(test)]
mod tests {
    /// spec 017 FR88: a name that's given for one write of a file is that file's, whatever its length, and no other's.
    #[test]
    fn a_name_beside_a_file_is_that_file_s() {
        use std::path::Path;
        for name in ["M.slean".to_string(), "a".repeat(255), "é".repeat(127)] {
            let file = Path::new("/lib").join(&name);
            assert!(super::is_beside(&super::beside(&file), &file), "{name}");
            assert!(!super::is_beside(&file, &file), "{name}");
            let part = super::beside(&file);
            let part = part.file_name().unwrap().to_str().unwrap();
            let start = super::is_for(part).unwrap();
            assert!(name.starts_with(start) && start.len() + 22 == part.len());
            assert_eq!(super::is_for(&name), None);
        }
        for no_such in [
            "M.part",
            ".part",
            "M.slean.0123456789abcdeg.part",
            "M.slean-0123456789abcdef.part",
        ] {
            assert_eq!(super::is_for(no_such), None, "{no_such}");
        }
        let file = Path::new("/lib/M.slean");
        let part = super::beside(file);
        for other in [
            "/lib/N.slean",
            "/lib/M",
            "/lib/M.olean",
            "/lib/A/M.slean",
            "/lib/M.slea",
        ] {
            assert!(!super::is_beside(&part, Path::new(other)), "{other}");
        }
    }

    /// What `f` gives while a program has `path` loaded: nobody may replace it.
    #[cfg(windows)]
    fn in_use<T>(path: &std::path::Path, f: impl FnOnce() -> T) -> T {
        use std::os::windows::fs::OpenOptionsExt as _;
        let mut open = std::fs::File::options();
        let _loaded = open.read(true).share_mode(1).open(path).unwrap();
        f()
    }

    /// The same: here only its directory can refuse it.
    #[cfg(unix)]
    fn in_use<T>(path: &std::path::Path, f: impl FnOnce() -> T) -> T {
        use std::os::unix::fs::PermissionsExt as _;
        let dir = path.parent().unwrap();
        let may = |mode| std::fs::set_permissions(dir, std::fs::Permissions::from_mode(mode));
        may(0o555).unwrap();
        let r = f();
        may(0o755).unwrap();
        r
    }

    /// spec 017 FR77: a file that nobody may replace, as Windows has it of a library that's loaded, is as good as the new one where that has the same bytes, and only there.
    #[test]
    fn a_file_that_cant_be_replaced_is_as_good_if_its_the_same() {
        let d = std::env::temp_dir().join(format!("slean-in-use-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let (made, path) = (d.join("made"), d.join("there"));
        for (there, new, is_right) in [("one", "one", true), ("one", "two", false)] {
            std::fs::write(&path, there).unwrap();
            std::fs::write(&made, new).unwrap();
            let put = in_use(&path, || super::place_or_same(&made, &path));
            let is_root = put.is_ok() && !made.exists();
            assert!(is_root || put.is_ok() == is_right, "{put:?}");
            let now = std::fs::read_to_string(&path).unwrap();
            assert_eq!(now, if is_root { new } else { there });
        }
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR10: a file stays the one that it is where one with the same bytes is to take its place, and goes where another is.
    #[test]
    fn a_file_with_the_same_bytes_stays() {
        let d = std::env::temp_dir().join(format!("slean-same-bytes-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let (made, path) = (d.join("made"), d.join("there"));
        let id = || crate::file::FileId::of(&std::fs::metadata(&path).unwrap());
        std::fs::write(&made, "one").unwrap();
        super::replace_other(&made, &path).unwrap();
        let first = id();
        super::replace_other(&made, &path).unwrap();
        assert!(id() == first);
        std::fs::write(&made, "two").unwrap();
        super::replace_other(&made, &path).unwrap();
        assert!(id() != first);
        assert_eq!(std::fs::read(&path).unwrap(), b"two");
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR24: a file that nobody may write to is replaced as any other, by whatever name, and the file itself stays what it is where it has another name; it can be removed, by itself
    /// and with the directory that it's in; and where what's to take its place isn't there it stays.
    #[test]
    fn a_file_that_is_not_written_any_more_is_replaced_and_removed() {
        let d = std::env::temp_dir().join(format!("slean-kept-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("project")).unwrap();
        let (cached, linked) = (d.join("cached"), d.join("project/linked"));
        let read = |path: &std::path::Path| std::fs::read(path).unwrap();
        std::fs::write(&cached, "one").unwrap();
        super::is_not_written_any_more(&cached).unwrap();
        std::fs::hard_link(&cached, &linked).unwrap();
        // (a superuser may write to any)
        let is_kept =
            |path: &std::path::Path| std::fs::metadata(path).unwrap().permissions().readonly();
        assert!(is_kept(&cached) && is_kept(&linked));
        assert!(super::place(&d.join("missing"), &linked).is_err());
        assert_eq!(read(&linked), b"one");
        super::replace_file(&linked, b"two").unwrap();
        assert_eq!(
            (read(&linked), read(&cached)),
            (b"two".to_vec(), b"one".to_vec())
        );
        assert!(is_kept(&cached) && !is_kept(&linked));
        let names = || std::fs::read_dir(d.join("project")).unwrap().count();
        assert_eq!(names(), 1, "nothing else is left there");
        super::is_not_written_any_more(&linked).unwrap();
        std::fs::remove_file(&linked).unwrap();
        assert_eq!(names(), 0);
        std::fs::hard_link(&cached, &linked).unwrap();
        std::fs::remove_dir_all(&d).unwrap();
        assert!(!d.exists());
    }

    /// spec 031 FR131: a file whose name is as long as a disk takes is replaced, one with letters of several
    /// bytes too, and each write's name is its own.
    #[test]
    fn a_file_with_the_longest_name_is_replaced() {
        let d = std::env::temp_dir().join(format!("slean-long-name-{}", std::process::id()));
        for name in [
            "a".repeat(255),
            "é".repeat(127),
            "a".repeat(super::KEPT + 1),
        ] {
            let file = d.join(&name);
            super::replace_file(&file, b"one").unwrap();
            super::replace_file(&file, b"two").unwrap();
            assert_eq!(std::fs::read(&file).unwrap(), b"two");
            let (a, b) = (super::beside(&file), super::beside(&file));
            assert_ne!(a, b);
            assert_eq!(a.parent(), file.parent());
            for part in [a, b] {
                let part = part.file_name().unwrap().to_str().unwrap();
                assert!(part.len() <= 255, "{} bytes", part.len());
                assert!(super::is_part(part) && !super::is_part(&name));
            }
            assert_eq!(std::fs::read_dir(&d).unwrap().count(), 1);
            std::fs::remove_dir_all(&d).unwrap();
        }
    }

    /// spec 017 FR77: a write's name is its own, whatever number its process has: what a killed process with the same one
    /// left, as `lake` has in each container, is in nobody's way. Red first: the name was the process's number and a
    /// count, and a build that found one there failed, as every later one did.
    #[test]
    fn what_a_killed_write_left_is_in_nobodys_way() {
        let d = std::env::temp_dir().join(format!("slean-left-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let file = d.join("f");
        for n in 0..4096 {
            let left = d.join(format!("f.{}.{n}.part", std::process::id()));
            std::fs::write(left, "left").unwrap();
        }
        super::replace_file(&file, b"one").unwrap();
        super::replace_with(&file, |part| std::fs::hard_link(d.join("f"), part)).unwrap();
        assert_eq!(std::fs::read(&file).unwrap(), b"one");
        assert_eq!(std::fs::read_dir(&d).unwrap().count(), 4097);
        std::fs::remove_dir_all(&d).unwrap();
        let (one, other) = (super::RandomState::new(), super::RandomState::new());
        let ends = [(&one, 1, 0), (&other, 1, 0), (&one, 1, 1), (&one, 2, 0)];
        let ends = ends.map(|(ours, process, n)| super::end(ours, process, n));
        let all: std::collections::BTreeSet<_> = ends.iter().collect();
        assert_eq!(all.len(), ends.len(), "{ends:?}");
    }

    /// spec 015 FR21: many threads replacing one file at once each succeed, and the file is one of
    /// their writes, whole; its directory is made when missing, and no write is left beside it.
    #[test]
    fn a_file_replaced_from_many_threads_at_once_is_one_write_whole() {
        let d = std::env::temp_dir().join(format!("slean-replace-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let file = d.join("sub/f");
        let writes: Vec<Vec<u8>> = (0..32u8).map(|i| vec![i; 4096 + usize::from(i)]).collect();
        crate::sync::scope(|s| {
            for w in &writes {
                let file = &file;
                s.spawn(move || {
                    for _ in 0..16 {
                        super::replace_file(file, w).expect("replaced");
                    }
                });
            }
        });
        let got = std::fs::read(&file).unwrap();
        assert!(writes.contains(&got), "one write, whole");
        let left: Vec<_> = std::fs::read_dir(d.join("sub"))
            .unwrap()
            .flatten()
            .collect();
        assert_eq!(left.len(), 1, "no write left beside it");
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR77: a file is replaced once the new one is whole: what's open of the one before stays what it was, and
    /// a new one that's dropped, or whose writer fails, leaves nothing and changes nothing.
    #[test]
    fn a_file_is_replaced_whole_or_not_at_all() {
        use std::io::{Read as _, Write as _};
        let d = std::env::temp_dir().join(format!("slean-new-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let file = d.join("sub/f");
        let holds = |bytes: &str| {
            assert_eq!(std::fs::read_to_string(&file).unwrap(), bytes);
            let there = std::fs::read_dir(d.join("sub")).unwrap().count();
            assert_eq!(there, 1, "nothing beside it");
        };
        // (its directory isn't made for it)
        assert!(super::New::at(&file).is_err());
        std::fs::create_dir_all(d.join("sub")).unwrap();
        super::New::at(&file).unwrap().write_all(b"none").unwrap();
        assert_eq!(std::fs::read_dir(d.join("sub")).unwrap().count(), 0);
        super::replace_file(&file, b"one").unwrap();
        holds("one");
        let mut before = std::fs::File::open(&file).unwrap();
        super::replace_file(&file, b"next").unwrap();
        holds("next");
        let mut new = super::New::at(&file).unwrap();
        new.write_all(b"tw").unwrap();
        assert_eq!(std::fs::read_to_string(&file).unwrap(), "next");
        new.write_all(b"o").unwrap();
        new.put().unwrap();
        holds("two");
        let mut was = String::new();
        before.read_to_string(&mut was).unwrap();
        assert_eq!(was, "one", "the open one stays");
        let failed = super::replace_with(&file, |part| {
            std::fs::write(part, b"half")?;
            Err(std::io::Error::other("no more"))
        });
        assert_eq!(failed.unwrap_err().to_string(), "no more");
        holds("two");
        // (a link to it, in its own place)
        super::replace_with(&file, |part| std::fs::hard_link(&file, part)).unwrap();
        holds("two");
        // (a directory can't be replaced by a file)
        let dir = d.join("sub");
        assert!(super::replace_file(&dir, b"no").is_err());
        assert_eq!(std::fs::read_dir(&d).unwrap().count(), 1);
        holds("two");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            let mode =
                |p: &std::path::Path| std::fs::metadata(p).unwrap().permissions().mode() & 0o777;
            super::New::private(&file).unwrap().put().unwrap();
            assert_eq!(mode(&file), 0o600);
        }
        let _ = std::fs::remove_dir_all(&d);
    }
}
