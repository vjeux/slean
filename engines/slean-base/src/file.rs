//! spec 011 FR32: is it still the same file? One type says what a file was ([`FileId`]) and one which file it is
//! ([`Place`]). Nothing else in slean reads a file's times and numbers (`cargo xtask file-check`).
//!
//! Until Dec 22, 2026 there were 13 of them, each with its own choice of fields. Three left out the time of the last
//! change, so a file written again with its old modification time was taken for the one before.
//!
//! What the bytes were made into is kept for as long as the file is what it was, which its identity alone doesn't
//! always say: slean-olean's `file::open` asks the kernel too.

use std::path::Path;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

/// A time of the file system's: seconds and nanoseconds since 1970.
pub type Time = (i64, u32);

/// What `stat` says of a file, enough to tell that it was written again or replaced: its kind, size, the times of its
/// last modification and of its last change, its device and its number there. On Windows a file has no change time, and
/// its number is not in what is asked: the time it was made stands for the one, and zeros for the other.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct FileId {
    kind: Kind,
    size: u64,
    modified: Time,
    changed: Time,
    device: u64,
    number: u64,
}

/// What a file is.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Kind {
    #[default]
    File,
    Dir,
    Link,
    /// A device, a pipe, a socket.
    Other,
}

impl FileId {
    /// The identity in `md`.
    pub fn of(md: &std::fs::Metadata) -> FileId {
        let ty = md.file_type();
        let kind = match () {
            () if ty.is_file() => Kind::File,
            () if ty.is_dir() => Kind::Dir,
            () if ty.is_symlink() => Kind::Link,
            () => Kind::Other,
        };
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt as _;
            FileId {
                kind,
                size: md.size(),
                modified: (md.mtime(), md.mtime_nsec() as u32),
                changed: (md.ctime(), md.ctime_nsec() as u32),
                device: md.dev(),
                number: md.ino(),
            }
        }
        #[cfg(not(unix))]
        FileId {
            kind,
            size: md.len(),
            modified: written(md).map_or((0, 0), time_of),
            changed: md.created().map_or((0, 0), time_of),
            device: 0,
            number: 0,
        }
    }

    /// The identity of the file at `path` (`follow`: through a symbolic link, as `stat`; else of the link itself, as
    /// `lstat`), or `None` when there is none. No recorder hears of it ([`crate::observe::file_id`]).
    pub fn at(path: &Path, follow: bool) -> Option<FileId> {
        let md = match follow {
            true => std::fs::metadata(path),
            false => std::fs::symlink_metadata(path),
        };
        md.ok().map(|md| FileId::of(&md))
    }

    pub fn kind(&self) -> Kind {
        self.kind
    }

    pub fn size(&self) -> u64 {
        self.size
    }

    /// When it was last modified, which any program can set.
    pub fn written_at(&self) -> Time {
        self.modified
    }

    /// When it was last changed, its modification time included, which no program can set.
    pub fn changed_at(&self) -> Time {
        self.changed
    }

    /// Its device.
    pub fn device(&self) -> u64 {
        self.device
    }

    /// The identity in numbers, for what is kept of it on disk ([`FileId::of_words`] reads them back).
    pub fn words(&self) -> [u64; 8] {
        [
            self.size,
            self.modified.0 as u64,
            self.modified.1.into(),
            self.changed.0 as u64,
            self.changed.1.into(),
            self.device,
            self.number,
            self.kind as u64,
        ]
    }

    /// The identity that [`FileId::words`] gave; `None` for numbers that it gives of none.
    pub fn of_words(w: [u64; 8]) -> Option<FileId> {
        let time = |s: u64, ns: u64| Some((s as i64, u32::try_from(ns).ok()?));
        let kinds = [Kind::File, Kind::Dir, Kind::Link, Kind::Other];
        Some(FileId {
            kind: *kinds.get(usize::try_from(w[7]).ok()?)?,
            size: w[0],
            modified: time(w[1], w[2])?,
            changed: time(w[3], w[4])?,
            device: w[5],
            number: w[6],
        })
    }
}

/// All of it, in text, for what is kept of it in text.
impl std::fmt::Display for FileId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let FileId {
            kind,
            size,
            modified: (m, mn),
            changed: (c, cn),
            device,
            number,
        } = self;
        let kind = *kind as u8;
        write!(f, "{kind} {device} {number} {size} {m}.{mn:09} {c}.{cn:09}")
    }
}

/// Which file one is, whatever is written into it since and whatever paths lead to it: its device, its number there and
/// when it was made (a file's number is given to another once it is gone).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Place {
    device: u64,
    number: u64,
    made: Option<SystemTime>,
}

impl Place {
    /// The place in `md`, or `None` where the system doesn't say it there: on Windows, where an open file is asked
    /// (slean-olean's `file::place_of`, by [`Place::numbered`]).
    pub fn of(md: &std::fs::Metadata) -> Option<Place> {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt as _;
            Some(Place::numbered(md.dev(), md.ino(), md))
        }
        #[cfg(not(unix))]
        {
            let _ = md;
            None
        }
    }

    /// The place of the file of number `number` on `device`, `md` saying when it was made.
    pub fn numbered(device: u64, number: u64, md: &std::fs::Metadata) -> Place {
        Place {
            device,
            number,
            made: md.created().ok(),
        }
    }
}

/// When the file of `md` was last written: for how old it is or which of two is newer, never for whether it's the same.
pub fn written(md: &std::fs::Metadata) -> std::io::Result<SystemTime> {
    md.modified()
}

/// `t` in seconds and nanoseconds since 1970 (a time before it has negative seconds).
pub fn time_of(t: SystemTime) -> Time {
    match t.duration_since(UNIX_EPOCH) {
        Ok(d) => (d.as_secs() as i64, d.subsec_nanos()),
        Err(e) => {
            let before = e.duration();
            match before.subsec_nanos() {
                0 => (-(before.as_secs() as i64), 0),
                ns => (-(before.as_secs() as i64) - 1, 1_000_000_000 - ns),
            }
        }
    }
}

/// How long before a read a file must have changed last for its identity to tell most of its later changes, where the
/// kernel doesn't say more.
pub const SETTLED: Duration = Duration::from_secs(3);

impl FileId {
    /// Whether the file last changed more than [`SETTLED`] before `now`.
    pub fn settled(&self, now: SystemTime) -> bool {
        let last = self.modified.max(self.changed);
        now.checked_sub(SETTLED).is_some_and(|t| time_of(t) > last)
    }

    /// Whether the file last changed before the step `now` of the clock that dates its changes: the next one has
    /// another time.
    pub fn changed_before(&self, now: Time) -> bool {
        // (Windows says when it was made and when it was modified)
        let last = match cfg!(unix) {
            true => self.changed,
            false => self.modified.max(self.changed),
        };
        match last.1 {
            // (a file system may keep whole seconds)
            0 => now.0 > last.0,
            _ => now > last,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn id(modified: Time, changed: Time) -> FileId {
        FileId {
            modified,
            changed,
            ..FileId::default()
        }
    }

    /// spec 011 FR32: other bytes of the same size written into a file, with the modification time it had: another
    /// file, though its device, number, size and modification time are what they were.
    #[cfg(unix)]
    #[test]
    fn a_file_with_other_bytes_and_its_old_time_is_another() {
        let file = std::env::temp_dir().join(format!("slean-file-id-{}", std::process::id()));
        std::fs::write(&file, "one").unwrap();
        let (id, md) = (FileId::at(&file, true), std::fs::metadata(&file).unwrap());
        assert!(id.is_some());
        // (a clock tick, at the coarsest a file system keeps in nanoseconds)
        std::thread::sleep(Duration::from_millis(20));
        std::fs::write(&file, "two").unwrap();
        let f = std::fs::File::options().write(true).open(&file).unwrap();
        f.set_modified(written(&md).unwrap()).unwrap();
        let now = FileId::at(&file, true);
        assert_eq!(now.map(|i| i.written_at()), id.map(|i| i.written_at()));
        assert_ne!(now, id);
        assert_eq!(Place::of(&f.metadata().unwrap()), Place::of(&md));
        std::fs::remove_file(&file).unwrap();
        assert_eq!(FileId::at(&file, true), None);
    }

    /// spec 011 FR32: an identity reads back from the numbers it's kept as, each kind of file; numbers that are of none
    /// give none. Its text has every field.
    #[test]
    fn an_identity_reads_back_from_its_words() {
        for kind in [Kind::File, Kind::Dir, Kind::Link, Kind::Other] {
            let id = FileId {
                kind,
                size: 1,
                modified: (-2, 3),
                changed: (4, 5),
                device: 6,
                number: u64::MAX,
            };
            assert_eq!(FileId::of_words(id.words()), Some(id));
        }
        assert_eq!(FileId::of_words([0, 0, 1 << 32, 0, 0, 0, 0, 0]), None);
        assert_eq!(FileId::of_words([0, 0, 0, 0, 0, 0, 0, 4]), None);
        let id = FileId::of_words([10, 20, 30, 40, 50, 60, 70, 0]).unwrap();
        assert_eq!(id.to_string(), "0 60 70 10 20.000000030 40.000000050");
    }

    /// spec 011 FR32: a time before 1970 and one after, in seconds and nanoseconds.
    #[test]
    fn times_are_counted_from_1970() {
        let at = |ms| UNIX_EPOCH + Duration::from_millis(ms);
        assert_eq!(time_of(at(1_500)), (1, 500_000_000));
        assert_eq!(time_of(UNIX_EPOCH), (0, 0));
        let before = |ms| UNIX_EPOCH - Duration::from_millis(ms);
        assert_eq!(time_of(before(1_000)), (-1, 0));
        assert_eq!(time_of(before(1_500)), (-2, 500_000_000));
    }

    /// spec 011 FR32: a file's identity tells most of its later changes once its last one is a while back.
    #[test]
    fn a_file_just_changed_is_not_known_by_its_identity() {
        let at = |ms| UNIX_EPOCH + Duration::from_millis(ms);
        let changed = id((1000, 0), (1000, 500_000_000));
        assert!(!changed.settled(at(1_000_500)), "at once");
        assert!(!changed.settled(at(1_003_400)), "less than 3 s after");
        assert!(changed.settled(at(1_003_600)));
        // the modification time put back: the change time tells; set to come: never
        assert!(!id((10, 0), (1000, 500_000_000)).settled(at(1_003_400)));
        assert!(!id((2000, 0), (1000, 500_000_000)).settled(at(1_003_600)));
        // times in whole seconds
        assert!(!id((1000, 0), (1000, 0)).settled(at(1_002_999)));
        assert!(!id((0, 0), (1000, 0)).changed_before((1000, 999_999_999)));
        assert!(id((0, 0), (1000, 0)).changed_before((1001, 0)));
        assert!(!id((0, 0), (1000, 7)).changed_before((1000, 7)));
        assert!(id((0, 0), (1000, 7)).changed_before((1000, 8)));
    }
}
