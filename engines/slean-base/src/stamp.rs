//! spec 031 FR106: what `stat` says of a file, enough to tell that it changed: the stamps
//! slean-lake's plan cache keeps of every file a `lake build` observes (slean-rt's `observe`).

/// What `stat` says of a file, enough to tell that it changed, as git's index keeps it: its kind
/// (0 a directory, 1 a regular file, 2 a symbolic link, 3 anything else), size, modification and
/// change times, inode and device.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Stamp {
    pub kind: u8,
    pub size: u64,
    pub mtime: i64,
    pub mtime_nsec: u32,
    pub ctime: i64,
    pub ctime_nsec: u32,
    pub ino: u64,
    pub dev: u64,
}

impl Stamp {
    /// The stamp of a file's metadata.
    pub fn of(md: &std::fs::Metadata) -> Stamp {
        let ft = md.file_type();
        let kind = if ft.is_dir() {
            0
        } else if ft.is_file() {
            1
        } else if ft.is_symlink() {
            2
        } else {
            3
        };
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            Stamp {
                kind,
                size: md.size(),
                mtime: md.mtime(),
                mtime_nsec: md.mtime_nsec() as u32,
                ctime: md.ctime(),
                ctime_nsec: md.ctime_nsec() as u32,
                ino: md.ino(),
                dev: md.dev(),
            }
        }
        #[cfg(not(unix))]
        {
            let since = |t: std::io::Result<std::time::SystemTime>| {
                t.ok()
                    .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                    .unwrap_or_default()
            };
            let m = since(md.modified());
            let c = since(md.created());
            Stamp {
                kind,
                size: md.len(),
                mtime: m.as_secs() as i64,
                mtime_nsec: m.subsec_nanos(),
                ctime: c.as_secs() as i64,
                ctime_nsec: c.subsec_nanos(),
                ino: 0,
                dev: 0,
            }
        }
    }

    /// The stamp of the file at `path` (`follow`: through a symbolic link, as `stat`; else of
    /// the link itself, as `lstat`), or `None` when it has none (absent, unreadable).
    pub fn at(path: &std::path::Path, follow: bool) -> Option<Stamp> {
        let md = if follow {
            std::fs::metadata(path)
        } else {
            std::fs::symlink_metadata(path)
        };
        md.ok().map(|md| Stamp::of(&md))
    }
}
