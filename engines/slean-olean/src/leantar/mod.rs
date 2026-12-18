//! `leantar`: Lean's (de)compression utility for Lake's module archives (`.ltar`), the tool stock
//! Lean's toolchain ships as `bin/leantar` (Lean v4.37.0's CMakeLists.txt downloads leangz
//! v0.1.22-pre2 from Kha/leangz, whose version is 0.1.21), ported to slean as one of its multi-call
//! binary's tools (spec 004 FR26). Port of leangz v0.1.22-pre2 (<https://github.com/Kha/leangz>,
//! with the history of <https://github.com/digama0/leangz>; Copyright Mario Carneiro, Apache 2.0):
//! `lgz` (the object-graph compression of `.olean` files), `ltar` (the archive format) and `cli`
//! (`src/tar.rs`, the `leantar` command line). The archives it writes and reads are leangz's, byte
//! for byte: `.ltar` files move between stock and slean toolchains.
//!
//! Differences from leangz, none observable: files are read whole instead of memory-mapped (this
//! crate forbids `unsafe`), the `byteorder`, `zerocopy` and `tempfile` crates are replaced by the
//! little code of theirs leangz uses ([`byteorder`], the headers' explicit layouts in [`lgz`],
//! [`TempFile`] and [`StagedFile`]), and unpacking runs on a thread pool of its own rather than on
//! rayon's global one, which the multi-call binary does not own ([`cli`]).

#![forbid(unsafe_code)]

pub mod byteorder;
pub mod cli;
pub mod lgz;
pub mod ltar;

use std::fs::File;
use std::io;
use std::path::PathBuf;

/// The leangz version this port follows, which `leantar --version` prints: leangz v0.1.22-pre2's
/// `Cargo.toml` still says 0.1.21, as stock Lean v4.37.0's `bin/leantar --version` does.
pub const LEANTAR_VERSION: &str = "0.1.21";

/// A file written under a temporary name beside its destination and renamed onto it by
/// [`TempFile::save`] (`tempfile::NamedTempFile::persist`), or removed when dropped unsaved.
pub struct TempFile {
    // Declared first, so that dropping a `TempFile` closes the file before removing it.
    file: File,
    staged: StagedFile,
}

impl std::ops::Deref for TempFile {
    type Target = File;
    fn deref(&self) -> &Self::Target {
        &self.file
    }
}
impl std::ops::DerefMut for TempFile {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.file
    }
}

impl TempFile {
    pub fn new(path: PathBuf) -> io::Result<Self> {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let dir = match path.parent() {
            Some(p) if !p.as_os_str().is_empty() => p.to_path_buf(),
            _ => PathBuf::from("."),
        };
        loop {
            let n = NEXT.fetch_add(1, Ordering::Relaxed);
            let temp = dir.join(format!(".tmp{}.{n}", std::process::id()));
            let mut options = std::fs::OpenOptions::new();
            options.write(true).read(true).create_new(true);
            // `tempfile` creates its files readable and writable by their owner alone, as they stay
            // once renamed into place: stock leantar's archives and unpacked files are 0600.
            #[cfg(unix)]
            std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
            match options.open(&temp) {
                Ok(file) => {
                    return Ok(TempFile {
                        file,
                        staged: StagedFile {
                            temp,
                            path,
                            saved: false,
                        },
                    });
                }
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
    }

    pub fn save(self) -> io::Result<PathBuf> {
        // `NamedTempFile::persist` renames the file while it is still open.
        let TempFile { file, staged } = self;
        let path = staged.save();
        drop(file);
        path
    }

    /// Stage the fully written file for commit, closing the file handle and keeping only the
    /// temp path for the final rename (leangz 723d10e: unpacking an archive keeps no file open
    /// until it commits, so its open files stay bounded).
    pub fn stage(self) -> StagedFile {
        self.staged
    }
}

/// A file fully written under a temporary name, staged for commit (`tempfile::TempPath`). `save`
/// renames it into place; dropping it unsaved deletes it.
pub struct StagedFile {
    temp: PathBuf,
    path: PathBuf,
    saved: bool,
}

impl StagedFile {
    pub fn save(mut self) -> io::Result<PathBuf> {
        std::fs::rename(&self.temp, &self.path)?;
        self.saved = true;
        Ok(std::mem::take(&mut self.path))
    }
}

impl Drop for StagedFile {
    fn drop(&mut self) {
        if !self.saved {
            let _ = std::fs::remove_file(&self.temp);
        }
    }
}
