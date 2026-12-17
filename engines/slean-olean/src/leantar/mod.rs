//! `leantar`: Lean's (de)compression utility for Lake's module archives (`.ltar`), the tool stock
//! Lean's toolchain ships as `bin/leantar` (leangz 0.1.20), ported to slean as one of its multi-call
//! binary's tools (spec 004 FR26). Port of leangz v0.1.20 (<https://github.com/digama0/leangz>,
//! Copyright Mario Carneiro, Apache 2.0): `lgz` (the object-graph compression of `.olean` files),
//! `ltar` (the archive format) and `cli` (`src/tar.rs`, the `leantar` command line). The archives
//! it writes and reads are leangz's, byte for byte: `.ltar` files move between stock and slean
//! toolchains.
//!
//! Differences from leangz, none observable: files are read whole instead of memory-mapped (this
//! crate forbids `unsafe`), the `byteorder`, `zerocopy` and `tempfile` crates are replaced by the
//! little code of theirs leangz uses ([`byteorder`], the headers' explicit layouts in [`lgz`],
//! [`TempFile`]).

#![forbid(unsafe_code)]

pub mod byteorder;
pub mod cli;
pub mod lgz;
pub mod ltar;

use std::fs::File;
use std::io;
use std::path::{Path, PathBuf};

/// The leangz version this port follows, which `leantar --version` prints.
pub const LEANTAR_VERSION: &str = "0.1.20";

/// A file written under a temporary name beside its destination and renamed onto it by
/// [`TempFile::save`] (`tempfile::NamedTempFile::persist`), or removed when dropped unsaved.
pub struct TempFile {
    file: File,
    temp: PathBuf,
    path: PathBuf,
    saved: bool,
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
            match std::fs::OpenOptions::new()
                .write(true)
                .read(true)
                .create_new(true)
                .open(&temp)
            {
                Ok(file) => {
                    return Ok(TempFile {
                        file,
                        temp,
                        path,
                        saved: false,
                    });
                }
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
    }

    pub fn save(mut self) -> io::Result<PathBuf> {
        std::fs::rename(&self.temp, &self.path)?;
        self.saved = true;
        Ok(std::mem::take(&mut self.path))
    }

    /// The destination.
    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempFile {
    fn drop(&mut self) {
        if !self.saved {
            let _ = std::fs::remove_file(&self.temp);
        }
    }
}
