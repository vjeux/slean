//! The fixed header at the start of every compacted-region file (.olean, .olean.server,
//! .olean.private, .ir.sig, .ir).
//!
//! Ported from `olean_header` in lean4 `src/library/module.cpp` (v4.37.0, `OLEAN_VERSION` 4; the
//! reader also takes the versions 2 and 3 of earlier releases):
//!
//! ```text
//! offset  size  field
//!      0     5  "olean"
//!      5     1  version: 2 (plain data) or 3 (`allowClosures`, with trailing sections), up to
//!               v4.36; 4 from v4.37 (always with the trailing sections, and its `Expr` hashes)
//!      6     1  flags: bit 0 = bignums use GMP's encoding
//!      7    33  Lean version string, NUL-padded (e.g. "4.37.0")
//!     40    40  build githash, NUL-padded
//!     80     8  base address the file was laid out for
//!     88        v2: compacted data (a root pointer slot, then the objects)
//!               v3, v4: u64 data_size, then data_size bytes of compacted data, then
//!                   u32 num_closure_offsets, that many u64 offsets, then the library table
//! ```

use crate::error::{Error, Result};
use std::path::Path;

/// Size of the fixed header in bytes.
pub const HEADER_SIZE: usize = 88;

/// Bit 0 of `flags`: persisted bignums use GMP's `__mpz_struct` layout (64-bit limbs).
pub const FLAG_GMP: u8 = 1;

/// Bit 1 of `flags` (slean's, spec 017 FR54): the region holds references to objects a pack's rows
/// build (a snapshot of an environment imported from module packs), which only a reader given the
/// packs resolves; never in a Lean file.
pub const FLAG_PACK_REFS: u8 = 2;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    pub version: u8,
    pub flags: u8,
    /// e.g. "4.37.0"
    pub lean_version: String,
    /// The Lean build's git commit.
    pub githash: String,
    /// The address at which the first byte of the file is meant to be mapped. Every pointer
    /// in the file is an absolute address in that layout.
    pub base_addr: u64,
}

impl Header {
    pub fn gmp(&self) -> bool {
        self.flags & FLAG_GMP != 0
    }

    pub fn parse(bytes: &[u8], path: &Path) -> Result<Header> {
        if bytes.len() < HEADER_SIZE || &bytes[..5] != b"olean" {
            return Err(Error::NotOlean(path.to_path_buf()));
        }
        if !of_this_lean(bytes) {
            return Err(Error::AnotherLean(path.to_path_buf()));
        }
        let version = bytes[5];
        if !(2..=4).contains(&version) {
            return Err(Error::Unsupported(
                path.to_path_buf(),
                format!("olean format version {version}"),
            ));
        }
        let flags = bytes[6];
        if flags & !(FLAG_GMP | FLAG_PACK_REFS) != 0 {
            return Err(Error::Unsupported(
                path.to_path_buf(),
                format!("olean flags {flags:#x}"),
            ));
        }
        Ok(Header {
            version,
            flags,
            lean_version: c_string(&bytes[7..40]),
            githash: c_string(&bytes[40..80]),
            base_addr: u64::from_le_bytes(bytes[80..88].try_into().unwrap()),
        })
    }

    /// Serialize, for writing .olean files.
    pub fn to_bytes(&self) -> [u8; HEADER_SIZE] {
        let mut b = [0u8; HEADER_SIZE];
        b[..5].copy_from_slice(b"olean");
        b[5] = self.version;
        b[6] = self.flags;
        let v = self.lean_version.as_bytes();
        b[7..7 + v.len().min(33)].copy_from_slice(&v[..v.len().min(33)]);
        let g = self.githash.as_bytes();
        b[40..40 + g.len().min(40)].copy_from_slice(&g[..g.len().min(40)]);
        b[80..88].copy_from_slice(&self.base_addr.to_le_bytes());
        b
    }
}

/// spec 017 FR2: whether the file that begins with `header` is of the Lean release that slean stands for:
/// built by its commit, which stock Lean's release compares too. What another one's modules state of the
/// library is of its library, and can be false of this one's.
pub fn of_this_lean(header: &[u8]) -> bool {
    header.get(40..80) == Some(slean_base::lean_release::GITHASH.as_bytes())
}

fn c_string(b: &[u8]) -> String {
    let end = b.iter().position(|&c| c == 0).unwrap_or(b.len());
    String::from_utf8_lossy(&b[..end]).into_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip() {
        let h = Header {
            version: 4,
            flags: FLAG_GMP,
            lean_version: slean_base::lean_release::VERSION.into(),
            githash: slean_base::lean_release::GITHASH.into(),
            base_addr: 0x31fc_9d50_0000,
        };
        let b = h.to_bytes();
        assert_eq!(Header::parse(&b, Path::new("x")).unwrap(), h);
    }

    /// spec 017 FR2: a file that another Lean wrote is refused, whatever byte of the commit differs, in
    /// stock Lean's words; its version's text alone says nothing, as in stock Lean.
    #[test]
    fn a_file_of_another_lean_is_refused() {
        let ours = Header {
            version: 2,
            flags: FLAG_GMP,
            lean_version: slean_base::lean_release::VERSION.into(),
            githash: slean_base::lean_release::GITHASH.into(),
            base_addr: 0x1000_0000,
        }
        .to_bytes();
        let parse = |b: &[u8]| Header::parse(b, Path::new("A.olean"));
        assert!(parse(&ours).is_ok());
        for at in 40..80 {
            let mut b = ours;
            b[at] ^= 1;
            let e = parse(&b).unwrap_err().to_string();
            assert_eq!(e, "failed to read file 'A.olean', incompatible header");
        }
        let mut b = ours;
        b[7..12].copy_from_slice(b"4.0.0");
        assert!(parse(&b).is_ok());
    }

    /// spec 017 FR2: files that are not module data are rejected.
    #[test]
    fn rejects_garbage() {
        assert!(matches!(
            Header::parse(b"hello", Path::new("x")),
            Err(Error::NotOlean(_))
        ));
        let mut b = [0u8; HEADER_SIZE];
        b[..5].copy_from_slice(b"olean");
        b[40..80].copy_from_slice(slean_base::lean_release::GITHASH.as_bytes());
        b[5] = 9;
        assert!(matches!(
            Header::parse(&b, Path::new("x")),
            Err(Error::Unsupported(..))
        ));
    }
}
