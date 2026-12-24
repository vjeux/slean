//! The fixed header at the start of every compacted-region file (.olean, .olean.server,
//! .olean.private, .ir.sig, .ir).
//!
//! Ported from `olean_header` in lean4 `src/library/module.cpp` (v4.36.0; v4.37.0's
//! `OLEAN_VERSION` 4):
//!
//! ```text
//! offset  size  field
//!      0     5  "olean"
//!      5     1  version: 2 (plain data) or 3 (`allowClosures`, with trailing sections), up to
//!               v4.36; 4 from v4.37 (always with the trailing sections, and its `Expr` hashes): [`FORMATS`]
//!      6     1  flags: bit 0 = bignums use GMP's encoding
//!      7    33  Lean version string, NUL-padded (e.g. "4.36.0")
//!     40    40  build githash, NUL-padded
//!     80     8  base address the file was laid out for
//!     88        v2: compacted data (a root pointer slot, then the objects)
//!               v3, v4: u64 data_size, then data_size bytes of compacted data, then
//!                   u32 num_closure_offsets, that many u64 offsets, then the library table
//! ```

use crate::file::read_whole_at;
use std::convert::Infallible;
use std::fs::File;
use std::io;
use std::ops::Range;

/// Size of the fixed header in bytes.
pub const HEADER_SIZE: usize = 88;

/// The formats that this Lean writes and reads (its `OLEAN_VERSION`): 2, plain data, and 3, data with closures.
pub const FORMATS: [u8; 2] = [2, 3];

/// Bit 0 of `flags`: persisted bignums use GMP's `__mpz_struct` layout (64-bit limbs), as in every release of Lean.
pub const FLAG_GMP: u8 = 1;

/// Bit 1 of `flags` (slean's, spec 017 FR54): the region holds references to objects a pack's rows
/// build (a snapshot of an environment imported from module packs), which only a reader given the
/// packs resolves; never in a Lean file.
pub const FLAG_PACK_REFS: u8 = 2;

/// What is wrong with a file that should be a region file of this Lean.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wrong {
    /// It doesn't begin as one does.
    NotOne,
    /// Another Lean wrote it: its format, its flags or its commit isn't ours.
    AnotherLean,
}

impl Wrong {
    /// What stock Lean says of such a file at `path`.
    pub fn at(self, path: impl std::fmt::Display) -> String {
        let what = match self {
            Wrong::NotOne => "invalid",
            Wrong::AnotherLean => "incompatible",
        };
        format!("failed to read file '{path}', {what} header")
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    pub version: u8,
    pub flags: u8,
    /// e.g. "4.36.0"
    pub lean_version: String,
    /// The Lean build's git commit.
    pub githash: String,
    /// The address at which the first byte of the file is meant to be mapped. Every pointer
    /// in the file is an absolute address in that layout.
    pub base_addr: u64,
}

/// Where the sections of a region file are.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sections {
    /// The root's slot, then the objects.
    pub data: Range<usize>,
    /// Where in the data the closures have their functions: 8 bytes each. The library table follows, if there are any.
    pub closures: Range<usize>,
    /// Whether the region may hold code: slean reads such a one only if it's a snapshot that this user's slean sealed
    /// (spec 017 FR22).
    pub code: bool,
}

impl Header {
    /// The header of the region file that begins with `bytes`: the one place that says whether a file is one of this
    /// Lean's (spec 017 FR2), by what `lean_compacted_region_read` compares (lean4 `src/library/module.cpp`). Its
    /// format, its flags (a snapshot may refer to a pack's objects besides, [`Header::pack_refs`]) and its commit.
    pub fn parse(bytes: &[u8]) -> Result<Header, Wrong> {
        let b = bytes.first_chunk::<HEADER_SIZE>();
        let b = b.filter(|b| b.starts_with(b"olean")).ok_or(Wrong::NotOne)?;
        let (version, flags) = (b[5], b[6]);
        if !FORMATS.contains(&version) || flags & !FLAG_PACK_REFS != FLAG_GMP || !of_this_lean(b) {
            return Err(Wrong::AnotherLean);
        }
        Ok(Header {
            version,
            flags,
            lean_version: c_string(&b[7..40]),
            githash: c_string(&b[40..80]),
            base_addr: u64::from_le_bytes(b[80..88].try_into().expect("8 bytes")),
        })
    }

    /// [`Header::parse`] of the open file `file` of `size` bytes.
    pub fn of(file: &File, size: u64) -> io::Result<Result<Header, Wrong>> {
        let mut bytes = [0; HEADER_SIZE];
        let bytes = &mut bytes[..size.min(HEADER_SIZE as u64) as usize];
        read_whole_at(file, bytes, 0)?;
        Ok(Header::parse(bytes))
    }

    /// Whether the region holds references to a pack's objects ([`FLAG_PACK_REFS`]).
    pub fn pack_refs(&self) -> bool {
        self.flags & FLAG_PACK_REFS != 0
    }

    /// Where the sections of the region file `bytes` are, which begins with this header, or why it has none: each lies
    /// inside the file. `head`: the 16 bytes after the header, where they were read already; `bytes` isn't touched
    /// for them then.
    pub fn sections(&self, bytes: &[u8], head: Option<[u8; 16]>) -> Result<Sections, &'static str> {
        let read = |at: usize, to: &mut [u8]| {
            let from = match &head {
                Some(head) if at == HEADER_SIZE => &head[..],
                _ => &bytes[at..],
            };
            to.copy_from_slice(&from[..to.len()]);
            Ok::<_, Infallible>(())
        };
        let Ok(sections) = self.sections_by(bytes.len(), read);
        sections
    }

    /// [`Header::sections`] of the open file `file` of `size` bytes, which begins with this header.
    pub fn sections_of(
        &self,
        file: &File,
        size: u64,
    ) -> io::Result<Result<Sections, &'static str>> {
        // fits: a file of a module or a snapshot
        self.sections_by(size as usize, |at, to| read_whole_at(file, to, at as u64))
    }

    /// Where the sections of a region file of `all` bytes are, which begins with this header: `read` reads those at a place
    /// that it has.
    fn sections_by<E>(
        &self,
        all: usize,
        read: impl Fn(usize, &mut [u8]) -> Result<(), E>,
    ) -> Result<Result<Sections, &'static str>, E> {
        let start = HEADER_SIZE + if self.version == 2 { 0 } else { 8 };
        if all < start {
            return Ok(Err("a file cut short"));
        }
        if self.version == 2 {
            return Ok(Ok(Sections {
                data: start..all,
                closures: all..all,
                code: false,
            }));
        }
        let mut size = [0; 8];
        read(HEADER_SIZE, &mut size)?;
        let inside = |from: usize, len: u64| {
            let end = usize::try_from(len).ok().and_then(|n| from.checked_add(n));
            end.filter(|&end| end <= all)
        };
        let Some(end) = inside(start, u64::from_le_bytes(size)) else {
            return Ok(Err("data section out of bounds"));
        };
        if inside(end, 4).is_none() {
            return Ok(Err("truncated closure table"));
        }
        let mut count = [0; 4];
        read(end, &mut count)?;
        let count = u32::from_le_bytes(count);
        let Some(closures) = inside(end + 4, 8 * u64::from(count)) else {
            return Ok(Err("a closure table longer than its file"));
        };
        Ok(Ok(Sections {
            data: start..end,
            closures: end + 4..closures,
            code: self.version == 3 || count > 0,
        }))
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
            version: 2,
            flags: FLAG_GMP,
            lean_version: slean_base::lean_release::VERSION.into(),
            githash: slean_base::lean_release::GITHASH.into(),
            base_addr: 0x31fc_9d50_0000,
        };
        let b = h.to_bytes();
        assert_eq!(Header::parse(&b), Ok(h));
    }

    /// spec 017 FR2: files that are not module data are rejected.
    #[test]
    fn rejects_garbage() {
        let mut short = [0u8; HEADER_SIZE - 1];
        short[..5].copy_from_slice(b"olean");
        for b in [&b"hello"[..], &[7; 200], &short] {
            assert_eq!(Header::parse(b), Err(Wrong::NotOne));
        }
        let said = Wrong::NotOne.at("A.olean");
        assert_eq!(said, "failed to read file 'A.olean', invalid header");
    }

    /// spec 017 FR22: each section of a region file lies inside it, or the file has none, whatever its sizes say.
    #[test]
    fn a_region_files_sections_lie_inside_it() {
        let cut = Err("a file cut short");
        let header = |version| Header {
            version,
            flags: FLAG_GMP,
            lean_version: String::new(),
            githash: String::new(),
            base_addr: 0x1000_0000,
        };
        let plain = [0u8; HEADER_SIZE + 24];
        let of_2 = header(2).sections(&plain, None).unwrap();
        assert_eq!(
            (of_2.data, of_2.closures.len(), of_2.code),
            (88..112, 0, false)
        );
        assert_eq!(header(2).sections(&plain[..HEADER_SIZE - 1], None), cut);
        // The data's size, 16 bytes of it, two closures, and 4 bytes more.
        let file = |size: u64, count: u32| {
            let mut b = vec![0u8; HEADER_SIZE];
            b.extend(size.to_le_bytes());
            b.extend([1; 16]);
            b.extend(count.to_le_bytes());
            b.extend([2; 16]);
            b.extend([3; 4]);
            b
        };
        for version in [3, 4] {
            let of = |b: &[u8]| header(version).sections(b, None);
            let good = file(16, 2);
            let all = Sections {
                data: 96..112,
                closures: 116..132,
                code: true,
            };
            assert_eq!(of(&good), Ok(all.clone()));
            let head = good[HEADER_SIZE..HEADER_SIZE + 16].try_into().unwrap();
            let mut unread = good.clone();
            unread[HEADER_SIZE..HEADER_SIZE + 8].fill(0xff);
            assert_eq!(header(version).sections(&unread, Some(head)), Ok(all));
            assert_eq!(of(&file(16, 0)).map(|s| s.code), Ok(version == 3));
            for size in [41, 1000, u64::MAX, u64::MAX - 95, u64::MAX - 100] {
                assert_eq!(
                    of(&file(size, 0)),
                    Err("data section out of bounds"),
                    "{size}"
                );
            }
            for size in [37, 40] {
                assert_eq!(of(&file(size, 0)), Err("truncated closure table"));
            }
            for count in [3, u32::MAX] {
                assert_eq!(
                    of(&file(16, count)),
                    Err("a closure table longer than its file")
                );
            }
            assert_eq!(of(&good[..HEADER_SIZE + 7]), cut);
        }
    }
}
