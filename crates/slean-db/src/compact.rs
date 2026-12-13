//! Compact databases (spec 018 FR11): the stored and distributed form of a database. The term
//! store is in its compact form (`slean_term::Frozen::to_compact`, about 3 bytes per expression
//! once compressed), it and every other section that can be under brotli, and nothing that can be
//! recomputed is kept (the term store's hashes and indexes, the name fingerprints). A compact
//! database is unpacked once into the database it stands for, which is mapped as any other:
//! [`crate::Db::open`] keeps the unpacked file in the user's cache directory
//! (`$XDG_CACHE_HOME/slean/db` or `~/.cache/slean/db`, by the compact file's identity, so a
//! rewritten file is unpacked again; `SLEAN_DB_CACHE=<dir>` names another directory, `=0` keeps it
//! in memory).

use crate::Db;
use crate::error::{Error, Result};
use crate::format::{self, codec, sec};
use std::path::{Path, PathBuf};

/// Whether `b` is a compact database (its term store is in the compact form).
pub fn is_compact(b: &[u8]) -> bool {
    format::parse_header(b).is_ok_and(|h| {
        h.sections.iter().zip(&h.codecs).any(|((id, _), &c)| {
            *id == sec::TERMS && (c == codec::COMPACT_TERMS || c == codec::COMPACT_TERMS_BROTLI)
        })
    })
}

/// The sections a compact database leaves out, recomputed when it is unpacked.
const RECOMPUTED: [u32; 1] = [sec::FP_NAMES];

/// The sections stored raw in a compact database too (read through their own structures, or
/// already compressed).
const KEPT_RAW: [u32; 6] = [
    sec::PROOF_OFFSETS,
    sec::PROOFS,
    sec::PROOF_META,
    sec::PROOF_BLOCKS,
    sec::PROOFS_Z,
    // Range-coded already (refcode): zstd would only add its frame.
    sec::VALUES_REFS,
];

/// The compact form of the database `db` (opened from a raw file, with its proofs when they are
/// inline).
pub fn pack(db: &Db) -> Result<Vec<u8>> {
    let mut out: Vec<(u32, u32, Vec<u8>)> = Vec::new();
    for (id, _) in db.sections() {
        if RECOMPUTED.contains(id) {
            continue;
        }
        let raw = db.section_bytes(*id).unwrap_or_default();
        if *id == sec::TERMS {
            let c = db.terms().to_compact();
            out.push((
                *id,
                codec::COMPACT_TERMS_BROTLI,
                format::encode_section(codec::BROTLI, &c),
            ));
        } else if KEPT_RAW.contains(id) {
            out.push((*id, codec::RAW, raw.to_vec()));
        } else {
            // Every other section under brotli (FR10): the value store's columns, and the
            // interface tier's records and indexes, 36% smaller than one ruzstd frame on Mathlib
            // (Dec 13: 182.6 -> 74.9 MB besides the term store).
            out.push((
                *id,
                codec::BROTLI,
                format::encode_section(codec::BROTLI, raw),
            ));
        }
    }
    let stored: Vec<(u32, u32, &[u8])> = out.iter().map(|(i, c, b)| (*i, *c, &b[..])).collect();
    Ok(format::assemble_coded(
        &db.lean_version,
        &db.githash,
        &stored,
    ))
}

/// The database the compact database `b` stands for: every section decoded, the term store
/// unpacked (`slean_term::compact_to_bytes`), the name fingerprints recomputed.
pub fn unpack(b: &[u8]) -> Result<Vec<u8>> {
    let h = format::parse_header(b)?;
    let mut sections: Vec<(u32, Vec<u8>)> = Vec::with_capacity(h.sections.len() + 1);
    let mut terms: Option<usize> = None;
    for ((id, r), &c) in h.sections.iter().zip(&h.codecs) {
        let stored = &b[r.clone()];
        let bytes = match c {
            codec::RAW => stored.to_vec(),
            codec::COMPACT_TERMS | codec::COMPACT_TERMS_BROTLI if *id == sec::TERMS => {
                let inner = if c == codec::COMPACT_TERMS {
                    codec::ZSTD
                } else {
                    codec::BROTLI
                };
                let z = format::decode_section(*id, inner, stored)?;
                terms = Some(sections.len());
                slean_term::compact_to_bytes(z.as_bytes()).map_err(Error::Corrupt)?
            }
            codec::COMPACT_TERMS | codec::COMPACT_TERMS_BROTLI => {
                return Err(Error::Corrupt(format!(
                    "section {} under the compact term codec",
                    format::section_name(*id)
                )));
            }
            _ => format::decode_section(*id, c, stored)?.as_bytes().to_vec(),
        };
        sections.push((*id, bytes));
    }
    let terms = terms.ok_or_else(|| Error::Corrupt("not a compact database".into()))?;
    if !sections.iter().any(|s| s.0 == sec::FP_NAMES) {
        let store = slean_term::Frozen::open_mapped(std::sync::Arc::new(sections[terms].1.clone()))
            .map_err(Error::Corrupt)?;
        let names = crate::fp::name_fps(&store);
        sections.push((sec::FP_NAMES, format::records_bytes(&names)));
    }
    Ok(format::assemble(&h.lean_version, &h.githash, &sections))
}

/// The directory unpacked databases are kept in, or `None` to keep them in memory.
fn cache_dir() -> Option<PathBuf> {
    match std::env::var_os("SLEAN_DB_CACHE") {
        Some(v) if v == "0" || v.is_empty() => None,
        Some(v) => Some(PathBuf::from(v)),
        None => {
            let base = std::env::var_os("XDG_CACHE_HOME")
                .filter(|v| !v.is_empty())
                .map(PathBuf::from)
                .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache")))?;
            Some(base.join("slean").join("db"))
        }
    }
}

/// Where the unpacked form of the compact database at `path` is kept: named by the file's
/// identity (device, inode, size, modification and change times) and this build's format.
pub fn cache_path(path: &Path) -> Option<PathBuf> {
    let id = slean_olean::archive::FileId::of_path(path.as_os_str().as_encoded_bytes())?;
    let mut h = blake3::Hasher::new();
    for w in [
        id.dev,
        id.ino,
        id.size,
        id.mtime as u64,
        id.mtime_ns,
        id.ctime as u64,
        id.ctime_ns,
        u64::from(format::VERSION),
    ] {
        h.update(&w.to_le_bytes());
    }
    let hex: String = h.finalize().as_bytes()[..16]
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    Some(cache_dir()?.join(format!("{hex}.sleandb")))
}

/// Opens the compact database at `path` (its bytes `b`): the unpacked file kept for it, else
/// unpacked now and kept (in memory when it cannot be written).
pub fn open(path: &Path, b: &[u8]) -> Result<Db> {
    let cached = cache_path(path);
    if let Some(c) = &cached
        && c.is_file()
        && let Ok(db) = Db::open(c)
    {
        return Ok(db);
    }
    let raw = unpack(b)?;
    if let Some(c) = &cached
        && let Some(dir) = c.parent()
        && std::fs::create_dir_all(dir).is_ok()
    {
        let tmp = c.with_extension(format!("tmp{}", std::process::id()));
        if std::fs::write(&tmp, &raw).is_ok() && std::fs::rename(&tmp, c).is_ok() {
            return Db::open(c);
        }
        let _ = std::fs::remove_file(&tmp);
    }
    Db::from_vec(raw)
}
