//! spec 017 FR69: a module's C (what `lean -c` writes) kept in its own `.slean`, in the pack's
//! `CText` section: before `LakeTraces` and, like it, outside the pack's content id.
//! Lake's `lean -o M.slean -c M.c` elaborates and compiles the module once and writes no `.c` file; Lake
//! writes that file from the section for a target that asks for it (the module's `:c`). No other
//! pack holds C: not a package's (a CDN install's), nor a toolchain's core pack.
//!
//! The bytes: [`MAGIC`], the text's length (8 bytes, little-endian) and its bytes compressed
//! (zstd).

use crate::format::SectionKind;
use crate::lake_traces;
use std::path::Path;

/// The section's first bytes (its layout's version in the last).
pub const MAGIC: [u8; 8] = *b"SLNCTXT1";

/// The longest text a section gives back: one that says more does not decode.
const MAX_LEN: u64 = 1 << 31;

/// The section of a module's C, `text`.
pub fn section(text: &[u8]) -> Result<crate::write::Section, String> {
    let mut bytes = MAGIC.to_vec();
    bytes.extend_from_slice(&(text.len() as u64).to_le_bytes());
    bytes.extend(zstd::bulk::compress(text, 1).map_err(|e| format!("a module's C: {e}"))?);
    Ok(crate::write::Section {
        kind: SectionKind::CText,
        level: 0,
        rows: 1,
        bytes,
    })
}

/// The C the bytes of a section hold, as `lean -c` writes it; `None` when they do not decode.
pub fn decode(section: &[u8]) -> Option<Vec<u8>> {
    let (len, zstd) = section.strip_prefix(&MAGIC)?.split_first_chunk::<8>()?;
    let len = u64::from_le_bytes(*len);
    if len > MAX_LEN {
        return None;
    }
    let len = usize::try_from(len).ok()?;
    let text = zstd::bulk::decompress(zstd, len).ok()?;
    (text.len() == len).then_some(text)
}

/// The C of the module whose own pack is at `pack`; `None` when that holds none: a package's pack, a `.slean` written
/// before packs held C, or an empty one; and when it isn't the one that [`id`] stands for.
pub fn of(pack: &Path) -> Option<Vec<u8>> {
    let bytes = lake_traces::read_slot(pack, SectionKind::CText)?;
    let is_its = id(pack) == Some(crate::write::section_id(&bytes));
    is_its.then(|| decode(&bytes)).flatten()
}

/// What stands for the C that [`of`] gives, none of it read.
pub fn id(pack: &Path) -> Option<[u8; 16]> {
    lake_traces::slot_id(pack, SectionKind::CText)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR69: a module's C comes back byte for byte.
    #[test]
    fn a_module_s_c_comes_back() {
        let long = "x_1 = lean_box(0); // é\n".repeat(5000);
        for text in ["", "int main;\n", &long] {
            let bytes = section(text.as_bytes()).unwrap().bytes;
            assert!(bytes.len() < 100 + text.len() / 10);
            assert_eq!(decode(&bytes).unwrap(), text.as_bytes());
        }
    }

    /// spec 017 FR69: bytes that are no section (none, cut short, with a length that lies) hold no
    /// C.
    #[test]
    fn a_damaged_c_section_holds_none() {
        let whole = section(b"int main;\n").unwrap().bytes;
        for end in 0..whole.len() {
            assert_eq!(decode(&whole[..end]), None, "{end}");
        }
        for len in [1u64, 11, u64::MAX] {
            let mut lies = whole.clone();
            lies[8..16].copy_from_slice(&len.to_le_bytes());
            assert_eq!(decode(&lies), None, "{len}");
        }
    }
}
