//! What stands for each of a module's official files in its own file ([`PartSumRow`]): Lake's traces go by it, and so does whoever asks whether a module still
//! shows what it did.
//!
//! In a module's own file the rows are numbered file by file ([`module::SHOWN`]): what an official file has comes behind all that the files before it have. So
//! the pieces with the rows of these files are the same bytes whatever the ones behind them say, and what the front says of them stands for all that they say:
//! an edit within a proof leaves what others see as it was.

use super::layout::*;
use crate::adapter::PartInfo;
use crate::format::NONE;

/// What stands for the official file at the place `place` of [`module::SHOWN`] and for those before it, whose rows use the first `shapes` of the values'
/// shapes: by the arrays of the front, and by all that the heads `parts` of the module's official files say of these.
pub(super) fn sum<'a>(
    array: impl Fn(Array, Table) -> &'a [u8],
    parts: &[PartInfo],
    (place, shapes): (usize, u32),
) -> [u8; 16] {
    let number = |b: &[u8], i: usize| {
        let b = b.get(4 * i..4 * i + 4);
        b.map_or(NONE, |b| u32::from_le_bytes(b.try_into().expect("4 bytes")))
    };
    let mut sum = blake3::Hasher::new();
    let pieces = array(Array::Pieces, Table::Name);
    for table in ALL_TABLES {
        let mut runs = array(Array::Runs, table).chunks_exact(RUN_ROW).peekable();
        while let (Some(run), Some(next)) = (runs.next(), runs.peek()) {
            if usize::from(run[9]) >= 2 * (place + 1) {
                break;
            }
            let (from, to, shift) = (number(run, 0), number(next, 0), run[8]);
            sum.update(&[table as u8, shift, 0, 0]);
            sum.update(&from.to_le_bytes());
            sum.update(&to.to_le_bytes());
            // (a front that somebody made up can say anything)
            let its = to
                .saturating_sub(from)
                .div_ceil(1u32.checked_shl(shift.into()).unwrap_or(1));
            let first = number(run, 1) as usize * PIECE_ROW;
            let last = first.saturating_add(its as usize * PIECE_ROW);
            sum.update(pieces.get(first..last).unwrap_or_default());
        }
    }
    let of_values = array(Array::Shapes, Table::Value);
    let used = shapes as usize * value::SHAPE_ROW;
    sum.update(of_values.get(..used).unwrap_or_default());
    let row = array(Array::Modules, Table::Name);
    sum.update(&number(row, module::NAME).to_le_bytes());
    for level in &module::SHOWN[..=place] {
        for part in parts.iter().filter(|part| part.level == *level) {
            // (all of it, by its fields: a new one is asked for here)
            let PartInfo {
                level,
                version,
                flags,
                base_addr,
                lean_version,
                githash,
                is_module,
                imports,
                entries,
                extra,
                consts,
                module: _,
            } = part;
            sum.update(&[*level, *version, *flags, u8::from(*is_module)]);
            sum.update(&base_addr.to_le_bytes());
            // (where a code's constants would begin goes by files that are shown later)
            for n in [*imports, *entries, *extra, consts.1 - consts.0] {
                sum.update(&n.to_le_bytes());
            }
            for text in [lean_version, githash] {
                sum.update(&(text.len() as u64).to_le_bytes())
                    .update(text.as_bytes());
            }
        }
    }
    sum.finalize().as_bytes()[..16]
        .try_into()
        .expect("32 bytes")
}
