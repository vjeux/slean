//! spec 017 FR66: one identity for a row of a raw pack: the pack's content id (its header's, what
//! a process keys the objects it built of the pack by), the table and the row's index in it. Rows
//! are pack-global, so no module or part is part of it. The imported constants an environment
//! builds when first read and spec 043's snapshot references both name rows this way.

/// A table of a raw pack whose rows build objects, numbered for good: a snapshot stores the
/// number (spec 043), so a table keeps its number and a new table takes the next one.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum RowTable {
    Strs = 0,
    Nats = 1,
    Names = 2,
    Levels = 3,
    Exprs = 4,
    Values = 5,
    Consts = 6,
}

impl RowTable {
    /// Every table, by number.
    pub const ALL: [RowTable; 7] = [
        RowTable::Strs,
        RowTable::Nats,
        RowTable::Names,
        RowTable::Levels,
        RowTable::Exprs,
        RowTable::Values,
        RowTable::Consts,
    ];

    /// The table numbered `n`, if any.
    pub fn from_u8(n: u8) -> Option<RowTable> {
        RowTable::ALL.get(usize::from(n)).copied()
    }
}

/// A row of a raw pack: the pack's content id, the table and the row's index in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PackRow {
    pub pack: [u8; 32],
    pub table: RowTable,
    pub row: u32,
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR66: the tables keep their numbers (a snapshot stores them, spec 043): each
    /// table's number reads back as the table, and no other number names one.
    #[test]
    fn a_pack_row_s_table_numbers_are_fixed() {
        let numbered = [
            (RowTable::Strs, 0),
            (RowTable::Nats, 1),
            (RowTable::Names, 2),
            (RowTable::Levels, 3),
            (RowTable::Exprs, 4),
            (RowTable::Values, 5),
            (RowTable::Consts, 6),
        ];
        for (t, n) in numbered {
            assert_eq!(t as u8, n);
            assert_eq!(RowTable::from_u8(n), Some(t));
        }
        assert_eq!(RowTable::ALL.len(), numbered.len());
        assert_eq!(RowTable::from_u8(7), None);
        assert_eq!(RowTable::from_u8(255), None);
        let r = PackRow {
            pack: [7; 32],
            table: RowTable::Consts,
            row: 42,
        };
        let copied = r;
        assert_eq!(copied, r);
    }
}
