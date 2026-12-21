//! spec 017 DEC-11: a pack's expression section, laid out as the store keeps its expressions
//! (spec 014 DEC-20): the 16-byte nodes of expressions `0..n` ([`ExprNode::to_le_bytes`], zeros
//! for an unused id), then the table of their cold fields: `m` (u32) and a zero u32; the
//! `ceil(n / 64)` words (u64) whose bit `i % 64` of word `i / 64` is set when expression `i` has
//! cold fields (every `Lam`, `Pi`, `Let` and `Proj`, and nothing else); their ranks (u32: the
//! entries before each word's first), padded with zeros to 8 bytes; the `m` entries (`x`, `y`:
//! u32 each) in id order; and [`TAG`]. A section of `24 * n` bytes is the rows of packs written
//! before (`crate::rows_v2`): the tag makes this section's length 4 more than a multiple of 8, so
//! never that (without it, `n` expressions of which `m = n - 3` have cold fields, `n` up to 64,
//! took exactly `24 * n` bytes: a module of three constants' types read as 24-byte rows).

use crate::ids::*;
use crate::node::*;
use crate::terms::Terms;

/// The length of one row.
pub const ROW: usize = 16;

/// The last 4 bytes of a section (little-endian): `DE11`.
pub const TAG: u32 = u32::from_le_bytes(*b"DE11");

/// The words of the presence bits of `n` expressions.
fn words(n: u32) -> usize {
    (n as usize).div_ceil(64)
}

/// The length of the cold table's count, presence bits and ranks for `n` expressions.
fn index_len(n: u32) -> usize {
    let w = words(n);
    8 + 8 * w + (4 * w).next_multiple_of(8)
}

/// The length of the cold table of `n` expressions, `m` of which have cold fields (its tag
/// included).
fn cold_len(n: u32, m: u32) -> usize {
    index_len(n) + 8 * m as usize + 4
}

/// The length of the section of `n` expressions, `m` of which have cold fields.
pub fn section_len(n: u32, m: u32) -> usize {
    ROW * n as usize + cold_len(n, m)
}

/// Where the cold table's entries start in the section of `n` expressions.
pub fn entries_at(n: u32) -> usize {
    ROW * n as usize + index_len(n)
}

/// Writes in `index` (the section's bytes from `ROW * n` on, to its end) the cold table's count,
/// presence bits and ranks for expressions `0..n`, of which those `has_cold` holds for have cold
/// fields, and its [`TAG`]; their count.
pub fn write_cold_index(index: &mut [u8], n: u32, mut has_cold: impl FnMut(u32) -> bool) -> u32 {
    let w = words(n);
    let mut m = 0u32;
    for k in 0..w {
        let mut x = 0u64;
        for b in 0..64.min(n as usize - 64 * k) {
            if has_cold((64 * k + b) as u32) {
                x |= 1 << b;
            }
        }
        index[8 + 8 * k..16 + 8 * k].copy_from_slice(&x.to_le_bytes());
        index[8 + 8 * w + 4 * k..12 + 8 * w + 4 * k].copy_from_slice(&m.to_le_bytes());
        m += x.count_ones();
    }
    index[..4].copy_from_slice(&m.to_le_bytes());
    index[4..8].fill(0);
    index[8 + 12 * w..index_len(n)].fill(0);
    let end = index.len();
    index[end - 4..].copy_from_slice(&TAG.to_le_bytes());
    m
}

/// Writes entry `k` of the cold table (its expression's cold fields, [`split_view`]) in
/// `entries` (the section's bytes from [`entries_at`] on).
pub fn write_entry(entries: &mut [u8], k: usize, cold: [u32; 2]) {
    entries[8 * k..8 * k + 4].copy_from_slice(&cold[0].to_le_bytes());
    entries[8 * k + 4..8 * k + 8].copy_from_slice(&cold[1].to_le_bytes());
}

/// The fields of `v` as a row says them (its kind, the bits of its own, its two fields; its
/// cached data zero, for a build to compute: [`ExprNode::build`]) and its cold fields, if its
/// kind has them.
pub fn split_view(v: &ExprView) -> ([u8; ROW], Option<[u32; 2]>) {
    let (node, cold) = ExprNode::build(*v, &NoEnv);
    let mut r = node.to_le_bytes();
    // The cached data (the flags, the range, the support) is the build's of no children.
    r[1] &= !0xF;
    r[2..4].fill(0);
    r[12..].fill(0);
    (r, node.has_cold().then_some([cold.x, cold.y]))
}

/// The view of a row [`split_view`] (or [`ExprNode::to_le_bytes`]) wrote, with the cold fields
/// `cold` (exactly when its kind has them); `None` for an unused slot or a row no node has.
#[inline]
pub fn join_view(r: &[u8; ROW], cold: Option<[u32; 2]>) -> Option<ExprView> {
    ExprNode::view_row(r, cold)
}

/// An environment of no node: [`split_view`]'s build reads its children's cached data from it,
/// and the row keeps none of it.
struct NoEnv;

impl crate::node::NodeEnv for NoEnv {
    fn e(&self, _: ExprId) -> ExprNode {
        ExprNode::default()
    }
    fn level_info(&self, _: LevelId) -> (u64, u8) {
        (0, 0)
    }
    fn levels_info(&self, _: LevelsId) -> (u64, u8) {
        (0, 0)
    }
}

/// The section of expressions `0..n` of `t`.
pub fn expr_section(t: &impl Terms, n: u32) -> Vec<u8> {
    let mut b = Vec::with_capacity(ROW * n as usize);
    let mut entries = Vec::new();
    for i in 0..n {
        let node = t.expr(ExprId(i));
        if node.is_hole() {
            b.extend_from_slice(&[0; ROW]);
            continue;
        }
        b.extend_from_slice(&node.to_le_bytes());
        if node.has_cold() {
            entries.push((i, t.cold(ExprId(i))));
        }
    }
    push_cold_table(&mut b, n, &entries);
    b
}

/// Appends to `b` the cold table of expressions `0..n` with the cold fields `entries` (one for
/// each expression that has them, in id order).
pub fn push_cold_table(b: &mut Vec<u8>, n: u32, entries: &[(u32, Cold)]) {
    let at = b.len();
    b.resize(at + cold_len(n, entries.len() as u32), 0);
    let mut k = 0;
    let m = write_cold_index(&mut b[at..], n, |i| {
        while k < entries.len() && entries[k].0 < i {
            k += 1;
        }
        k < entries.len() && entries[k].0 == i
    });
    debug_assert_eq!(m as usize, entries.len());
    let e = at + index_len(n);
    for (k, &(_, c)) in entries.iter().enumerate() {
        write_entry(&mut b[e..], k, [c.x, c.y]);
    }
}

/// A section's cold table read in place ([`ColdIndex::parse`]).
#[derive(Clone, Copy)]
pub struct ColdIndex<'a> {
    bits: &'a [u8],
    ranks: &'a [u8],
    entries: &'a [u8],
}

fn u32_at(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes(b[o..o + 4].try_into().expect("4 bytes"))
}

fn u64_at(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(b[o..o + 8].try_into().expect("8 bytes"))
}

impl<'a> ColdIndex<'a> {
    /// The cold table of `n` expressions in `b` (the section's bytes from `ROW * n` on), if its
    /// length is its count's, its padding zero and no bit set past `n`: checks of a few words,
    /// since a pack's term tables are opened once per module read. Its ranks are read as they
    /// are: one past the entries gives no entry ([`ColdIndex::get`]), and a wrong one an entry
    /// whose ids are checked like any other.
    pub fn parse(b: &'a [u8], n: u32) -> Result<ColdIndex<'a>, String> {
        if b.len() < 8 {
            return Err("expression rows: the section is too short for its rows".into());
        }
        let m = u32_at(b, 0);
        if u32_at(b, 4) != 0 || b.len() != cold_len(n, m) || u32_at(b, b.len() - 4) != TAG {
            return Err("expression rows: the cold table is not as long as its count says".into());
        }
        let w = words(n);
        let bits = &b[8..8 + 8 * w];
        let ranks = &b[8 + 8 * w..8 + 12 * w];
        let pad = &b[8 + 12 * w..index_len(n)];
        let past_n = n % 64 != 0 && u64_at(bits, 8 * (w - 1)) >> (n % 64) != 0;
        if past_n || pad.iter().any(|&x| x != 0) {
            return Err("expression rows: the cold table's bits are not its entries".into());
        }
        Ok(ColdIndex {
            bits,
            ranks,
            entries: &b[index_len(n)..b.len() - 4],
        })
    }

    /// Expression `i`'s entry, if it has one (and its rank is within the entries).
    #[inline]
    pub fn get(&self, i: u32) -> Option<[u32; 2]> {
        let w = (i >> 6) as usize;
        if 8 * w >= self.bits.len() {
            return None;
        }
        let word = u64_at(self.bits, 8 * w);
        let bit = 1u64 << (i & 63);
        if word & bit == 0 {
            return None;
        }
        let r = u32_at(self.ranks, 4 * w) as usize + (word & (bit - 1)).count_ones() as usize;
        let e = self.entries.get(8 * r..8 * r + 8)?;
        Some([u32_at(e, 0), u32_at(e, 4)])
    }
}

/// An expression section read in place ([`ExprSection::parse`]).
#[derive(Clone, Copy)]
pub struct ExprSection<'a> {
    rows: &'a [u8],
    cold: ColdIndex<'a>,
}

impl<'a> ExprSection<'a> {
    /// The section of `n` expressions in `b`, if its length and its cold table's counts hold (each
    /// row's kind and fields are checked by whoever reads them: [`ExprSection::view`]).
    pub fn parse(b: &'a [u8], n: u32) -> Result<ExprSection<'a>, String> {
        let at = ROW
            .checked_mul(n as usize)
            .filter(|&o| o <= b.len())
            .ok_or("expression rows: the section is too short for its rows")?;
        let (rows, cold) = b.split_at(at);
        Ok(ExprSection {
            rows,
            cold: ColdIndex::parse(cold, n)?,
        })
    }

    /// Expression `i`'s entry in the cold table, if it has one.
    pub fn cold(&self, i: u32) -> Option<Cold> {
        self.cold.get(i).map(|[x, y]| Cold { x, y })
    }

    /// Expression `i` (`None` for an unused id, a row no node has, or an entry in the cold table
    /// where its kind has none, or none where it has): its fields as the row says, its ids
    /// checked by whoever reads them. Inlined into the reader, so that its checks fold into the
    /// decoding's one match.
    #[inline]
    pub fn view(&self, i: u32) -> Option<ExprView> {
        self.view_checked(i, &crate::node::Unchecked).ok()
    }

    /// [`ExprSection::view`] with each id the row holds checked by `c` as it is decoded
    /// ([`ExprNode::view_row_checked`]); no row is `c`'s malformed one.
    #[inline]
    pub fn view_checked<C: RowCheck>(&self, i: u32, c: &C) -> Result<ExprView, C::Error> {
        let o = ROW * i as usize;
        let row = self.rows.get(o..o + ROW).ok_or_else(|| c.malformed())?;
        ExprNode::view_row_checked(row.try_into().expect("a row"), self.cold.get(i), c)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BinderInfo, Store, TermsMut};

    /// spec 017 DEC-11: a section is never as long as the 24-byte rows of as many expressions
    /// (which a reader takes it for when it is), whatever their count and how many have cold
    /// fields; three leaves' section reads back as its own rows.
    #[test]
    fn a_section_is_never_as_long_as_24_byte_rows() {
        for n in 0..=200u32 {
            for m in 0..=n {
                let len = section_len(n, m);
                assert_ne!(
                    len,
                    24 * n as usize,
                    "{n} expressions, {m} with cold fields"
                );
                assert_eq!(len % 8, 4);
            }
        }
        let store = Store::new();
        let mut b = store.builder();
        let s = b.mk_sort(LevelId::ZERO);
        let v = b.mk_bvar(0);
        let k = b.mk_nat_small(7);
        b.give_back();
        drop(b);
        let f = store.freeze();
        let n = f.counts().exprs;
        let bytes = expr_section(&f, n);
        assert_eq!(bytes.len(), section_len(n, 0));
        let sec = ExprSection::parse(&bytes, n).expect("well formed");
        for e in [s, v, k] {
            assert_eq!(sec.view(e.0), Some(f.expr_view(e)));
        }
    }

    /// spec 017 DEC-11: a store's section gives back every expression with its cold fields,
    /// unused ids as unused, and is refused when its cold table's counts do not hold.
    #[test]
    fn a_section_gives_back_the_stores_expressions() {
        let store = Store::new();
        let mut b = store.builder();
        let x = b.mk_name_from_dotted("x");
        let s = b.mk_name_from_dotted("Prod");
        let ty = b.mk_sort(LevelId::ZERO);
        let v0 = b.mk_bvar(0);
        let lam = b.mk_lam(x, ty, v0, BinderInfo::Implicit);
        let app = b.mk_app(lam, ty);
        let let_ = b.mk_let(x, ty, app, v0, true);
        let proj = b.mk_proj(s, 2, let_);
        b.give_back();
        drop(b);
        let f = store.freeze();
        let n = f.counts().exprs;
        let bytes = expr_section(&f, n);
        let sec = ExprSection::parse(&bytes, n).expect("well formed");
        assert_eq!(bytes.len(), section_len(n, 3));
        for i in 0..n {
            let want = (!f.expr(ExprId(i)).is_hole()).then(|| f.expr_view(ExprId(i)));
            assert_eq!(sec.view(i), want, "expression {i}");
        }
        for e in [lam, let_, proj] {
            assert_eq!(sec.cold(e.0), Some(f.cold(e)));
        }
        assert_eq!(sec.cold(app.0), None);
        // A count off by one, a bit set past the expressions: refused. A rank past the entries:
        // no entry, so no view of a term whose kind has one.
        let w = words(n);
        let at = ROW * n as usize;
        let mut bad = bytes.clone();
        bad[at] ^= 1;
        assert!(ExprSection::parse(&bad, n).is_err());
        let mut bad = bytes.clone();
        bad[at + 8 + 8 * (w - 1) + 7] |= 0x80;
        assert!(ExprSection::parse(&bad, n).is_err());
        let mut bad = bytes.clone();
        bad[at + 8 + 8 * w..at + 12 + 8 * w].copy_from_slice(&7u32.to_le_bytes());
        let sec = ExprSection::parse(&bad, n).expect("its counts hold");
        assert_eq!((sec.cold(lam.0), sec.view(lam.0)), (None, None));
        // A binder without an entry: no view.
        let mut bad = bytes;
        let o = ROW * app.0 as usize;
        bad[o] = ExprKind::Lam as u8;
        assert_eq!(
            ExprSection::parse(&bad, n)
                .expect("counts hold")
                .view(app.0),
            None
        );
    }
}
