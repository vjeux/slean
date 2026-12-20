//! spec 017 DEC-9's 24-byte expression rows, those of the packs written before spec 017 DEC-11's
//! split rows (`crate::rows`; the pk2.1 channel's, read until pk2.2 replaces it): `{kind u8,
//! bits u8, lbr u16, a u32, b u32, c u32, d u32, hf u32}`, with a binder's name and info, a `let`'s
//! body and a projection's structure in the row, and in `hf` the structural hash (28 bits:
//! Lean's `Expr.hash` way, binder names and infos left out) and the `HAS_*` flags. A pack's
//! readers turn rows into nodes and their cold fields; [`expr_rows`] writes them for the tests of
//! those readers.

use crate::hash;
use crate::ids::*;
use crate::node::*;
use crate::terms::Terms;

/// The bytes of a row.
pub const ROW_V2: usize = 24;

const SEED_BVAR: u64 = 0xe0_0001;
const SEED_FVAR: u64 = 0xe0_0002;
const SEED_MVAR: u64 = 0xe0_0003;
const SEED_SORT: u64 = 0xe0_0004;
const SEED_CONST: u64 = 0xe0_0005;
const SEED_APP: u64 = 0xe0_0006;
const SEED_LAM: u64 = 0xe0_0007;
const SEED_PI: u64 = 0xe0_0008;
const SEED_LET: u64 = 0xe0_0009;
const SEED_NAT: u64 = 0xe0_000a;
const SEED_STR: u64 = 0xe0_000b;
const SEED_MDATA: u64 = 0xe0_000c;
const SEED_PROJ: u64 = 0xe0_000d;
const SEED_BYTE_ARRAY: u64 = 0xe0_000e;

/// The bits of `hf` that hold the hash.
const HASH_BITS: u32 = 28;
/// A row's `d` for a term whose support it keeps none of.
const SUPPORT_NONE_V2: u32 = u32::MAX;
/// The largest range whose support a row keeps.
const SUPPORT_MAX_RANGE_V2: u32 = 31;
const BITS_NONDEP: u8 = 1 << 2;
const BITS_BIG_NAT: u8 = 1 << 3;

/// What a row is built from besides its view: the rows of its children (built before it) and the
/// content hashes of the objects it names.
pub trait RowEnv {
    /// The row of expression `e`, built.
    fn row(&self, e: ExprId) -> [u8; ROW_V2];
    /// Lean's `Name.hash` of a name.
    fn name_hash(&self, n: NameId) -> u64;
    /// A level's hash.
    fn level_hash(&self, l: LevelId) -> u64;
    /// A level list's hash.
    fn levels_hash(&self, ls: LevelsId) -> u64;
    /// A string's hash.
    fn str_hash(&self, s: StrId) -> u64;
    /// A byte array's hash.
    fn bytes_hash(&self, b: BytesId) -> u64;
    /// A big natural's hash.
    fn nat_hash(&self, n: NatId) -> u64;
    /// A metadata map's hash.
    fn mdata_hash(&self, m: MDataId) -> u64;
}

fn get32(b: &[u8; ROW_V2], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}

/// The spread hash of a row: what a parent's hash takes for it.
fn spread(row: &[u8; ROW_V2]) -> u64 {
    u64::from(get32(row, 20) & ((1 << HASH_BITS) - 1)).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

/// The row of the expression whose view is `v`, node `node` (its loose bound variables and
/// flags).
pub fn build_row(v: ExprView, node: &ExprNode, env: &impl RowEnv) -> [u8; ROW_V2] {
    let h = |e: ExprId| spread(&env.row(e));
    let (kind, bits, a, b, c, d, hh): (ExprKind, u8, u32, u32, u32, Option<u32>, u64) = match v {
        ExprView::BVar(i) => (
            ExprKind::BVar,
            0,
            i,
            0,
            0,
            None,
            hash::hash1(SEED_BVAR, u64::from(i)),
        ),
        ExprView::FVar(f) => (
            ExprKind::FVar,
            0,
            f.0,
            0,
            0,
            None,
            hash::hash1(SEED_FVAR, u64::from(f.0)),
        ),
        ExprView::MVar(m) => (
            ExprKind::MVar,
            0,
            m.0,
            0,
            0,
            None,
            hash::hash1(SEED_MVAR, env.name_hash(m)),
        ),
        ExprView::Sort(l) => (
            ExprKind::Sort,
            0,
            l.0,
            0,
            0,
            None,
            hash::hash1(SEED_SORT, env.level_hash(l)),
        ),
        ExprView::Const(n, ls) => (
            ExprKind::Const,
            0,
            n.0,
            ls.0,
            0,
            None,
            hash::hash2(SEED_CONST, env.name_hash(n), env.levels_hash(ls)),
        ),
        ExprView::App(f, x) => (
            ExprKind::App,
            0,
            f.0,
            x.0,
            0,
            None,
            hash::hash2(SEED_APP, h(f), h(x)),
        ),
        ExprView::Lam(n, t, bd, bi) => (
            ExprKind::Lam,
            bi as u8,
            n.0,
            t.0,
            bd.0,
            None,
            hash::hash2(SEED_LAM, h(t), h(bd)),
        ),
        ExprView::Pi(n, t, bd, bi) => (
            ExprKind::Pi,
            bi as u8,
            n.0,
            t.0,
            bd.0,
            None,
            hash::hash2(SEED_PI, h(t), h(bd)),
        ),
        ExprView::Let(n, t, val, bd, nondep) => (
            ExprKind::Let,
            if nondep { BITS_NONDEP } else { 0 },
            n.0,
            t.0,
            val.0,
            Some(bd.0),
            hash::hash4(SEED_LET, h(t), h(val), h(bd), u64::from(nondep)),
        ),
        ExprView::NatSmall(x) => (
            ExprKind::NatLit,
            0,
            x as u32,
            (x >> 32) as u32,
            0,
            None,
            hash::hash1(SEED_NAT, nat_small_hash(x)),
        ),
        ExprView::NatBig(n) => (
            ExprKind::NatLit,
            BITS_BIG_NAT,
            n.0,
            0,
            0,
            None,
            hash::hash1(SEED_NAT, env.nat_hash(n)),
        ),
        ExprView::Str(s) => (
            ExprKind::StrLit,
            0,
            s.0,
            0,
            0,
            None,
            hash::hash1(SEED_STR, env.str_hash(s)),
        ),
        ExprView::ByteArray(b) => (
            ExprKind::ByteArrayLit,
            0,
            b.0,
            0,
            0,
            None,
            hash::hash1(SEED_BYTE_ARRAY, env.bytes_hash(b)),
        ),
        ExprView::MData(m, e) => (
            ExprKind::MData,
            0,
            m.0,
            e.0,
            0,
            None,
            hash::hash2(SEED_MDATA, env.mdata_hash(m), h(e)),
        ),
        ExprView::Proj(s, i, e) => (
            ExprKind::Proj,
            0,
            s.0,
            i,
            e.0,
            None,
            hash::hash3(SEED_PROJ, env.name_hash(s), u64::from(i), h(e)),
        ),
    };
    let lbr = node.loose_bvar_range();
    let d = d.unwrap_or(if lbr == 0 {
        0
    } else if lbr <= SUPPORT_MAX_RANGE_V2
        && let Some(m) = node.support_mask()
    {
        m
    } else {
        SUPPORT_NONE_V2
    });
    let h32 = (hh ^ (hh >> 32)) as u32;
    let hf = (h32 & ((1 << HASH_BITS) - 1)) | (u32::from(node.flags()) << HASH_BITS);
    let mut r = [0u8; ROW_V2];
    r[0] = kind as u8;
    r[1] = bits;
    r[2..4].copy_from_slice(&(lbr.min(u32::from(u16::MAX)) as u16).to_le_bytes());
    for (o, w) in [(4, a), (8, b), (12, c), (16, d), (20, hf)] {
        r[o..o + 4].copy_from_slice(&w.to_le_bytes());
    }
    r
}

/// The rows of expressions `0..n` of `t`, whose children come before them (a hole's row is all
/// zeros).
pub fn expr_rows<T: Terms + ?Sized>(t: &T, n: u32) -> Vec<[u8; ROW_V2]> {
    struct Env<'a, T: ?Sized> {
        t: &'a T,
        rows: Vec<[u8; ROW_V2]>,
    }
    impl<T: Terms + ?Sized> RowEnv for Env<'_, T> {
        fn row(&self, e: ExprId) -> [u8; ROW_V2] {
            // A child after its parent (a store a pack cannot hold, which its readers refuse)
            // hashes as a hole.
            self.rows.get(e.0 as usize).copied().unwrap_or([0; ROW_V2])
        }
        fn name_hash(&self, n: NameId) -> u64 {
            self.t.name_hash(n)
        }
        fn level_hash(&self, l: LevelId) -> u64 {
            self.t.level(l).hash()
        }
        fn levels_hash(&self, ls: LevelsId) -> u64 {
            self.t.levels_info(ls).0
        }
        fn str_hash(&self, s: StrId) -> u64 {
            self.t.str_hash(s)
        }
        fn bytes_hash(&self, b: BytesId) -> u64 {
            self.t.bytes_hash(b)
        }
        fn nat_hash(&self, n: NatId) -> u64 {
            self.t.nat_hash(n)
        }
        fn mdata_hash(&self, m: MDataId) -> u64 {
            self.t.mdata_hash(m)
        }
    }
    let mut env = Env {
        t,
        rows: Vec::with_capacity(n as usize),
    };
    for i in 0..n {
        let node = *t.expr(ExprId(i));
        let row = if node.is_hole() {
            [0; ROW_V2]
        } else {
            build_row(t.expr_view(ExprId(i)), &node, &env)
        };
        env.rows.push(row);
    }
    env.rows
}

/// The node of the expression a row holds, its loose bound variables and flags read from the row
/// (not from its children); `None` for a kind no expression has, or a hole.
pub fn node_of_row(r: &[u8; ROW_V2]) -> Option<ExprNode> {
    let (bits, a, b, c, d, hf) = (
        r[1],
        get32(r, 4),
        get32(r, 8),
        get32(r, 12),
        get32(r, 16),
        get32(r, 20),
    );
    let k = r[0];
    let kind = match k {
        1 => ExprKind::BVar,
        2 => ExprKind::FVar,
        3 => ExprKind::MVar,
        4 => ExprKind::Sort,
        5 => ExprKind::Const,
        6 => ExprKind::App,
        7 => ExprKind::Lam,
        8 => ExprKind::Pi,
        9 => ExprKind::Let,
        10 => ExprKind::NatLit,
        11 => ExprKind::StrLit,
        12 => ExprKind::MData,
        13 => ExprKind::Proj,
        14 => ExprKind::ByteArrayLit,
        _ => return None,
    };
    let (extra, x, y) = match kind {
        ExprKind::Lam | ExprKind::Pi | ExprKind::Proj => (false, b, c),
        ExprKind::Let => (bits & BITS_NONDEP != 0, b, c),
        ExprKind::NatLit if bits & BITS_BIG_NAT != 0 => (true, a, 0),
        _ => (false, a, b),
    };
    let lbr = u32::from(u16::from_le_bytes([r[2], r[3]]));
    let sup = if kind == ExprKind::Let || lbr > SUPPORT_MAX_RANGE_V2 {
        SUPPORT_NONE
    } else if lbr == 0 {
        0
    } else {
        d
    };
    let lbr = if lbr == u32::from(u16::MAX) {
        LBR_MANY
    } else {
        lbr
    };
    Some(ExprNode::make(
        kind,
        extra,
        x,
        y,
        (hf >> HASH_BITS) as u8,
        lbr,
        sup,
    ))
}

/// The view of the expression a row holds; `None` for a kind no expression has, or a hole.
pub fn row_view(r: &[u8; ROW_V2]) -> Option<ExprView> {
    let (bits, a, b, c, d) = (r[1], get32(r, 4), get32(r, 8), get32(r, 12), get32(r, 16));
    Some(match r[0] {
        1 => ExprView::BVar(a),
        2 => ExprView::FVar(FVarId(a)),
        3 => ExprView::MVar(NameId(a)),
        4 => ExprView::Sort(LevelId(a)),
        5 => ExprView::Const(NameId(a), LevelsId(b)),
        6 => ExprView::App(ExprId(a), ExprId(b)),
        7 => ExprView::Lam(NameId(a), ExprId(b), ExprId(c), BinderInfo::from_bits(bits)),
        8 => ExprView::Pi(NameId(a), ExprId(b), ExprId(c), BinderInfo::from_bits(bits)),
        9 => ExprView::Let(
            NameId(a),
            ExprId(b),
            ExprId(c),
            ExprId(d),
            bits & BITS_NONDEP != 0,
        ),
        10 if bits & BITS_BIG_NAT != 0 => ExprView::NatBig(NatId(a)),
        10 => ExprView::NatSmall(u64::from(a) | (u64::from(b) << 32)),
        11 => ExprView::Str(StrId(a)),
        12 => ExprView::MData(MDataId(a), ExprId(b)),
        13 => ExprView::Proj(NameId(a), b, ExprId(c)),
        14 => ExprView::ByteArray(BytesId(a)),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Store, TermsMut};

    /// spec 017 DEC-9: a store's expressions written as 24-byte rows read back as the same
    /// views, and their hashes do not depend on ids or on the order terms were made in.
    #[test]
    fn rows_read_back_and_hash_alike_in_any_order() {
        let build = |order: bool| {
            let store = Store::new();
            let mut b = store.builder();
            if order {
                b.mk_name_from_dotted("Unrelated.stuff");
                b.mk_bvar(42);
            }
            let n = b.mk_name_from_dotted("Nat");
            let c = b.mk_const(n, LevelsId::EMPTY);
            let x = b.mk_name_from_dotted("x");
            let v = b.mk_bvar(0);
            let lam = b.mk_lam(x, c, v, BinderInfo::Implicit);
            let e = b.mk_pi(x, c, lam, BinderInfo::Default);
            let l = b.mk_let(x, c, lam, v, true);
            let p = b.mk_proj(n, 2, e);
            b.give_back();
            drop(b);
            let f = store.freeze();
            let rows = expr_rows(&f, f.counts().exprs);
            for (i, r) in rows.iter().enumerate() {
                let id = ExprId(i as u32);
                if !f.expr(id).is_hole() {
                    assert_eq!(row_view(r), Some(f.expr_view(id)), "row {i}");
                }
            }
            [e, l, p].map(|t| rows[t.0 as usize][20..].to_vec())
        };
        assert_eq!(build(false), build(true));
    }
}
