//! The evaluation-based checker's copy of a store's expressions: 16-byte nodes, half the size
//! of the store's [`ExprNode`]s.
//!
//! The checker reads terms at random (the bodies of the definitions it unfolds, the
//! spines it walks to infer and evaluate applications), and on a large export most of
//! those reads miss every cache: the arena Mathlib export has 107 million expressions,
//! 3.4 GB of store nodes. The checker needs neither a node's structural hash nor its binder
//! name, so its copy keeps the kind, the binder bits, the flags, the loose bound variable
//! range and up to three fields: four nodes to a cache line instead of two, and a table half
//! the size.

use slean_term::*;

/// An expression node of a [`TermTable`]. Word 0 packs the kind (bits 0-7), the binder info
/// (bits 8-9), the `let` nondep bit (10), the big-literal bit (11), the `HAS_*` flags (bits
/// 12-15) and the loose bound variable range saturated at `u16::MAX` (bits 16-31); words
/// 1-3 hold the fields: `x` the first one of [`ExprView`] that the checker reads (binder
/// names are dropped), then `y` and `z`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct TermNode([u32; 4]);

const NONDEP: u32 = 1 << 10;
const BIG_NAT: u32 = 1 << 11;

/// The loose bound variable range a node records: the true one below `u16::MAX`.
/// The checker only distinguishes 0, 1, 2..=63 and above 63 (a support it does not track),
/// so the saturation changes nothing it decides.
const LBR_MAX: u32 = u16::MAX as u32;

impl TermNode {
    /// An unused slot.
    const HOLE: [u32; 4] = [0; 4];

    #[inline(always)]
    fn head(kind: ExprKind, bits: u32, n: &ExprNode) -> u32 {
        kind as u32
            | (bits << 8)
            | (u32::from(n.flags() & 0xf) << 12)
            | (n.loose_bvar_range().min(LBR_MAX) << 16)
    }

    /// The compact form of a store node (not a hole).
    fn encode(n: &ExprNode) -> [u32; 4] {
        let h = |k: ExprKind, bits: u32| Self::head(k, bits, n);
        match n.view() {
            ExprView::BVar(i) => [h(ExprKind::BVar, 0), i, 0, 0],
            ExprView::FVar(f) => [h(ExprKind::FVar, 0), f.0, 0, 0],
            ExprView::MVar(m) => [h(ExprKind::MVar, 0), m.0, 0, 0],
            ExprView::Sort(l) => [h(ExprKind::Sort, 0), l.0, 0, 0],
            ExprView::Const(c, ls) => [h(ExprKind::Const, 0), c.0, ls.0, 0],
            ExprView::App(f, a) => [h(ExprKind::App, 0), f.0, a.0, 0],
            ExprView::Lam(_, t, b, bi) => [h(ExprKind::Lam, bi as u32), t.0, b.0, 0],
            ExprView::Pi(_, t, b, bi) => [h(ExprKind::Pi, bi as u32), t.0, b.0, 0],
            ExprView::Let(_, t, v, b, nondep) => {
                let bits = if nondep { NONDEP >> 8 } else { 0 };
                [h(ExprKind::Let, bits), t.0, v.0, b.0]
            }
            ExprView::NatSmall(v) => [h(ExprKind::NatLit, 0), v as u32, (v >> 32) as u32, 0],
            ExprView::NatBig(id) => [h(ExprKind::NatLit, BIG_NAT >> 8), id.0, 0, 0],
            ExprView::Str(s) => [h(ExprKind::StrLit, 0), s.0, 0, 0],
            ExprView::MData(m, e) => [h(ExprKind::MData, 0), m.0, e.0, 0],
            ExprView::Proj(s, i, e) => [h(ExprKind::Proj, 0), s.0, i, e.0],
        }
    }

    /// The kind of the node.
    #[inline(always)]
    pub fn kind(self) -> ExprKind {
        // The discriminants of `ExprKind` in declaration order: a match LLVM folds to the
        // byte itself.
        match self.0[0] & 0xff {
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
            _ => ExprKind::Hole,
        }
    }

    /// One more than the largest loose bound variable index (0 if closed), saturated at
    /// `u16::MAX` ([`LBR_MAX`]).
    #[inline(always)]
    pub fn loose_bvar_range(self) -> u32 {
        self.0[0] >> 16
    }

    #[inline(always)]
    fn flags(self) -> u8 {
        ((self.0[0] >> 12) & 0xf) as u8
    }

    /// Whether the expression has a free variable.
    #[inline(always)]
    pub fn has_fvar(self) -> bool {
        self.flags() & HAS_FVAR != 0
    }

    /// Whether the expression has any metavariable.
    #[inline(always)]
    pub fn has_mvar(self) -> bool {
        self.flags() & (HAS_EXPR_MVAR | HAS_LEVEL_MVAR) != 0
    }

    /// The first field (the index of a `BVar`).
    #[inline(always)]
    pub fn raw_a(self) -> u32 {
        self.0[1]
    }

    /// For an `App`: the function.
    #[inline(always)]
    pub fn app_fn(self) -> ExprId {
        debug_assert_eq!(self.kind(), ExprKind::App);
        ExprId(self.0[1])
    }

    /// For an `App`: the argument.
    #[inline(always)]
    pub fn app_arg(self) -> ExprId {
        debug_assert_eq!(self.kind(), ExprKind::App);
        ExprId(self.0[2])
    }

    /// For a `Lam`, `Pi` or `Let`: the binder type.
    #[inline(always)]
    pub fn binder_type(self) -> ExprId {
        ExprId(self.0[1])
    }

    /// For a `Lam` or `Pi`: the body. For a `Let`: the value.
    #[inline(always)]
    pub fn binder_body(self) -> ExprId {
        ExprId(self.0[2])
    }

    /// Decodes the node. Binder names are not kept: binders carry the anonymous name.
    #[inline]
    pub fn view(self) -> ExprView {
        let [h, x, y, z] = self.0;
        let bi = BinderInfo::from_bits((h >> 8) as u8);
        match self.kind() {
            ExprKind::BVar => ExprView::BVar(x),
            ExprKind::FVar => ExprView::FVar(FVarId(x)),
            ExprKind::MVar => ExprView::MVar(NameId(x)),
            ExprKind::Sort => ExprView::Sort(LevelId(x)),
            ExprKind::Const => ExprView::Const(NameId(x), LevelsId(y)),
            ExprKind::App => ExprView::App(ExprId(x), ExprId(y)),
            ExprKind::Lam => ExprView::Lam(NameId::ANONYMOUS, ExprId(x), ExprId(y), bi),
            ExprKind::Pi => ExprView::Pi(NameId::ANONYMOUS, ExprId(x), ExprId(y), bi),
            ExprKind::Let => ExprView::Let(
                NameId::ANONYMOUS,
                ExprId(x),
                ExprId(y),
                ExprId(z),
                h & NONDEP != 0,
            ),
            ExprKind::NatLit => {
                if h & BIG_NAT != 0 {
                    ExprView::NatBig(NatId(x))
                } else {
                    ExprView::NatSmall(u64::from(x) | (u64::from(y) << 32))
                }
            }
            ExprKind::StrLit => ExprView::Str(StrId(x)),
            ExprKind::MData => ExprView::MData(MDataId(x), ExprId(y)),
            ExprKind::Proj => ExprView::Proj(NameId(x), y, ExprId(z)),
            ExprKind::Hole => panic!("read of an unused expression slot"),
        }
    }
}

/// The expressions of a frozen store as [`TermNode`]s, by id, shared by the workers of a
/// check (built once, then only read).
pub struct TermTable {
    nodes: Vec<[u32; 4]>,
}

impl TermTable {
    /// The compact copy of every expression of `store`, made on up to `threads` threads.
    pub fn new(store: &Frozen, threads: usize) -> TermTable {
        let n = store.expr_capacity() as usize;
        // Zeroed memory (an unused slot reads as a hole) from the allocator: fresh pages,
        // written once by the threads below.
        let mut nodes = vec![TermNode::HOLE; n];
        let per = n.div_ceil(threads.clamp(1, 64)).max(1 << 16);
        std::thread::scope(|s| {
            for (i, part) in nodes.chunks_mut(per).enumerate() {
                s.spawn(move || {
                    let t = store.expr_table();
                    let first = i * per;
                    for (j, slot) in part.iter_mut().enumerate() {
                        let node = t.get(ExprId((first + j) as u32));
                        if !node.is_hole() {
                            *slot = TermNode::encode(node);
                        }
                    }
                });
            }
        });
        TermTable { nodes }
    }

    /// The node of expression `e` of the store (an id below its capacity).
    #[inline(always)]
    pub(crate) fn get(&self, e: ExprId) -> TermNode {
        TermNode(self.nodes[e.0 as usize])
    }

    /// The bytes the table takes.
    pub fn bytes(&self) -> usize {
        self.nodes.len() * std::mem::size_of::<[u32; 4]>()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR1: the checker's compact nodes decode to the store's nodes, binder names
    /// aside, for every kind of expression.
    #[test]
    fn compact_nodes_decode_to_the_store_nodes() {
        let mut st = Store::new();
        let mut b = st.builder();
        let nat = b.mk_name_from_dotted("Nat");
        let x = b.mk_name_from_dotted("x");
        let u = b.mk_param(x);
        let one = b.mk_succ(LevelId::ZERO);
        let us = b.intern_levels(&[u, one]);
        let c = b.mk_const(nat, us);
        let v0 = b.mk_bvar(0);
        let v70 = b.mk_bvar(70_000);
        let s = b.mk_sort(u);
        let app = b.mk_app(c, v0);
        let lam = b.mk_lam(x, s, app, BinderInfo::InstImplicit);
        let pi = b.mk_pi(x, c, v70, BinderInfo::Implicit);
        let lit = b.mk_nat_small(u64::MAX - 3);
        let big = b.mk_nat_lit(&num_bigint::BigUint::from(u128::MAX));
        let str_lit = b.mk_str_lit("hello");
        let let_ = b.mk_let(x, c, lit, v0, true);
        let proj = b.mk_proj(nat, 3, app);
        drop(b);
        let frozen = st.freeze();
        let table = TermTable::new(&frozen, 3);
        let anon = |v: ExprView| match v {
            ExprView::Lam(_, t, b, bi) => ExprView::Lam(NameId::ANONYMOUS, t, b, bi),
            ExprView::Pi(_, t, b, bi) => ExprView::Pi(NameId::ANONYMOUS, t, b, bi),
            ExprView::Let(_, t, v, b, nd) => ExprView::Let(NameId::ANONYMOUS, t, v, b, nd),
            v => v,
        };
        for e in [c, v0, v70, s, app, lam, pi, lit, big, str_lit, let_, proj] {
            let n = frozen.expr(e);
            let t = table.get(e);
            assert_eq!(t.view(), anon(n.view()), "expression {}", e.0);
            assert_eq!(t.kind(), n.kind());
            assert_eq!(t.has_fvar(), n.has_fvar());
            assert_eq!(t.has_mvar(), n.has_mvar());
            assert_eq!(
                t.loose_bvar_range(),
                n.loose_bvar_range().min(u32::from(u16::MAX))
            );
        }
        assert_eq!(table.get(pi).loose_bvar_range(), 69_999u32.min(u16::MAX.into()));
    }
}
