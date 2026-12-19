//! Node layouts and views.
//!
//! Nodes are plain-old-data records stored in arrays and addressed by id. Each node
//! caches its structural hash; expression nodes also cache their loose bound variable
//! range and flags. Use the `*View` enums to read a node and the `mk_*` methods of
//! [`crate::TermsMut`] to create one.

use crate::hash::{self, ANONYMOUS_NAME_HASH};
use crate::ids::*;

// ---------------------------------------------------------------------------------------
// Names
// ---------------------------------------------------------------------------------------

pub(crate) const NAME_HOLE: u8 = 0;
pub(crate) const NAME_ANON: u8 = 1;
pub(crate) const NAME_STR: u8 = 2;
pub(crate) const NAME_NUM: u8 = 3;

/// A name node: `anonymous`, `str prefix s` or `num prefix n`.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct NameNode {
    pub(crate) kind: u8,
    pub(crate) prefix: u32,
    /// The [`StrId`] of a string component or the number of a numeric one.
    pub(crate) payload: u64,
    /// Lean's `Name.hash`.
    pub(crate) hash: u64,
}

/// A decoded name node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NameView {
    /// `Name.anonymous`
    Anonymous,
    /// `Name.str prefix s`
    Str(NameId, StrId),
    /// `Name.num prefix n`
    Num(NameId, u64),
}

impl NameNode {
    pub(crate) const ANONYMOUS: NameNode = NameNode {
        kind: NAME_ANON,
        prefix: 0,
        payload: 0,
        hash: ANONYMOUS_NAME_HASH,
    };

    /// Lean's `Name.hash` of this name.
    #[inline(always)]
    pub fn hash(&self) -> u64 {
        self.hash
    }

    /// Decodes the node.
    #[inline]
    pub fn view(&self) -> NameView {
        match self.kind {
            NAME_STR => NameView::Str(NameId(self.prefix), StrId(self.payload as u32)),
            NAME_NUM => NameView::Num(NameId(self.prefix), self.payload),
            _ => NameView::Anonymous,
        }
    }

    pub(crate) fn is_hole(&self) -> bool {
        self.kind == NAME_HOLE
    }

    pub(crate) fn same(&self, o: &NameNode) -> bool {
        self.kind == o.kind && self.prefix == o.prefix && self.payload == o.payload
    }

    /// spec 017 DEC-9: the node of `v` with its derived field (Lean's `Name.hash`) computed from
    /// its prefix's hash (`prefix_hash`) and its string's (`str_hash`): what the store interns,
    /// and what a pack's unpack writes, from the same structural fields.
    pub fn build(
        v: NameView,
        prefix_hash: impl Fn(NameId) -> u64,
        str_hash: impl Fn(StrId) -> u64,
    ) -> NameNode {
        match v {
            NameView::Anonymous => NameNode::ANONYMOUS,
            NameView::Str(p, s) => NameNode {
                kind: NAME_STR,
                prefix: p.0,
                payload: u64::from(s.0),
                hash: hash::name_str_hash(prefix_hash(p), str_hash(s)),
            },
            NameView::Num(p, n) => NameNode {
                kind: NAME_NUM,
                prefix: p.0,
                payload: n,
                hash: hash::name_num_hash(prefix_hash(p), n),
            },
        }
    }
}

// ---------------------------------------------------------------------------------------
// Levels
// ---------------------------------------------------------------------------------------

/// The kind of a level node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum LevelKind {
    /// Unused slot.
    Hole = 0,
    /// `0`
    Zero,
    /// `l + 1`
    Succ,
    /// `max a b`
    Max,
    /// `imax a b`
    IMax,
    /// A universe parameter.
    Param,
    /// A universe metavariable.
    MVar,
}

/// The level has a universe parameter.
pub const LEVEL_HAS_PARAM: u8 = 1;
/// The level has a universe metavariable.
pub const LEVEL_HAS_MVAR: u8 = 2;

/// A universe level node.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct LevelNode {
    pub(crate) kind: LevelKind,
    pub(crate) flags: u8,
    pub(crate) a: u32,
    pub(crate) b: u32,
    pub(crate) hash: u64,
}

impl Default for LevelNode {
    fn default() -> Self {
        LevelNode {
            kind: LevelKind::Hole,
            flags: 0,
            a: 0,
            b: 0,
            hash: 0,
        }
    }
}

/// A decoded level node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LevelView {
    /// `0`
    Zero,
    /// `l + 1`
    Succ(LevelId),
    /// `max a b`
    Max(LevelId, LevelId),
    /// `imax a b`
    IMax(LevelId, LevelId),
    /// A universe parameter.
    Param(NameId),
    /// A universe metavariable (`LMVarId` name).
    MVar(NameId),
}

const SEED_LZERO: u64 = 0x5a1e_0001;
const SEED_LSUCC: u64 = 0x5a1e_0002;
const SEED_LMAX: u64 = 0x5a1e_0003;
const SEED_LIMAX: u64 = 0x5a1e_0004;
const SEED_LPARAM: u64 = 0x5a1e_0005;
const SEED_LMVAR: u64 = 0x5a1e_0006;

impl LevelNode {
    pub(crate) const ZERO: LevelNode = LevelNode {
        kind: LevelKind::Zero,
        flags: 0,
        a: 0,
        b: 0,
        hash: hash::fmix64(SEED_LZERO),
    };

    /// The structural hash.
    #[inline(always)]
    pub fn hash(&self) -> u64 {
        self.hash
    }

    /// The kind of the node.
    #[inline(always)]
    pub fn kind(&self) -> LevelKind {
        self.kind
    }

    /// Whether the level mentions a universe parameter.
    #[inline(always)]
    pub fn has_param(&self) -> bool {
        self.flags & LEVEL_HAS_PARAM != 0
    }

    /// Whether the level mentions a universe metavariable.
    #[inline(always)]
    pub fn has_mvar(&self) -> bool {
        self.flags & LEVEL_HAS_MVAR != 0
    }

    /// Decodes the node.
    #[inline]
    pub fn view(&self) -> LevelView {
        match self.kind {
            LevelKind::Succ => LevelView::Succ(LevelId(self.a)),
            LevelKind::Max => LevelView::Max(LevelId(self.a), LevelId(self.b)),
            LevelKind::IMax => LevelView::IMax(LevelId(self.a), LevelId(self.b)),
            LevelKind::Param => LevelView::Param(NameId(self.a)),
            LevelKind::MVar => LevelView::MVar(NameId(self.a)),
            LevelKind::Zero | LevelKind::Hole => LevelView::Zero,
        }
    }

    pub(crate) fn same(&self, o: &LevelNode) -> bool {
        self.kind == o.kind && self.a == o.a && self.b == o.b
    }

    /// Builds a node from its view; `child` gives the hash and flags of child levels,
    /// `name_hash` the hash of names.
    pub fn build(
        v: LevelView,
        child: impl Fn(LevelId) -> (u64, u8),
        name_hash: impl Fn(NameId) -> u64,
    ) -> LevelNode {
        let (kind, a, b, hash, flags) = match v {
            LevelView::Zero => return LevelNode::ZERO,
            LevelView::Succ(l) => {
                let (h, f) = child(l);
                (LevelKind::Succ, l.0, 0, hash::hash1(SEED_LSUCC, h), f)
            }
            LevelView::Max(x, y) => {
                let ((hx, fx), (hy, fy)) = (child(x), child(y));
                (
                    LevelKind::Max,
                    x.0,
                    y.0,
                    hash::hash2(SEED_LMAX, hx, hy),
                    fx | fy,
                )
            }
            LevelView::IMax(x, y) => {
                let ((hx, fx), (hy, fy)) = (child(x), child(y));
                (
                    LevelKind::IMax,
                    x.0,
                    y.0,
                    hash::hash2(SEED_LIMAX, hx, hy),
                    fx | fy,
                )
            }
            LevelView::Param(n) => (
                LevelKind::Param,
                n.0,
                0,
                hash::hash1(SEED_LPARAM, name_hash(n)),
                LEVEL_HAS_PARAM,
            ),
            LevelView::MVar(n) => (
                LevelKind::MVar,
                n.0,
                0,
                hash::hash1(SEED_LMVAR, name_hash(n)),
                LEVEL_HAS_MVAR,
            ),
        };
        LevelNode {
            kind,
            flags,
            a,
            b,
            hash,
        }
    }
}

// ---------------------------------------------------------------------------------------
// Expressions
// ---------------------------------------------------------------------------------------

/// The kind of an expression node.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[repr(u8)]
pub enum ExprKind {
    /// Unused slot.
    Hole = 0,
    /// Bound variable (de Bruijn index).
    BVar,
    /// Free variable.
    FVar,
    /// Expression metavariable.
    MVar,
    /// `Sort u`
    Sort,
    /// Constant applied to universe levels.
    Const,
    /// Application.
    App,
    /// `fun x : t => b`
    Lam,
    /// `(x : t) → b`
    Pi,
    /// `let x : t := v; b`
    Let,
    /// Natural number literal.
    NatLit,
    /// String literal.
    StrLit,
    /// Metadata annotation.
    MData,
    /// Structure projection.
    Proj,
}

impl ExprKind {
    /// A term with no subterm: a variable, a sort, a constant or a literal.
    #[inline]
    pub fn is_leaf(self) -> bool {
        matches!(
            self,
            ExprKind::BVar
                | ExprKind::FVar
                | ExprKind::MVar
                | ExprKind::Sort
                | ExprKind::Const
                | ExprKind::NatLit
                | ExprKind::StrLit
        )
    }
}

/// The expression has a free variable.
pub const HAS_FVAR: u8 = 1;
/// The expression has an expression metavariable.
pub const HAS_EXPR_MVAR: u8 = 2;
/// The expression has a universe metavariable.
pub const HAS_LEVEL_MVAR: u8 = 4;
/// The expression has a universe parameter.
pub const HAS_LEVEL_PARAM: u8 = 8;

const BITS_BIG_NAT: u8 = 1 << 3;
const BITS_NONDEP: u8 = 1 << 2;

/// An expression node (24 bytes).
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct ExprNode {
    pub(crate) kind: ExprKind,
    /// Binder info (2 low bits), `let` nondep flag, big-nat flag.
    pub(crate) bits: u8,
    /// The loose bound variable range, saturated: [`LBR_MANY`] stands for every range from
    /// 65535 up ([`ExprNode::loose_bvar_range`] reads it as `u32::MAX`).
    pub(crate) lbr: u16,
    pub(crate) a: u32,
    pub(crate) b: u32,
    pub(crate) c: u32,
    /// A `let`'s body; for every other kind, the loose bound variables the term reads
    /// (bit `i`: variable `i` occurs): 0 for a closed term, and otherwise kept when its
    /// range is at most [`SUPPORT_MAX_RANGE`] and no open `let` or term of a larger range
    /// is inside, [`SUPPORT_NONE`] if not ([`ExprNode::support_mask`]). Derived from the
    /// children, like the range and the flags.
    pub(crate) d: u32,
    /// The structural hash (the low [`HASH_BITS`] bits; [`ExprNode::hash`] spreads them to
    /// 64) and the `HAS_*` flags (the 4 high bits).
    pub(crate) hf: u32,
}

/// The saturated loose bound variable range of an [`ExprNode`].
pub(crate) const LBR_MANY: u16 = u16::MAX;

/// The largest loose bound variable range whose support an [`ExprNode`] keeps.
pub const SUPPORT_MAX_RANGE: u32 = 31;

/// An [`ExprNode`]'s `d` when it keeps no support (range above [`SUPPORT_MAX_RANGE`], or a
/// `let` inside): no support of a range up to 31 has bit 31 set.
pub(crate) const SUPPORT_NONE: u32 = u32::MAX;

/// The support of a child, for its parent: empty for a closed term, none for an open
/// `let` (its `d` is its body).
#[inline(always)]
fn support_of(n: &ExprNode) -> u32 {
    if n.lbr == 0 {
        0
    } else if n.kind == ExprKind::Let {
        SUPPORT_NONE
    } else {
        n.d
    }
}

/// The union of two supports (none if either is none: [`SUPPORT_NONE`] has every bit set, so
/// the union of bits gives it).
#[inline(always)]
fn support_or(x: u32, y: u32) -> u32 {
    x | y
}

/// The support of a binder's body seen from outside the binder.
#[inline(always)]
fn support_under(x: u32) -> u32 {
    if x == SUPPORT_NONE { x } else { x >> 1 }
}

/// The bits of an [`ExprNode`]'s `hf` that hold its hash.
const HASH_BITS: u32 = 28;

/// The range kept for a loose bound variable range.
#[inline(always)]
fn lbr_of(k: u32) -> u16 {
    k.min(u32::from(LBR_MANY)) as u16
}

/// The range of a binder's body seen from outside the binder (a saturated range stays
/// saturated).
#[inline(always)]
fn lbr_under(k: u16) -> u16 {
    if k == LBR_MANY {
        k
    } else {
        k.saturating_sub(1)
    }
}

/// The hash bits and flags of a node: [`HASH_BITS`] bits of the 64-bit structural hash
/// `h`, then `flags`.
#[inline(always)]
fn pack_hf(h: u64, flags: u8) -> u32 {
    let h32 = (h ^ (h >> 32)) as u32;
    (h32 & ((1 << HASH_BITS) - 1)) | (u32::from(flags) << HASH_BITS)
}

impl ExprNode {
    /// An unused slot.
    pub(crate) const HOLE: ExprNode = ExprNode {
        kind: ExprKind::Hole,
        bits: 0,
        lbr: 0,
        a: 0,
        b: 0,
        c: 0,
        d: 0,
        hf: 0,
    };
}

impl Default for ExprNode {
    fn default() -> Self {
        ExprNode::HOLE
    }
}

/// A decoded expression node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExprView {
    /// `#i`
    BVar(u32),
    /// A free variable.
    FVar(FVarId),
    /// A metavariable (`MVarId` name).
    MVar(NameId),
    /// `Sort u`
    Sort(LevelId),
    /// `c.{us}`
    Const(NameId, LevelsId),
    /// `f a`
    App(ExprId, ExprId),
    /// `fun (name : ty) => body`
    Lam(NameId, ExprId, ExprId, BinderInfo),
    /// `(name : ty) → body`
    Pi(NameId, ExprId, ExprId, BinderInfo),
    /// `let name : ty := val; body` (the flag is `nonDep`)
    Let(NameId, ExprId, ExprId, ExprId, bool),
    /// A natural number literal below 2^64.
    NatSmall(u64),
    /// A natural number literal of at least 2^64.
    NatBig(NatId),
    /// A string literal.
    Str(StrId),
    /// `mdata m e`
    MData(MDataId, ExprId),
    /// `e.idx` for the structure `name` (`Expr.proj name idx e`).
    Proj(NameId, u32, ExprId),
}

/// An expression node's hot fields (spec 014 DEC-20): what the kernel and the elaborator's
/// engines read as they walk terms. A binder's name and info, a `let`'s name, body and
/// `nonDep` flag, and a projection's structure are left out: [`crate::Terms::expr_view`]
/// gives them, as do [`crate::Terms::binder_name`], [`crate::Terms::binder_info`],
/// [`crate::Terms::let_body`] and [`crate::Terms::proj_struct`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    /// `#i`
    BVar(u32),
    /// A free variable.
    FVar(FVarId),
    /// A metavariable (`MVarId` name).
    MVar(NameId),
    /// `Sort u`
    Sort(LevelId),
    /// `c.{us}`
    Const(NameId, LevelsId),
    /// `f a`
    App(ExprId, ExprId),
    /// `fun (_ : ty) => body`
    Lam(ExprId, ExprId),
    /// `(_ : ty) → body`
    Pi(ExprId, ExprId),
    /// `let _ : ty := val; _`
    Let(ExprId, ExprId),
    /// A natural number literal below 2^64.
    NatSmall(u64),
    /// A natural number literal of at least 2^64.
    NatBig(NatId),
    /// A string literal.
    Str(StrId),
    /// `mdata m e`
    MData(MDataId, ExprId),
    /// `e.idx` (`Expr.proj _ idx e`).
    Proj(u32, ExprId),
}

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

/// What building an expression node needs to know about the objects it refers to: the store
/// it is interned into, or a pack's unpack, which computes every derived field from the
/// structural ones children first (spec 017 DEC-9).
pub trait NodeEnv {
    /// The node of an expression already built (by value: an unpack reads it back from the rows
    /// it wrote rather than keep the nodes twice).
    fn e(&self, e: ExprId) -> ExprNode;
    /// What a parent's hash takes for its child `e` (node `n`, [`crate::Terms::expr_key`]).
    #[inline(always)]
    fn child_hash(&self, e: ExprId, n: &ExprNode) -> u64 {
        let _ = e;
        n.hash()
    }
    /// Lean's `Name.hash` of a name.
    fn name_hash(&self, n: NameId) -> u64;
    /// A level's hash and flags.
    fn level_info(&self, l: LevelId) -> (u64, u8);
    /// A level list's hash and flags ([`crate::levels_hash_flags_with`]).
    fn levels_info(&self, ls: LevelsId) -> (u64, u8);
    /// A string's hash ([`crate::hash::lean_string_hash`]).
    fn str_hash(&self, s: StrId) -> u64;
    /// A big natural's hash ([`crate::big_nat_hash`]).
    fn nat_hash(&self, n: NatId) -> u64;
    /// A metadata map's hash ([`crate::kvmap_hash`]).
    fn mdata_hash(&self, m: MDataId) -> u64;
}

#[inline(always)]
fn level_flags_to_expr(f: u8) -> u8 {
    let mut r = 0;
    if f & LEVEL_HAS_PARAM != 0 {
        r |= HAS_LEVEL_PARAM;
    }
    if f & LEVEL_HAS_MVAR != 0 {
        r |= HAS_LEVEL_MVAR;
    }
    r
}

/// The hash of a small natural number literal, shared with big literals through
/// [`nat_limbs_hash`] so that the value alone decides the hash.
#[inline]
pub(crate) fn nat_small_hash(v: u64) -> u64 {
    nat_limbs_hash(std::iter::once(v))
}

/// Hash of a natural number given by its little-endian 64-bit limbs (no trailing zeros).
pub(crate) fn nat_limbs_hash(limbs: impl IntoIterator<Item = u64>) -> u64 {
    hash::list_hash(0x4e41_5400, limbs)
}

impl ExprNode {
    /// The kind of the node.
    #[inline(always)]
    pub fn kind(&self) -> ExprKind {
        self.kind
    }

    /// The structural hash: the 32 bits the node keeps, spread over 64 (hash tables take
    /// their buckets from the low bits and their tags from the high ones).
    #[inline(always)]
    pub fn hash(&self) -> u64 {
        u64::from(self.hash_bits()).wrapping_mul(0x9e37_79b9_7f4a_7c15)
    }

    /// The hash bits the node keeps (what [`ExprNode::hash`] spreads).
    #[inline(always)]
    pub(crate) fn hash_bits(&self) -> u32 {
        self.hf & ((1 << HASH_BITS) - 1)
    }

    /// One more than the largest loose bound variable index (0 if closed); `u32::MAX` for
    /// any range from 65535 up (an upper bound: such a term may have loose variables at
    /// every index).
    #[inline(always)]
    pub fn loose_bvar_range(&self) -> u32 {
        if self.lbr == LBR_MANY {
            u32::MAX
        } else {
            u32::from(self.lbr)
        }
    }

    /// The loose bound variables the term reads (bit `i`: variable `i` occurs), when the
    /// node keeps them: 0 for a closed term (but a `let`), and for an open one of range at
    /// most [`SUPPORT_MAX_RANGE`] with no open `let` or term of a larger range inside;
    /// `None` otherwise (spec 014 FR10).
    #[inline(always)]
    pub fn support_mask(&self) -> Option<u32> {
        (self.kind != ExprKind::Let && self.d != SUPPORT_NONE).then_some(self.d)
    }

    /// The `HAS_*` flags.
    #[inline(always)]
    pub fn flags(&self) -> u8 {
        (self.hf >> HASH_BITS) as u8
    }

    /// Whether the expression has a free variable.
    #[inline(always)]
    pub fn has_fvar(&self) -> bool {
        self.flags() & HAS_FVAR != 0
    }

    /// Whether the expression has an expression metavariable.
    #[inline(always)]
    pub fn has_expr_mvar(&self) -> bool {
        self.flags() & HAS_EXPR_MVAR != 0
    }

    /// Whether the expression has a universe metavariable.
    #[inline(always)]
    pub fn has_level_mvar(&self) -> bool {
        self.flags() & HAS_LEVEL_MVAR != 0
    }

    /// Whether the expression has any metavariable.
    #[inline(always)]
    pub fn has_mvar(&self) -> bool {
        self.flags() & (HAS_EXPR_MVAR | HAS_LEVEL_MVAR) != 0
    }

    /// Whether the expression has a universe parameter.
    #[inline(always)]
    pub fn has_level_param(&self) -> bool {
        self.flags() & HAS_LEVEL_PARAM != 0
    }

    /// The binder info of a `Lam` or `Pi` node.
    #[inline(always)]
    pub fn binder_info(&self) -> BinderInfo {
        BinderInfo::from_bits(self.bits)
    }

    /// First field: the function of an `App`, the binder name of a binder, ...
    #[inline(always)]
    pub fn raw_a(&self) -> u32 {
        self.a
    }

    /// Second field.
    #[inline(always)]
    pub fn raw_b(&self) -> u32 {
        self.b
    }

    /// Third field.
    #[inline(always)]
    pub fn raw_c(&self) -> u32 {
        self.c
    }

    /// Fourth field.
    #[inline(always)]
    pub fn raw_d(&self) -> u32 {
        self.d
    }

    /// For an `App`: the function.
    #[inline(always)]
    pub fn app_fn(&self) -> ExprId {
        debug_assert_eq!(self.kind, ExprKind::App);
        ExprId(self.a)
    }

    /// For an `App`: the argument.
    #[inline(always)]
    pub fn app_arg(&self) -> ExprId {
        debug_assert_eq!(self.kind, ExprKind::App);
        ExprId(self.b)
    }

    /// For a `Lam`, `Pi` or `Let`: the binder name.
    #[inline(always)]
    pub fn binder_name(&self) -> NameId {
        NameId(self.a)
    }

    /// For a `Lam`, `Pi` or `Let`: the binder type.
    #[inline(always)]
    pub fn binder_type(&self) -> ExprId {
        ExprId(self.b)
    }

    /// For a `Lam` or `Pi`: the body. For a `Let`: the value.
    #[inline(always)]
    pub fn binder_body(&self) -> ExprId {
        ExprId(self.c)
    }

    /// For a `Let`: the value.
    #[inline(always)]
    pub fn let_value(&self) -> ExprId {
        ExprId(self.c)
    }

    /// For a `Let`: the body.
    #[inline(always)]
    pub fn let_body(&self) -> ExprId {
        ExprId(self.d)
    }

    /// The node's hot fields.
    #[inline(always)]
    pub fn shape(&self) -> Shape {
        match self.kind {
            ExprKind::BVar => Shape::BVar(self.a),
            ExprKind::FVar => Shape::FVar(FVarId(self.a)),
            ExprKind::MVar => Shape::MVar(NameId(self.a)),
            ExprKind::Sort => Shape::Sort(LevelId(self.a)),
            ExprKind::Const => Shape::Const(NameId(self.a), LevelsId(self.b)),
            ExprKind::App => Shape::App(ExprId(self.a), ExprId(self.b)),
            ExprKind::Lam => Shape::Lam(ExprId(self.b), ExprId(self.c)),
            ExprKind::Pi => Shape::Pi(ExprId(self.b), ExprId(self.c)),
            ExprKind::Let => Shape::Let(ExprId(self.b), ExprId(self.c)),
            ExprKind::NatLit => {
                if self.bits & BITS_BIG_NAT != 0 {
                    Shape::NatBig(NatId(self.a))
                } else {
                    Shape::NatSmall(u64::from(self.a) | (u64::from(self.b) << 32))
                }
            }
            ExprKind::StrLit => Shape::Str(StrId(self.a)),
            ExprKind::MData => Shape::MData(MDataId(self.a), ExprId(self.b)),
            ExprKind::Proj => Shape::Proj(self.b, ExprId(self.c)),
            ExprKind::Hole => panic!("read of an unused expression slot"),
        }
    }

    /// For a `Proj`: the structure.
    #[inline(always)]
    pub fn proj_struct(&self) -> NameId {
        NameId(self.a)
    }

    /// For a `Let`: its `nonDep` flag.
    #[inline(always)]
    pub fn let_nondep(&self) -> bool {
        self.bits & BITS_NONDEP != 0
    }

    /// Decodes the node, its cold fields included ([`crate::Terms::expr_view`]).
    #[inline]
    pub fn view(&self) -> ExprView {
        match self.kind {
            ExprKind::BVar => ExprView::BVar(self.a),
            ExprKind::FVar => ExprView::FVar(FVarId(self.a)),
            ExprKind::MVar => ExprView::MVar(NameId(self.a)),
            ExprKind::Sort => ExprView::Sort(LevelId(self.a)),
            ExprKind::Const => ExprView::Const(NameId(self.a), LevelsId(self.b)),
            ExprKind::App => ExprView::App(ExprId(self.a), ExprId(self.b)),
            ExprKind::Lam => ExprView::Lam(
                NameId(self.a),
                ExprId(self.b),
                ExprId(self.c),
                BinderInfo::from_bits(self.bits),
            ),
            ExprKind::Pi => ExprView::Pi(
                NameId(self.a),
                ExprId(self.b),
                ExprId(self.c),
                BinderInfo::from_bits(self.bits),
            ),
            ExprKind::Let => ExprView::Let(
                NameId(self.a),
                ExprId(self.b),
                ExprId(self.c),
                ExprId(self.d),
                self.bits & BITS_NONDEP != 0,
            ),
            ExprKind::NatLit => {
                if self.bits & BITS_BIG_NAT != 0 {
                    ExprView::NatBig(NatId(self.a))
                } else {
                    ExprView::NatSmall(u64::from(self.a) | (u64::from(self.b) << 32))
                }
            }
            ExprKind::StrLit => ExprView::Str(StrId(self.a)),
            ExprKind::MData => ExprView::MData(MDataId(self.a), ExprId(self.b)),
            ExprKind::Proj => ExprView::Proj(NameId(self.a), self.b, ExprId(self.c)),
            ExprKind::Hole => panic!("read of an unused expression slot"),
        }
    }

    /// Whether this is an unused slot (ids are reserved in blocks, so a store may have some).
    pub fn is_hole(&self) -> bool {
        self.kind == ExprKind::Hole
    }

    /// Structural identity of the fields (children compared by id).
    #[inline(always)]
    pub(crate) fn same(&self, o: &ExprNode) -> bool {
        self.kind == o.kind
            && self.bits == o.bits
            && self.a == o.a
            && self.b == o.b
            && self.c == o.c
            && self.d == o.d
    }

    /// Whether every child id of this node is a base (non-local) id, so that the node
    /// may already exist in a base store.
    pub(crate) fn children_are_base(&self) -> bool {
        let base = |x: u32| x & LOCAL_BIT == 0;
        match self.kind {
            ExprKind::BVar | ExprKind::FVar => true,
            ExprKind::MVar | ExprKind::Sort => base(self.a),
            ExprKind::Const | ExprKind::App | ExprKind::MData => base(self.a) && base(self.b),
            ExprKind::Lam | ExprKind::Pi | ExprKind::Proj => {
                base(self.a) && base(self.b) && base(self.c)
            }
            ExprKind::Let => base(self.a) && base(self.b) && base(self.c) && base(self.d),
            ExprKind::NatLit => self.bits & BITS_BIG_NAT == 0 || base(self.a),
            ExprKind::StrLit => base(self.a),
            ExprKind::Hole => true,
        }
    }

    /// Builds a node (fields and cached data) from its view.
    pub fn build(v: ExprView, env: &impl NodeEnv) -> ExprNode {
        let mut n = ExprNode::default();
        let mut flags: u8 = 0;
        // The support kept in `d` (every kind but `let`).
        let mut sup: u32 = 0;
        let hh: u64;
        match v {
            ExprView::BVar(i) => {
                n.kind = ExprKind::BVar;
                n.a = i;
                n.lbr = lbr_of(i.saturating_add(1));
                sup = if i < SUPPORT_MAX_RANGE {
                    1 << i
                } else {
                    SUPPORT_NONE
                };
                hh = hash::hash1(SEED_BVAR, u64::from(i));
            }
            ExprView::FVar(f) => {
                n.kind = ExprKind::FVar;
                n.a = f.0;
                flags = HAS_FVAR;
                hh = hash::hash1(SEED_FVAR, u64::from(f.0));
            }
            ExprView::MVar(m) => {
                n.kind = ExprKind::MVar;
                n.a = m.0;
                flags = HAS_EXPR_MVAR;
                hh = hash::hash1(SEED_MVAR, env.name_hash(m));
            }
            ExprView::Sort(l) => {
                let (h, f) = env.level_info(l);
                n.kind = ExprKind::Sort;
                n.a = l.0;
                flags = level_flags_to_expr(f);
                hh = hash::hash1(SEED_SORT, h);
            }
            ExprView::Const(c, ls) => {
                let (h, f) = env.levels_info(ls);
                n.kind = ExprKind::Const;
                n.a = c.0;
                n.b = ls.0;
                flags = level_flags_to_expr(f);
                hh = hash::hash2(SEED_CONST, env.name_hash(c), h);
            }
            ExprView::App(f, a) => return Self::build_app::<true>(f, a, env),
            ExprView::Lam(x, t, b, bi) | ExprView::Pi(x, t, b, bi) => {
                let (nt, nb) = (&env.e(t), &env.e(b));
                let lam = matches!(v, ExprView::Lam(..));
                n.kind = if lam { ExprKind::Lam } else { ExprKind::Pi };
                n.bits = bi as u8;
                n.a = x.0;
                n.b = t.0;
                n.c = b.0;
                flags = nt.flags() | nb.flags();
                n.lbr = nt.lbr.max(lbr_under(nb.lbr));
                sup = support_or(support_of(nt), support_under(support_of(nb)));
                // Like Lean's `Expr.hash`, the hash ignores binder names and binder
                // infos, so alpha-equivalent terms hash alike (identity still compares
                // them).
                hh = hash::hash2(
                    if lam { SEED_LAM } else { SEED_PI },
                    env.child_hash(t, nt),
                    env.child_hash(b, nb),
                );
            }
            ExprView::Let(x, t, val, b, nondep) => {
                let (nt, nv, nb) = (&env.e(t), &env.e(val), &env.e(b));
                n.kind = ExprKind::Let;
                n.bits = if nondep { BITS_NONDEP } else { 0 };
                n.a = x.0;
                n.b = t.0;
                n.c = val.0;
                n.d = b.0;
                flags = nt.flags() | nv.flags() | nb.flags();
                n.lbr = nt.lbr.max(nv.lbr).max(lbr_under(nb.lbr));
                hh = hash::hash4(
                    SEED_LET,
                    env.child_hash(t, nt),
                    env.child_hash(val, nv),
                    env.child_hash(b, nb),
                    u64::from(nondep),
                );
            }
            ExprView::NatSmall(v) => {
                n.kind = ExprKind::NatLit;
                n.a = v as u32;
                n.b = (v >> 32) as u32;
                hh = hash::hash1(SEED_NAT, nat_small_hash(v));
            }
            ExprView::NatBig(id) => {
                n.kind = ExprKind::NatLit;
                n.bits = BITS_BIG_NAT;
                n.a = id.0;
                hh = hash::hash1(SEED_NAT, env.nat_hash(id));
            }
            ExprView::Str(s) => {
                n.kind = ExprKind::StrLit;
                n.a = s.0;
                hh = hash::hash1(SEED_STR, env.str_hash(s));
            }
            ExprView::MData(m, e) => {
                let ne = &env.e(e);
                n.kind = ExprKind::MData;
                n.a = m.0;
                n.b = e.0;
                flags = ne.flags();
                n.lbr = ne.lbr;
                sup = support_of(ne);
                hh = hash::hash2(SEED_MDATA, env.mdata_hash(m), env.child_hash(e, ne));
            }
            ExprView::Proj(s, i, e) => {
                let ne = &env.e(e);
                n.kind = ExprKind::Proj;
                n.a = s.0;
                n.b = i;
                n.c = e.0;
                flags = ne.flags();
                n.lbr = ne.lbr;
                sup = support_of(ne);
                hh = hash::hash3(
                    SEED_PROJ,
                    env.name_hash(s),
                    u64::from(i),
                    env.child_hash(e, ne),
                );
            }
        }
        n.finish(hh, flags, sup);
        n
    }

    /// [`ExprNode::build`] of a binder (a `Lam` or a `Pi`, one node in eight) from its raw node,
    /// without a view in between.
    #[inline(always)]
    pub(crate) fn build_binder<const HASH: bool>(raw: &ExprNode, env: &impl NodeEnv) -> ExprNode {
        debug_assert!(matches!(raw.kind, ExprKind::Lam | ExprKind::Pi));
        let (nt, nb) = (&env.e(ExprId(raw.b)), &env.e(ExprId(raw.c)));
        let mut n = ExprNode {
            kind: raw.kind,
            bits: raw.binder_info() as u8,
            a: raw.a,
            b: raw.b,
            c: raw.c,
            lbr: nt.lbr.max(lbr_under(nb.lbr)),
            ..ExprNode::default()
        };
        let flags = nt.flags() | nb.flags();
        let sup = support_or(support_of(nt), support_under(support_of(nb)));
        // As in `build`: the hash ignores binder names and binder infos.
        let hh = if HASH {
            let seed = if raw.kind == ExprKind::Lam {
                SEED_LAM
            } else {
                SEED_PI
            };
            hash::hash2(
                seed,
                env.child_hash(ExprId(raw.b), nt),
                env.child_hash(ExprId(raw.c), nb),
            )
        } else {
            0
        };
        n.finish(hh, flags, sup);
        n
    }

    /// [`ExprNode::build`] of an application (nine nodes in ten), without a view in between.
    #[inline(always)]
    pub(crate) fn build_app<const HASH: bool>(
        f: ExprId,
        a: ExprId,
        env: &impl NodeEnv,
    ) -> ExprNode {
        let (nf, na) = (&env.e(f), &env.e(a));
        let mut n = ExprNode {
            kind: ExprKind::App,
            a: f.0,
            b: a.0,
            lbr: nf.lbr.max(na.lbr),
            ..ExprNode::default()
        };
        let flags = nf.flags() | na.flags();
        let sup = support_or(support_of(nf), support_of(na));
        let hh = if HASH {
            hash::hash2(SEED_APP, env.child_hash(f, nf), env.child_hash(a, na))
        } else {
            0
        };
        n.finish(hh, flags, sup);
        n
    }

    /// Sets the cached hash and flags, and the support kept in `d` (every kind but `let`).
    #[inline(always)]
    fn finish(&mut self, hh: u64, flags: u8, sup: u32) {
        self.hf = pack_hf(hh, flags);
        if self.kind != ExprKind::Let {
            self.d = if self.lbr == 0 {
                0
            } else if u32::from(self.lbr) <= SUPPORT_MAX_RANGE {
                sup
            } else {
                SUPPORT_NONE
            };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn node_sizes() {
        assert_eq!(std::mem::size_of::<ExprNode>(), 24);
        assert_eq!(std::mem::size_of::<LevelNode>(), 24);
        assert_eq!(std::mem::size_of::<NameNode>(), 24);
    }
}

// ---------------------------------------------------------------------------------------
// Rows (spec 017 DEC-9): a node as its 24 little-endian bytes, the layout a slean pack stores
// and the arena maps. `from_le_bytes` refuses an unknown kind; every other field is checked by
// whoever follows its ids.
// ---------------------------------------------------------------------------------------

fn put32(b: &mut [u8; 24], o: usize, v: u32) {
    b[o..o + 4].copy_from_slice(&v.to_le_bytes());
}
fn put64(b: &mut [u8; 24], o: usize, v: u64) {
    b[o..o + 8].copy_from_slice(&v.to_le_bytes());
}
fn get32(b: &[u8; 24], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}
fn get64(b: &[u8; 24], o: usize) -> u64 {
    let mut w = [0u8; 8];
    w.copy_from_slice(&b[o..o + 8]);
    u64::from_le_bytes(w)
}

impl NameNode {
    /// `{kind u8, 0 [3], prefix u32, payload u64, hash u64}`.
    pub fn to_le_bytes(&self) -> [u8; 24] {
        let mut b = [0u8; 24];
        b[0] = self.kind;
        put32(&mut b, 4, self.prefix);
        put64(&mut b, 8, self.payload);
        put64(&mut b, 16, self.hash);
        b
    }

    /// The node [`NameNode::to_le_bytes`] wrote; `None` for a kind other than `anonymous`,
    /// `str` or `num`.
    pub fn from_le_bytes(b: &[u8; 24]) -> Option<NameNode> {
        matches!(b[0], NAME_ANON | NAME_STR | NAME_NUM).then(|| NameNode {
            kind: b[0],
            prefix: get32(b, 4),
            payload: get64(b, 8),
            hash: get64(b, 16),
        })
    }
}

impl LevelNode {
    /// `{kind u8, flags u8, 0 [2], a u32, b u32, 0 [4], hash u64}`.
    pub fn to_le_bytes(&self) -> [u8; 24] {
        let mut b = [0u8; 24];
        b[0] = self.kind as u8;
        b[1] = self.flags;
        put32(&mut b, 4, self.a);
        put32(&mut b, 8, self.b);
        put64(&mut b, 16, self.hash);
        b
    }

    /// The node [`LevelNode::to_le_bytes`] wrote; `None` for an unknown kind or a hole.
    pub fn from_le_bytes(b: &[u8; 24]) -> Option<LevelNode> {
        let kind = match b[0] {
            1 => LevelKind::Zero,
            2 => LevelKind::Succ,
            3 => LevelKind::Max,
            4 => LevelKind::IMax,
            5 => LevelKind::Param,
            6 => LevelKind::MVar,
            _ => return None,
        };
        Some(LevelNode {
            kind,
            flags: b[1],
            a: get32(b, 4),
            b: get32(b, 8),
            hash: get64(b, 16),
        })
    }
}

impl ExprNode {
    /// `{kind u8, bits u8, lbr u16, a u32, b u32, c u32, d u32, hf u32}`.
    pub fn to_le_bytes(&self) -> [u8; 24] {
        let mut b = [0u8; 24];
        b[0] = self.kind as u8;
        b[1] = self.bits;
        b[2..4].copy_from_slice(&self.lbr.to_le_bytes());
        put32(&mut b, 4, self.a);
        put32(&mut b, 8, self.b);
        put32(&mut b, 12, self.c);
        put32(&mut b, 16, self.d);
        put32(&mut b, 20, self.hf);
        b
    }

    /// The node [`ExprNode::to_le_bytes`] wrote; `None` for an unknown kind or a hole.
    pub fn from_le_bytes(b: &[u8; 24]) -> Option<ExprNode> {
        let kind = match b[0] {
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
            _ => return None,
        };
        Some(ExprNode {
            kind,
            bits: b[1],
            lbr: u16::from_le_bytes([b[2], b[3]]),
            a: get32(b, 4),
            b: get32(b, 8),
            c: get32(b, 12),
            d: get32(b, 16),
            hf: get32(b, 20),
        })
    }
}

/// [`crate::Terms::expr_key`] of a compound term whose structural hash a bulk load skipped: its id,
/// spread over 64 bits as [`ExprNode::hash`] spreads a hash.
#[inline(always)]
pub(crate) fn id_key(e: ExprId) -> u64 {
    u64::from(e.0).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}
