//! Node layouts and views.
//!
//! Nodes are plain-old-data records stored in arrays and addressed by id. Each node
//! caches its structural hash (an expression node in its cold half, [`ExprCold`]); expression
//! nodes also cache their loose bound variable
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
    pub(crate) fn build(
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
/// The `HAS_*` flags' place in an [`ExprNode`]'s `bits`.
const FLAGS_SHIFT: u32 = 4;

/// An expression node's fields that checking reads (16 bytes, four to a 64-byte cache line):
/// the kind, the binder info and flags, the loose bound variable range and three fields. The
/// rest of the node, its structural hash and a binder's name, is an [`ExprCold`] in an array
/// of its own at the same index (spec 014 DEC-14).
///
/// The fields by kind (`x`, `y`, `z`; [`ExprCold`]'s `w`):
/// - `BVar`: the index, -, the support; `FVar`: the id; `MVar`: the name; `Sort`: the level;
///   `Const`: the name, the levels.
/// - `App`: the function, the argument, the support.
/// - `Lam`, `Pi`: the binder type, the body, the support; `w` the binder name.
/// - `Let`: the type, the value, the body; `w` the name.
/// - `NatLit`: the value's low and high words, or a [`NatId`] (`bits` big-nat flag); `StrLit`:
///   the [`StrId`].
/// - `MData`: the [`MDataId`], the expression, the support.
/// - `Proj`: the index, the expression, the support; `w` the structure's name.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct ExprNode {
    pub(crate) kind: ExprKind,
    /// Binder info (2 low bits), `let` nondep flag, big-nat flag, then the `HAS_*` flags (4
    /// high bits).
    pub(crate) bits: u8,
    /// The loose bound variable range, saturated: [`LBR_MANY`] stands for every range from
    /// 65535 up ([`ExprNode::loose_bvar_range`] reads it as `u32::MAX`).
    pub(crate) lbr: u16,
    pub(crate) x: u32,
    pub(crate) y: u32,
    /// A `let`'s body; for every other kind, the loose bound variables the term reads
    /// (bit `i`: variable `i` occurs): 0 for a closed term, and otherwise kept when its
    /// range is at most [`SUPPORT_MAX_RANGE`] and no open `let` or term of a larger range
    /// is inside, [`SUPPORT_NONE`] if not ([`ExprNode::support_mask`]). Derived from the
    /// children, like the range and the flags.
    pub(crate) z: u32,
}

/// The rest of an expression node (8 bytes): what checking seldom reads.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct ExprCold {
    /// The structural hash's 32 bits ([`ExprCold::hash`] spreads them to 64).
    pub(crate) hash: u32,
    /// A binder's or `let`'s name, a projection's structure name; 0 for the other kinds.
    pub(crate) w: u32,
}

impl ExprCold {
    /// The structural hash: the 32 bits kept, spread over 64 (hash tables take their buckets
    /// from the low bits and their tags from the high ones). It ignores binder names and binder
    /// infos, so alpha-equivalent terms hash alike.
    #[inline(always)]
    pub fn hash(&self) -> u64 {
        u64::from(self.hash).wrapping_mul(0x9e37_79b9_7f4a_7c15)
    }
}

/// The saturated loose bound variable range of an [`ExprNode`].
pub(crate) const LBR_MANY: u16 = u16::MAX;

/// The largest loose bound variable range whose support an [`ExprNode`] keeps.
pub const SUPPORT_MAX_RANGE: u32 = 31;

/// An [`ExprNode`]'s `z` when it keeps no support (range above [`SUPPORT_MAX_RANGE`], or a
/// `let` inside): no support of a range up to 31 has bit 31 set.
pub(crate) const SUPPORT_NONE: u32 = u32::MAX;

/// The support of a child, for its parent: empty for a closed term, none for an open
/// `let` (its `z` is its body).
#[inline(always)]
fn support_of(n: &ExprNode) -> u32 {
    if n.lbr == 0 {
        0
    } else if n.kind == ExprKind::Let {
        SUPPORT_NONE
    } else {
        n.z
    }
}

/// The union of two supports (none if either is none).
#[inline(always)]
fn support_or(x: u32, y: u32) -> u32 {
    if x == SUPPORT_NONE || y == SUPPORT_NONE {
        SUPPORT_NONE
    } else {
        x | y
    }
}

/// The support of a binder's body seen from outside the binder.
#[inline(always)]
fn support_under(x: u32) -> u32 {
    if x == SUPPORT_NONE { x } else { x >> 1 }
}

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

/// The 32 bits of a 64-bit structural hash an [`ExprCold`] keeps.
#[inline(always)]
fn fold_hash(h: u64) -> u32 {
    (h ^ (h >> 32)) as u32
}

impl ExprNode {
    /// An unused slot.
    pub(crate) const HOLE: ExprNode = ExprNode {
        kind: ExprKind::Hole,
        bits: 0,
        lbr: 0,
        x: 0,
        y: 0,
        z: 0,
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

/// An [`ExprNode`] decoded without its [`ExprCold`]: an [`ExprView`] less the names a binder,
/// a `let` and a projection keep there (read them with [`crate::Terms::expr_view`]).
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
    Lam(ExprId, ExprId, BinderInfo),
    /// `(_ : ty) → body`
    Pi(ExprId, ExprId, BinderInfo),
    /// `let _ : ty := val; body` (the flag is `nonDep`)
    Let(ExprId, ExprId, ExprId, bool),
    /// A natural number literal below 2^64.
    NatSmall(u64),
    /// A natural number literal of at least 2^64.
    NatBig(NatId),
    /// A string literal.
    Str(StrId),
    /// `mdata m e`
    MData(MDataId, ExprId),
    /// `e.idx` of some structure.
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

/// What building an expression node needs to know about the objects it refers to.
pub(crate) trait NodeEnv {
    fn e(&self, e: ExprId) -> &ExprNode;
    fn e_hash(&self, e: ExprId) -> u64;
    fn name_hash(&self, n: NameId) -> u64;
    fn level_info(&self, l: LevelId) -> (u64, u8);
    fn levels_info(&self, ls: LevelsId) -> (u64, u8);
    fn str_hash(&self, s: StrId) -> u64;
    fn nat_hash(&self, n: NatId) -> u64;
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
        (self.kind != ExprKind::Let && self.z != SUPPORT_NONE).then_some(self.z)
    }

    /// The `HAS_*` flags.
    #[inline(always)]
    pub fn flags(&self) -> u8 {
        self.bits >> FLAGS_SHIFT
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

    /// First field: the function of an `App`, the binder type of a binder, ...
    #[inline(always)]
    pub fn raw_x(&self) -> u32 {
        self.x
    }

    /// Second field.
    #[inline(always)]
    pub fn raw_y(&self) -> u32 {
        self.y
    }

    /// Third field.
    #[inline(always)]
    pub fn raw_z(&self) -> u32 {
        self.z
    }

    /// For an `App`: the function.
    #[inline(always)]
    pub fn app_fn(&self) -> ExprId {
        debug_assert_eq!(self.kind, ExprKind::App);
        ExprId(self.x)
    }

    /// For an `App`: the argument.
    #[inline(always)]
    pub fn app_arg(&self) -> ExprId {
        debug_assert_eq!(self.kind, ExprKind::App);
        ExprId(self.y)
    }

    /// For a `Lam`, `Pi` or `Let`: the binder type.
    #[inline(always)]
    pub fn binder_type(&self) -> ExprId {
        ExprId(self.x)
    }

    /// For a `Lam` or `Pi`: the body. For a `Let`: the value.
    #[inline(always)]
    pub fn binder_body(&self) -> ExprId {
        ExprId(self.y)
    }

    /// For a `Let`: the value.
    #[inline(always)]
    pub fn let_value(&self) -> ExprId {
        ExprId(self.y)
    }

    /// For a `Let`: the body.
    #[inline(always)]
    pub fn let_body(&self) -> ExprId {
        ExprId(self.z)
    }

    /// Decodes the node without its cold half.
    #[inline]
    pub fn shape(&self) -> Shape {
        match self.kind {
            ExprKind::BVar => Shape::BVar(self.x),
            ExprKind::FVar => Shape::FVar(FVarId(self.x)),
            ExprKind::MVar => Shape::MVar(NameId(self.x)),
            ExprKind::Sort => Shape::Sort(LevelId(self.x)),
            ExprKind::Const => Shape::Const(NameId(self.x), LevelsId(self.y)),
            ExprKind::App => Shape::App(ExprId(self.x), ExprId(self.y)),
            ExprKind::Lam => Shape::Lam(
                ExprId(self.x),
                ExprId(self.y),
                BinderInfo::from_bits(self.bits),
            ),
            ExprKind::Pi => Shape::Pi(
                ExprId(self.x),
                ExprId(self.y),
                BinderInfo::from_bits(self.bits),
            ),
            ExprKind::Let => Shape::Let(
                ExprId(self.x),
                ExprId(self.y),
                ExprId(self.z),
                self.bits & BITS_NONDEP != 0,
            ),
            ExprKind::NatLit => {
                if self.bits & BITS_BIG_NAT != 0 {
                    Shape::NatBig(NatId(self.x))
                } else {
                    Shape::NatSmall(u64::from(self.x) | (u64::from(self.y) << 32))
                }
            }
            ExprKind::StrLit => Shape::Str(StrId(self.x)),
            ExprKind::MData => Shape::MData(MDataId(self.x), ExprId(self.y)),
            ExprKind::Proj => Shape::Proj(self.x, ExprId(self.y)),
            ExprKind::Hole => panic!("read of an unused expression slot"),
        }
    }

    /// Decodes the node, with `cold` its cold half.
    #[inline]
    pub fn view(&self, cold: &ExprCold) -> ExprView {
        match self.kind {
            ExprKind::Lam => ExprView::Lam(
                NameId(cold.w),
                ExprId(self.x),
                ExprId(self.y),
                BinderInfo::from_bits(self.bits),
            ),
            ExprKind::Pi => ExprView::Pi(
                NameId(cold.w),
                ExprId(self.x),
                ExprId(self.y),
                BinderInfo::from_bits(self.bits),
            ),
            ExprKind::Let => ExprView::Let(
                NameId(cold.w),
                ExprId(self.x),
                ExprId(self.y),
                ExprId(self.z),
                self.bits & BITS_NONDEP != 0,
            ),
            ExprKind::Proj => ExprView::Proj(NameId(cold.w), self.x, ExprId(self.y)),
            _ => match self.shape() {
                Shape::BVar(i) => ExprView::BVar(i),
                Shape::FVar(f) => ExprView::FVar(f),
                Shape::MVar(m) => ExprView::MVar(m),
                Shape::Sort(l) => ExprView::Sort(l),
                Shape::Const(c, ls) => ExprView::Const(c, ls),
                Shape::App(f, a) => ExprView::App(f, a),
                Shape::NatSmall(v) => ExprView::NatSmall(v),
                Shape::NatBig(n) => ExprView::NatBig(n),
                Shape::Str(s) => ExprView::Str(s),
                Shape::MData(m, e) => ExprView::MData(m, e),
                Shape::Lam(..) | Shape::Pi(..) | Shape::Let(..) | Shape::Proj(..) => {
                    unreachable!()
                }
            },
        }
    }

    /// Whether this is an unused slot (ids are reserved in blocks, so a store may have some).
    pub fn is_hole(&self) -> bool {
        self.kind == ExprKind::Hole
    }

    /// Structural identity of the fields (children compared by id), with `cold` and `o_cold`
    /// the two nodes' cold halves.
    #[inline(always)]
    pub(crate) fn same(&self, cold: &ExprCold, o: &ExprNode, o_cold: &ExprCold) -> bool {
        self.kind == o.kind
            && self.bits == o.bits
            && self.x == o.x
            && self.y == o.y
            && self.z == o.z
            && cold.w == o_cold.w
    }

    /// Whether every child id of this node (and of `cold`) is a base (non-local) id, so that
    /// the node may already exist in a base store.
    pub(crate) fn children_are_base(&self, cold: &ExprCold) -> bool {
        let base = |x: u32| x & LOCAL_BIT == 0;
        match self.kind {
            ExprKind::BVar | ExprKind::FVar => true,
            ExprKind::MVar | ExprKind::Sort => base(self.x),
            ExprKind::Const | ExprKind::App => base(self.x) && base(self.y),
            ExprKind::MData => base(self.x) && base(self.y),
            ExprKind::Lam | ExprKind::Pi => base(cold.w) && base(self.x) && base(self.y),
            ExprKind::Proj => base(cold.w) && base(self.y),
            ExprKind::Let => base(cold.w) && base(self.x) && base(self.y) && base(self.z),
            ExprKind::NatLit => self.bits & BITS_BIG_NAT == 0 || base(self.x),
            ExprKind::StrLit => base(self.x),
            ExprKind::Hole => true,
        }
    }

    /// Builds a node (fields and cached data) and its cold half from its view.
    pub(crate) fn build(v: ExprView, env: &impl NodeEnv) -> (ExprNode, ExprCold) {
        let mut n = ExprNode::default();
        let mut w = 0;
        let mut flags: u8 = 0;
        // The support kept in `z` (every kind but `let`).
        let mut sup: u32 = 0;
        let hh: u64;
        match v {
            ExprView::BVar(i) => {
                n.kind = ExprKind::BVar;
                n.x = i;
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
                n.x = f.0;
                flags = HAS_FVAR;
                hh = hash::hash1(SEED_FVAR, u64::from(f.0));
            }
            ExprView::MVar(m) => {
                n.kind = ExprKind::MVar;
                n.x = m.0;
                flags = HAS_EXPR_MVAR;
                hh = hash::hash1(SEED_MVAR, env.name_hash(m));
            }
            ExprView::Sort(l) => {
                let (h, f) = env.level_info(l);
                n.kind = ExprKind::Sort;
                n.x = l.0;
                flags = level_flags_to_expr(f);
                hh = hash::hash1(SEED_SORT, h);
            }
            ExprView::Const(c, ls) => {
                let (h, f) = env.levels_info(ls);
                n.kind = ExprKind::Const;
                n.x = c.0;
                n.y = ls.0;
                flags = level_flags_to_expr(f);
                hh = hash::hash2(SEED_CONST, env.name_hash(c), h);
            }
            ExprView::App(f, a) => return Self::build_app(f, a, env),
            ExprView::Lam(x, t, b, bi) | ExprView::Pi(x, t, b, bi) => {
                let (nt, nb) = (env.e(t), env.e(b));
                let lam = matches!(v, ExprView::Lam(..));
                n.kind = if lam { ExprKind::Lam } else { ExprKind::Pi };
                n.bits = bi as u8;
                n.x = t.0;
                n.y = b.0;
                w = x.0;
                flags = nt.flags() | nb.flags();
                n.lbr = nt.lbr.max(lbr_under(nb.lbr));
                sup = support_or(support_of(nt), support_under(support_of(nb)));
                // Like Lean's `Expr.hash`, the hash ignores binder names and binder
                // infos, so alpha-equivalent terms hash alike (identity still compares
                // them).
                hh = hash::hash2(
                    if lam { SEED_LAM } else { SEED_PI },
                    env.e_hash(t),
                    env.e_hash(b),
                );
            }
            ExprView::Let(x, t, val, b, nondep) => {
                let (nt, nv, nb) = (env.e(t), env.e(val), env.e(b));
                n.kind = ExprKind::Let;
                n.bits = if nondep { BITS_NONDEP } else { 0 };
                n.x = t.0;
                n.y = val.0;
                n.z = b.0;
                w = x.0;
                flags = nt.flags() | nv.flags() | nb.flags();
                n.lbr = nt.lbr.max(nv.lbr).max(lbr_under(nb.lbr));
                hh = hash::hash4(
                    SEED_LET,
                    env.e_hash(t),
                    env.e_hash(val),
                    env.e_hash(b),
                    u64::from(nondep),
                );
            }
            ExprView::NatSmall(v) => {
                n.kind = ExprKind::NatLit;
                n.x = v as u32;
                n.y = (v >> 32) as u32;
                hh = hash::hash1(SEED_NAT, nat_small_hash(v));
            }
            ExprView::NatBig(id) => {
                n.kind = ExprKind::NatLit;
                n.bits = BITS_BIG_NAT;
                n.x = id.0;
                hh = hash::hash1(SEED_NAT, env.nat_hash(id));
            }
            ExprView::Str(s) => {
                n.kind = ExprKind::StrLit;
                n.x = s.0;
                hh = hash::hash1(SEED_STR, env.str_hash(s));
            }
            ExprView::MData(m, e) => {
                let ne = env.e(e);
                n.kind = ExprKind::MData;
                n.x = m.0;
                n.y = e.0;
                flags = ne.flags();
                n.lbr = ne.lbr;
                sup = support_of(ne);
                hh = hash::hash2(SEED_MDATA, env.mdata_hash(m), env.e_hash(e));
            }
            ExprView::Proj(s, i, e) => {
                let ne = env.e(e);
                n.kind = ExprKind::Proj;
                n.x = i;
                n.y = e.0;
                w = s.0;
                flags = ne.flags();
                n.lbr = ne.lbr;
                sup = support_of(ne);
                hh = hash::hash3(SEED_PROJ, env.name_hash(s), u64::from(i), env.e_hash(e));
            }
        }
        n.finish(flags, sup);
        (
            n,
            ExprCold {
                hash: fold_hash(hh),
                w,
            },
        )
    }

    /// [`ExprNode::build`] of an application (nine nodes in ten), without a view in between.
    #[inline(always)]
    pub(crate) fn build_app(f: ExprId, a: ExprId, env: &impl NodeEnv) -> (ExprNode, ExprCold) {
        let (nf, na) = (env.e(f), env.e(a));
        let mut n = ExprNode {
            kind: ExprKind::App,
            x: f.0,
            y: a.0,
            lbr: nf.lbr.max(na.lbr),
            ..ExprNode::default()
        };
        let flags = nf.flags() | na.flags();
        let sup = support_or(support_of(nf), support_of(na));
        n.finish(flags, sup);
        let hh = hash::hash2(SEED_APP, env.e_hash(f), env.e_hash(a));
        (
            n,
            ExprCold {
                hash: fold_hash(hh),
                w: 0,
            },
        )
    }

    /// Sets the flags, and the support kept in `z` (every kind but `let`).
    #[inline(always)]
    fn finish(&mut self, flags: u8, sup: u32) {
        self.bits |= flags << FLAGS_SHIFT;
        if self.kind != ExprKind::Let {
            self.z = if self.lbr == 0 {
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
        assert_eq!(std::mem::size_of::<ExprNode>(), 16);
        assert_eq!(std::mem::size_of::<ExprCold>(), 8);
        assert_eq!(std::mem::size_of::<LevelNode>(), 24);
        assert_eq!(std::mem::size_of::<NameNode>(), 24);
    }
}
