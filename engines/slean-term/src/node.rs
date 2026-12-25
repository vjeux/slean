//! Node layouts and views.
//!
//! Nodes are plain-old-data records stored in arrays and addressed by id. Name and level
//! nodes cache their structural hash; expression nodes cache their loose bound variables and
//! flags, and keep their cold fields beside them (spec 014 DEC-20). Use the `*View` enums to
//! read a node and the `mk_*` methods of [`crate::TermsMut`] to create one.

use crate::hash::{self, lean_mix_hash};
use crate::ids::*;
use slean_base::names::{ANONYMOUS_HASH, BIG_NUMBER_HASH};
use slean_base::number::Natural;

// ---------------------------------------------------------------------------------------
// Names
// ---------------------------------------------------------------------------------------

pub(crate) const NAME_HOLE: u8 = 0;
pub(crate) const NAME_ANON: u8 = 1;
pub(crate) const NAME_STR: u8 = 2;
pub(crate) const NAME_NUM: u8 = 3;
pub(crate) const NAME_BIG: u8 = 4;
pub(crate) const NAME_OF: u8 = 5;

/// A name node: `anonymous`, `str prefix s` or `num prefix n`.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct NameNode {
    pub(crate) kind: u8,
    pub(crate) prefix: u32,
    /// The [`StrId`] of a string component, the number of a numeric one, or the [`StrId`] of the
    /// digits of one from 2^64 on ([`NameNumber`]).
    pub(crate) payload: u64,
    /// Lean's `Name.hash`.
    pub(crate) hash: u64,
}

/// A name's node.
pub type NameView = crate::form::NameView<NameId, StrId, NameNumber>;

/// The number of a numeric component of a name: any natural number, as in Lean (spec 014 FR78). Within one
/// store two of them are equal exactly when their numbers are; [`crate::Terms::name_number_cmp`] orders them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NameNumber {
    /// Below 2^64.
    Small(u64),
    /// From 2^64 on: its decimal digits. A string and no [`NatId`]: an overlay that drops its terms drops
    /// its big numbers with them, and keeps its names and strings ([`crate::Local::clear_terms`]).
    Big(StrId),
    /// No number, and in no name of Lean's: the name before it as this module of the import means it, whose constant of
    /// that name the file being checked hasn't got (spec 014 FR102). [`crate::TermsMut::mk_name_of`] alone makes one, and no
    /// file's row is one.
    Of(u32),
}

impl NameNumber {
    /// The number, if it's below 2^64.
    pub fn small(self) -> Option<u64> {
        match self {
            NameNumber::Small(n) => Some(n),
            NameNumber::Big(_) | NameNumber::Of(_) => None,
        }
    }

    /// The number in 64-bit limbs, the lowest first, the last one not zero; `digits` reads a string of the
    /// store it is of.
    pub fn limbs<'a>(self, digits: impl FnOnce(StrId) -> &'a str) -> Vec<u64> {
        match self {
            NameNumber::Small(0) => Vec::new(),
            NameNumber::Small(n) => vec![n],
            NameNumber::Big(s) => {
                let n = Natural::from_decimal(digits(s).as_bytes()).expect("a number in decimal");
                n.limbs().to_vec()
            }
            NameNumber::Of(_) => unreachable!("a module is no number"),
        }
    }
}

/// Whether `digits` are what a store has for the number of a name from 2^64 on ([`NameNumber::Big`]): its
/// decimal digits, and no zero in front. With any other text two names of a store would be one of Lean's.
pub fn is_big_name_number(digits: &str) -> bool {
    !digits.is_empty()
        && digits.bytes().all(|b| b.is_ascii_digit())
        && !digits.starts_with('0')
        && digits.parse::<u64>().is_err()
}

impl NameNode {
    pub(crate) const ANONYMOUS: NameNode = NameNode {
        kind: NAME_ANON,
        prefix: 0,
        payload: 0,
        hash: ANONYMOUS_HASH,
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
            NAME_NUM => NameView::Num(NameId(self.prefix), NameNumber::Small(self.payload)),
            NAME_BIG => {
                let digits = StrId(self.payload as u32);
                NameView::Num(NameId(self.prefix), NameNumber::Big(digits))
            }
            NAME_OF => NameView::Num(NameId(self.prefix), NameNumber::Of(self.payload as u32)),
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
    /// and what a pack's unpack writes, from the same structural fields. (It's `slean_base::names::hash`,
    /// of a text whose own hash is there.)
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
                hash: lean_mix_hash(prefix_hash(p), str_hash(s)),
            },
            NameView::Num(p, NameNumber::Small(n)) => NameNode {
                kind: NAME_NUM,
                prefix: p.0,
                payload: n,
                hash: lean_mix_hash(prefix_hash(p), n),
            },
            NameView::Num(p, NameNumber::Big(digits)) => NameNode {
                kind: NAME_BIG,
                prefix: p.0,
                payload: u64::from(digits.0),
                hash: lean_mix_hash(prefix_hash(p), BIG_NUMBER_HASH),
            },
            NameView::Num(p, NameNumber::Of(module)) => NameNode {
                kind: NAME_OF,
                prefix: p.0,
                payload: u64::from(module),
                hash: lean_mix_hash(u64::from(module), prefix_hash(p)),
            },
        }
    }

    /// The string the node holds, a component's or a number's digits.
    pub(crate) fn string(&self) -> Option<StrId> {
        matches!(self.kind, NAME_STR | NAME_BIG).then_some(StrId(self.payload as u32))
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

/// A level's node.
pub type LevelView = crate::form::LevelView<LevelId, NameId>;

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
/// The expression has a free variable of the checker's own (one without [`crate::FOREIGN_FVAR`]).
const HAS_OWN_FVAR: u8 = 1 << 5;

/// An expression node (16 bytes, spec 014 DEC-20): its kind, two fields, and what a walk of
/// terms reads of the loose bound variables and the `HAS_*` flags. A binder's name and info, a
/// `let`'s name and body, and a projection's structure are cold ([`Cold`]): the store keeps them
/// beside the node ([`crate::Terms::cold`]).
///
/// The fields by kind: `App` its function and argument; `Lam` and `Pi` their binder type and
/// body; `Let` its type and value; `Const` its name and levels; `BVar` its index; `Sort` its
/// level; `FVar`, `MVar` and `Str` their id; `MData` its map and term; `Proj` its index and term;
/// a natural number literal below 2^64 its value's two halves, a bigger one its id.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct ExprNode {
    pub(crate) kind: ExprKind,
    /// The `HAS_*` flags (low four bits), [`BITS_EXTRA`], and [`HAS_OWN_FVAR`].
    pub(crate) bits: u8,
    /// The loose bound variable range below 65535; [`LBR_LARGE`] for any other, which `sup` has then
    /// ([`ExprNode::loose_bvar_range`]).
    pub(crate) lbr: u16,
    pub(crate) a: u32,
    pub(crate) b: u32,
    /// The loose bound variables the term reads (bit `i`: variable `i` occurs): 0 for a closed
    /// term, kept for a range of at most [`SUPPORT_MAX_RANGE`] without an open `let` inside, and
    /// [`SUPPORT_NONE`] otherwise and for every `let` ([`ExprNode::support_mask`]). With
    /// [`LBR_LARGE`] the range, below [`LARGE_RANGE`].
    pub(crate) sup: u32,
}

/// An expression's cold fields (spec 014 DEC-20): a `Lam`'s or `Pi`'s binder name and binder
/// info, a `let`'s binder name and body, a `Proj`'s structure; nothing for other kinds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct Cold {
    pub(crate) x: u32,
    pub(crate) y: u32,
}

impl Cold {
    /// A binder's: its name and info.
    #[inline(always)]
    pub(crate) fn binder(name: NameId, bi: BinderInfo) -> Cold {
        Cold {
            x: name.0,
            y: bi as u32,
        }
    }

    /// A `let`'s: its name and body.
    #[inline(always)]
    pub(crate) fn let_(name: NameId, body: ExprId) -> Cold {
        Cold {
            x: name.0,
            y: body.0,
        }
    }

    /// A projection's: its structure.
    #[inline(always)]
    pub(crate) fn proj(s: NameId) -> Cold {
        Cold { x: s.0, y: 0 }
    }
}

/// [`ExprNode::bits`]: a natural number literal's value is a [`NatId`] (at least 2^64); a
/// `let`'s `nonDep` flag.
const BITS_EXTRA: u8 = 1 << 4;

/// [`ExprNode::lbr`] of a term whose loose bound variable range isn't below 65535: [`ExprNode::sup`] has it.
pub(crate) const LBR_LARGE: u16 = u16::MAX;

/// The bit that a range in [`ExprNode::sup`] has and no support, and the first range with no room beside it.
const LARGE_RANGE: u32 = 1 << 31;

/// The largest loose bound variable range whose support an [`ExprNode`] keeps.
pub const SUPPORT_MAX_RANGE: u32 = 31;

/// A support that is not kept (range above [`SUPPORT_MAX_RANGE`], or a `let` inside): its bits
/// are all set, so that the union of bits keeps it. With [`LBR_LARGE`], a range that has no room either.
pub(crate) const SUPPORT_NONE: u32 = u32::MAX;

/// The range of a binder's body seen from outside the binder (past the last that a node keeps, it stays that).
#[inline(always)]
fn lbr_under(k: u32) -> u32 {
    if k == u32::MAX {
        k
    } else {
        k.saturating_sub(1)
    }
}

/// The support of a binder's body seen from outside the binder.
#[inline(always)]
fn support_under(x: u32) -> u32 {
    if x == SUPPORT_NONE { x } else { x >> 1 }
}

impl Default for ExprNode {
    fn default() -> Self {
        ExprNode::HOLE
    }
}

impl ExprNode {
    /// An unused slot.
    pub(crate) const HOLE: ExprNode = ExprNode {
        kind: ExprKind::Hole,
        bits: 0,
        lbr: 0,
        a: 0,
        b: 0,
        sup: 0,
    };

    /// A raw node: kind `kind` (a natural number literal of at least 2^64, or a `nonDep` `let`,
    /// with `extra`) and fields `a`, `b`, its cached data not computed yet (a bulk load's, until
    /// its build).
    #[inline(always)]
    pub(crate) const fn raw(kind: ExprKind, extra: bool, a: u32, b: u32) -> ExprNode {
        ExprNode {
            kind,
            bits: if extra { BITS_EXTRA } else { 0 },
            lbr: 0,
            a,
            b,
            sup: 0,
        }
    }

    /// A natural number literal of at least 2^64, a `nonDep` `let`.
    #[inline(always)]
    pub(crate) fn extra(&self) -> bool {
        self.bits & BITS_EXTRA != 0
    }

    /// The larger of two terms' ranges.
    #[inline(always)]
    fn wider(&self, o: &ExprNode) -> u32 {
        match self.lbr.max(o.lbr) {
            LBR_LARGE => self.loose_bvar_range().max(o.loose_bvar_range()),
            k => u32::from(k),
        }
    }

    /// The support of this node for its parent: empty for a closed term, [`SUPPORT_NONE`] when
    /// it is not kept.
    #[inline(always)]
    fn support_for_parent(&self) -> u32 {
        if self.lbr == 0 { 0 } else { self.sup }
    }

    /// The node of kind `kind` (its own bit `extra`) with `flags`, range `lbr` and
    /// support `sup` ([`SUPPORT_NONE`] if not kept), and fields `a`, `b`.
    #[inline(always)]
    pub(crate) fn make(
        kind: ExprKind,
        extra: bool,
        a: u32,
        b: u32,
        flags: u8,
        lbr: u32,
        sup: u32,
    ) -> ExprNode {
        let sup = if lbr >= u32::from(LBR_LARGE) {
            if lbr < LARGE_RANGE {
                LARGE_RANGE | lbr
            } else {
                SUPPORT_NONE
            }
        } else if kind == ExprKind::Let {
            SUPPORT_NONE
        } else if lbr == 0 {
            // A closed term reads no variable, whatever its children keep.
            0
        } else if lbr <= SUPPORT_MAX_RANGE {
            sup
        } else {
            SUPPORT_NONE
        };
        ExprNode {
            kind,
            bits: flags | if extra { BITS_EXTRA } else { 0 },
            lbr: lbr.min(u32::from(LBR_LARGE)) as u16,
            a,
            b,
            sup,
        }
    }
}

/// A term's node.
pub type ExprView = crate::form::View<
    ExprId,
    LevelId,
    LevelsId,
    NameId,
    FVarId,
    u32,
    crate::NatValue,
    StrId,
    MDataId,
>;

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

/// What building an expression node needs to know about the objects it refers to: the store
/// it is interned into, or a pack's unpack, which computes every derived field from the
/// structural ones children first (spec 017 DEC-9).
pub trait NodeEnv {
    /// The node of an expression already built (by value: an unpack reads it back from the rows
    /// it wrote rather than keep the nodes twice).
    fn e(&self, e: ExprId) -> ExprNode;
    /// A level's hash and flags.
    fn level_info(&self, l: LevelId) -> (u64, u8);
    /// A level list's hash and flags ([`crate::levels_hash_flags_with`]).
    fn levels_info(&self, ls: LevelsId) -> (u64, u8);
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

    /// The hash the store's tables find the node by: its kind and fields (ids are canonical in
    /// a store, so equal terms have equal fields), spread over 64 bits.
    #[inline(always)]
    pub(crate) fn hash(&self) -> u64 {
        let k = (u64::from(self.a) | (u64::from(self.b) << 32))
            ^ u64::from(self.kind as u8)
            ^ (u64::from(self.extra()) << 7);
        hash::fmix64(k.wrapping_mul(0x9e37_79b9_7f4a_7c15))
    }

    /// [`ExprNode::hash`] with the one child a node keeps cold, a `let`'s body (its type and
    /// value are the node's fields): without it, `let`s that differ only in their bodies share
    /// a hash, and a store that holds many (a telescope instantiated binder by binder rebuilds
    /// the `let`s below it each time) probes them all on every intern (spec 014 FR76). The
    /// store's tables find and grow by this hash.
    #[inline(always)]
    pub(crate) fn hash_cold(&self, cold: impl FnOnce() -> Cold) -> u64 {
        let h = self.hash();
        if self.kind == ExprKind::Let {
            hash::fmix64(h ^ u64::from(cold().y).wrapping_mul(0x9e37_79b9_7f4a_7c15))
        } else {
            h
        }
    }

    /// Whether the term is closed (no loose bound variable).
    #[inline(always)]
    pub fn is_closed(&self) -> bool {
        self.lbr == 0
    }

    /// One more than the largest loose bound variable index (0 if closed). `u32::MAX` stands for any range from
    /// 2^31 - 1 up, an upper bound. (Such a term is open: no store holds as many binders. Lean has none: its own
    /// ranges are below 2^20.)
    #[inline(always)]
    pub fn loose_bvar_range(&self) -> u32 {
        if self.lbr != LBR_LARGE {
            u32::from(self.lbr)
        } else if self.sup != SUPPORT_NONE {
            self.sup & !LARGE_RANGE
        } else {
            u32::MAX
        }
    }

    /// The loose bound variables the term reads (bit `i`: variable `i` occurs), when the
    /// node keeps them: 0 for a closed term (but a `let`), and for an open one of range at
    /// most [`SUPPORT_MAX_RANGE`] with no open `let` inside; `None` otherwise (spec 014 FR10).
    #[inline(always)]
    pub fn support_mask(&self) -> Option<u32> {
        (self.sup & LARGE_RANGE == 0).then_some(self.sup)
    }

    /// The `HAS_*` flags.
    #[inline(always)]
    pub fn flags(&self) -> u8 {
        self.bits & (0xF | HAS_OWN_FVAR)
    }

    /// Whether the term has a free variable.
    #[inline(always)]
    pub fn has_fvar(&self) -> bool {
        self.flags() & HAS_FVAR != 0
    }

    /// Whether the term has a free variable of the checker's own ([`HAS_OWN_FVAR`]).
    #[inline(always)]
    pub fn has_own_fvar(&self) -> bool {
        self.flags() & HAS_OWN_FVAR != 0
    }

    /// Whether the term has an expression metavariable.
    #[inline(always)]
    pub fn has_expr_mvar(&self) -> bool {
        self.flags() & HAS_EXPR_MVAR != 0
    }

    /// Whether the term has a universe metavariable.
    #[inline(always)]
    pub fn has_level_mvar(&self) -> bool {
        self.flags() & HAS_LEVEL_MVAR != 0
    }

    /// Whether the term has an expression or universe metavariable.
    #[inline(always)]
    pub fn has_mvar(&self) -> bool {
        self.flags() & (HAS_EXPR_MVAR | HAS_LEVEL_MVAR) != 0
    }

    /// Whether the term has a universe parameter.
    #[inline(always)]
    pub fn has_level_param(&self) -> bool {
        self.flags() & HAS_LEVEL_PARAM != 0
    }

    /// First field: the function of an `App`, the index of a `BVar`, ...
    #[inline(always)]
    pub fn raw_a(&self) -> u32 {
        self.a
    }

    /// Second field.
    #[inline(always)]
    pub fn raw_b(&self) -> u32 {
        self.b
    }

    /// For an `App`: the function.
    #[inline(always)]
    pub fn app_fn(&self) -> ExprId {
        debug_assert_eq!(self.kind(), ExprKind::App);
        ExprId(self.a)
    }

    /// For an `App`: the argument.
    #[inline(always)]
    pub fn app_arg(&self) -> ExprId {
        debug_assert_eq!(self.kind(), ExprKind::App);
        ExprId(self.b)
    }

    /// For a `Lam`, `Pi` or `Let`: the binder type.
    #[inline(always)]
    pub fn binder_type(&self) -> ExprId {
        ExprId(self.a)
    }

    /// For a `Lam` or `Pi`: the body. For a `Let`: the value.
    #[inline(always)]
    pub fn binder_body(&self) -> ExprId {
        ExprId(self.b)
    }

    /// For a `Let`: the value.
    #[inline(always)]
    pub fn let_value(&self) -> ExprId {
        ExprId(self.b)
    }

    /// For a `Let`: its `nonDep` flag.
    #[inline(always)]
    pub fn let_nondep(&self) -> bool {
        self.extra()
    }

    /// The node's hot fields.
    #[inline(always)]
    pub fn shape(&self) -> Shape {
        match self.kind() {
            ExprKind::BVar => Shape::BVar(self.a),
            ExprKind::FVar => Shape::FVar(FVarId(self.a)),
            ExprKind::MVar => Shape::MVar(NameId(self.a)),
            ExprKind::Sort => Shape::Sort(LevelId(self.a)),
            ExprKind::Const => Shape::Const(NameId(self.a), LevelsId(self.b)),
            ExprKind::App => Shape::App(ExprId(self.a), ExprId(self.b)),
            ExprKind::Lam => Shape::Lam(ExprId(self.a), ExprId(self.b)),
            ExprKind::Pi => Shape::Pi(ExprId(self.a), ExprId(self.b)),
            ExprKind::Let => Shape::Let(ExprId(self.a), ExprId(self.b)),
            ExprKind::NatLit if self.extra() => Shape::NatBig(NatId(self.a)),
            ExprKind::NatLit => Shape::NatSmall(u64::from(self.a) | (u64::from(self.b) << 32)),
            ExprKind::StrLit => Shape::Str(StrId(self.a)),
            ExprKind::MData => Shape::MData(MDataId(self.a), ExprId(self.b)),
            ExprKind::Proj => Shape::Proj(self.a, ExprId(self.b)),
            ExprKind::Hole => panic!("read of an unused expression slot"),
        }
    }

    /// Decodes the node with its cold fields `cold` ([`crate::Terms::expr_view`]).
    #[inline]
    pub(crate) fn view(&self, cold: Cold) -> ExprView {
        match self.shape() {
            Shape::BVar(i) => ExprView::BVar(i),
            Shape::FVar(f) => ExprView::FVar(f),
            Shape::MVar(m) => ExprView::MVar(m),
            Shape::Sort(l) => ExprView::Sort(l),
            Shape::Const(c, ls) => ExprView::Const(c, ls),
            Shape::App(f, a) => ExprView::App(f, a),
            Shape::Lam(t, b) => {
                ExprView::Lam(NameId(cold.x), t, b, BinderInfo::from_bits(cold.y as u8))
            }
            Shape::Pi(t, b) => {
                ExprView::Pi(NameId(cold.x), t, b, BinderInfo::from_bits(cold.y as u8))
            }
            Shape::Let(t, v) => {
                ExprView::Let(NameId(cold.x), t, v, ExprId(cold.y), self.let_nondep())
            }
            Shape::NatSmall(v) => ExprView::Nat(crate::NatValue::Small(v)),
            Shape::NatBig(n) => ExprView::Nat(crate::NatValue::Big(n)),
            Shape::Str(s) => ExprView::Str(s),
            Shape::MData(m, e) => ExprView::MData(m, e),
            Shape::Proj(i, e) => ExprView::Proj(NameId(cold.x), i, e),
        }
    }

    /// Whether this is an unused slot (ids are reserved in blocks, so a store may have some).
    #[inline(always)]
    pub fn is_hole(&self) -> bool {
        self.kind == ExprKind::Hole
    }

    /// Whether the node has cold fields (a `Lam`, `Pi`, `Let` or `Proj`).
    #[inline(always)]
    pub(crate) fn has_cold(&self) -> bool {
        matches!(
            self.kind(),
            ExprKind::Lam | ExprKind::Pi | ExprKind::Let | ExprKind::Proj
        )
    }

    /// Whether this node, with cold fields `c()` (read only for a kind that has them), is the
    /// node `o` with cold fields `oc`.
    #[inline(always)]
    pub(crate) fn same(&self, c: impl FnOnce() -> Cold, o: &ExprNode, oc: Cold) -> bool {
        self.a == o.a
            && self.b == o.b
            && self.kind == o.kind
            && self.extra() == o.extra()
            && (!self.has_cold() || c() == oc)
    }

    /// Whether every id this node holds (its cold fields `cold` included) is a base
    /// (non-local) id, so that the node may already exist in a base store.
    pub(crate) fn children_are_base(&self, cold: Cold) -> bool {
        let base = |x: u32| x & LOCAL_BIT == 0;
        match self.kind() {
            ExprKind::NatLit if self.extra() => base(self.a),
            // A variable's index, a free variable, a small numeral's value.
            ExprKind::BVar | ExprKind::FVar | ExprKind::NatLit | ExprKind::Hole => true,
            ExprKind::MVar | ExprKind::Sort | ExprKind::StrLit => base(self.a),
            ExprKind::Const | ExprKind::App | ExprKind::MData => base(self.a) && base(self.b),
            ExprKind::Proj => base(self.b) && base(cold.x),
            ExprKind::Lam | ExprKind::Pi => base(self.a) && base(self.b) && base(cold.x),
            ExprKind::Let => base(self.a) && base(self.b) && base(cold.x) && base(cold.y),
        }
    }

    /// Builds a node (fields and cached data) and its cold fields from its view: an application
    /// (nine nodes in ten during elaboration) inline in the caller, the other kinds in
    /// [`ExprNode::build_other`].
    #[inline(always)]
    pub fn build(v: ExprView, env: &impl NodeEnv) -> (ExprNode, Cold) {
        match v {
            ExprView::App(f, a) => (Self::build_app(f, a, env), Cold::default()),
            _ => Self::build_other(v, env),
        }
    }

    /// [`ExprNode::build`] of the kinds other than an application.
    fn build_other(v: ExprView, env: &impl NodeEnv) -> (ExprNode, Cold) {
        let none = Cold::default();
        match v {
            ExprView::BVar(i) => {
                let lbr = i.saturating_add(1);
                let sup = if i < SUPPORT_MAX_RANGE {
                    1 << i
                } else {
                    SUPPORT_NONE
                };
                (Self::make(ExprKind::BVar, false, i, 0, 0, lbr, sup), none)
            }
            ExprView::FVar(f) => {
                let own = f.0 & crate::FOREIGN_FVAR == 0;
                let flags = HAS_FVAR | if own { HAS_OWN_FVAR } else { 0 };
                (Self::make(ExprKind::FVar, false, f.0, 0, flags, 0, 0), none)
            }
            ExprView::MVar(m) => (
                Self::make(ExprKind::MVar, false, m.0, 0, HAS_EXPR_MVAR, 0, 0),
                none,
            ),
            ExprView::Sort(l) => {
                let flags = level_flags_to_expr(env.level_info(l).1);
                (Self::make(ExprKind::Sort, false, l.0, 0, flags, 0, 0), none)
            }
            ExprView::Const(c, ls) => {
                let flags = level_flags_to_expr(env.levels_info(ls).1);
                (
                    Self::make(ExprKind::Const, false, c.0, ls.0, flags, 0, 0),
                    none,
                )
            }
            ExprView::App(f, a) => (Self::build_app(f, a, env), none),
            ExprView::Lam(x, t, b, bi) => (
                Self::build_binder(ExprKind::Lam, t, b, env),
                Cold::binder(x, bi),
            ),
            ExprView::Pi(x, t, b, bi) => (
                Self::build_binder(ExprKind::Pi, t, b, env),
                Cold::binder(x, bi),
            ),
            ExprView::Let(x, t, val, b, nondep) => {
                let (nt, nv, nb) = (&env.e(t), &env.e(val), &env.e(b));
                let flags = nt.flags() | nv.flags() | nb.flags();
                let lbr = nt.wider(nv).max(lbr_under(nb.loose_bvar_range()));
                let n = Self::make(ExprKind::Let, nondep, t.0, val.0, flags, lbr, SUPPORT_NONE);
                (n, Cold::let_(x, b))
            }
            ExprView::Nat(crate::NatValue::Small(v)) => (
                Self::make(ExprKind::NatLit, false, v as u32, (v >> 32) as u32, 0, 0, 0),
                none,
            ),
            ExprView::Nat(crate::NatValue::Big(id)) => {
                (Self::make(ExprKind::NatLit, true, id.0, 0, 0, 0, 0), none)
            }
            ExprView::Str(s) => (Self::make(ExprKind::StrLit, false, s.0, 0, 0, 0, 0), none),
            ExprView::MData(m, e) => {
                let ne = &env.e(e);
                let n = Self::make(
                    ExprKind::MData,
                    false,
                    m.0,
                    e.0,
                    ne.flags(),
                    ne.loose_bvar_range(),
                    ne.support_for_parent(),
                );
                (n, none)
            }
            ExprView::Proj(s, i, e) => {
                let ne = &env.e(e);
                let n = Self::make(
                    ExprKind::Proj,
                    false,
                    i,
                    e.0,
                    ne.flags(),
                    ne.loose_bvar_range(),
                    ne.support_for_parent(),
                );
                (n, Cold::proj(s))
            }
        }
    }

    /// [`ExprNode::build`] of a binder's node (a `Lam` or a `Pi`: one node in eight) from its type
    /// `t` and body `b`, without a view in between.
    #[inline(always)]
    pub(crate) fn build_binder(
        kind: ExprKind,
        t: ExprId,
        b: ExprId,
        env: &impl NodeEnv,
    ) -> ExprNode {
        let (nt, nb) = (&env.e(t), &env.e(b));
        let flags = nt.flags() | nb.flags();
        let lbr = nt.loose_bvar_range().max(lbr_under(nb.loose_bvar_range()));
        let sup = nt.support_for_parent() | support_under(nb.support_for_parent());
        Self::make(kind, false, t.0, b.0, flags, lbr, sup)
    }

    /// [`ExprNode::build`] of an application (nine nodes in ten), without a view in between.
    #[inline(always)]
    pub(crate) fn build_app(f: ExprId, a: ExprId, env: &impl NodeEnv) -> ExprNode {
        let (nf, na) = (&env.e(f), &env.e(a));
        let flags = nf.flags() | na.flags();
        let lbr = nf.wider(na);
        let sup = nf.support_for_parent() | na.support_for_parent();
        Self::make(ExprKind::App, false, f.0, a.0, flags, lbr, sup)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn node_sizes() {
        assert_eq!(std::mem::size_of::<ExprNode>(), 16);
        assert_eq!(std::mem::size_of::<Cold>(), 8);
        assert_eq!(std::mem::size_of::<LevelNode>(), 24);
        assert_eq!(std::mem::size_of::<NameNode>(), 24);
    }

    /// spec 017 FR54, DEC-11: a row's ids are checked by the table each refers to as the row is
    /// decoded, in its fields' order, and a row no expression has is malformed.
    #[test]
    fn a_row_s_ids_are_checked_as_it_is_decoded() {
        struct Below(u32);
        type R = Result<(), &'static str>;
        impl RowCheck for Below {
            type Error = &'static str;
            fn malformed(&self) -> &'static str {
                "malformed"
            }
            fn expr(&self, x: u32) -> R {
                if x < self.0 { Ok(()) } else { Err("expr") }
            }
            fn name(&self, x: u32) -> R {
                if x < self.0 { Ok(()) } else { Err("name") }
            }
            fn level(&self, x: u32) -> R {
                if x < self.0 { Ok(()) } else { Err("level") }
            }
            fn levels(&self, x: u32) -> R {
                if x < self.0 { Ok(()) } else { Err("levels") }
            }
            fn nat(&self, x: u32) -> R {
                if x < self.0 { Ok(()) } else { Err("nat") }
            }
            fn str(&self, x: u32) -> R {
                if x < self.0 { Ok(()) } else { Err("str") }
            }
            fn mdata(&self, x: u32) -> R {
                if x < self.0 { Ok(()) } else { Err("mdata") }
            }
        }
        let row = |kind: u8, bits: u8, x: u32, y: u32| {
            let mut r = [0u8; 16];
            (r[0], r[1]) = (kind, bits);
            r[4..8].copy_from_slice(&x.to_le_bytes());
            r[8..12].copy_from_slice(&y.to_le_bytes());
            r
        };
        let c = Below(10);
        let check = |k, bits, x, y, cold| ExprNode::view_row_checked(&row(k, bits, x, y), cold, &c);
        assert_eq!(
            check(6, 0, 3, 4, None),
            Ok(ExprView::App(ExprId(3), ExprId(4)))
        );
        assert_eq!(check(6, 0, 3, 40, None), Err("expr"));
        assert_eq!(check(5, 0, 40, 4, None), Err("name"));
        assert_eq!(check(5, 0, 4, 40, None), Err("levels"));
        assert_eq!(check(7, 0, 30, 40, Some([40, 0])), Err("name"));
        assert_eq!(check(9, 0, 3, 4, Some([1, 40])), Err("expr"));
        assert_eq!(check(10, BITS_EXTRA, 40, 0, None), Err("nat"));
        assert_eq!(
            check(10, 0, 40, 0, None),
            Ok(ExprView::Nat(crate::NatValue::Small(40)))
        );
        assert_eq!(check(11, 0, 40, 0, None), Err("str"));
        assert_eq!(check(12, 0, 40, 1, None), Err("mdata"));
        assert_eq!(check(4, 0, 40, 0, None), Err("level"));
        assert_eq!(
            check(13, 0, 40, 4, Some([2, 0])),
            Ok(ExprView::Proj(NameId(2), 40, ExprId(4)))
        );
        assert_eq!(check(6, 0, 3, 4, Some([1, 2])), Err("malformed"));
        assert_eq!(check(14, 0, 3, 4, None), Err("malformed"));
        assert_eq!(check(6, 0x20, 3, 4, None), Err("malformed"));
    }

    /// spec 017 FR54, DEC-11: `view_row` is `from_le_bytes`, then `view` with the cold fields
    /// exactly when the kind has them, for every kind byte, flag bits and cold entry or none.
    #[test]
    fn a_row_s_view_is_its_node_s_view() {
        let mut random = slean_base::random::Random::new(0);
        let mut next = move || random.bits();
        for kind in 0..=16u8 {
            for bits in [0, 0x5, 0xF, BITS_EXTRA, BITS_EXTRA | 0xA, 0x20, 0x80] {
                for cold in [None, Some([next() as u32, next() as u32])] {
                    let mut r = [0u8; 16];
                    r[..8].copy_from_slice(&next().to_le_bytes());
                    r[8..].copy_from_slice(&next().to_le_bytes());
                    (r[0], r[1]) = (kind, bits);
                    let by_node =
                        ExprNode::from_le_bytes(&r).and_then(|n| match (n.has_cold(), cold) {
                            (true, Some([x, y])) => Some(n.view(Cold { x, y })),
                            (false, None) => Some(n.view(Cold::default())),
                            _ => None,
                        });
                    assert_eq!(ExprNode::view_row(&r, cold), by_node, "{r:?} {cold:?}");
                }
            }
        }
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

    /// The node [`NameNode::to_le_bytes`] wrote; `None` for an unknown kind or a hole. Whether the string
    /// of a number from 2^64 on is one, whoever reads the row has to ask ([`is_big_name_number`]).
    pub fn from_le_bytes(b: &[u8; 24]) -> Option<NameNode> {
        matches!(b[0], NAME_ANON | NAME_STR | NAME_NUM | NAME_BIG).then(|| NameNode {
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
    /// `{kind u8, bits u8, lbr u16, a u32, b u32, sup u32}` (spec 017 DEC-11: a pack's expression
    /// row). No row says [`HAS_OWN_FVAR`]: whose a variable is, is known where a checker runs.
    pub fn to_le_bytes(&self) -> [u8; 16] {
        let mut b = [0u8; 16];
        b[0] = self.kind as u8;
        b[1] = self.bits & !HAS_OWN_FVAR;
        b[2..4].copy_from_slice(&self.lbr.to_le_bytes());
        b[4..8].copy_from_slice(&self.a.to_le_bytes());
        b[8..12].copy_from_slice(&self.b.to_le_bytes());
        b[12..].copy_from_slice(&self.sup.to_le_bytes());
        b
    }

    /// The node [`ExprNode::to_le_bytes`] wrote; `None` for an unused slot (all zeros), a kind
    /// byte no node has, or bits no node sets. Its fields' ids and cached data are checked by
    /// whoever reads it (a store builds its own from the fields: spec 003 FR14).
    pub fn from_le_bytes(b: &[u8; 16]) -> Option<ExprNode> {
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
        let w = |o: usize| u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]]);
        (b[1] & !(0xF | BITS_EXTRA) == 0).then(|| ExprNode {
            kind,
            bits: b[1],
            lbr: u16::from_le_bytes([b[2], b[3]]),
            a: w(4),
            b: w(8),
            sup: w(12),
        })
    }

    /// The view of the row [`ExprNode::from_le_bytes`] reads with the cold fields `cold`
    /// (exactly when its kind has them), as that node's [`ExprNode::view`] gives it; `None` for
    /// what `from_le_bytes` refuses or a cold entry where the kind has none, or none where it has.
    #[inline]
    pub fn view_row(b: &[u8; 16], cold: Option<[u32; 2]>) -> Option<ExprView> {
        Self::view_row_checked(b, cold, &Unchecked).ok()
    }

    /// [`ExprNode::view_row`] with each id the row holds checked by `c` as it is read: one match
    /// on the kind byte, the fields read in place and checked in it (a pack's import decodes and
    /// checks every row it builds this way, spec 017 FR54, spec 003 FR14).
    #[inline(always)]
    pub fn view_row_checked<C: RowCheck>(
        b: &[u8; 16],
        cold: Option<[u32; 2]>,
        c: &C,
    ) -> Result<ExprView, C::Error> {
        if b[1] & !(0xF | BITS_EXTRA) != 0 {
            return Err(c.malformed());
        }
        let w = |o: usize| u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]]);
        let (x, y, extra) = (w(4), w(8), b[1] & BITS_EXTRA != 0);
        let bi = |c: u32| BinderInfo::from_bits(c as u8);
        Ok(match (b[0], cold) {
            (1, None) => ExprView::BVar(x),
            (2, None) => {
                c.name(x)?;
                ExprView::FVar(FVarId(x))
            }
            (3, None) => {
                c.name(x)?;
                ExprView::MVar(NameId(x))
            }
            (4, None) => {
                c.level(x)?;
                ExprView::Sort(LevelId(x))
            }
            (5, None) => {
                c.name(x)?;
                c.levels(y)?;
                ExprView::Const(NameId(x), LevelsId(y))
            }
            (6, None) => {
                c.expr(x)?;
                c.expr(y)?;
                ExprView::App(ExprId(x), ExprId(y))
            }
            (7, Some([n, i])) => {
                c.name(n)?;
                c.expr(x)?;
                c.expr(y)?;
                ExprView::Lam(NameId(n), ExprId(x), ExprId(y), bi(i))
            }
            (8, Some([n, i])) => {
                c.name(n)?;
                c.expr(x)?;
                c.expr(y)?;
                ExprView::Pi(NameId(n), ExprId(x), ExprId(y), bi(i))
            }
            (9, Some([n, body])) => {
                c.name(n)?;
                c.expr(x)?;
                c.expr(y)?;
                c.expr(body)?;
                ExprView::Let(NameId(n), ExprId(x), ExprId(y), ExprId(body), extra)
            }
            (10, None) if extra => {
                c.nat(x)?;
                ExprView::Nat(crate::NatValue::Big(NatId(x)))
            }
            (10, None) => {
                ExprView::Nat(crate::NatValue::Small(u64::from(x) | (u64::from(y) << 32)))
            }
            (11, None) => {
                c.str(x)?;
                ExprView::Str(StrId(x))
            }
            (12, None) => {
                c.mdata(x)?;
                c.expr(y)?;
                ExprView::MData(MDataId(x), ExprId(y))
            }
            (13, Some([n, _])) => {
                c.name(n)?;
                c.expr(y)?;
                ExprView::Proj(NameId(n), x, ExprId(y))
            }
            _ => return Err(c.malformed()),
        })
    }
}

/// The ids an expression row holds, each checked by the table it refers to as the row is decoded
/// ([`ExprNode::view_row_checked`]); an error stops the decoding.
pub trait RowCheck {
    /// What checking reports.
    type Error;
    /// The error of a row no expression has: an unknown kind, flag bits past the node's, cold
    /// fields where its kind has none or none where it has, or no row at all.
    fn malformed(&self) -> Self::Error;
    /// A subterm.
    fn expr(&self, x: u32) -> Result<(), Self::Error>;
    /// A name (a free or meta variable's, a constant's, a binder's, a projection's structure).
    fn name(&self, x: u32) -> Result<(), Self::Error>;
    /// A sort's level.
    fn level(&self, x: u32) -> Result<(), Self::Error>;
    /// A constant's level list.
    fn levels(&self, x: u32) -> Result<(), Self::Error>;
    /// A big natural number literal's value.
    fn nat(&self, x: u32) -> Result<(), Self::Error>;
    /// A string literal's value.
    fn str(&self, x: u32) -> Result<(), Self::Error>;
    /// A metadata node's map.
    fn mdata(&self, x: u32) -> Result<(), Self::Error>;
}

/// No check ([`ExprNode::view_row`]).
pub(crate) struct Unchecked;

impl RowCheck for Unchecked {
    type Error = ();
    #[inline(always)]
    fn malformed(&self) {}
    #[inline(always)]
    fn expr(&self, _: u32) -> Result<(), ()> {
        Ok(())
    }
    #[inline(always)]
    fn name(&self, _: u32) -> Result<(), ()> {
        Ok(())
    }
    #[inline(always)]
    fn level(&self, _: u32) -> Result<(), ()> {
        Ok(())
    }
    #[inline(always)]
    fn levels(&self, _: u32) -> Result<(), ()> {
        Ok(())
    }
    #[inline(always)]
    fn nat(&self, _: u32) -> Result<(), ()> {
        Ok(())
    }
    #[inline(always)]
    fn str(&self, _: u32) -> Result<(), ()> {
        Ok(())
    }
    #[inline(always)]
    fn mdata(&self, _: u32) -> Result<(), ()> {
        Ok(())
    }
}
