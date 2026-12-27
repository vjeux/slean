//! Values: weak-head forms with closures over environments of values.
//!
//! Every value, environment and level substitution is hash-consed in the worker's arena,
//! so the same computation reached twice is the same id: identity is structural equality
//! of values, and the memos attached to a value (its weak head normal forms, its type)
//! are shared by every route that reaches it.

use slean_term::*;

pub(crate) use super::arena::{EnvId, NO_UNFOLD, V};

/// A universe level substitution id; [`Sub::ID`] is the identity.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Sub(pub u32);

impl Sub {
    /// The identity substitution.
    pub const ID: Sub = Sub(0);
}

/// The kind of a value.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[repr(u8)]
pub(crate) enum Tag {
    /// `Sort l`: `a` = level.
    Sort,
    /// A natural number literal below 2^64: `a`, `b` = low and high words.
    Nat,
    /// A natural number literal of at least 2^64: `a` = `NatId`.
    NatBig,
    /// A string literal: `a` = `StrId`.
    Str,
    /// A byte array literal: `a` = the `StrId` of its digits.
    Bytes,
    /// `(x : dom) → body`: `a` = the `Pi` term, `b` = environment, `c` = substitution,
    /// `d` = the domain's value.
    Pi,
    /// The type of a lambda, as it was inferred ([`super::Vk::lambda_type`]): `a` = the lambda term
    /// (its binder's name), `b` = the free variable its body was checked under, bound here
    /// (`V::NONE` when the body's type does not name it), `c` = the body's type under it, `d` = the
    /// domain's value.
    PiTyped,
    /// `fun x => body`: `a` = the `Lam` term, `b` = environment, `c` = substitution.
    Lam,
    /// A lambda that Lean's kernel makes to compare a function with another ([`super::Vk::eta`]), and
    /// only there: `fun x => s x` of a function `s`, or what a recursor applied to too few arguments
    /// is on variables for the others. `a` = the binder term its variable is named after, `b` = the
    /// variable bound here (`V::NONE` when `c` does not name it), `c` = what is under it, `d` = the
    /// domain's value.
    Expansion,
    /// A constant: `a` = name, `b` = level list.
    Const,
    /// A free variable: `a` = its index in the local context.
    FVar,
    /// A projection that does not reduce (spec 014 DEC-21, lazy values: any projection, reduced
    /// in weak head normal form): `a` = structure name, `b` = field index, `c` = the structure's
    /// value.
    Proj,
    /// An application: `a` = the head (a `Const`, `FVar` or `Proj` value; with lazy values, spec
    /// 014 DEC-21, any value a term's head evaluates to, a closure or a `let` included), `b` = the
    /// first argument's index in the spine arena, `c` = the number of arguments, `d` = the spine's
    /// hash.
    App,
    /// spec 014 DEC-21 (lazy values only): `let x := v; b`, reduced in weak head normal form:
    /// `a` = the `Let` term, `b` = environment (trimmed to the term's support), `c` = substitution.
    Let,
    /// The type of a `let` whose body's type names its variable ([`super::Vk::let_type`]), a `let` too:
    /// `a` = the `Let` term (its variable's name), `b` = the free variable the body was checked
    /// under, bound here (its declaration holds its type and value), `c` = the body's type under it.
    LetTyped,
    /// A term with metadata around it (spec 014 FR84): `a` = the metadata, `c` = the term's value.
    /// Another term to Lean's kernel, which looks through metadata only at a head.
    MData,
    /// What stands where a variable is that no term reads (spec 014 FR20): equal to itself alone, never
    /// reduced, without a type. It is no constant and has no name, so nothing a file declares can stand for it.
    Unread,
}

/// How many kinds of values there are.
pub(crate) const TAGS: usize = Tag::Unread as usize + 1;

/// A value node (20 bytes).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub(crate) struct Node {
    pub tag: Tag,
    /// The value mentions a free variable (closures: through their environment): Lean's `has_fvar`.
    pub open: bool,
    /// The value is a binder or a `let`, or a part of it is: another value may be the same term
    /// ([`super::Vk::key`]).
    pub binds: bool,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
}

impl Node {
    #[inline(always)]
    pub fn new(tag: Tag, open: bool, a: u32, b: u32, c: u32, d: u32) -> Node {
        Node {
            tag,
            open,
            binds: matches!(
                tag,
                Tag::Lam | Tag::Expansion | Tag::Pi | Tag::PiTyped | Tag::Let | Tag::LetTyped
            ),
            a,
            b,
            c,
            d,
        }
    }

    /// The node with `binds`: an application's or a projection's, from its parts'.
    #[inline(always)]
    pub fn with_binds(self, binds: bool) -> Node {
        Node { binds, ..self }
    }

    /// A 32-bit hash of every field, computed from the fields one by one (the node is
    /// usually in registers).
    #[inline(always)]
    pub fn hash32(&self) -> u32 {
        let x = u64::from(self.a) ^ (u64::from(self.b) << 32) ^ ((self.tag as u64) << 29);
        let y = u64::from(self.c) ^ (u64::from(self.d) << 32);
        (mix2(x, y) >> 32) as u32
    }
}

/// Mixes two words (a multiply-xorshift in the style of wyhash).
#[inline(always)]
pub(crate) fn mix2(x: u64, y: u64) -> u64 {
    let m = (x ^ 0x9e37_79b9_7f4a_7c15).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let r = (m ^ y).wrapping_mul(0x94d0_49bb_1331_11eb);
    r ^ (r >> 29)
}

/// Results cached on a value.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Memo {
    /// `whnf_core`: its full form, `V::NONE` if not found.
    pub whnf_core: V,
    /// `whnf`.
    pub whnf: V,
    /// The value's type as it was inferred: Lean's `m_infer_type[infer_only]`, which only another
    /// inference asks (spec 014 FR85).
    pub ty: V,
    /// Delta: the unfolded value, `V::NONE` if not computed, [`NO_UNFOLD`] if the head
    /// does not unfold.
    pub unfold: V,
    /// The value's type as a check found it (lazy values, [`super::Vk::check_v`]): Lean's
    /// `m_infer_type[0]`, which only another check asks.
    pub checked_ty: V,
    /// spec 014 DEC-21, FR79: the mode of that check, and for which declarations it holds.
    pub checked: CheckedTag,
    /// The value of the same term everything found about it is kept under ([`super::Vk::key`]),
    /// `V::NONE` if not looked for.
    pub key: V,
}

/// What a value's memo says of its checks (spec 014 DEC-21, FR79): none, a kernel query's
/// (`Kernel.check`, which skips universe-parameter scope checks), or a declaration's, for every
/// declaration (it used no universe parameter) or for those of one list of universe parameters.
/// The tag is sealed: only [`CheckedTag::of_check`] and [`CheckedTag::of_query`] make one, and
/// [`CheckedTag::answers`] alone reads it. So a query's check, which never looked at universe
/// parameters' scope, answers queries but never a declaration's check (#28), and still spares
/// a query the re-check of every shared subterm.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CheckedTag(u32);

impl CheckedTag {
    /// No check typed the value.
    pub(crate) const UNCHECKED: CheckedTag = CheckedTag(u32::MAX);
    /// A query's check. Were a declaration's universe list to have this id, its checks would be
    /// read as a query's: answering queries alone, never a declaration's check wrongly.
    const QUERY: CheckedTag = CheckedTag(u32::MAX - 1);

    /// A declaration's check that used the declaration's universe parameters (`scoped`, then for
    /// `uparams`' declarations alone) or none (then for every declaration).
    pub(crate) fn of_check(scoped: bool, uparams: LevelsId) -> CheckedTag {
        CheckedTag(if scoped { uparams.0 } else { LevelsId::EMPTY.0 })
    }

    /// A kernel query's check.
    pub(crate) fn of_query() -> CheckedTag {
        CheckedTag::QUERY
    }

    /// Whether the check it records answers a check now (a query's when `query`, under
    /// universe parameters `uparams`): `Some(scoped)`, `scoped` when it holds for `uparams`'
    /// declarations alone, or `None`. A declaration's check is answered only by a declaration's
    /// check; a query by either.
    pub(crate) fn answers(self, query: bool, uparams: LevelsId) -> Option<bool> {
        if self == CheckedTag::UNCHECKED {
            None
        } else if self == CheckedTag::QUERY {
            query.then_some(false)
        } else if self.0 == LevelsId::EMPTY.0 {
            Some(false)
        } else {
            (self.0 == uparams.0).then_some(true)
        }
    }

    /// Whether this tag, of a check made now, may replace `old`: a query's never replaces a
    /// declaration's, which answers queries too.
    pub(crate) fn replaces(self, old: CheckedTag) -> bool {
        self != CheckedTag::QUERY || old == CheckedTag::UNCHECKED
    }
}

impl Memo {
    pub const EMPTY: Memo = Memo {
        whnf_core: V::NONE,
        whnf: V::NONE,
        ty: V::NONE,
        unfold: V::NONE,
        checked_ty: V::NONE,
        checked: CheckedTag::UNCHECKED,
        key: V::NONE,
    };
}

/// An environment: a frame (`frame`: `len` values stored from index `head` of the frame arena), or a
/// node: a run of up to [`super::ENV_RUN`] values over a frame or the empty environment (`base`), all of
/// them held here (`head` the newest, `depth` how many), so that a lookup in the run reads one node, and a
/// run is one node however its values came. Equal contents are one environment. A sparse frame (`sparse`, spec 014 FR24) holds only the
/// values of the slots of a support set (its id in `base`, their count in `depth`), from
/// `head`: its other slots up to `len` are the placeholder. A frame of many values holds the
/// newest of them itself ([`EnvNode::own`]) and goes on in `tail`, a frame too (spec 014 FR88).
#[derive(Clone, Copy, Debug)]
pub(crate) struct EnvNode {
    pub head: V,
    /// A frame's: what it goes on in ([`EnvNode::tail`]). A node's: the hash of what it holds ([`EnvNode::hash`]).
    pub below: u32,
    pub len: u32,
    pub base: EnvId,
    /// A node's values in slots 1 to `depth - 1` of its run (slot 0 is `head`): a lookup in the
    /// run reads the node it starts at and no other (spec 014 FR56). Unused past the run, and in a
    /// frame but for [`EnvNode::skip`].
    pub run: [V; super::ENV_RUN - 1],
    pub depth: u8,
    pub open: bool,
    pub frame: bool,
    pub sparse: bool,
}

impl EnvNode {
    /// The hash that a run of nodes over this environment goes on from: a node's own, or one of the frame `id` that this is.
    #[inline(always)]
    pub fn hash(&self, id: EnvId) -> u32 {
        match self.is_node() {
            true => self.below,
            false => id.0.wrapping_mul(0x27d4_eb2f) ^ 0x1656_67b1,
        }
    }

    /// What a frame goes on in: another frame, or nothing, as the empty environment does.
    #[inline(always)]
    pub fn tail(&self) -> EnvId {
        debug_assert!(!self.is_node());
        EnvId::of_field(self.below)
    }

    /// Whether it's a node: neither a frame nor the empty environment.
    #[inline(always)]
    pub fn is_node(&self) -> bool {
        !self.frame && self.len > 0
    }

    /// How many values a frame that is not sparse holds itself, in its first slots (kept in `base`): all
    /// of them, or the newest when it goes on in `tail`. (None, of the empty environment.)
    #[inline(always)]
    pub fn own(&self) -> u32 {
        self.base.0
    }

    /// An older frame that this one, which goes on in `tail`, goes on in too, `tail` itself or one
    /// further down, and how many slots come before that one's (kept in `run`, which no frame has):
    /// a lookup takes a logarithm of the frames under it, not each of them.
    #[inline(always)]
    pub fn skip(&self) -> (EnvId, u32) {
        (EnvId::of_field(self.run[0].0), self.run[1].0)
    }
}

/// A local declaration.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LocalDecl {
    pub ty: V,
    /// The value of a `let` variable, or `V::NONE`.
    pub val: V,
    /// The name and binder info of the binder or `let` that opened it, for the local context
    /// of an exception (spec 014 FR31) and the `let`s of a query's answer.
    pub name: NameId,
    pub bi: BinderInfo,
}

/// A level substitution: the parameters (as `Param` levels) and their values.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct SubEntry {
    pub params: LevelsId,
    pub values: LevelsId,
}

/// A base-store [`NameId`] proven not to carry `LOCAL_BIT` (safe to retain across session resets).
/// Zero-cost `#[repr(transparent)]` wrapper: the only constructor rejects overlay IDs so
/// cross-session caches cannot hold session-local names by construction (spec 014 FR20, FR85).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(transparent)]
pub(crate) struct BaseNameId(NameId);

impl BaseNameId {
    /// Returns `Some` iff `id` is a base-store name (not an overlay `LOCAL_BIT` id).
    #[inline(always)]
    pub(crate) fn new(id: NameId) -> Option<Self> {
        (!id.is_local()).then_some(Self(id))
    }

    /// The underlying base-store [`NameId`].
    #[inline(always)]
    pub(crate) fn get(self) -> NameId {
        self.0
    }
}

/// A base-store [`ExprId`] proven not to carry `LOCAL_BIT` (safe across session resets; also
/// rejects `ExprId::NONE`, whose sentinel value sets `LOCAL_BIT`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(transparent)]
pub(crate) struct BaseExprId(ExprId);

impl BaseExprId {
    /// Returns `Some` iff `id` is a base-store expression (not an overlay `LOCAL_BIT` id).
    #[inline(always)]
    pub(crate) fn new(id: ExprId) -> Option<Self> {
        (!id.is_local()).then_some(Self(id))
    }

    /// The underlying base-store [`ExprId`].
    #[inline(always)]
    pub(crate) fn get(self) -> ExprId {
        self.0
    }
}
