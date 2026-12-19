//! Values: weak-head forms with closures over environments of values.
//!
//! Every value, environment and level substitution is hash-consed in the worker's arena,
//! so the same computation reached twice is the same id: identity is structural equality
//! of values, and the memos attached to a value (its weak head normal forms, its type)
//! are shared by every route that reaches it.

use slean_term::*;

/// A value id (an index into the worker's value arena).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord, Default)]
pub(crate) struct V(pub u32);

impl V {
    /// "No value": an unset memo.
    pub const NONE: V = V(u32::MAX);

    #[inline(always)]
    pub fn is_none(self) -> bool {
        self.0 == u32::MAX
    }
}

/// An environment id: a hash-consed list of values, the innermost bound variable first.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct EnvId(pub u32);

impl EnvId {
    /// The empty environment.
    pub const EMPTY: EnvId = EnvId(0);
}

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
    /// `(x : dom) → body`: `a` = the `Pi` term, `b` = environment, `c` = substitution,
    /// `d` = the domain's value.
    Pi,
    /// The type of a lambda: a `Pi` whose codomain is the type of the lambda's body.
    /// Fields as for [`Tag::Pi`], with `a` the lambda term.
    PiTyped,
    /// `fun x => body`: `a` = the `Lam` term, `b` = environment, `c` = substitution.
    Lam,
    /// A constant: `a` = name, `b` = level list.
    Const,
    /// A free variable: `a` = its index in the local context.
    FVar,
    /// A projection that does not reduce: `a` = structure name, `b` = field index,
    /// `c` = the structure's value.
    Proj,
    /// An application of a neutral head: `a` = function, `b` = argument, `c` = the head
    /// (a `Const`, `FVar` or `Proj` value), `d` = the number of arguments.
    App,
    /// A structural value's application that keeps a redex (spec 014 DEC-20, [`super::scheck`]):
    /// its head is not neutral, or an argument keeps a redex. Fields as for [`Tag::App`].
    SApp,
    /// A structural value's `let`: `a` = the `Let` term, `b` = environment, `c` = substitution.
    SLet,
    /// A structural value's projection of a constructor application or of a value that keeps a
    /// redex. Fields as for [`Tag::Proj`].
    SProj,
}

/// A value node (20 bytes).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub(crate) struct Node {
    pub tag: Tag,
    /// The value mentions a free variable (closures: through their environment).
    pub open: bool,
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
            a,
            b,
            c,
            d,
        }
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
    /// `whnf_core`.
    pub whnf_core: V,
    /// `whnf`.
    pub whnf: V,
    /// The value's type.
    pub ty: V,
    /// Delta: the unfolded value, `V::NONE` if not computed, [`NO_UNFOLD`] if the head
    /// does not unfold.
    pub unfold: V,
}

/// The `unfold` memo of a value whose head does not unfold.
pub(crate) const NO_UNFOLD: V = V(u32::MAX - 1);

impl Memo {
    pub const EMPTY: Memo = Memo {
        whnf_core: V::NONE,
        whnf: V::NONE,
        ty: V::NONE,
        unfold: V::NONE,
    };
}

/// An environment node: a value on top of an environment, or a frame (`frame`: `len`
/// values stored from index `head` of the frame arena, with no tail). A node also records
/// the frame (or empty environment) under its run of nodes and the run's length, so a
/// lookup walks at most the run. A sparse frame (`sparse`, spec 014 FR24) holds only the
/// values of the slots of a support set (its id in `base`, their count in `depth`), from
/// `head`: its other slots up to `len` are the placeholder.
#[derive(Clone, Copy, Debug)]
pub(crate) struct EnvNode {
    pub head: V,
    pub tail: EnvId,
    pub len: u32,
    pub base: EnvId,
    pub depth: u8,
    pub open: bool,
    pub frame: bool,
    pub sparse: bool,
}

/// A local declaration.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LocalDecl {
    pub ty: V,
    /// The value of a `let` variable, or `V::NONE`.
    pub val: V,
    /// The name and binder info of the binder or `let` that opened it last, for the local context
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
