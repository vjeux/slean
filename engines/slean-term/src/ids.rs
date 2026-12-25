//! Typed 32-bit ids.
//!
//! Every interned object is named by a 32-bit id. Ids handed out by a [`crate::Store`]
//! (and its frozen form [`crate::Frozen`]) have the top bit clear; ids handed out by a
//! per-worker [`crate::Local`] overlay have it set ([`LOCAL_BIT`]). Within one store
//! (base plus overlay), two equal ids always denote structurally identical objects and,
//! for every kind except free variables, two structurally identical objects always get
//! the same id (hash-consing).
//!
//! An id has no order (spec 014 FR106). Which of two is the smaller number depends on what the store
//! met first, and nothing that can be seen may: whoever puts names, levels or terms in order goes by
//! what they are ([`crate::form::name_cmp_core`] and its like), or says why any order will do
//! (`any_order`).

/// The bit that marks an id as belonging to a [`crate::Local`] overlay.
pub const LOCAL_BIT: u32 = 1 << 31;

macro_rules! id_type {
    ($(#[$doc:meta])* $name:ident) => {
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
        #[repr(transparent)]
        pub struct $name(pub u32);

        impl $name {
            /// A sentinel that no store ever hands out.
            pub const NONE: Self = Self(u32::MAX);

            /// The raw id.
            #[inline(always)]
            pub const fn raw(self) -> u32 {
                self.0
            }

            /// A number to sort by where any order gives the same answer; say there why it does.
            #[inline(always)]
            pub const fn any_order(self) -> u32 {
                self.0
            }

            /// Whether the id belongs to a [`crate::Local`] overlay.
            #[inline(always)]
            pub const fn is_local(self) -> bool {
                self.0 & LOCAL_BIT != 0
            }

            /// The index of the id inside its table (base or local).
            #[inline(always)]
            pub const fn index(self) -> usize {
                (self.0 & !LOCAL_BIT) as usize
            }

            /// Whether this is the [`Self::NONE`] sentinel.
            #[inline(always)]
            pub const fn is_none(self) -> bool {
                self.0 == u32::MAX
            }
        }
    };
}

id_type!(
    /// An interned hierarchical name (`Lean.Name`). [`NameId::ANONYMOUS`] is id 0.
    NameId
);
id_type!(
    /// An interned string (name components, string literals, syntax atoms).
    /// [`StrId::EMPTY`] is the empty string.
    StrId
);
id_type!(
    /// An interned universe level. [`LevelId::ZERO`] is id 0.
    LevelId
);
id_type!(
    /// An interned list of universe levels. [`LevelsId::EMPTY`] is id 0.
    LevelsId
);
id_type!(
    /// An interned expression.
    ExprId
);
id_type!(
    /// An interned natural number that does not fit in 64 bits.
    NatId
);
id_type!(
    /// An interned metadata map (`Lean.KVMap`) attached by `Expr.mdata`.
    MDataId
);
id_type!(
    /// An interned syntax tree (`Lean.Syntax`), used inside metadata values.
    SyntaxId
);

impl NameId {
    /// `Name.anonymous`.
    pub const ANONYMOUS: NameId = NameId(0);
}

impl StrId {
    /// The empty string.
    pub const EMPTY: StrId = StrId(0);
}

impl LevelId {
    /// `Level.zero`.
    pub const ZERO: LevelId = LevelId(0);
}

impl LevelsId {
    /// The empty level list.
    pub const EMPTY: LevelsId = LevelsId(0);
}

/// The id of a free variable. Its meaning is chosen by whoever creates it: the olean
/// reader and the frontend use the [`NameId`] of Lean's `FVarId` name, the kernel uses
/// its own counter in its [`crate::Local`] overlay. The two are never mixed in one store.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
#[repr(transparent)]
pub struct FVarId(pub u32);

/// The bit of a free variable that somebody else than the checker declares (a question's of
/// `Meta`'s, spec 027): the ids without it are the checker's own, opened under binders.
pub const FOREIGN_FVAR: u32 = 1 << 31;

/// How a binder was written (`Lean.BinderInfo`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[repr(u8)]
pub enum BinderInfo {
    /// `(x : α)`
    #[default]
    Default = 0,
    /// `{x : α}`
    Implicit = 1,
    /// `⦃x : α⦄`
    StrictImplicit = 2,
    /// `[x : α]`
    InstImplicit = 3,
}

impl BinderInfo {
    /// The one that Lean numbers `b`.
    pub const fn from_u8(b: u8) -> Option<BinderInfo> {
        match b {
            0..4 => Some(BinderInfo::from_bits(b)),
            _ => None,
        }
    }

    /// Decodes the two low bits.
    #[inline(always)]
    pub const fn from_bits(b: u8) -> BinderInfo {
        match b & 3 {
            0 => BinderInfo::Default,
            1 => BinderInfo::Implicit,
            2 => BinderInfo::StrictImplicit,
            _ => BinderInfo::InstImplicit,
        }
    }
}
