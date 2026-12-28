//! `grind`'s E-graph on flat tables (spec 027 FR26): nothing here knows Lean's `Obj`
//! representation, and equivalence-class nodes are dense `NodeId(u32)` indices.

pub mod ac;
pub mod comm_ring;
pub mod cutsat;
pub mod egraph;
pub mod linear;
pub mod named;
pub mod order;

pub mod shared;

/// Dense index of an E-node inside a native `grind` E-graph (`0, 1, 2, …`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub u32);

impl NodeId {
    /// Sentinel representing the absence of a node (e.g. proof-forest tree root).
    pub const NONE: Self = Self(u32::MAX);

    /// Returns `true` iff this id is not [`NodeId::NONE`].
    #[inline(always)]
    pub const fn is_some(self) -> bool {
        self.0 != u32::MAX
    }
}

impl NodeId {
    /// Index into a flat node slice.
    #[inline(always)]
    pub const fn idx(self) -> usize {
        self.0 as usize
    }
}
