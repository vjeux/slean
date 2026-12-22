//! The worker's arenas: its values (a node and a memo each), environments and frame values,
//! and the ids that name them. slean-kernel's only `unsafe` (SAFETY.md tier 1, spec 003 FR2) is
//! here: the five reads the evaluator makes most ([`Values::node`], [`Memos::memo`],
//! [`Memos::memo_mut`], [`EnvsView::older`], [`FrameVals::at`]) skip the bounds check. Checked, they
//! cost 2–4% of a check's instructions (Init's export: +3.8%).
//!
//! The invariant they rely on: an id names an entry of its arena. Ids are made only here, by
//! the arenas' pushes ([`Values::push`], [`Envs::push`]), or read back by [`V::of_field`] and
//! [`EnvId::of_field`] from where an earlier push's id was stored (a node's or an environment's
//! fields, a cache, the regions' undo log). An arena shrinks only where nothing can hold an id
//! of what goes: at a region's rollback, once its undo log has taken every reference to the
//! region's entries out of the caches (spec 014 FR30, checked by `check_region` in debug
//! builds and the region tests), and between sessions, which clear every structure that holds
//! ids (`Vk::start_session`).

use super::value::{EnvNode, Memo, Node};

/// What makes an id's constructor this module's alone: an id's index is read as `.0` anywhere
/// (a plain field read; a method call in its place cost 0.4% of a check's instructions, from the
/// inlining it changed), but only this module can make one, as nothing outside it can make a
/// `Sealed`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub(crate) struct Sealed(());

const SEALED: Sealed = Sealed(());

/// A value id (an index into the worker's value arena).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub(crate) struct V(pub(crate) u32, Sealed);

impl Default for V {
    /// What an empty slot of a memo table (`MemoMap`) holds; never read as an id.
    fn default() -> V {
        V(0, SEALED)
    }
}

impl V {
    /// "No value": an unset memo.
    pub const NONE: V = V(u32::MAX, SEALED);

    #[inline(always)]
    pub fn is_none(self) -> bool {
        self.0 == u32::MAX
    }

    /// Whether it is a value's id: neither unset nor a mark a memo field holds ([`NO_UNFOLD`],
    /// [`CHEAP`]).
    #[inline(always)]
    pub fn is_value(self) -> bool {
        self.0 < u32::MAX - 1
    }

    /// The id stored as `x` by a field, cache or log that holds an id one of the arenas made
    /// (the module's invariant).
    #[inline(always)]
    pub const fn of_field(x: u32) -> V {
        V(x, SEALED)
    }
}

/// The `unfold` memo of a value whose head does not unfold.
pub(crate) const NO_UNFOLD: V = V(u32::MAX - 1, SEALED);

/// The `whnf_core` memo of a value a comparison reduced with `cheap_proj` as far as a projection,
/// its full form not found yet (spec 014 FR85).
pub(crate) const CHEAP: V = V(u32::MAX - 1, SEALED);

/// An environment id: a hash-consed list of values, the innermost bound variable first.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct EnvId(pub(crate) u32, Sealed);

impl EnvId {
    /// The empty environment.
    pub const EMPTY: EnvId = EnvId(0, SEALED);

    /// The id stored as `x` by a field, cache or log that holds an id the arena made.
    #[inline(always)]
    pub const fn of_field(x: u32) -> EnvId {
        EnvId(x, SEALED)
    }
}

/// The value nodes, in id order.
#[derive(Default)]
pub(crate) struct Values(Vec<Node>);

/// The values' memos, one per value, pushed with them.
#[derive(Default)]
pub(crate) struct Memos(Vec<Memo>);

/// The environment nodes, in id order.
#[derive(Default)]
pub(crate) struct Envs(Vec<EnvNode>);

/// The frames' values, each frame's in one run.
#[derive(Default)]
pub(crate) struct FrameVals(Vec<V>);

macro_rules! arena {
    ($t:ident, $e:ty) => {
        impl std::ops::Deref for $t {
            type Target = [$e];
            #[inline(always)]
            fn deref(&self) -> &[$e] {
                &self.0
            }
        }

        impl std::ops::DerefMut for $t {
            #[inline(always)]
            fn deref_mut(&mut self) -> &mut [$e] {
                &mut self.0
            }
        }

        impl $t {
            /// An empty arena with room for `n` entries.
            pub fn with_capacity(n: usize) -> $t {
                $t(Vec::with_capacity(n))
            }

            /// Forgets every entry (a session's end: the module's invariant).
            pub fn clear(&mut self) {
                self.0.clear();
            }

            /// Forgets the entries from `n` on (a region's rollback, or a run just pushed and
            /// found already held: the module's invariant).
            #[inline(always)]
            pub fn truncate(&mut self, n: usize) {
                self.0.truncate(n);
            }

            /// Gives back the room past `n` entries when it has room for more than `4 * n`
            /// (spec 014 FR17); `fresh`: makes a new arena with room for `n` instead.
            pub fn shrink_past(&mut self, n: usize, fresh: bool) {
                if self.0.capacity() > 4 * n {
                    if fresh {
                        self.0 = Vec::with_capacity(n);
                    } else {
                        self.0.shrink_to(n);
                    }
                }
            }

            /// The heap bytes of its room.
            pub fn bytes(&self) -> usize {
                self.0.capacity() * std::mem::size_of::<$e>()
            }
        }
    };
}

arena!(Values, Node);
arena!(Memos, Memo);
arena!(Envs, EnvNode);
arena!(FrameVals, V);

#[cfg(test)]
impl Values {
    /// The values it has room for.
    pub fn capacity(&self) -> usize {
        self.0.capacity()
    }

    /// Makes room for `n` more values.
    pub fn reserve(&mut self, n: usize) {
        self.0.reserve(n);
    }
}

#[cfg(test)]
impl Memos {
    /// The memos it has room for.
    pub fn capacity(&self) -> usize {
        self.0.capacity()
    }

    /// Makes room for `n` more memos.
    pub fn reserve(&mut self, n: usize) {
        self.0.reserve(n);
    }
}

#[cfg(test)]
impl Envs {
    /// The environments it has room for.
    pub fn capacity(&self) -> usize {
        self.0.capacity()
    }

    /// Makes room for `n` more environments.
    pub fn reserve(&mut self, n: usize) {
        self.0.reserve(n);
    }
}

impl Values {
    /// Adds a value: its id.
    #[inline(always)]
    pub fn push(&mut self, n: Node) -> V {
        let id = self.0.len() as u32;
        self.0.push(n);
        V(id, SEALED)
    }

    /// Value `v`'s node.
    #[inline(always)]
    pub fn node(&self, v: V) -> Node {
        debug_assert!((v.0 as usize) < self.0.len());
        // SAFETY: tier 1 (SAFETY.md): the module's invariant: `v` names one of the values.
        unsafe { *self.0.get_unchecked(v.0 as usize) }
    }
}

impl Memos {
    /// The memo of a value just pushed.
    #[inline(always)]
    pub fn push(&mut self, m: Memo) {
        self.0.push(m);
    }

    /// Value `v`'s memo.
    #[inline(always)]
    pub fn memo(&self, v: V) -> &Memo {
        debug_assert!((v.0 as usize) < self.0.len());
        // SAFETY: as in [`Values::node`]: the memos are pushed with the values, one each.
        unsafe { self.0.get_unchecked(v.0 as usize) }
    }

    /// Value `v`'s memo, to update.
    #[inline(always)]
    pub fn memo_mut(&mut self, v: V) -> &mut Memo {
        debug_assert!((v.0 as usize) < self.0.len());
        // SAFETY: as in [`Memos::memo`].
        unsafe { self.0.get_unchecked_mut(v.0 as usize) }
    }
}

impl Envs {
    /// Adds an environment: its id.
    #[inline(always)]
    pub fn push(&mut self, n: EnvNode) -> EnvId {
        let id = self.0.len() as u32;
        self.0.push(n);
        EnvId(id, SEALED)
    }

    /// The environments, for a lookup's walk (their slice, taken once).
    #[inline(always)]
    pub fn view(&self) -> EnvsView<'_> {
        EnvsView(&self.0)
    }
}

/// The environments' slice, taken once for a lookup's walk ([`Envs::view`]).
#[derive(Clone, Copy)]
pub(crate) struct EnvsView<'a>(&'a [EnvNode]);

impl<'a> EnvsView<'a> {
    /// Environment `e`.
    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // an id this arena minted
    pub fn get(self, e: EnvId) -> &'a EnvNode {
        &self.0[e.0 as usize]
    }

    /// Environment `e`, which an environment already read (and so in the arena) refers to:
    /// every environment refers only to older ones.
    #[inline(always)]
    pub fn older(self, e: EnvId) -> &'a EnvNode {
        debug_assert!((e.0 as usize) < self.0.len());
        // SAFETY: tier 1 (SAFETY.md): the module's invariant: `e` names one of the environments.
        unsafe { self.0.get_unchecked(e.0 as usize) }
    }
}

impl FrameVals {
    /// Adds a frame's value.
    #[inline(always)]
    pub fn push(&mut self, v: V) {
        self.0.push(v);
    }

    /// Adds frame values.
    pub fn extend(&mut self, vs: impl IntoIterator<Item = V>) {
        self.0.extend(vs);
    }

    /// Adds frame values.
    pub fn extend_from_slice(&mut self, vs: &[V]) {
        self.0.extend_from_slice(vs);
    }

    /// The value at `at`, inside the run of a frame in the arena (a frame's values
    /// `head..head + len` are pushed when it is made, and go only with it).
    #[inline(always)]
    pub fn at(&self, at: usize) -> V {
        debug_assert!(at < self.0.len());
        // SAFETY: tier 1 (SAFETY.md): the module's invariant: `at` is inside a frame of the arena.
        unsafe { *self.0.get_unchecked(at) }
    }
}
