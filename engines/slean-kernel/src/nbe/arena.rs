//! The worker's arenas: its values (a node and a memo each), environments, frame values and
//! spines, and the ids that name them. slean-kernel's only `unsafe` (SAFETY.md tier 1, spec 003
//! FR2) is here. An arena ([`Tiered`]) is one allocation of two parts (spec 014 DEC-22): tier 0,
//! the values a session's end keeps, at the indexes below its prefix's size, and tier 1, the
//! session's, from there. Its reads ([`Tiered::at`], [`Tiered::run_of`], and the arenas' own:
//! [`Values::node`], [`Memos::memo`], [`Memos::memo_mut`], [`EnvsView::older`], [`FrameVals::val`])
//! skip the bounds check, so an index reads its entry in one step at either tier: checked, the
//! reads cost 2–4% of a check's instructions (Init's export: +3.8%), and a tier dispatch 9% (p11,
//! Dec 20). Its pushes write past what they checked the allocation holds, and its prefix's slots
//! past tier 0's entries are reserved and never written, so never touched.
//!
//! The invariant they rely on: an id names an entry of its arena, and a run recorded in a value
//! or an environment (a spine, a frame) lies in one part of its arena, written. Ids are made only
//! here, by the arenas' pushes ([`Values::push_value`], [`Envs::push_env`], [`Tiered::push`]), or
//! read back by [`V::of_field`] and [`EnvId::of_field`] from where an earlier push's id was stored
//! (a node's or an environment's fields, a cache, the regions' undo log). An arena drops entries
//! only where nothing can hold an id of what goes: at a region's rollback, once its undo log has
//! taken every reference to the region's entries out of the caches (spec 014 FR30, checked by
//! `check_region` in debug builds and the region tests); at a session's end, which drops tier 1
//! and clears every structure that holds tier-1 ids, tier 0's memos included (`Vk::keep_t0_only`,
//! checked by `Vk::verify_t0` in debug builds and the tier tests); and at a full reset, which
//! clears every structure that holds ids (`Vk::start_session_with`).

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

    /// The id stored as `x` by a field, cache or log that holds an id one of the arenas made
    /// (the module's invariant).
    #[inline(always)]
    pub const fn of_field(x: u32) -> V {
        V(x, SEALED)
    }
}

/// The `unfold` memo of a value whose head does not unfold.
pub(crate) const NO_UNFOLD: V = V(u32::MAX - 1, SEALED);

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

/// An arena of two parts (spec 014 DEC-22): a tier-0 prefix of `base` slots, which a session's end
/// keeps, filled from index 0, and tier 1, which a session's end drops, from index `base` on. An
/// entry's index never changes; the tier of an index is whether it is below `base`. Both parts
/// live in one allocation, so an index reads its entry in one step whatever its tier; the
/// prefix's unused slots are reserved, never written, and so never touched (the allocation is
/// large enough to be its own mapping). A run of entries (a spine, a frame's values) lies in one
/// part.
pub(crate) struct Tiered<T: Copy> {
    ptr: std::ptr::NonNull<T>,
    /// Slots allocated: the prefix's and tier 1's.
    cap: usize,
    /// The prefix's slots: tier 1 starts here.
    base: usize,
    /// Tier-0 entries: `0..t0`.
    t0: usize,
    /// One past the last tier-1 entry: tier 1 is `base..end`.
    end: usize,
}

// SAFETY: a `Tiered` owns its allocation (as a `Vec` does) and holds plain data.
unsafe impl<T: Copy + Send> Send for Tiered<T> {}
// SAFETY: as above: shared references only read.
unsafe impl<T: Copy + Sync> Sync for Tiered<T> {}

impl<T: Copy> Default for Tiered<T> {
    fn default() -> Self {
        Tiered::with_capacity(0, 0)
    }
}

impl<T: Copy> Drop for Tiered<T> {
    fn drop(&mut self) {
        if self.cap > 0 && std::mem::size_of::<T>() > 0 {
            // SAFETY: allocated by `Tiered::alloc` with this layout.
            unsafe {
                std::alloc::dealloc(self.ptr.as_ptr().cast(), Self::layout(self.cap));
            }
        }
    }
}

impl<T: Copy> Tiered<T> {
    fn layout(cap: usize) -> std::alloc::Layout {
        std::alloc::Layout::array::<T>(cap).expect("the arena's size")
    }

    fn alloc(cap: usize) -> std::ptr::NonNull<T> {
        if cap == 0 || std::mem::size_of::<T>() == 0 {
            return std::ptr::NonNull::dangling();
        }
        // SAFETY: a layout of nonzero size.
        let p = unsafe { std::alloc::alloc(Self::layout(cap)) };
        match std::ptr::NonNull::new(p.cast::<T>()) {
            Some(p) => p,
            None => std::alloc::handle_alloc_error(Self::layout(cap)),
        }
    }

    /// An empty arena with a tier-0 prefix of `base` slots and room for `n` tier-1 entries.
    pub fn with_capacity(base: usize, n: usize) -> Self {
        assert!(base + n < (u32::MAX - 2) as usize, "the arena's size");
        let cap = base + n;
        Tiered {
            ptr: Self::alloc(cap),
            cap,
            base,
            t0: 0,
            end: base,
        }
    }

    /// Moves to an allocation of `cap` slots (at least `end`).
    fn realloc(&mut self, cap: usize) {
        debug_assert!(cap >= self.end);
        assert!(cap < (u32::MAX - 2) as usize, "the worker's arena is full");
        if std::mem::size_of::<T>() == 0 {
            self.cap = cap;
            return;
        }
        assert!(cap > 0, "an arena of no room");
        let p = if self.cap == 0 {
            Self::alloc(cap)
        } else {
            // SAFETY: `ptr` was allocated with `layout(self.cap)`; the new size is nonzero.
            let p = unsafe {
                std::alloc::realloc(
                    self.ptr.as_ptr().cast(),
                    Self::layout(self.cap),
                    Self::layout(cap).size(),
                )
            };
            match std::ptr::NonNull::new(p.cast::<T>()) {
                Some(p) => p,
                None => std::alloc::handle_alloc_error(Self::layout(cap)),
            }
        };
        self.ptr = p;
        self.cap = cap;
    }

    /// Whether index `i` names an entry (of either part).
    #[inline(always)]
    fn holds(&self, i: usize) -> bool {
        i < self.t0 || (self.base <= i && i < self.end)
    }

    /// The entry at index `i`, which the arena made (the module's invariant).
    #[inline(always)]
    pub fn at(&self, i: u32) -> &T {
        debug_assert!(self.holds(i as usize), "index {i} names no entry");
        // SAFETY: tier 1 (SAFETY.md): the module's invariant: `i` names an entry, written.
        unsafe { &*self.ptr.as_ptr().add(i as usize) }
    }

    /// The entry at index `i`, to update.
    #[inline(always)]
    pub fn at_mut(&mut self, i: u32) -> &mut T {
        debug_assert!(self.holds(i as usize), "index {i} names no entry");
        // SAFETY: as in [`Tiered::at`].
        unsafe { &mut *self.ptr.as_ptr().add(i as usize) }
    }

    /// The entry at index `i`, if the arena holds one there.
    pub fn get(&self, i: u32) -> Option<&T> {
        self.holds(i as usize).then(|| self.at(i))
    }

    /// The entry at index `i`, to update, if the arena holds one there.
    pub fn get_mut(&mut self, i: u32) -> Option<&mut T> {
        if self.holds(i as usize) {
            Some(self.at_mut(i))
        } else {
            None
        }
    }

    /// The run of `len` entries from index `start` (one part's).
    #[inline(always)]
    pub fn run(&self, start: u32, len: u32) -> &[T] {
        let (s, e) = (start as usize, start as usize + len as usize);
        assert!(
            (e <= self.t0) || (self.base <= s && e <= self.end),
            "a run past its part"
        );
        // SAFETY: the run lies in one part, every entry written (checked just above).
        unsafe { std::slice::from_raw_parts(self.ptr.as_ptr().add(s), len as usize) }
    }

    /// The run of `len` entries from index `start`, which an entry of the arena's owner recorded
    /// when the run was made (a spine or a frame of a value or environment found in an index):
    /// unchecked but in debug builds.
    #[inline(always)]
    pub fn run_of(&self, start: u32, len: u32) -> &[T] {
        let (s, e) = (start as usize, start as usize + len as usize);
        debug_assert!(
            (e <= self.t0) || (self.base <= s && e <= self.end),
            "a run past its part"
        );
        // SAFETY: tier 1 (SAFETY.md): the module's invariant: a recorded run lies in one part,
        // every entry written, and goes only with its owner.
        unsafe { std::slice::from_raw_parts(self.ptr.as_ptr().add(s), len as usize) }
    }

    /// Adds an entry to tier 0 (`t0`) or tier 1: its index.
    #[inline(always)]
    pub fn push(&mut self, x: T, t0: bool) -> u32 {
        let i = if t0 {
            assert!(self.t0 < self.base, "the arena's tier-0 part is full");
            self.t0 += 1;
            self.t0 - 1
        } else {
            if self.end == self.cap {
                self.realloc(self.base + 2 * (self.cap - self.base).max(8));
            }
            self.end += 1;
            self.end - 1
        };
        // SAFETY: `i < cap`, a slot of the part just grown by one.
        unsafe { self.ptr.as_ptr().add(i).write(x) };
        i as u32
    }

    /// Adds `xs` to tier 1, in one run: the index of the first.
    pub fn extend_t1(&mut self, xs: &[T]) -> u32 {
        let first = self.end;
        if self.end + xs.len() > self.cap {
            let want = (self.end + xs.len() - self.base).max(2 * (self.cap - self.base));
            self.realloc(self.base + want);
        }
        // SAFETY: `end + xs.len() <= cap`, and `xs` is no part of the arena (a shared borrow of
        // it would conflict with `&mut self`).
        unsafe {
            std::ptr::copy_nonoverlapping(xs.as_ptr(), self.ptr.as_ptr().add(self.end), xs.len());
        }
        self.end += xs.len();
        first as u32
    }

    /// Appends to tier 1 a copy of the run of `len` entries from index `start` (either part's).
    pub fn extend_t1_from_run(&mut self, start: u32, len: u32) {
        let (s, n) = (start as usize, len as usize);
        assert!(
            (s + n <= self.t0) || (self.base <= s && s + n <= self.end),
            "a run past its part"
        );
        if self.end + n > self.cap {
            let want = (self.end + n - self.base).max(2 * (self.cap - self.base));
            self.realloc(self.base + want);
        }
        // SAFETY: the source run is written (checked above) and ends at or before `end`, where
        // the copy starts: the two do not overlap; `end + n <= cap`.
        unsafe {
            let p = self.ptr.as_ptr();
            std::ptr::copy_nonoverlapping(p.add(s), p.add(self.end), n);
        }
        self.end += n;
    }

    /// Adds `xs` to tier 0, in one run, which must have room for them ([`Tiered::room0`]): the
    /// index of the first.
    pub fn extend_t0(&mut self, xs: &[T]) -> u32 {
        assert!(
            self.t0 + xs.len() <= self.base,
            "the arena's tier-0 part is full"
        );
        let first = self.t0;
        // SAFETY: `t0 + xs.len() <= base <= cap`; `xs` is no part of the arena (`&mut self`).
        unsafe {
            std::ptr::copy_nonoverlapping(xs.as_ptr(), self.ptr.as_ptr().add(self.t0), xs.len());
        }
        self.t0 += xs.len();
        first as u32
    }

    /// Appends to tier 0 a copy of the run of `len` tier-0 entries from index `start`, which must
    /// have room for them.
    pub fn extend_t0_from_run(&mut self, start: u32, len: u32) {
        let (s, n) = (start as usize, len as usize);
        assert!(s + n <= self.t0, "a tier-0 run past its part");
        assert!(self.t0 + n <= self.base, "the arena's tier-0 part is full");
        // SAFETY: the source run is written and ends at or before `t0`, where the copy starts;
        // `t0 + n <= base`.
        unsafe {
            let p = self.ptr.as_ptr();
            std::ptr::copy_nonoverlapping(p.add(s), p.add(self.t0), n);
        }
        self.t0 += n;
    }

    /// The index the next tier-1 (`t0` false) or tier-0 entry gets.
    #[inline(always)]
    pub fn next(&self, t0: bool) -> u32 {
        if t0 { self.t0 as u32 } else { self.end as u32 }
    }

    /// The index the next tier-1 entry gets: a mark for [`Tiered::truncate_to`] and
    /// [`Tiered::since`].
    #[inline(always)]
    pub fn mark(&self) -> usize {
        self.end
    }

    /// Forgets the tier-1 entries from mark `m` on.
    #[inline(always)]
    pub fn truncate_to(&mut self, m: usize) {
        debug_assert!(self.base <= m && m <= self.end);
        self.end = m;
    }

    /// The tier-1 entries from mark `m` on (a run just appended).
    #[inline(always)]
    pub fn since(&self, m: usize) -> &[T] {
        assert!(self.base <= m && m <= self.end, "a mark past tier 1");
        // SAFETY: `m..end` is written.
        unsafe { std::slice::from_raw_parts(self.ptr.as_ptr().add(m), self.end - m) }
    }

    /// The tier-1 entries.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.end - self.base
    }

    /// The tier-0 entries.
    #[inline(always)]
    pub fn len0(&self) -> usize {
        self.t0
    }

    /// The tier-0 prefix's slots (tier 1's first index).
    #[inline(always)]
    pub fn base(&self) -> usize {
        self.base
    }

    /// The tier-1 entries, in index order.
    pub fn t1(&self) -> &[T] {
        // SAFETY: `base..end` is written.
        unsafe {
            std::slice::from_raw_parts(self.ptr.as_ptr().add(self.base), self.end - self.base)
        }
    }

    /// The tier-0 entries, in index order.
    pub fn t0(&self) -> &[T] {
        // SAFETY: `0..t0` is written.
        unsafe { std::slice::from_raw_parts(self.ptr.as_ptr(), self.t0) }
    }

    /// Moves the tier-1 entries from index `start` on (a run just appended) to tier 0: the index
    /// of the first, or `None` (nothing moved) if the prefix has no room for them.
    pub fn move_to_t0(&mut self, start: u32) -> Option<u32> {
        let s = start as usize;
        assert!(self.base <= s && s <= self.end, "a run past tier 1");
        let n = self.end - s;
        if self.t0 + n > self.base {
            return None;
        }
        let first = self.t0;
        // SAFETY: `s..end` is written; `t0 + n <= base <= s`: the two runs do not overlap.
        unsafe {
            let p = self.ptr.as_ptr();
            std::ptr::copy_nonoverlapping(p.add(s), p.add(self.t0), n);
        }
        self.t0 += n;
        self.end = s;
        Some(first as u32)
    }

    /// Whether the prefix has room for `n` more entries.
    #[inline(always)]
    pub fn room0(&self, n: usize) -> bool {
        self.t0 + n <= self.base
    }

    /// Forgets every tier-1 entry (a session's end: the module's invariant).
    pub fn clear(&mut self) {
        self.end = self.base;
    }

    /// Forgets every entry of both tiers.
    pub fn clear_all(&mut self) {
        self.t0 = 0;
        self.end = self.base;
    }

    /// Forgets the tier-1 entries past the first `n` (a region's rollback: the module's
    /// invariant).
    #[inline(always)]
    pub fn truncate(&mut self, n: usize) {
        self.end = self.end.min(self.base + n);
    }

    /// Gives back the tier-1 room past `n` entries when it has room for more than `4 * n` (spec
    /// 014 FR17) and holds at most `n`; `fresh`: its entries of both tiers go (the next session
    /// starts by clearing them), and so the room past `n` goes whatever it held.
    pub fn shrink_past(&mut self, n: usize, fresh: bool) {
        if fresh {
            self.clear_all();
        }
        if self.cap - self.base > 4 * n.max(8) && self.end - self.base <= n {
            self.realloc(self.base + n.max(8));
        }
    }

    /// The heap bytes of its room: tier 1's, and the tier-0 entries' (the prefix's slots past them
    /// are never touched).
    pub fn bytes(&self) -> usize {
        (self.cap - self.base + self.t0) * std::mem::size_of::<T>()
    }
}

/// The value nodes, by id.
#[derive(Default)]
pub(crate) struct Values(pub(crate) Tiered<Node>);

/// The values' memos, one per value, pushed with them.
#[derive(Default)]
pub(crate) struct Memos(pub(crate) Tiered<Memo>);

/// The environment nodes, by id.
#[derive(Default)]
pub(crate) struct Envs(pub(crate) Tiered<EnvNode>);

/// The frames' values, each frame's in one run of one part.
#[derive(Default)]
pub(crate) struct FrameVals(pub(crate) Tiered<V>);

macro_rules! arena {
    ($t:ident, $e:ty) => {
        impl std::ops::Deref for $t {
            type Target = Tiered<$e>;
            #[inline(always)]
            fn deref(&self) -> &Tiered<$e> {
                &self.0
            }
        }

        impl std::ops::DerefMut for $t {
            #[inline(always)]
            fn deref_mut(&mut self) -> &mut Tiered<$e> {
                &mut self.0
            }
        }

        impl $t {
            /// An empty arena with a tier-0 prefix of `base` slots and room for `n` tier-1
            /// entries.
            pub fn with_capacity(base: usize, n: usize) -> $t {
                $t(Tiered::with_capacity(base, n))
            }
        }
    };
}

arena!(Values, Node);
arena!(Memos, Memo);
arena!(Envs, EnvNode);
arena!(FrameVals, V);

#[cfg(test)]
impl<T: Copy> Tiered<T> {
    /// The tier-1 entries it has room for.
    pub fn capacity(&self) -> usize {
        self.cap - self.base
    }

    /// Makes room for `n` more tier-1 entries.
    pub fn reserve(&mut self, n: usize) {
        if self.end + n > self.cap {
            self.realloc(self.end + n);
        }
    }
}

impl Values {
    /// Adds a value to tier 0 (`t0`) or tier 1: its id.
    #[inline(always)]
    pub fn push_value(&mut self, n: Node, t0: bool) -> V {
        V(self.0.push(n, t0), SEALED)
    }

    /// Value `v`'s node.
    #[inline(always)]
    pub fn node(&self, v: V) -> Node {
        *self.0.at(v.0)
    }
}

impl Memos {
    /// The memo of a value just pushed (to the value's tier).
    #[inline(always)]
    pub fn push_memo(&mut self, m: Memo, t0: bool) {
        self.0.push(m, t0);
    }

    /// Value `v`'s memo.
    #[inline(always)]
    pub fn memo(&self, v: V) -> &Memo {
        self.0.at(v.0)
    }

    /// Value `v`'s memo, to update.
    #[inline(always)]
    pub fn memo_mut(&mut self, v: V) -> &mut Memo {
        self.0.at_mut(v.0)
    }
}

impl Envs {
    /// Adds an environment to tier 0 (`t0`) or tier 1: its id.
    #[inline(always)]
    pub fn push_env(&mut self, n: EnvNode, t0: bool) -> EnvId {
        EnvId(self.0.push(n, t0), SEALED)
    }

    /// The environments, for a lookup's walk (taken once).
    #[inline(always)]
    pub fn view(&self) -> EnvsView<'_> {
        EnvsView(&self.0)
    }
}

/// The environments, taken once for a lookup's walk ([`Envs::view`]).
#[derive(Clone, Copy)]
pub(crate) struct EnvsView<'a>(&'a Tiered<EnvNode>);

impl<'a> EnvsView<'a> {
    /// Environment `e`.
    #[inline(always)]
    pub fn get(self, e: EnvId) -> &'a EnvNode {
        self.0.at(e.0)
    }

    /// Environment `e`, which an environment already read (and so in the arena) refers to.
    #[inline(always)]
    pub fn older(self, e: EnvId) -> &'a EnvNode {
        self.0.at(e.0)
    }
}

impl FrameVals {
    /// Adds a frame's value to tier 1 (a frame's values are appended there, then looked up,
    /// [`super::Vk::frame_at`]).
    #[inline(always)]
    pub fn push_val(&mut self, v: V) {
        self.0.push(v, false);
    }

    /// Adds frame values to tier 1.
    pub fn extend(&mut self, vs: impl IntoIterator<Item = V>) {
        for v in vs {
            self.0.push(v, false);
        }
    }

    /// Adds frame values to tier 1.
    pub fn extend_from_slice(&mut self, vs: &[V]) {
        self.0.extend_t1(vs);
    }

    /// The value at index `at`, inside the run of a frame of the arena (a frame's values
    /// `head..head + len` are pushed when it is made, and go only with it).
    #[inline(always)]
    pub fn val(&self, at: u32) -> V {
        *self.0.at(at)
    }
}

#[cfg(test)]
mod tests {
    use super::Tiered;

    /// spec 014 DEC-22: an arena's tier-0 entries take the indexes below its prefix's size and
    /// tier 1's the indexes from there; a session's end drops tier 1 alone, a run moved to tier 0
    /// reads back there, and the arena's room grows with tier 1 alone.
    #[test]
    fn tiers_keep_their_indexes() {
        let mut a: Tiered<u32> = Tiered::with_capacity(16, 2);
        let t0: Vec<u32> = (0..3).map(|x| a.push(100 + x, true)).collect();
        assert_eq!(t0, [0, 1, 2]);
        let t1: Vec<u32> = (0..20).map(|x| a.push(200 + x, false)).collect();
        assert_eq!(t1[0], 16, "tier 1 starts past the prefix");
        assert_eq!(*a.at(1), 101);
        assert_eq!(*a.at(t1[19]), 219, "tier 1 grew past its room");
        assert_eq!(a.run(16, 3), [200, 201, 202]);
        let m = a.mark();
        a.extend_t1(&[7, 8, 9]);
        assert_eq!(
            a.move_to_t0(m as u32),
            Some(3),
            "the run moved behind tier 0's entries"
        );
        assert_eq!(a.t0(), [100, 101, 102, 7, 8, 9]);
        assert_eq!(a.len(), 20, "the moved run left tier 1");
        a.extend_t0_from_run(3, 3);
        assert_eq!(a.run_of(6, 2), [7, 8]);
        assert_eq!(
            a.move_to_t0(a.mark() as u32),
            Some(9),
            "an empty run moves anywhere"
        );
        let m = a.mark();
        a.extend_t1(&[1; 8]);
        assert_eq!(
            a.move_to_t0(m as u32),
            None,
            "the prefix has no room for the run"
        );
        assert_eq!(a.len(), 28, "a run tier 0 has no room for stays in tier 1");
        a.clear();
        assert_eq!((a.len0(), a.len()), (9, 0), "a session's end keeps tier 0");
        assert_eq!(*a.at(4), 8);
        a.clear_all();
        assert_eq!((a.len0(), a.len()), (0, 0));
        assert_eq!(a.push(5, false), 16);
    }

    /// spec 014 FR17: an arena given to the next worker gives back its room past what a normal
    /// session needs, whatever it held (alloc-proof's audit, TT-2), and its entries go.
    #[test]
    fn a_fresh_shrink_gives_the_room_back() {
        let mut a: Tiered<u32> = Tiered::with_capacity(4, 2);
        a.push(1, true);
        for x in 0..10_000 {
            a.push(x, false);
        }
        a.shrink_past(16, false);
        assert!(
            a.capacity() >= 10_000,
            "a session's entries keep their room"
        );
        a.shrink_past(16, true);
        assert!(a.capacity() <= 64, "room {}", a.capacity());
        assert_eq!((a.len0(), a.len()), (0, 0));
    }
}
