//! Port of Lean v4.37.0's `src/kernel/expr_eq_fn.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): structural equality of expressions, `Expr.eqv` (binder names and infos
//! ignored) and `Expr.equal` (compared), with a cache of pairs of shared subterms.

use crate::abi::add_heartbeats;
use crate::level::level_eq;
use crate::obj::*;
use lean_obj::{LString, Value};
use slean_base::mem::{for_the_process, with_room};
use std::cell::RefCell;

/// C++ `expr_eq_fn`'s `cache`: the pairs of shared subterms a comparison has met (a pair met again
/// is equal or being compared, so it is not compared again). Open addressing with linear probing
/// over a power-of-two table, emptied by starting a new generation (each slot records the
/// generation that filled it): a pooled table keeps its capacity at no cost, so a comparison of
/// large terms does not regrow its set from empty (grind_cases_next spent 32% of its cycles in
/// hashbrown's insert and rehash for these pairs). The caching decisions are unchanged.
struct PairCache {
    slots: Vec<PairSlot>,
    /// `64 - log2(slots.len())`: a pair's hash keeps its top bits.
    shift: u32,
    generation: u32,
    len: usize,
}

#[derive(Clone, Copy, Default)]
struct PairSlot {
    a: usize,
    b: usize,
    generation: u32,
}

impl PairCache {
    const MIN_SLOTS: usize = 64;

    fn new() -> Self {
        PairCache {
            slots: vec![PairSlot::default(); Self::MIN_SLOTS],
            shift: 64 - Self::MIN_SLOTS.trailing_zeros(),
            generation: 1,
            len: 0,
        }
    }

    #[inline]
    fn index(&self, a: usize, b: usize) -> usize {
        // Objects are at least 8-byte aligned; Fibonacci hashing of the mixed addresses.
        let h = ((a as u64) >> 3) ^ ((b as u64) >> 3).rotate_left(29);
        (h.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.shift) as usize
    }

    /// Inserts `(a, b)`: whether it was not there yet (hashbrown's `insert`).
    #[inline]
    fn insert(&mut self, a: usize, b: usize) -> bool {
        // At most three quarters full.
        if 4 * (self.len + 1) > 3 * self.slots.len() {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut i = self.index(a, b);
        loop {
            let s = &mut self.slots[i];
            if s.generation != self.generation {
                *s = PairSlot {
                    a,
                    b,
                    generation: self.generation,
                };
                self.len += 1;
                return true;
            }
            if s.a == a && s.b == b {
                return false;
            }
            i = (i + 1) & mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let n = self.slots.len() * 2;
        let new = for_the_process(|| vec![PairSlot::default(); n]);
        let old = std::mem::replace(&mut self.slots, new);
        let live = self.generation;
        self.shift = 64 - n.trailing_zeros();
        self.generation = 1;
        self.len = 0;
        for s in old {
            if s.generation == live {
                self.insert(s.a, s.b);
            }
        }
    }

    /// Empties the table, keeping its capacity.
    fn clear(&mut self) {
        self.len = 0;
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            // Every 2^32 - 1 generations: no slot may claim the restarted ones.
            self.slots.fill(PairSlot::default());
            self.generation = 1;
        }
    }
}

thread_local! {
    /// The emptied pair caches of finished comparisons, reused by the next ones (a stack, as
    /// replace.rs pools its caches).
    static EQ_CACHES: RefCell<Vec<PairCache>> = const { RefCell::new(Vec::new()) };
}

/// A cache above this many slots (24 bytes each) is freed instead of pooled.
const POOLED_CACHE_SLOTS: usize = 1 << 16;

/// A pooled pair cache, else a new one. Out of line, as [`return_cache`]: most comparisons never
/// make a cache, and inlined pool code slowed their common path (big_omega +0.4%).
#[cold]
#[inline(never)]
fn take_cache() -> PairCache {
    EQ_CACHES
        .try_with(|p| p.borrow_mut().pop())
        .ok()
        .flatten()
        .unwrap_or_else(|| for_the_process(PairCache::new))
}

/// A finished comparison's cache back to the pool, emptied (freed when above
/// [`POOLED_CACHE_SLOTS`]).
#[cold]
#[inline(never)]
fn return_cache(mut cache: PairCache) {
    if cache.slots.len() <= POOLED_CACHE_SLOTS {
        cache.clear();
        // During thread teardown the pool may be gone: the set is then just freed.
        let _ = EQ_CACHES.try_with(|p| with_room(&mut *p.borrow_mut()).push(cache));
    }
}

/// Equal pairs of large distinct expressions met by earlier comparisons, so that comparing the
/// same pair again (or a pair containing it) stops there instead of walking both terms: Simp's
/// `e == r.expr` and the `inferType` cache's key test compare equal but distinct copies of large
/// terms bottom-up, each comparison re-walking the subterms the previous ones found equal
/// (grind_cases_next: about 300 µs per comparison, quadratic in the term).
///
/// spec 027, equality answers as Lean's: equality is a pure function, and each entry holds a
/// reference to both expressions, so neither address can be reused (nor either object updated in
/// place) while it is recorded; a hit answers as the walk would. The heartbeats the walk counted
/// are counted again on a hit, as the C++ would by walking again.
///
/// Only walks of nodes at least [`MEMO_MIN_DEPTH`] deep that compared at least [`MEMO_MIN_COST`]
/// nodes are recorded, only one node in eight (by hash), so a walk over equal copies meets a
/// recorded pair within a few levels while the memo holds an eighth of the pairs, and only the
/// second time a pair is found equal ([`SEEN`]). One memo per
/// mode (`Expr.eqv`, `Expr.equal`) per thread, made on its first entry, doubling from
/// [`MEMO_MIN_SLOTS`] to [`MEMO_SLOTS`] slots, emptied when three quarters full at that size.
///
/// Released (spec 010 FR24) when a task manager worker goes idle and when its thread ends its Lean
/// code. Kept in a [`Kept`](slean_rt::containers::regions::Kept): forgotten instead if regions were
/// unmapped since it was filled (spec 003 FR17: an address may then be reused, and a release would
/// read unmapped memory). The thread-local itself is never dropped, so no reference count is
/// touched after the runtime finalized (the main thread's exit).
struct EqMemo {
    slots: Vec<Option<MemoEntry>>,
    len: usize,
}

struct MemoEntry {
    a: Expr,
    b: Expr,
    /// The node comparisons the walk counted (its heartbeats).
    cost: u64,
}

/// Expressions shallower than this are cheap to walk again: not memoized.
const MEMO_MIN_DEPTH: u64 = 12;
/// Walks that compared fewer nodes than this are cheap to redo: not memoized (a pair compared
/// once costs only its entry).
const MEMO_MIN_COST: u64 = 256;
/// The slots a memo starts with.
const MEMO_MIN_SLOTS: usize = 1 << 8;
/// The slots a memo doubles up to.
const MEMO_SLOTS: usize = 1 << 13;
/// Linear probing stops after this many slots (a miss).
const MEMO_PROBES: usize = 8;

impl EqMemo {
    fn new() -> Self {
        EqMemo {
            slots: (0..MEMO_MIN_SLOTS).map(|_| None).collect(),
            len: 0,
        }
    }

    #[inline]
    fn index(&self, a: usize, b: usize) -> usize {
        let h = ((a as u64) >> 3) ^ ((b as u64) >> 3).rotate_left(29);
        let bits = self.slots.len().trailing_zeros();
        (h.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - bits)) as usize
    }

    /// The recorded walk's cost when `(a, b)` was found equal.
    fn get(&self, a: &Expr, b: &Expr) -> Option<u64> {
        let (pa, pb) = (a.obj().addr(), b.obj().addr());
        let mask = self.slots.len() - 1;
        let mut i = self.index(pa, pb);
        for _ in 0..MEMO_PROBES {
            match &self.slots[i] {
                None => return None,
                Some(e) if e.a.obj().addr() == pa && e.b.obj().addr() == pb => return Some(e.cost),
                Some(_) => {}
            }
            i = (i + 1) & mask;
        }
        None
    }

    /// Places `entry` in the first free slot of its probe sequence (dropped there is none).
    fn place(&mut self, entry: MemoEntry) -> Option<MemoEntry> {
        let mask = self.slots.len() - 1;
        let mut i = self.index(entry.a.obj().addr(), entry.b.obj().addr());
        for _ in 0..MEMO_PROBES {
            if self.slots[i].is_none() {
                self.slots[i] = Some(entry);
                self.len += 1;
                return None;
            }
            i = (i + 1) & mask;
        }
        Some(entry)
    }

    /// Records `(a, b)`. A memo three quarters full doubles, up to [`MEMO_SLOTS`]; at that size it
    /// is emptied instead (its entries returned, to be released outside the caller's borrow): the
    /// comparisons that need it are under way, so the pairs they recorded last are the ones to
    /// keep.
    fn insert(&mut self, a: &Expr, b: &Expr, cost: u64) -> Vec<MemoEntry> {
        let mut released = Vec::new();
        if 4 * (self.len + 1) > 3 * self.slots.len() {
            let n = self.slots.len();
            let grow = n < MEMO_SLOTS;
            let old = std::mem::replace(
                &mut self.slots,
                (0..if grow { 2 * n } else { n }).map(|_| None).collect(),
            );
            self.len = 0;
            for e in old.into_iter().flatten() {
                if grow {
                    released.extend(self.place(e));
                } else {
                    released.push(e);
                }
            }
        }
        released.extend(self.place(MemoEntry {
            a: a.clone(),
            b: b.clone(),
            cost,
        }));
        released
    }
}

type MemoCell = RefCell<slean_rt::containers::regions::Kept<EqMemo>>;

thread_local! {
    /// [`EqMemo`]s: `Expr.eqv`'s, then `Expr.equal`'s. Never dropped (see [`EqMemo`]).
    static EQ_MEMOS: std::mem::ManuallyDrop<[MemoCell; 2]> = const {
        std::mem::ManuallyDrop::new([
            RefCell::new(slean_rt::containers::regions::Kept::empty()),
            RefCell::new(slean_rt::containers::regions::Kept::empty()),
        ])
    };
    /// Whether this thread registered [`release_at_thread_end`].
    static MEMO_AT_THREAD_END: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Fingerprints of the pairs of large distinct expressions comparisons found equal, by address:
/// a pair is recorded in the memo (with its references) the second time it is found equal, so a
/// pair compared once pins nothing (riscv-ast: +4% peak memory when every such pair was kept).
/// A fingerprint collision only records a pair early; answers come from the memo's entries.
const SEEN_SLOTS: usize = 1 << 13;

thread_local! {
    static SEEN: RefCell<Option<Box<[u64]>>> = const { RefCell::new(None) };
}

/// Whether `(a, b)` was found equal before (by fingerprint), recording it.
#[cold]
#[inline(never)]
fn seen_before(a: &Expr, b: &Expr) -> bool {
    let (pa, pb) = (a.obj().addr() as u64, b.obj().addr() as u64);
    let h = ((pa >> 3) ^ (pb >> 3).rotate_left(29)).wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    let i = (h >> (64 - SEEN_SLOTS.trailing_zeros())) as usize;
    SEEN.try_with(|s| {
        let Ok(mut s) = s.try_borrow_mut() else {
            return false;
        };
        let new = || for_the_process(|| vec![0u64; SEEN_SLOTS].into_boxed_slice());
        let t = s.get_or_insert_with(new);
        let seen = t[i] == h;
        t[i] = h;
        seen
    })
    .unwrap_or(false)
}

/// `approxDepth`, of the data word.
#[inline(always)]
fn approx_depth(data: u64) -> u64 {
    slean_base::term_data::expr_depth(data)
}

#[cold]
#[inline(never)]
fn memo_get(mode: usize, a: &Expr, b: &Expr) -> Option<u64> {
    EQ_MEMOS
        .try_with(|m| {
            m[mode]
                .try_borrow_mut()
                .ok()
                .and_then(|mut k| k.get().and_then(|m| m.get(a, b)))
        })
        .ok()
        .flatten()
}

#[cold]
#[inline(never)]
fn memo_insert(mode: usize, a: &Expr, b: &Expr, cost: u64) {
    static IDLE: slean_base::sync::Once = slean_base::sync::Once::new();
    IDLE.call_once(|| slean_rt::task::on_worker_idle(release_eq_memos));
    if let Ok(false) = MEMO_AT_THREAD_END.try_with(|c| c.replace(true)) {
        slean_rt::init::register_thread_finalizer(release_at_thread_end, std::ptr::null_mut());
    }
    // (what goes for it may lie in a region that another thread frees: that waits, spec 003 FR17)
    slean_base::regions::reading(|| memo_put(mode, a, b, cost));
}

/// [`memo_insert`]'s entry, put in.
fn memo_put(mode: usize, a: &Expr, b: &Expr, cost: u64) {
    let released = EQ_MEMOS
        .try_with(|m| {
            let Ok(mut k) = m[mode].try_borrow_mut() else {
                return None;
            };
            match k.get_mut() {
                Some(memo) => Some((memo.insert(a, b, cost), None)),
                None => {
                    let mut memo = EqMemo::new();
                    let released = memo.insert(a, b, cost);
                    Some((released, Some(k.replace(memo))))
                }
            }
        })
        .ok()
        .flatten();
    // (outside the borrow)
    drop(released);
}

/// spec 010 FR24: releases this thread's equality memos (a task manager worker going idle, the end
/// of the thread's Lean code).
pub fn release_eq_memos() {
    let taken = EQ_MEMOS
        .try_with(|m| {
            m.iter()
                .map(|c| {
                    c.try_borrow_mut()
                        .map(|mut k| std::mem::take(&mut *k))
                        .unwrap_or_default()
                })
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    drop(taken);
}

extern "C" fn release_at_thread_end(_: *mut core::ffi::c_void) {
    release_eq_memos();
}

lean_obj::import! {
    /// `DataValue.beqExp` (`src/Lean/Data/KVMap.lean`): owned arguments.
    fn lean_data_value_beq(a: ObjRef, b: ObjRef) -> bool = "lean_data_value_beq";
}

/// C++ `literal == literal`: `natVal` (tag 0) or `strVal` (tag 1), by value.
fn lit_eq(a: &ObjRef, b: &ObjRef) -> bool {
    if a.ctor_tag() != b.ctor_tag() {
        return false;
    }
    if a.ctor_tag() == 1 {
        LString::cast_ref(a.field(0)).as_bytes() == LString::cast_ref(b.field(0)).as_bytes()
    } else {
        nat_eq(a.field(0), b.field(0))
    }
}

/// C++ `data_value == data_value` (`src/util/kvmap.cpp`).
fn data_value_eq(a: &ObjRef, b: &ObjRef) -> bool {
    if a.ptr_eq(b) {
        return true;
    }
    lean_data_value_beq(a.clone(), b.clone())
}

/// C++ `kvmap == kvmap`: `list_ref` equality of `(Name × DataValue)` pairs.
pub fn kvmap_eq(l1: &ObjRef, l2: &ObjRef) -> bool {
    let (mut it1, mut it2) = (l1, l2);
    while !it1.is_scalar() && !it2.is_scalar() {
        if it1.ptr_eq(it2) {
            return true;
        }
        let (h1, h2) = (it1.field(0), it2.field(0));
        if !(name_eq(h1.field(0), h2.field(0)) && data_value_eq(h1.field(1), h2.field(1))) {
            return false;
        }
        it1 = it1.field(1);
        it2 = it2.field(1);
    }
    it1.is_scalar() && it2.is_scalar()
}

/// C++ `compare(levels, levels, ==)`, stopping at a common tail: lists are immutable, so the
/// same cons cell (the same list, or both nil) is equal from there (the C++ compares each level,
/// each a pointer test then). The result is the same.
fn levels_eq(l1: &ObjRef, l2: &ObjRef) -> bool {
    let (mut it1, mut it2) = (l1, l2);
    loop {
        if it1.ptr_eq(it2) {
            return true;
        }
        if it1.is_scalar() || it2.is_scalar() {
            return false;
        }
        if !level_eq(Level::of(it1.field(0)), Level::of(it2.field(0))) {
            return false;
        }
        it1 = it1.field(1);
        it2 = it2.field(1);
    }
}

/// The panic of an `app` node without its two fields (a malformed term), out of line.
#[cold]
#[inline(never)]
fn bad_app() -> ! {
    panic!("expr_eq: an app node without two fields")
}

/// C++ `expr_eq_fn<CompareBinderInfo>`.
struct ExprEq<const COMPARE_BINDER_INFO: bool> {
    cache: Option<PairCache>,
    counter: u64,
    /// The memo's answers this comparison read: a walk that read one is not recorded (below).
    memo_hits: u64,
}

impl<const COMPARE_BINDER_INFO: bool> ExprEq<COMPARE_BINDER_INFO> {
    fn new() -> Self {
        ExprEq {
            cache: None,
            counter: 0,
            memo_hits: 0,
        }
    }

    fn check_cache(&mut self, a: &Expr, b: &Expr) -> bool {
        if !a.is_shared() || !b.is_shared() {
            return false;
        }
        let cache = self.cache.get_or_insert_with(take_cache);
        !cache.insert(a.obj().addr(), b.obj().addr())
    }

    /// A child comparison: the pointer test inline, the rest out of line ([`Self::apply_node`]), so
    /// the many children that are the same object cost no call (most of a cache key's subterms
    /// are shared with the key it is compared with).
    #[inline(always)]
    fn child(&mut self, a: &Expr, b: &Expr) -> bool {
        a.ptr_eq(b) || self.apply_node(a, b, false)
    }

    fn apply(&mut self, a: &Expr, b: &Expr, root: bool) -> bool {
        a.ptr_eq(b) || self.apply_node(a, b, root)
    }

    /// [`Self::apply`] on two different objects.
    fn apply_node(&mut self, a: &Expr, b: &Expr, root: bool) -> bool {
        let (na, nb) = (ExprNode::of(a), ExprNode::of(b));
        // C++ `hash(a) != hash(b)`: the low 32 bits of the data words.
        if na.data as u32 != nb.data as u32 {
            return false;
        }
        if na.kind != nb.kind {
            return false;
        }
        let (fa, fb) = (na.fields, nb.fields);
        match na.kind {
            ExprKind::BVar => return nat_eq(&fa[0], &fb[0]),
            ExprKind::Lit => return lit_eq(&fa[0], &fb[0]),
            ExprKind::MVar | ExprKind::FVar => return name_eq(&fa[0], &fb[0]),
            ExprKind::Sort => {
                return level_eq(Level::of(&fa[0]), Level::of(&fb[0]));
            }
            _ => {}
        }
        let big = approx_depth(na.data) >= MEMO_MIN_DEPTH && (na.data as u32) & 7 == 0;
        let mode = COMPARE_BINDER_INFO as usize;
        // The walk's own cache first, as the C++ checks it before counting a node: a pair met again
        // in this comparison costs nothing, whether its first meeting walked it or read the memo.
        if !root && self.check_cache(a, b) {
            return true;
        }
        if big && let Some(cost) = memo_get(mode, a, b) {
            self.counter += cost;
            self.memo_hits += 1;
            return true;
        }
        if big {
            let (start, hits) = (self.counter, self.memo_hits);
            let r = self.walk(a, b, na, nb);
            let cost = self.counter - start;
            // Only a walk that read no memo answer is recorded: its count is the C++ walk's. One
            // that read some counted their recorded walks whole, overlapping wherever the pairs
            // share subterms (the C++ walk counts a shared pair once), and recording that sum
            // compounded it at every level of a term built in rounds (unfolded hash rounds charged
            // trillions of heartbeats in a second, spec 001 FR2's deterministic timeouts).
            if r && self.memo_hits == hits && cost >= MEMO_MIN_COST && seen_before(a, b) {
                memo_insert(mode, a, b, cost);
            }
            return r;
        }
        self.walk(a, b, na, nb)
    }

    /// [`Self::apply_node`]'s structural walk of two non-leaf nodes of the same hash and kind.
    #[inline(always)]
    fn walk(&mut self, a: &Expr, b: &Expr, na: ExprNode<'_>, nb: ExprNode<'_>) -> bool {
        let (fa, fb) = (na.fields, nb.fields);
        // Comparisons that allocate nothing still count, like in the C++: they are added to the
        // heartbeats when the comparison ends.
        self.counter += 1;
        match na.kind {
            ExprKind::BVar | ExprKind::Lit | ExprKind::MVar | ExprKind::FVar | ExprKind::Sort => {
                unreachable!()
            }
            ExprKind::MData => self.child(na.expr(1), nb.expr(1)) && kvmap_eq(&fa[0], &fb[0]),
            ExprKind::Proj => {
                self.child(na.expr(2), nb.expr(2))
                    && name_eq(&fa[0], &fb[0])
                    && nat_eq(&fa[1], &fb[1])
            }
            ExprKind::Const => name_eq(&fa[0], &fb[0]) && levels_eq(&fa[1], &fb[1]),
            ExprKind::App => {
                let ([a_f, a_a], [b_f, b_a]) = (fa, fb) else {
                    bad_app()
                };
                if !self.child(Expr::cast_ref(a_a), Expr::cast_ref(b_a)) {
                    return false;
                }
                let (mut curr_a, mut curr_b) = (Expr::cast_ref(a_f), Expr::cast_ref(b_f));
                loop {
                    // The rest of both spines is one object: equal, and the C++ walk down it
                    // would count and cache nothing (each argument stops at its pointer test).
                    if curr_a.ptr_eq(curr_b) {
                        return true;
                    }
                    let nca = ExprNode::of(curr_a);
                    if nca.kind != ExprKind::App {
                        break;
                    }
                    let ncb = ExprNode::of(curr_b);
                    if ncb.kind != ExprKind::App {
                        return false;
                    }
                    let ([ca_f, ca_a], [cb_f, cb_a]) = (nca.fields, ncb.fields) else {
                        bad_app()
                    };
                    if !self.child(Expr::cast_ref(ca_a), Expr::cast_ref(cb_a)) {
                        return false;
                    }
                    curr_a = Expr::cast_ref(ca_f);
                    curr_b = Expr::cast_ref(cb_f);
                }
                self.child(curr_a, curr_b)
            }
            // The binder's name first: a hash doesn't tell it, so a cache whose keys are compared so has all terms that differ
            // in names alone in one list (`fun x✝ => …`, with another macro scope each time a term is elaborated), and goes
            // through it. (The C++ asks for the name last.)
            ExprKind::Lambda | ExprKind::Pi => {
                (!COMPARE_BINDER_INFO || name_eq(&fa[0], &fb[0]))
                    && (!COMPARE_BINDER_INFO || a.binding_info() == b.binding_info())
                    && self.child(na.expr(1), nb.expr(1))
                    && self.child(na.expr(2), nb.expr(2))
            }
            ExprKind::Let => {
                (!COMPARE_BINDER_INFO || name_eq(&fa[0], &fb[0]))
                    && a.let_nondep() == b.let_nondep()
                    && self.child(na.expr(1), nb.expr(1))
                    && self.child(na.expr(2), nb.expr(2))
                    && self.child(na.expr(3), nb.expr(3))
            }
        }
    }
}

impl<const COMPARE_BINDER_INFO: bool> Drop for ExprEq<COMPARE_BINDER_INFO> {
    fn drop(&mut self) {
        if self.counter > 0 {
            add_heartbeats(self.counter);
        }
        if let Some(cache) = self.cache.take() {
            return_cache(cache);
        }
    }
}

/// C++ `is_equal` (`expr == expr`): binder names and infos ignored.
pub fn is_equal(a: &Expr, b: &Expr) -> bool {
    ExprEq::<false>::new().apply(a, b, true)
}

/// `Expr.eqv`: alpha equivalence (binder names and infos ignored).
pub fn expr_eqv(a: &Expr, b: &Expr) -> bool {
    ExprEq::<false>::new().apply(a, b, true)
}

/// `Expr.equal`: also compares binder names and infos.
pub fn expr_equal(a: &Expr, b: &Expr) -> bool {
    ExprEq::<true>::new().apply(a, b, true)
}

/// Whether each of `pairs` is [`expr_equal`]: what several of them have in common is compared once.
pub fn all_equal(pairs: &[(Expr, Expr)]) -> bool {
    let mut same = ExprEq::<true>::new();
    pairs.iter().all(|(a, b)| same.apply(a, b, true))
}

// The C exports of Lean v4.36.0's `src/kernel/expr_eq_fn.cpp` (arguments borrowed), beside their
// ports: lean-glue imports `lean_expr_eqv` directly (lean-types' `HashEq` of `Expr`), so every
// binary that links lean-types links them, a crate's unit tests without slean-frontend included.
lean_obj::export! {
    native fn lean_expr_eqv(a: &Expr, b: &Expr) -> bool = crate::expr_eq::expr_eqv;
    native fn lean_expr_equal(a: &Expr, b: &Expr) -> bool = crate::expr_eq::expr_equal;
}

// v4.37's budgeted equality (`Expr.eqvBudgeted`/`equalBudgeted`, a `BaseIO LBool` whose C
// function takes no world and returns the `LBool`), ported in [`crate::expr_eq_budgeted`].

lean_obj::export! {
    native fn lean_expr_eqv_budgeted(a: &Expr, b: &Expr, budget: usize) -> u8 = crate::expr_eq_budgeted::expr_eqv_budgeted;
    native fn lean_expr_equal_budgeted(a: &Expr, b: &Expr, budget: usize) -> u8 = crate::expr_eq_budgeted::expr_equal_budgeted;
}

#[cfg(test)]
mod pair_cache_tests {
    use super::PairCache;

    /// spec 027: equality answers as Lean's only if the pair cache answers as the C++
    /// `unordered_set` of pairs does (a pair reported as met before is not compared): a pair is
    /// new once until the cache is cleared, across growth and the generation counter's wrap-around.
    #[test]
    fn pair_cache_answers_as_a_set() {
        let mut c = PairCache::new();
        let pairs: Vec<(usize, usize)> =
            (0..10_000usize).map(|i| (i * 8, (i * 7919) * 16)).collect();
        for &(a, b) in &pairs {
            assert!(c.insert(a, b));
        }
        for &(a, b) in &pairs {
            assert!(!c.insert(a, b));
        }
        assert!(c.insert(8, 8));
        let slots = c.slots.len();
        c.clear();
        assert_eq!(c.slots.len(), slots);
        for &(a, b) in pairs.iter().take(100) {
            assert!(c.insert(a, b));
            assert!(!c.insert(a, b));
        }
        c.generation = u32::MAX;
        c.clear();
        assert_eq!(c.generation, 1);
        for &(a, b) in pairs.iter().take(100) {
            assert!(c.insert(a, b));
        }
    }
}
