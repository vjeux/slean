//! Port of Lean v4.36.0's `src/kernel/expr_eq_fn.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): structural equality of expressions, `Expr.eqv` (binder names and infos
//! ignored) and `Expr.equal` (compared), with a cache of pairs of shared subterms.

use crate::abi::add_heartbeats;
use crate::fx::FxHashSet;
use crate::level::level_eq;
use crate::obj::*;
use lean_obj::{LString, Value};
use std::cell::RefCell;

thread_local! {
    /// The emptied pair caches of finished comparisons, reused by the next ones (a stack, as
    /// replace.rs pools its caches): a fresh set per comparison that compares shared subterms
    /// grew from empty and was freed (about 2% of big_omega's instructions in hashbrown's insert
    /// and rehash). The caching decisions are unchanged; only the set's memory is reused.
    static EQ_CACHES: RefCell<Vec<FxHashSet<(usize, usize)>>> = const { RefCell::new(Vec::new()) };
}

/// A cache above this capacity is freed instead of pooled (replace.rs's bound: `clear` costs the
/// capacity).
const POOLED_CACHE_CAPACITY: usize = 448;

/// A pooled pair cache, else a new one. Out of line, as [`return_cache`]: most comparisons never
/// make a cache, and inlined pool code slowed their common path (big_omega +0.4%).
#[cold]
#[inline(never)]
fn take_cache() -> FxHashSet<(usize, usize)> {
    EQ_CACHES
        .try_with(|p| p.borrow_mut().pop())
        .ok()
        .flatten()
        .unwrap_or_default()
}

/// A finished comparison's cache back to the pool, emptied (freed when above
/// [`POOLED_CACHE_CAPACITY`]).
#[cold]
#[inline(never)]
fn return_cache(mut cache: FxHashSet<(usize, usize)>) {
    if cache.capacity() <= POOLED_CACHE_CAPACITY {
        cache.clear();
        // During thread teardown the pool may be gone: the set is then just freed.
        let _ = EQ_CACHES.try_with(|p| p.borrow_mut().push(cache));
    }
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
fn kvmap_eq(l1: &ObjRef, l2: &ObjRef) -> bool {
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
    cache: Option<FxHashSet<(usize, usize)>>,
    counter: u64,
}

impl<const COMPARE_BINDER_INFO: bool> ExprEq<COMPARE_BINDER_INFO> {
    fn new() -> Self {
        ExprEq {
            cache: None,
            counter: 0,
        }
    }

    fn check_cache(&mut self, a: &Expr, b: &Expr) -> bool {
        if !a.is_shared() || !b.is_shared() {
            return false;
        }
        let cache = self.cache.get_or_insert_with(take_cache);
        !cache.insert((a.obj().addr(), b.obj().addr()))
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
        if !root && self.check_cache(a, b) {
            return true;
        }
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
            ExprKind::Lambda | ExprKind::Pi => {
                self.child(na.expr(1), nb.expr(1))
                    && self.child(na.expr(2), nb.expr(2))
                    && (!COMPARE_BINDER_INFO || name_eq(&fa[0], &fb[0]))
                    && (!COMPARE_BINDER_INFO || a.binding_info() == b.binding_info())
            }
            ExprKind::Let => {
                self.child(na.expr(1), nb.expr(1))
                    && self.child(na.expr(2), nb.expr(2))
                    && self.child(na.expr(3), nb.expr(3))
                    && a.let_nondep() == b.let_nondep()
                    && (!COMPARE_BINDER_INFO || name_eq(&fa[0], &fb[0]))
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
