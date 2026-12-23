//! Port of Lean v4.37.0's `src/library/instantiate_mvars.cpp` and `src/library/scope_cache.h`
//! (Copyright Lean FRO, LLC, Apache 2.0; author Joachim Breitner): `instantiateMVars` in two
//! passes. Pass 1 instantiates assigned direct metavariables (writing normalized assignments
//! back to the metavariable context) and level metavariables; pass 2, only when needed,
//! resolves delayed-assigned metavariables with a fused free-variable substitution. See the
//! C++ file for the design; this port keeps its traversal order, caches and reference
//! counts, which decide what is cached and what Lean's allocator counts as heartbeats.

use crate::instantiate::apply_beta;
use crate::level::{update_max, update_succ};
use crate::obj::*;
use lean_obj::{LArray, Nat, Obj, Value};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use std::cell::RefCell;
use std::hash::{Hash, Hasher};

lean_obj::import! {
    // `src/Lean/MetavarContext.lean` exports; arguments owned.
    fn lean_get_lmvar_assignment(mctx: ObjRef, mid: ObjRef) -> ObjRef = "lean_get_lmvar_assignment";
    fn lean_assign_lmvar(mctx: ObjRef, mid: ObjRef, val: Level) -> ObjRef = "lean_assign_lmvar";
    fn lean_get_mvar_assignment(mctx: ObjRef, mid: ObjRef) -> ObjRef = "lean_get_mvar_assignment";
    fn lean_get_delayed_mvar_assignment(mctx: ObjRef, mid: ObjRef) -> ObjRef = "lean_get_delayed_mvar_assignment";
    fn lean_delayed_mvar_assignment_fvars(d: ObjRef) -> ObjRef = "lean_delayed_mvar_assignment_fvars";
    fn lean_delayed_mvar_assignment_mvar_id_pending(d: ObjRef) -> ObjRef = "lean_delayed_mvar_assignment_mvar_id_pending";
    fn lean_assign_mvar(mctx: ObjRef, mid: ObjRef, val: Expr) -> ObjRef = "lean_assign_mvar";
}

fn boxed_zero() -> ObjRef {
    ObjRef::boxed(0)
}

/// C++ `metavar_ctx` (an `object_ref` to a `MetavarContext`), passed by reference to both
/// passes.
struct Mctx(ObjRef);

impl Mctx {
    /// C++ `assign_lmvar`: steals the context, which Lean may then update in place.
    fn assign_lmvar(&mut self, mid: &ObjRef, l: &Level) {
        let m = std::mem::replace(&mut self.0, boxed_zero());
        self.0 = lean_assign_lmvar(m, mid.clone(), l.clone());
    }

    /// C++ `get_lmvar_assignment`: an `Option Level`.
    fn get_lmvar_assignment(&self, mid: &ObjRef) -> ObjRef {
        lean_get_lmvar_assignment(self.0.clone(), mid.clone())
    }

    /// C++ `assign_mvar`.
    fn assign_mvar(&mut self, mid: &ObjRef, e: &Expr) {
        let m = std::mem::replace(&mut self.0, boxed_zero());
        self.0 = lean_assign_mvar(m, mid.clone(), e.clone());
    }

    /// C++ `get_mvar_assignment`: an `Option Expr`.
    fn get_mvar_assignment(&self, mid: &ObjRef) -> ObjRef {
        lean_get_mvar_assignment(self.0.clone(), mid.clone())
    }

    /// C++ `get_delayed_mvar_assignment`: an `Option DelayedMetavarAssignment`.
    fn get_delayed_mvar_assignment(&self, mid: &ObjRef) -> ObjRef {
        lean_get_delayed_mvar_assignment(self.0.clone(), mid.clone())
    }
}

/// C++ `option_ref<T>::get_val()`: a new reference to the value of a `some`.
fn option_val(o: &ObjRef) -> Option<ObjRef> {
    if o.is_scalar() {
        None
    } else {
        Some(o.field(0).clone())
    }
}

/// C++ `delayed_assignment_fvars`: an `Array Expr`.
fn delayed_assignment_fvars(d: &ObjRef) -> ObjRef {
    lean_delayed_mvar_assignment_fvars(d.clone())
}

/// C++ `delayed_assignment_mvar_id_pending`.
fn delayed_assignment_mvar_id_pending(d: &ObjRef) -> ObjRef {
    lean_delayed_mvar_assignment_mvar_id_pending(d.clone())
}

fn array_size(a: &ObjRef) -> usize {
    LArray::<Expr>::cast_ref(a).len()
}

fn array_get(a: &ObjRef, i: usize) -> &Expr {
    &LArray::<Expr>::cast_ref(a).as_slice()[i]
}

/// A `Name` as a hash-map key (C++ `name_hash_fn`, `name_eq_fn`).
#[derive(Clone)]
struct NameKey(ObjRef);

impl Hash for NameKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        // `lean_name_hash`: the stored hash of a `str`/`num`, 1723 for `anonymous`.
        state.write_u64(self.0.ctor().map_or(1723, |c| c.u64(0)));
    }
}

impl PartialEq for NameKey {
    fn eq(&self, other: &Self) -> bool {
        name_eq(&self.0, &other.0)
    }
}

impl Eq for NameKey {}

fn key(e: &Expr) -> usize {
    e.obj().addr()
}

/// C++ `instantiate_lmvars_all_fn`.
#[derive(Default)]
struct LevelFn {
    cache: FxHashMap<usize, Level>,
    saved: Vec<Level>,
}

impl LevelFn {
    fn cache(&mut self, l: &Level, r: Level, shared: bool) -> Level {
        if shared {
            self.cache
                .entry(l.obj().addr())
                .or_insert_with(|| r.clone());
        }
        r
    }

    fn visit(&mut self, mctx: &mut Mctx, l: &Level) -> Level {
        if !l.has_mvar() {
            return l.clone();
        }
        let mut shared = false;
        if l.obj().is_shared() {
            if let Some(r) = self.cache.get(&l.obj().addr()) {
                return r.clone();
            }
            shared = true;
        }
        match l.kind() {
            LevelKind::Succ => {
                let a = self.visit(mctx, l.succ_of());
                let r = update_succ(l, &a);
                self.cache(l, r, shared)
            }
            LevelKind::Max | LevelKind::IMax => {
                let a = self.visit(mctx, l.lhs());
                let b = self.visit(mctx, l.rhs());
                let r = update_max(l, &a, &b);
                self.cache(l, r, shared)
            }
            LevelKind::Zero | LevelKind::Param => unreachable!(),
            LevelKind::MVar => {
                let r = mctx.get_lmvar_assignment(l.id());
                match option_val(&r) {
                    None => l.clone(),
                    Some(a) => {
                        let a = Level::from_obj(a);
                        if !a.has_mvar() {
                            a
                        } else {
                            let a_new = self.visit(mctx, &a);
                            if !a.ptr_eq(&a_new) {
                                self.saved.push(a.clone());
                                mctx.assign_lmvar(l.id(), &a_new);
                            }
                            a_new
                        }
                    }
                }
            }
        }
    }
}

/// C++ `map_reuse(levels, f)` (`src/runtime/list_ref.h`): maps from the last element to the
/// first and shares the suffix after the last changed element.
fn map_reuse_levels(l: &ObjRef, mut f: impl FnMut(&Level) -> Level) -> ObjRef {
    if l.is_scalar() {
        return l.clone();
    }
    let mut cells = Vec::new();
    let mut it = l;
    while !it.is_scalar() {
        cells.push(it);
        it = it.field(1);
    }
    let mut i = cells.len();
    while i > 0 {
        i -= 1;
        let curr = cells[i];
        let h = Level::of(curr.field(0));
        let new_h = f(h);
        if !new_h.ptr_eq(h) {
            // `new_h` stays alive until the end, like the C++ local.
            let mut r = cons(new_h.obj().clone(), curr.field(1).clone());
            while i > 0 {
                i -= 1;
                let h = Level::of(cells[i].field(0));
                r = cons(f(h).into_obj(), r);
            }
            return r;
        }
    }
    l.clone()
}

/// `List.cons h t` (C++ `list_ref(h, t)`): consumes both.
fn cons(h: ObjRef, t: ObjRef) -> ObjRef {
    Obj::new_ctor(1, [h, t], 0).finish()
}

/// Pass 1, C++ `instantiate_direct_fn`.
struct DirectFn {
    mctx: Mctx,
    level_fn: LevelFn,
    already_normalized: FxHashSet<NameKey>,
    has_updateable_delayed: bool,
    cache: FxHashMap<usize, Expr>,
    saved: Vec<Expr>,
}

impl DirectFn {
    fn new(mctx: Mctx) -> DirectFn {
        DirectFn {
            mctx,
            level_fn: LevelFn::default(),
            already_normalized: FxHashSet::default(),
            has_updateable_delayed: false,
            cache: FxHashMap::default(),
            saved: Vec::new(),
        }
    }

    fn visit_level(&mut self, l: &Level) -> Level {
        self.level_fn.visit(&mut self.mctx, l)
    }

    fn visit_levels(&mut self, ls: &ObjRef) -> ObjRef {
        map_reuse_levels(ls, |l| self.visit_level(l))
    }

    fn cache(&mut self, e: &Expr, r: Expr, shared: bool) -> Expr {
        if shared {
            self.cache.entry(key(e)).or_insert_with(|| r.clone());
        }
        r
    }

    /// Gets and normalizes an updateable direct metavariable's assignment, writing back the
    /// normalized value.
    fn get_assignment(&mut self, mid: &ObjRef) -> Option<Expr> {
        let r = self.mctx.get_mvar_assignment(mid);
        let a = Expr::from_obj(option_val(&r)?);
        let mid_key = NameKey(mid.clone());
        if !a.has_mvar() || self.already_normalized.contains(&mid_key) {
            return Some(a);
        }
        self.already_normalized.insert(mid_key);
        let a_new = self.visit(&a);
        if !a.ptr_eq(&a_new) {
            self.saved.push(a.clone());
            self.mctx.assign_mvar(mid, &a_new);
        }
        Some(a_new)
    }

    /// An application whose head is not a metavariable, preserving the sharing of
    /// application prefixes.
    fn visit_nonmvar_app(&mut self, e: &Expr) -> Expr {
        let new_a = self.visit(e.app_arg());
        let f = e.app_fn();
        let new_f = if f.kind() == ExprKind::App {
            self.visit_nonmvar_app(f)
        } else {
            self.visit(f)
        };
        update_app(e, &new_f, &new_a)
    }

    fn visit_app_beta(&mut self, f_new: &Expr, e: &Expr) -> Expr {
        let mut args = Vec::new();
        let mut curr = e;
        while curr.kind() == ExprKind::App {
            args.push(self.visit(curr.app_arg()));
            curr = curr.app_fn();
        }
        apply_beta(f_new.clone(), &args, false, true)
    }

    /// The pending metavariable of a delayed assignment: pre-normalize its value so pass 2
    /// finds it ready; pass 2 is needed only when it is assigned.
    /// Returns the `Option DelayedMetavarAssignment`, which the C++ keeps alive until its caller
    /// returns.
    fn check_delayed(&mut self, mid: &ObjRef) -> ObjRef {
        let d = self.mctx.get_delayed_mvar_assignment(mid);
        if let Some(dv) = option_val(&d) {
            let mid_pending = delayed_assignment_mvar_id_pending(&dv);
            drop(dv);
            if self.get_assignment(&mid_pending).is_some() {
                self.has_updateable_delayed = true;
            }
        }
        d
    }

    fn visit_app(&mut self, e: &Expr) -> Expr {
        let f = get_app_fn(e);
        if f.kind() != ExprKind::MVar {
            return self.visit_nonmvar_app(e);
        }
        let mid = f.mvar_name();
        if let Some(f_new) = self.get_assignment(mid) {
            return self.visit_app_beta(&f_new, e);
        }
        let _d = self.check_delayed(mid);
        self.visit_nonmvar_app(e)
    }

    fn visit_mvar(&mut self, e: &Expr) -> Expr {
        let mid = e.mvar_name();
        if let Some(r) = self.get_assignment(mid) {
            return r;
        }
        let _d = self.check_delayed(mid);
        e.clone()
    }

    fn visit(&mut self, e: &Expr) -> Expr {
        if !e.has_mvar() {
            return e.clone();
        }
        let mut shared = false;
        if e.is_shared() {
            if let Some(r) = self.cache.get(&key(e)) {
                return r.clone();
            }
            shared = true;
        }
        match e.kind() {
            ExprKind::BVar | ExprKind::Lit | ExprKind::FVar => unreachable!(),
            ExprKind::Sort => {
                let l = self.visit_level(Level::of(e.sort_level()));
                let r = update_sort(e, &l);
                self.cache(e, r, shared)
            }
            ExprKind::Const => {
                let ls = self.visit_levels(e.const_levels());
                let r = update_const(e, &ls);
                self.cache(e, r, shared)
            }
            ExprKind::MVar => self.visit_mvar(e),
            ExprKind::MData => {
                let t = self.visit(e.mdata_expr());
                let r = update_mdata(e, &t);
                self.cache(e, r, shared)
            }
            ExprKind::Proj => {
                let t = self.visit(e.proj_expr());
                let r = update_proj(e, &t);
                self.cache(e, r, shared)
            }
            ExprKind::App => {
                let r = self.visit_app(e);
                self.cache(e, r, shared)
            }
            ExprKind::Pi | ExprKind::Lambda => {
                let d = self.visit(e.binding_domain());
                let b = self.visit(e.binding_body());
                let r = update_binding(e, &d, &b);
                self.cache(e, r, shared)
            }
            ExprKind::Let => {
                let t = self.visit(e.let_type());
                let v = self.visit(e.let_value());
                let b = self.visit(e.let_body());
                let r = update_let(e, &t, &v, &b);
                self.cache(e, r, shared)
            }
        }
    }
}

/// C++ `lift_fn`: `lift_loose_bvars` of free-variable substitution values, cached for the
/// whole pass and redirected to the origin of already-lifted values (issue #14329).
#[derive(Default)]
struct LiftFn {
    cache: FxHashMap<(usize, u32, u32), Expr>,
    /// Result node ↦ (origin, amount): `result = lift(origin, amount)`, for cutoff 0.
    origin: FxHashMap<usize, (Expr, u32)>,
    /// Keeps the inputs of pointer keys alive.
    saved: Vec<Expr>,
}

impl LiftFn {
    fn apply(&mut self, e: &Expr, cutoff: u32, amount: u32) -> Expr {
        if cutoff >= e.loose_bvar_range() {
            return e.clone();
        }
        if e.kind() == ExprKind::BVar {
            // The range check guarantees `bvar_idx(e) >= cutoff`.
            let idx = Nat::add(
                Nat::cast_ref(e.bvar_idx()),
                &Nat::from_u64(u64::from(amount)),
            );
            return mk_bvar(idx.as_obj());
        }
        if !e.is_likely_unshared() && self.origin.get(&key(e)).is_some_and(|(_, s)| cutoff <= *s) {
            // The origin is used without a new reference, like the C++ (whose map keeps it alive):
            // its entry is taken out for the call and put back. Nothing the call visits or
            // builds is keyed by `e`, which was built from the origin after it.
            let k = key(e);
            let (origin, s) = self.origin.remove(&k).expect("checked above");
            let r = self.apply(&origin, 0, s + amount);
            self.origin.entry(k).or_insert((origin, s));
            return r;
        }
        let k = (key(e), cutoff, amount);
        // Whole values are looked up once per occurrence of their free variable, so they are
        // always cached; interior nodes only when shared.
        let cache_it = cutoff == 0 || !e.is_likely_unshared();
        if cache_it && let Some(r) = self.cache.get(&k) {
            return r.clone();
        }
        let r = match e.kind() {
            ExprKind::MData => {
                let t = self.apply(e.mdata_expr(), cutoff, amount);
                update_mdata(e, &t)
            }
            ExprKind::Proj => {
                let t = self.apply(e.proj_expr(), cutoff, amount);
                update_proj(e, &t)
            }
            ExprKind::App => {
                let f = self.apply(e.app_fn(), cutoff, amount);
                let a = self.apply(e.app_arg(), cutoff, amount);
                update_app(e, &f, &a)
            }
            ExprKind::Pi | ExprKind::Lambda => {
                let d = self.apply(e.binding_domain(), cutoff, amount);
                let b = self.apply(e.binding_body(), cutoff + 1, amount);
                update_binding(e, &d, &b)
            }
            ExprKind::Let => {
                let t = self.apply(e.let_type(), cutoff, amount);
                let v = self.apply(e.let_value(), cutoff, amount);
                let b = self.apply(e.let_body(), cutoff + 1, amount);
                update_let(e, &t, &v, &b)
            }
            _ => unreachable!("no loose bound variables, or handled above"),
        };
        if cache_it {
            self.saved.push(e.clone());
            self.cache.entry(k).or_insert_with(|| r.clone());
        }
        if cutoff == 0 {
            self.origin
                .entry(key(&r))
                .or_insert_with(|| (e.clone(), amount));
        }
        r
    }

    fn call(&mut self, e: &Expr, amount: u32) -> Expr {
        if amount == 0 {
            return e.clone();
        }
        self.apply(e, 0, amount)
    }
}

/// C++ `scope_cache<Key, Value>` (`src/library/scope_cache.h`): conceptually a stack of
/// `Key → (Value × Scope)` maps, implemented as a map of stacks with generation counters and
/// lazy cleanup of entries of popped scopes.
struct ScopeCache<K> {
    map: FxHashMap<K, Vec<ScopeEntry>>,
    /// Generation nodes `(gen, parent)`; never freed, like the C++ arena.
    gens: Vec<(u32, Option<usize>)>,
    list: usize,
    gen_counter: u32,
    scope: u32,
}

struct ScopeEntry {
    result: Expr,
    scope_level: u32,
    scope_gens: usize,
    result_scope: u32,
}

impl<K: Hash + Eq> ScopeCache<K> {
    fn new() -> Self {
        ScopeCache {
            map: FxHashMap::default(),
            gens: vec![(0, None)],
            list: 0,
            gen_counter: 0,
            scope: 0,
        }
    }

    fn scope(&self) -> u32 {
        self.scope
    }

    fn push(&mut self) {
        self.scope += 1;
        self.gen_counter += 1;
        self.gens.push((self.gen_counter, Some(self.list)));
        self.list = self.gens.len() - 1;
    }

    fn pop(&mut self) {
        self.scope -= 1;
        self.list = self.gens[self.list].1.unwrap();
    }

    fn rewind(stack: &mut Vec<ScopeEntry>, scope: u32, list: usize, gens: &[(u32, Option<usize>)]) {
        let tail = |n: usize| gens[n].1.unwrap();
        while let Some(top) = stack.last_mut() {
            // Entries whose result depends on popped scopes.
            if top.result_scope > scope {
                stack.pop();
                continue;
            }
            // Degrade entries of popped scopes.
            while top.scope_level > scope {
                top.scope_gens = tail(top.scope_gens);
                top.scope_level -= 1;
            }
            let mut current = list;
            for _ in top.scope_level..scope {
                current = tail(current);
            }
            if gens[top.scope_gens].0 == gens[current].0 {
                return;
            }
            // A re-entered scope: walk both lists down to a valid level, if any.
            let mut entry_node = top.scope_gens;
            let mut level = top.scope_level;
            let mut found = false;
            while level > top.result_scope {
                entry_node = tail(entry_node);
                current = tail(current);
                level -= 1;
                if gens[entry_node].0 == gens[current].0 {
                    top.scope_level = level;
                    top.scope_gens = entry_node;
                    found = true;
                    break;
                }
            }
            if found {
                return;
            }
            stack.pop();
        }
    }

    /// The result cached for `key` at the current scope; on a hit, `result_scope` becomes
    /// at least the entry's.
    fn lookup(&mut self, key: &K, result_scope: &mut u32) -> Option<Expr> {
        let stack = self.map.get_mut(key)?;
        Self::rewind(stack, self.scope, self.list, &self.gens);
        let top = stack.last()?;
        if top.scope_level != self.scope {
            return None;
        }
        *result_scope = (*result_scope).max(top.result_scope);
        Some(top.result.clone())
    }

    /// Caches `result` for `key` at the current scope, valid down to `result_scope`; an
    /// existing valid entry with the same result scope is reused (and returned) for sharing.
    fn insert(&mut self, key: K, result: &Expr, result_scope: u32) -> Expr {
        let stack = self.map.entry(key).or_default();
        Self::rewind(stack, self.scope, self.list, &self.gens);
        let mut shared = result.clone();
        if let Some(top) = stack.last()
            && top.result_scope == result_scope
        {
            shared = top.result.clone();
        }
        while stack
            .last()
            .is_some_and(|top| top.scope_level >= result_scope)
        {
            stack.pop();
        }
        stack.push(ScopeEntry {
            result: shared,
            scope_level: self.scope,
            scope_gens: self.list,
            result_scope,
        });
        stack.last().unwrap().result.clone()
    }
}

/// C++ `fvar_subst_entry`.
#[derive(Clone)]
struct FvarSubstEntry {
    depth: u32,
    scope: u32,
    value: Expr,
}

/// Pass 2, C++ `instantiate_delayed_fn`.
struct DelayedFn {
    mctx: Mctx,
    fvar_subst: FxHashMap<NameKey, FvarSubstEntry>,
    depth: u32,
    cache: ScopeCache<(usize, u32)>,
    lift: LiftFn,
    /// After `visit` returns: the outermost substitution scope the result depends on.
    result_scope: u32,
    already_normalized: FxHashSet<NameKey>,
    saved: Vec<Expr>,
    resolvable_expr_cache: FxHashMap<usize, bool>,
    /// 0 = in progress, 1 = resolvable, 2 = not.
    resolvable_pending_cache: FxHashMap<NameKey, u32>,
}

impl DelayedFn {
    fn new(mctx: Mctx) -> DelayedFn {
        DelayedFn {
            mctx,
            fvar_subst: FxHashMap::default(),
            depth: 0,
            cache: ScopeCache::new(),
            lift: LiftFn::default(),
            result_scope: 0,
            already_normalized: FxHashSet::default(),
            saved: Vec::new(),
            resolvable_expr_cache: FxHashMap::default(),
            resolvable_pending_cache: FxHashMap::default(),
        }
    }

    fn is_resolvable_pending(&mut self, pending: &ObjRef) -> bool {
        let k = NameKey(pending.clone());
        if let Some(v) = self.resolvable_pending_cache.get(&k) {
            return *v == 1;
        }
        self.resolvable_pending_cache.insert(k.clone(), 0);
        let r = self.mctx.get_mvar_assignment(pending);
        let Some(v) = option_val(&r) else {
            self.resolvable_pending_cache.insert(k, 2);
            return false;
        };
        let ok = self.is_resolvable_expr(&Expr::from_obj(v));
        self.resolvable_pending_cache
            .insert(k, if ok { 1 } else { 2 });
        ok
    }

    fn is_resolvable_expr(&mut self, e: &Expr) -> bool {
        if !e.has_expr_mvar() {
            return true;
        }
        if e.is_shared()
            && let Some(r) = self.resolvable_expr_cache.get(&key(e))
        {
            return *r;
        }
        let r = self.is_resolvable_expr_core(e);
        if e.is_shared() {
            self.resolvable_expr_cache.insert(key(e), r);
        }
        r
    }

    fn is_resolvable_expr_core(&mut self, e: &Expr) -> bool {
        match e.kind() {
            // Direct assignments were resolved by pass 1: a bare metavariable is stuck.
            ExprKind::MVar => false,
            ExprKind::App => {
                let f = get_app_fn(e);
                if f.kind() == ExprKind::MVar {
                    let d = self.mctx.get_delayed_mvar_assignment(f.mvar_name());
                    let Some(dv) = option_val(&d) else {
                        return false;
                    };
                    let fvars = delayed_assignment_fvars(&dv);
                    drop(dv);
                    if array_size(&fvars) > get_app_num_args(e) {
                        return false;
                    }
                    let dv = option_val(&d).unwrap();
                    let mid_pending = delayed_assignment_mvar_id_pending(&dv);
                    drop(dv);
                    if !self.is_resolvable_pending(&mid_pending) {
                        return false;
                    }
                    let mut curr = e;
                    while curr.kind() == ExprKind::App {
                        if !self.is_resolvable_expr(curr.app_arg()) {
                            return false;
                        }
                        curr = curr.app_fn();
                    }
                    return true;
                }
                self.is_resolvable_expr(e.app_fn()) && self.is_resolvable_expr(e.app_arg())
            }
            ExprKind::Lambda | ExprKind::Pi => {
                self.is_resolvable_expr(e.binding_domain())
                    && self.is_resolvable_expr(e.binding_body())
            }
            ExprKind::Let => {
                self.is_resolvable_expr(e.let_type())
                    && self.is_resolvable_expr(e.let_value())
                    && self.is_resolvable_expr(e.let_body())
            }
            ExprKind::MData => self.is_resolvable_expr(e.mdata_expr()),
            ExprKind::Proj => self.is_resolvable_expr(e.proj_expr()),
            _ => true,
        }
    }

    /// Outer mode: no substitution; inner mode: inside a resolvable delayed-assigned
    /// metavariable, with its free variables mapped to its arguments.
    fn in_outer_mode(&self) -> bool {
        self.fvar_subst.is_empty()
    }

    fn lookup_fvar(&mut self, fid: &ObjRef) -> Option<Expr> {
        let entry = self.fvar_subst.get(&NameKey(fid.clone()))?;
        self.result_scope = self.result_scope.max(entry.scope);
        let d = self.depth - entry.depth;
        if d == 0 {
            return Some(entry.value.clone());
        }
        Some(self.lift.call(&entry.value, d))
    }

    /// A direct assignment, visited to resolve delayed-assigned metavariables and apply the
    /// substitution; in outer mode, normalized and written back.
    fn get_assignment(&mut self, mid: &ObjRef) -> Option<Expr> {
        let r = self.mctx.get_mvar_assignment(mid);
        let a = Expr::from_obj(option_val(&r)?);
        if self.in_outer_mode() {
            let mid_key = NameKey(mid.clone());
            if self.already_normalized.contains(&mid_key) {
                return Some(a);
            }
            self.already_normalized.insert(mid_key);
            let a_new = self.visit(&a);
            if !a.ptr_eq(&a_new) {
                self.saved.push(a);
                self.mctx.assign_mvar(mid, &a_new);
            }
            Some(a_new)
        } else {
            Some(self.visit(&a))
        }
    }

    fn visit_delayed(&mut self, fvars: &ObjRef, mid_pending: &ObjRef, e: &Expr) -> Expr {
        let mut args = Vec::new();
        let mut curr = e;
        while curr.kind() == ExprKind::App {
            args.push(self.visit(curr.app_arg()));
            curr = curr.app_fn();
        }
        let fvar_count = array_size(fvars);
        let extra_count = args.len() - fvar_count;

        // A new scope, and the substitution extended with the arguments.
        self.cache.push();
        let mut saved_entries: Vec<(NameKey, Option<FvarSubstEntry>)> =
            Vec::with_capacity(fvar_count);
        for i in 0..fvar_count {
            let fid = NameKey(array_get(fvars, i).fvar_name().clone());
            saved_entries.push((fid.clone(), self.fvar_subst.get(&fid).cloned()));
            let entry = FvarSubstEntry {
                depth: self.depth,
                scope: self.cache.scope(),
                value: args[args.len() - 1 - i].clone(),
            };
            self.fvar_subst.insert(fid, entry);
        }

        // The pending metavariable is assigned (pass 1 normalized it); inner mode, so no
        // write-back.
        let pending_val = self.mctx.get_mvar_assignment(mid_pending);
        let val_new = {
            let v =
                Expr::from_obj(option_val(&pending_val).expect("pending metavariable is assigned"));
            self.visit(&v)
        };

        // Entries of the popped scope go stale (detected by generation on lookup).
        self.cache.pop();
        // The result no longer depends on the popped scope.
        self.result_scope = self.result_scope.min(self.cache.scope());

        for (k, old) in &saved_entries {
            match old {
                None => {
                    self.fvar_subst.remove(k);
                }
                Some(old) => {
                    self.fvar_subst.insert(k.clone(), old.clone());
                }
            }
        }

        // Pass 1's beta reductions may have turned the pending value into a lambda that needs
        // the extra arguments.
        let rev_extra = &args[..extra_count];
        apply_beta(val_new.clone(), rev_extra, false, true)
    }

    fn visit_nonmvar_app(&mut self, e: &Expr) -> Expr {
        let new_a = self.visit(e.app_arg());
        let f = e.app_fn();
        let new_f = if f.kind() == ExprKind::App {
            self.visit_nonmvar_app(f)
        } else {
            self.visit(f)
        };
        update_app(e, &new_f, &new_a)
    }

    fn visit_app(&mut self, e: &Expr) -> Expr {
        let f = get_app_fn(e);
        if f.kind() != ExprKind::MVar {
            return self.visit_nonmvar_app(e);
        }
        let mid = f.mvar_name();
        let d = self.mctx.get_delayed_mvar_assignment(mid);
        let Some(dv) = option_val(&d) else {
            return self.visit_nonmvar_app(e);
        };
        let fvars = delayed_assignment_fvars(&dv);
        drop(dv);
        let dv = option_val(&d).unwrap();
        let mid_pending = delayed_assignment_mvar_id_pending(&dv);
        drop(dv);
        if array_size(&fvars) > get_app_num_args(e) {
            return self.visit_nonmvar_app(e);
        }
        if self.is_resolvable_pending(&mid_pending) {
            // An updateable delayed-assigned metavariable: cross the cut into inner mode.
            self.visit_delayed(&fvars, &mid_pending, e)
        } else {
            // Only in outer mode: normalize the pending value for the write-back.
            let _ = self.get_assignment(&mid_pending);
            self.visit_nonmvar_app(e)
        }
    }

    fn visit_fvar(&mut self, e: &Expr) -> Expr {
        match self.lookup_fvar(e.fvar_name()) {
            Some(r) => r,
            None => e.clone(),
        }
    }

    fn visit(&mut self, e: &Expr) -> Expr {
        if (!e.has_fvar() || self.in_outer_mode()) && !e.has_expr_mvar() {
            return e.clone();
        }
        let mut shared = false;
        if e.is_shared() {
            if let Some(r) = self
                .cache
                .lookup(&(key(e), self.depth), &mut self.result_scope)
            {
                return r;
            }
            shared = true;
        }
        let saved_result_scope = self.result_scope;
        self.result_scope = 0;
        let r = match e.kind() {
            ExprKind::BVar | ExprKind::Lit | ExprKind::Sort | ExprKind::Const => unreachable!(),
            // Not cached.
            ExprKind::FVar | ExprKind::MVar => {
                let r = if e.kind() == ExprKind::FVar {
                    self.visit_fvar(e)
                } else {
                    e.clone()
                };
                self.result_scope = saved_result_scope.max(self.result_scope);
                return r;
            }
            ExprKind::MData => {
                let t = self.visit(e.mdata_expr());
                update_mdata(e, &t)
            }
            ExprKind::Proj => {
                let t = self.visit(e.proj_expr());
                update_proj(e, &t)
            }
            ExprKind::App => self.visit_app(e),
            ExprKind::Pi | ExprKind::Lambda => {
                let d = self.visit(e.binding_domain());
                self.depth += 1;
                let b = self.visit(e.binding_body());
                self.depth -= 1;
                update_binding(e, &d, &b)
            }
            ExprKind::Let => {
                let t = self.visit(e.let_type());
                let v = self.visit(e.let_value());
                self.depth += 1;
                let b = self.visit(e.let_body());
                self.depth -= 1;
                update_let(e, &t, &v, &b)
            }
        };
        let r = if shared {
            self.cache
                .insert((key(e), self.depth), &r, self.result_scope)
        } else {
            r
        };
        self.result_scope = saved_result_scope.max(self.result_scope);
        r
    }
}

/// `(mctx, value)`, C++ `alloc_cnstr(0, 2, 0)`.
fn mk_pair(a: ObjRef, b: ObjRef) -> ObjRef {
    Obj::new_ctor(0, [a, b], 0).finish()
}

/// A recorded run of [`run_instantiate_all`] that left the metavariable context as it was: the
/// level and delayed assignment maps it ran under, its result and the heartbeats it counted.
type Recorded = Option<(ObjRef, ObjRef, Expr, u64)>;

thread_local! {
    /// [`run_instantiate_all`]'s runs, by the identities of the expression assignment map and of
    /// the expression.
    static INSTANTIATED: RefCell<
        slean_rt::containers::id_memo::IdMemo<std::rc::Rc<RefCell<Recorded>>>,
    > = const { RefCell::new(slean_rt::containers::id_memo::IdMemo::new()) };
}

/// `instantiateExprMVars`'s kernel (`lean_instantiate_expr_mvars`, C++ `run_instantiate_all`):
/// `(mctx, e)` with the assigned metavariables of `e` instantiated.
///
/// Elaboration instantiates the same expression under the same assignments again and again:
/// `isExprDefEqAuxImpl` instantiates both sides before its cache lookup (Lean's own TODO asks
/// whether that is a bottleneck), simp's `theoremTelescope` its lemma's type, and failed
/// unifications restore the same assignments. What a run computes depends only on the
/// expression and the three assignment maps (expression, level, delayed), never on the
/// declarations, counters or depths, all of them immutable objects while referenced. A run
/// that left the context unchanged (no normalized assignment written back) is recorded by the
/// identities of the expression assignment map and the expression (lean_containers' IdMemo, which
/// holds both: spec 010 FR24, spec 003 FR17), with the level and delayed maps (held too) and its
/// result. The same expression under the same three maps gets that result back, with the current
/// context unchanged, and the heartbeats the run counted (spec 001 FR5).
pub fn run_instantiate_all(m: ObjRef, e: Expr) -> ObjRef {
    use lean_types::lean::metavar_context::{MetavarContext, MetavarContextApi as _};
    // Shallow expressions are cheaper to instantiate again than to look up.
    if slean_base::term_data::expr_depth(ExprNode::of(&e).data) < MEMO_MIN_DEPTH {
        return run_instantiate_all_uncached(m, e);
    }
    let mc = <MetavarContext as Value>::cast_ref(&m);
    let (la, da) = (
        mc.l_assignment().as_obj().clone(),
        mc.d_assignment().as_obj().clone(),
    );
    let rec = slean_rt::containers::id_memo::id_memoized(
        &INSTANTIATED,
        mc.e_assignment().as_obj(),
        e.obj(),
        || std::rc::Rc::new(RefCell::new(None)),
    );
    if let Some((l, d, r, cost)) = rec.borrow().as_ref()
        && l.ptr_eq(&la)
        && d.ptr_eq(&da)
    {
        crate::abi::add_heartbeats(*cost);
        return mk_pair(m, r.clone().into_obj());
    }
    let h0 = crate::abi::heartbeats();
    let m_in = m.clone();
    let out = run_instantiate_all_uncached(m, e);
    if out.field(0).ptr_eq(&m_in) {
        let cost = crate::abi::heartbeats().saturating_sub(h0);
        *rec.borrow_mut() = Some((la, da, Expr::cast_ref(out.field(1)).clone(), cost));
    }
    out
}

/// The `approxDepth` from which [`run_instantiate_all`] memoizes.
const MEMO_MIN_DEPTH: u64 = 8;

/// [`run_instantiate_all`] without the memo.
fn run_instantiate_all_uncached(m: ObjRef, e: Expr) -> ObjRef {
    let mctx = Mctx(m);
    let mut pass1 = DirectFn::new(mctx);
    let e1 = pass1.visit(&e);
    drop(e);
    // Pass 2 only when pass 1 found delayed-assigned metavariables with assigned pending
    // metavariables.
    let e2 = if !pass1.has_updateable_delayed {
        e1.clone()
    } else {
        let mctx = std::mem::replace(&mut pass1.mctx, Mctx(boxed_zero()));
        let mut pass2 = DelayedFn::new(mctx);
        let e2 = pass2.visit(&e1);
        pass1.mctx = std::mem::replace(&mut pass2.mctx, Mctx(boxed_zero()));
        e2
    };
    let mctx = std::mem::replace(&mut pass1.mctx, Mctx(boxed_zero()));
    mk_pair(mctx.0, e2.into_obj())
}

/// `instantiateLevelMVars`'s kernel (`lean_instantiate_level_mvars`): `(mctx, l)` with the
/// assigned level metavariables of `l` instantiated.
pub fn run_instantiate_level(m: ObjRef, l: Level) -> ObjRef {
    let mut mctx = Mctx(m);
    let l_new = LevelFn::default().visit(&mut mctx, &l);
    drop(l);
    mk_pair(mctx.0, l_new.into_obj())
}
