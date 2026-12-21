//! `CompilerM.State.lctx` (src/Lean/Compiler/LCNF/CompilerM.lean and LCtx.lean, Copyright Lean
//! FRO, Apache 2.0) held in Rust while a run Rust drives is active: spec 023 FR73.
//!
//! LCNF's local context is six `Std.HashMap FVarId _`: the parameters, `let` declarations and
//! local functions of each purity. Internalization adds every binder it copies and every pass
//! erases the code it drops, so the maps take an insert or an erase at almost every step, and a
//! lookup at every variable the simplifier follows: as Lean objects, a bucket walk, a cons cell and
//! a bucket-array update each. During a run [`run`] starts, each map is a [`MirrorMap`] instead:
//! the same buckets with the same cells in the same order as the Lean map the same inserts and
//! erases build (`Std.HashMap`'s `insert`, `erase` and `expand`, as lean-containers runs them),
//! held in Rust vectors. The Lean `LCtx` is built from the mirrors only where something reads it as
//! a Lean value (a message's context, a pass another package installed), and is then exactly the
//! one Lean would hold.
//!
//! While a store is active the state's `lctx` field holds a placeholder that is not an `LCtx`, so a
//! read that bypasses the store fails loudly instead of seeing stale maps. Code that is not ours
//! (compiled or interpreted Lean, which reads and writes the state itself: `modifyLCtx` is
//! `@[inline]`) runs under [`suspend`], which writes the real `LCtx` into the state first and takes
//! it back afterwards. A run another caller starts (Lean's own `CompilerM.run` export) has a state
//! of its own and no store: everything in it reads and writes the Lean maps, as before.

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::compiler::lcnf::basic::{
    AltView, CasesApi as _, Code, CodeView, FunDecl, FunDeclApi as _, LetDecl, LetDeclApi as _,
    Param, ParamApi as _, Purity,
};
use lean_types::lean::compiler::lcnf::compiler_m::StateApi as _;
use lean_types::lean::compiler::lcnf::l_ctx::LCtx;
use lean_types::lean::expr::FVarId;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::CompilerM;
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::key::Key as _;
use std::cell::RefCell;

/// Sentinel for the end of a bucket chain in [`MirrorMap`].
const EMPTY: u32 = u32::MAX;

/// One cell of a bucket: the next (older) cell in its bucket chain (`EMPTY` at the tail), the
/// key's hash (`hash k`, kept to index and to skip unequal keys), the key and the value.
struct Cell {
    next: u32,
    hash: u64,
    key: FVarId,
    val: Obj,
}

/// A `Std.HashMap FVarId V` in flat Rust storage: its size, a compact bucket-head table (`u32`
/// indices into `cells`, head-of-`AssocList` first), and one contiguous cell arena with O(1) slot
/// reuse. Every `insert`, `erase`, and `expand` preserves the exact bucket count and per-bucket
/// cell order of Lean's `Std.HashMap`.
pub struct MirrorMap {
    size: usize,
    heads: Vec<u32>,
    cells: Vec<Cell>,
    free: Vec<u32>,
}

/// `mkIdx sz hash`: `scrambleHash hash`, then its low bits (lean-containers' `mk_idx`).
#[inline]
fn mk_idx(hash: u64, buckets: usize) -> usize {
    let h = hash ^ (hash >> 32);
    let h = h ^ (h >> 16);
    (h as usize) & buckets.wrapping_sub(1)
}

#[cold]
#[inline(never)]
fn not_a_map(m: &Obj) -> ! {
    panic!("Std.HashMap: not a map: {m:?}")
}

impl MirrorMap {
    /// `{}` (`Std.HashMap.emptyWithCapacity`): no cell, the default capacity's buckets (spec 023 FR75:
    /// an assignment of the dead-branch pass).
    pub fn empty() -> Self {
        let n = slean_rt::containers::hash_map::bucket_count(
            slean_rt::containers::hash_map::DEFAULT_CAPACITY,
        );
        MirrorMap {
            size: 0,
            heads: vec![EMPTY; n],
            cells: Vec::new(),
            free: Vec::new(),
        }
    }

    /// The Lean map `m` (a `Std.HashMap FVarId V`), cell for cell.
    pub fn of_lean(m: &Obj) -> Self {
        let Some(c) = m.ctor().filter(|c| c.tag() == 0) else {
            not_a_map(m)
        };
        let [size, buckets] = c.fields() else {
            not_a_map(m)
        };
        let size = Nat::cast_ref(size)
            .to_small()
            .expect("a hash map's size fits a scalar");
        let buckets = LArray::<Obj>::cast_ref(buckets);
        let mut heads = vec![EMPTY; buckets.len()];
        let mut cells = Vec::with_capacity(size);
        for (bi, b) in buckets.iter().enumerate() {
            let mut l = b;
            let mut prev: u32 = EMPTY;
            while l.unbox() != Some(0) {
                let Some(c) = l.ctor().filter(|c| c.tag() == 1) else {
                    not_a_map(m)
                };
                let [k, v, tail] = c.fields() else {
                    not_a_map(m)
                };
                let key = FVarId::cast_ref(k).clone();
                let idx = cells.len() as u32;
                cells.push(Cell {
                    next: EMPTY,
                    hash: key.key_hash(),
                    key,
                    val: v.clone(),
                });
                if prev == EMPTY {
                    heads[bi] = idx;
                } else {
                    cells[prev as usize].next = idx;
                }
                prev = idx;
                l = tail;
            }
        }
        MirrorMap {
            size,
            heads,
            cells,
            free: Vec::new(),
        }
    }

    /// The Lean map: `{ size, buckets }`, each bucket's cells consed from its tail. An untouched
    /// `{}` is the shared `{}`.
    pub fn to_lean(&self) -> Obj {
        let default = slean_rt::containers::hash_map::bucket_count(
            slean_rt::containers::hash_map::DEFAULT_CAPACITY,
        );
        if self.size == 0 && self.heads.len() == default {
            return HashMap::<FVarId, Obj>::empty().into_obj();
        }
        let mut chain = Vec::new();
        let buckets: Vec<Obj> = self
            .heads
            .iter()
            .map(|&head| {
                if head == EMPTY {
                    return Obj::boxed(0);
                }
                chain.clear();
                let mut i = head;
                while i != EMPTY {
                    chain.push(i);
                    i = self.cells[i as usize].next;
                }
                chain.iter().rev().fold(Obj::boxed(0), |tail, &idx| {
                    let c = &self.cells[idx as usize];
                    Obj::new_ctor(1, [c.key.clone().into_obj(), c.val.clone(), tail], 0).finish()
                })
            })
            .collect();
        Obj::new_ctor(
            0,
            [
                Nat::small(self.size).into_obj(),
                LArray::from_vec(buckets).into_obj(),
            ],
            0,
        )
        .finish()
    }

    /// `m.get? k`.
    #[inline]
    pub fn get(&self, k: &FVarId) -> Option<&Obj> {
        let hash = k.key_hash();
        let mut i = self.heads[mk_idx(hash, self.heads.len())];
        while i != EMPTY {
            let c = &self.cells[i as usize];
            if c.hash == hash && c.key.key_eq(k) {
                return Some(&c.val);
            }
            i = c.next;
        }
        None
    }

    /// Mutable reference to an existing entry's value, for in-place updates without re-probing or
    /// cloning the key.
    #[inline]
    pub fn get_mut(&mut self, k: &FVarId) -> Option<&mut Obj> {
        let hash = k.key_hash();
        let mut i = self.heads[mk_idx(hash, self.heads.len())];
        while i != EMPTY {
            let c = &self.cells[i as usize];
            if c.hash == hash && c.key.key_eq(k) {
                return Some(&mut self.cells[i as usize].val);
            }
            i = c.next;
        }
        None
    }

    /// `m.insert k v`: an existing key's cell gets the new key and value in place; a new key goes
    /// at the head of its bucket, and the buckets double once the size passes three quarters of
    /// their count (`expandIfNecessary`).
    #[inline]
    pub fn insert(&mut self, key: FVarId, val: Obj) {
        let hash = key.key_hash();
        let n = self.heads.len();
        let b = mk_idx(hash, n);
        let mut i = self.heads[b];
        while i != EMPTY {
            let c = &mut self.cells[i as usize];
            if c.hash == hash && c.key.key_eq(&key) {
                c.key = key;
                c.val = val;
                return;
            }
            i = c.next;
        }
        let next = self.heads[b];
        let cell = Cell {
            next,
            hash,
            key,
            val,
        };
        let slot = if let Some(idx) = self.free.pop() {
            self.cells[idx as usize] = cell;
            idx
        } else {
            let idx = self.cells.len() as u32;
            self.cells.push(cell);
            idx
        };
        self.heads[b] = slot;
        self.size += 1;
        if self.size * 4 / 3 > n {
            self.expand();
        }
    }

    /// `expand`: twice the buckets, each cell moved to the head of its new bucket, the old buckets
    /// in order and each from its head (`reinsertAux`). Relinks indices in place with no cell move.
    fn expand(&mut self) {
        let n2 = self.heads.len() * 2;
        let old = std::mem::replace(&mut self.heads, vec![EMPTY; n2]);
        for mut idx in old {
            while idx != EMPTY {
                let c = &mut self.cells[idx as usize];
                let next = c.next;
                let j = mk_idx(c.hash, n2);
                c.next = self.heads[j];
                self.heads[j] = idx;
                idx = next;
            }
        }
    }

    /// `m.erase k`.
    pub fn erase(&mut self, k: &FVarId) {
        let hash = k.key_hash();
        let b = mk_idx(hash, self.heads.len());
        let mut prev = EMPTY;
        let mut i = self.heads[b];
        while i != EMPTY {
            let c = &self.cells[i as usize];
            if c.hash == hash && c.key.key_eq(k) {
                let next = c.next;
                if prev == EMPTY {
                    self.heads[b] = next;
                } else {
                    self.cells[prev as usize].next = next;
                }
                self.cells[i as usize] = Cell {
                    next: EMPTY,
                    hash: 0,
                    key: FVarId::from_obj(Obj::boxed(0)),
                    val: Obj::boxed(0),
                };
                self.free.push(i);
                self.size -= 1;
                return;
            }
            prev = i;
            i = c.next;
        }
    }
}

/// Which of a purity's three maps.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kind {
    Param = 0,
    Let = 1,
    Fun = 2,
}

/// The `LCtx` field of a kind and purity: `paramsPure`, `paramsImpure`, `letDeclsPure`,
/// `letDeclsImpure`, `funDeclsPure`, `funDeclsImpure`.
#[inline]
fn slot(kind: Kind, pu: Purity) -> usize {
    kind as usize * 2 + pu as usize
}

/// An `LCtx`'s six maps, in its field order.
struct Maps([MirrorMap; 6]);

impl Maps {
    fn of_lean(l: &LCtx) -> Self {
        let c = lctx_fields(l);
        Maps(std::array::from_fn(|i| MirrorMap::of_lean(&c[i])))
    }

    fn to_lean(&self) -> LCtx {
        LCtx::from_obj(
            Obj::new_ctor(
                0,
                std::array::from_fn::<Obj, 6, _>(|i| self.0[i].to_lean()),
                0,
            )
            .finish(),
        )
    }

    /// `LCtx.eraseParams` and the rest of `eraseCode`'s erasures (LCtx.lean), on the mirrors.
    /// Erasures commute (a bucket array never shrinks; an erase keeps the other cells' order), so
    /// any order erases to the same map.
    fn erase_params(&mut self, pu: Purity, ps: &LArray<Param>) {
        let m = &mut self.0[slot(Kind::Param, pu)];
        for p in ps.iter() {
            m.erase(p.fvar_id());
        }
    }

    fn erase_fun_decl(&mut self, pu: Purity, d: &FunDecl, recursive: bool) {
        self.0[slot(Kind::Fun, pu)].erase(d.fvar_id());
        if recursive {
            self.erase_params(pu, d.params());
            self.erase_code(pu, d.value());
        }
    }

    fn erase_code(&mut self, pu: Purity, code: &Code) {
        let mut c = code;
        loop {
            c = match c.view() {
                CodeView::Let { decl, k } => {
                    self.0[slot(Kind::Let, pu)].erase(decl.fvar_id());
                    k
                }
                CodeView::Jp { decl, k } | CodeView::Fun { decl, k, .. } => {
                    self.erase_fun_decl(pu, decl, true);
                    k
                }
                CodeView::Cases { cases } => {
                    for alt in cases.alts().iter() {
                        match alt.view() {
                            AltView::Alt { params, code, .. } => {
                                self.erase_params(pu, params);
                                self.erase_code(pu, code);
                            }
                            _ => self.erase_code(pu, crate::compiler::lcnf::basic::alt_code(alt)),
                        }
                    }
                    return;
                }
                CodeView::Oset { k, .. }
                | CodeView::Uset { k, .. }
                | CodeView::Sset { k, .. }
                | CodeView::Inc { k, .. }
                | CodeView::Dec { k, .. }
                | CodeView::Del { k, .. }
                | CodeView::SetTag { k, .. } => k,
                _ => return,
            };
        }
    }
}

/// An `LCtx`'s six fields, borrowed.
fn lctx_fields(l: &LCtx) -> &[Obj] {
    let c = l
        .obj()
        .ctor()
        .filter(|c| c.tag() == 0 && c.has_shape(6, 0))
        .unwrap_or_else(|| panic!("LCtx: not a LCtx: {:?}", l.obj()));
    c.fields()
}

/// A run's store: the run's `ST.Ref` ([`lean_obj::monad::Layer::state_addr`]) and its maps, `None`
/// while [`suspend`]ed.
struct Store {
    cell: usize,
    maps: Option<Maps>,
}

thread_local! {
    /// The stores of the runs active on this thread, innermost last.
    static STORES: RefCell<Vec<Store>> = const { RefCell::new(Vec::new()) };
}

/// `f` on the maps of `m`'s run, read-only, when it has an active store.
#[inline]
fn with_maps_ref<R>(m: &CompilerM<'_>, f: impl FnOnce(&Maps) -> R) -> Option<R> {
    let cell = m.state_addr();
    STORES.with(|s| {
        let s = s.borrow();
        let st = match s.last() {
            Some(st) if st.cell == cell => st,
            _ => s.iter().rev().find(|st| st.cell == cell)?,
        };
        st.maps.as_ref().map(f)
    })
}

/// `f` on the maps of `m`'s run, when it has an active store.
#[inline]
fn with_maps<R>(m: &CompilerM<'_>, f: impl FnOnce(&mut Maps) -> R) -> Option<R> {
    let cell = m.state_addr();
    STORES.with(|s| {
        let mut s = s.borrow_mut();
        let st = match s.last_mut() {
            Some(st) if st.cell == cell => st,
            _ => s.iter_mut().rev().find(|st| st.cell == cell)?,
        };
        st.maps.as_mut().map(f)
    })
}

/// Whether `m`'s run has a store, active or suspended.
fn has_store(cell: usize) -> bool {
    STORES.with(|s| s.borrow().iter().any(|st| st.cell == cell))
}

/// The maps of the store of `cell`, taken out (the store left suspended).
fn take_maps(cell: usize) -> Option<Maps> {
    STORES.with(|s| {
        s.borrow_mut()
            .iter_mut()
            .rev()
            .find(|st| st.cell == cell)
            .and_then(|st| st.maps.take())
    })
}

/// The placeholder the state's `lctx` holds while a store is active: not an `LCtx`, so that any
/// read of it fails.
fn placeholder() -> LCtx {
    LCtx::from_obj(Obj::boxed(0))
}

/// The state's `LCtx`, taken out and the placeholder left in its place.
fn take_state_lctx(m: &mut CompilerM<'_>) -> LCtx {
    let mut taken = None;
    m.state().update(|s| {
        s.update_lctx(|l| {
            taken = Some(l);
            placeholder()
        })
    });
    taken.expect("set by the update")
}

/// Runs `f` with `m`'s local context in a store, unless the run has one already. The state's
/// `LCtx` is taken into mirrors and the placeholder left in the state: the run's state is
/// discarded afterwards (`CompilerM.run` is `x.run' s`), so the maps are not put back.
#[allow(unreachable_code)]
pub(crate) fn run<T>(m: &mut CompilerM<'_>, f: impl FnOnce(&mut CompilerM<'_>) -> T) -> T {
    // spec 036 FR4: on <= v4.35 held LCNF passes (e.g. ToImpure) run compiled Lean that reads
    // `CompilerM.State.lctx` directly and would hit the placeholder.

    return f(m);

    let cell = m.state_addr();
    if has_store(cell) {
        return f(m);
    }
    let maps = Maps::of_lean(&take_state_lctx(m));
    STORES.with(|s| {
        s.borrow_mut().push(Store {
            cell,
            maps: Some(maps),
        })
    });
    struct Pop;
    impl Drop for Pop {
        fn drop(&mut self) {
            STORES.with(|s| s.borrow_mut().pop());
        }
    }
    let _pop = Pop;
    f(m)
}

/// Runs `f`, which may read or write the state's `lctx` itself (compiled or interpreted Lean),
/// with the real `LCtx` in the state, and takes it back into the store afterwards. Without a store
/// (or when `f` unwinds, leaving the store suspended) the state's `LCtx` is the local context.
pub(crate) fn suspend<T>(m: &mut CompilerM<'_>, f: impl FnOnce(&mut CompilerM<'_>) -> T) -> T {
    let cell = m.state_addr();
    let Some(maps) = take_maps(cell) else {
        return f(m);
    };
    let l = maps.to_lean();
    drop(maps);
    m.state().update(|s| s.with_lctx(l));
    let r = f(m);
    let maps = Maps::of_lean(&take_state_lctx(m));
    STORES.with(|s| {
        if let Some(st) = s.borrow_mut().iter_mut().rev().find(|st| st.cell == cell) {
            st.maps = Some(maps);
        }
    });
    r
}

/// The local context as a Lean `LCtx` (built from the store's mirrors when the run has one).
pub(crate) fn lctx(m: &CompilerM<'_>) -> LCtx {
    with_maps_ref(m, |maps| maps.to_lean()).unwrap_or_else(|| m.with_state(|s| s.lctx().clone()))
}

/// The local context of the run whose `ST.Ref` is at `cell`, built from its store, when it has an
/// active one (an export handed the state's reference itself).
pub(crate) fn lctx_of_cell(cell: usize) -> Option<LCtx> {
    STORES.with(|s| {
        let s = s.borrow();
        let st = match s.last() {
            Some(st) if st.cell == cell => st,
            _ => s.iter().rev().find(|st| st.cell == cell)?,
        };
        st.maps.as_ref().map(Maps::to_lean)
    })
}

/// `modifyLCtx f` for a function of the whole `LCtx`: under [`suspend`] when the run has a
/// store.
pub(crate) fn modify(m: &mut CompilerM<'_>, f: impl FnOnce(LCtx) -> LCtx) {
    suspend(m, |m| m.state().update(|s| s.update_lctx(f)));
}

/// `findParam?`, `findLetDecl?`, `findFunDecl?` (CompilerM.lean): the map of `kind` and `pu`.
#[inline]
pub(crate) fn find(m: &CompilerM<'_>, kind: Kind, pu: Purity, f: &FVarId) -> Option<Obj> {
    if pu == Purity::Pure
        && let Some(r) = crate::compiler::lcnf::arena::lookup_active(kind, f)
    {
        return r;
    }
    match with_maps_ref(m, |maps| maps.0[slot(kind, pu)].get(f).cloned()) {
        Some(r) => r,
        None => m.with_state(|s| {
            HashMap::<FVarId, Obj>::cast_ref(&lctx_fields(s.lctx())[slot(kind, pu)])
                .get(f)
                .cloned()
        }),
    }
}

/// `findParam? fvarId`.
#[inline]
pub(crate) fn find_param(m: &CompilerM<'_>, pu: Purity, f: &FVarId) -> Option<Param> {
    find(m, Kind::Param, pu, f).map(Param::from_obj)
}

/// `findLetDecl? fvarId`.
#[inline]
pub(crate) fn find_let_decl(m: &CompilerM<'_>, pu: Purity, f: &FVarId) -> Option<LetDecl> {
    find(m, Kind::Let, pu, f).map(LetDecl::from_obj)
}

/// `findFunDecl? fvarId`.
#[inline]
pub(crate) fn find_fun_decl(m: &CompilerM<'_>, pu: Purity, f: &FVarId) -> Option<FunDecl> {
    find(m, Kind::Fun, pu, f).map(FunDecl::from_obj)
}

/// Simp's `findFunDecl'?` (`findFunDecl?`, else through a `let` whose value is a variable with no
/// arguments, again): every hop's two lookups in one visit of the store, borrowing intermediate
/// `LetDecl`s without refcount churn.
pub(crate) fn follow_fun_decl(m: &CompilerM<'_>, pu: Purity, f: &FVarId) -> Option<FunDecl> {
    use lean_types::lean::compiler::lcnf::basic::LetValueView;
    if !crate::compiler::lcnf::arena::active()
        && let Some(r) = with_maps_ref(m, |maps| {
            let funs = &maps.0[slot(Kind::Fun, pu)];
            let lets = &maps.0[slot(Kind::Let, pu)];
            let mut cur: &FVarId = f;
            loop {
                if let Some(d) = funs.get(cur) {
                    return Some(FunDecl::cast_ref(d).clone());
                }
                let d = LetDecl::cast_ref(lets.get(cur)?);
                match d.value().view() {
                    LetValueView::Fvar { fvar_id, args } if args.is_empty() => cur = fvar_id,
                    _ => return None,
                }
            }
        })
    {
        return r;
    }
    let mut owned_f;
    let mut cur: &FVarId = f;
    loop {
        if let Some(d) = find(m, Kind::Fun, pu, cur) {
            return Some(FunDecl::from_obj(d));
        }
        let d = LetDecl::from_obj(find(m, Kind::Let, pu, cur)?);
        match d.value().view() {
            LetValueView::Fvar { fvar_id, args } if args.is_empty() => {
                owned_f = fvar_id.clone();
                cur = &owned_f;
            }
            _ => return None,
        }
    }
}

/// Whether `m`'s run has an active store.
pub(crate) fn active(m: &CompilerM<'_>) -> bool {
    with_maps_ref(m, |_| ()).is_some()
}

/// `(lctx.<kind> pu).contains f` in the active store of the run whose `ST.Ref` is at `cell`, for a
/// reader that cannot hold the run's handle (Specialize's `Collector.collect`, whose test runs
/// inside `Closure.run`); `None` without an active store.
pub(crate) fn contains_in(cell: usize, kind: Kind, pu: Purity, f: &FVarId) -> Option<bool> {
    STORES.with(|s| {
        let s = s.borrow();
        let st = s.iter().rev().find(|st| st.cell == cell)?;
        st.maps
            .as_ref()
            .map(|maps| maps.0[slot(kind, pu)].get(f).is_some())
    })
}

/// `lctx` with its map of `kind` and `pu` replaced by `f`'s (in place when exclusive).
fn update_lean_map(
    lctx: LCtx,
    kind: Kind,
    pu: Purity,
    f: impl FnOnce(HashMap<FVarId, Obj>) -> HashMap<FVarId, Obj>,
) -> LCtx {
    let i = slot(kind, pu);
    let mut o = lctx.into_obj();
    {
        let mut c = o.make_mut().expect("an LCtx");
        let v = c.take(i);
        c.set(i, f(HashMap::from_obj(v)).into_obj());
    }
    LCtx::from_obj(o)
}

/// `LCtx.addParam`, `addLetDecl`, `addFunDecl` under `modifyLCtx`: `key ↦ val` in the map of
/// `kind` and `pu`.
#[inline]
pub(crate) fn insert(m: &mut CompilerM<'_>, kind: Kind, pu: Purity, key: FVarId, val: Obj) {
    let mut kv = Some((key, val));
    if with_maps(m, |maps| {
        let (k, v) = kv.take().expect("unused");
        maps.0[slot(kind, pu)].insert(k, v)
    })
    .is_some()
    {
        return;
    }
    let (k, v) = kv.expect("not taken without a store");
    m.state()
        .update(|s| s.update_lctx(|l| update_lean_map(l, kind, pu, |mp| mp.insert(k, v))));
}

/// Erases `f` from the map of `kind` and `pu` (the arena passes' write-back: spec 023 FR86).
pub(crate) fn erase(m: &mut CompilerM<'_>, kind: Kind, pu: Purity, f: &FVarId) {
    if with_maps(m, |maps| maps.0[slot(kind, pu)].erase(f)).is_some() {
        return;
    }
    m.state()
        .update(|s| s.update_lctx(|l| update_lean_map(l, kind, pu, |mp| mp.erase(f))));
}

/// `modifyLCtx (·.addParam p)`.
pub(crate) fn add_param(m: &mut CompilerM<'_>, pu: Purity, p: Param) {
    insert(m, Kind::Param, pu, p.fvar_id().clone(), p.into_obj());
}

/// `modifyLCtx (·.addLetDecl d)`.
pub(crate) fn add_let_decl(m: &mut CompilerM<'_>, pu: Purity, d: LetDecl) {
    insert(m, Kind::Let, pu, d.fvar_id().clone(), d.into_obj());
}

/// `modifyLCtx (·.addFunDecl d)`.
pub(crate) fn add_fun_decl(m: &mut CompilerM<'_>, pu: Purity, d: FunDecl) {
    insert(m, Kind::Fun, pu, d.fvar_id().clone(), d.into_obj());
}

/// `eraseParam p` (`modifyLCtx (·.eraseParam p)`).
pub(crate) fn erase_param(m: &mut CompilerM<'_>, pu: Purity, p: &Param) {
    if with_maps(m, |maps| maps.0[slot(Kind::Param, pu)].erase(p.fvar_id())).is_none() {
        m.state()
            .update(|s| s.update_lctx(|l| crate::compiler::lcnf::l_ctx::erase_param(l, pu, p)));
    }
}

/// `eraseParams ps`.
pub(crate) fn erase_params(m: &mut CompilerM<'_>, pu: Purity, ps: &LArray<Param>) {
    if with_maps(m, |maps| maps.erase_params(pu, ps)).is_none() {
        m.state()
            .update(|s| s.update_lctx(|l| crate::compiler::lcnf::l_ctx::erase_params(l, pu, ps)));
    }
}

/// `eraseLetDecl d`.
pub(crate) fn erase_let_decl(m: &mut CompilerM<'_>, pu: Purity, d: &LetDecl) {
    if with_maps(m, |maps| maps.0[slot(Kind::Let, pu)].erase(d.fvar_id())).is_none() {
        m.state()
            .update(|s| s.update_lctx(|l| crate::compiler::lcnf::l_ctx::erase_let_decl(l, pu, d)));
    }
}

/// `eraseFunDecl d recursive`.
pub(crate) fn erase_fun_decl(m: &mut CompilerM<'_>, pu: Purity, d: &FunDecl, recursive: bool) {
    if with_maps(m, |maps| maps.erase_fun_decl(pu, d, recursive)).is_none() {
        m.state().update(|s| {
            s.update_lctx(|l| crate::compiler::lcnf::l_ctx::erase_fun_decl(l, pu, d, recursive))
        });
    }
}

/// `eraseCode code`.
pub(crate) fn erase_code(m: &mut CompilerM<'_>, pu: Purity, code: &Code) {
    if with_maps(m, |maps| maps.erase_code(pu, code)).is_none() {
        m.state()
            .update(|s| s.update_lctx(|l| crate::compiler::lcnf::l_ctx::erase_code(pu, code, l)));
    }
}
