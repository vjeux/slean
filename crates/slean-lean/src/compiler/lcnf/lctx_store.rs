//! `CompilerM.State.lctx` (src/Lean/Compiler/LCNF/CompilerM.lean and LCtx.lean, Copyright Lean
//! FRO, Apache 2.0) held in Rust while a run Rust drives is active: spec 019 FR6.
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

use lean_containers::hash_map::HashMapExt;
use lean_containers::key::Key as _;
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
use std::cell::RefCell;

/// One cell of a bucket: the key's hash (`hash k`, kept to index and to skip unequal keys), the
/// key and the value.
struct Cell {
    hash: u64,
    key: FVarId,
    val: Obj,
}

/// A `Std.HashMap FVarId V` as Rust vectors: its size, and each bucket's cells from its tail to
/// its head (Lean conses a new key at the head of its bucket; here it is pushed last).
pub(crate) struct MirrorMap {
    size: usize,
    buckets: Vec<Vec<Cell>>,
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
    /// `{}` (`Std.HashMap.emptyWithCapacity`): no cell, the default capacity's buckets (spec 019 FR8:
    /// an assignment of the dead-branch pass).
    pub(crate) fn empty() -> Self {
        let n =
            lean_containers::hash_map::bucket_count(lean_containers::hash_map::DEFAULT_CAPACITY);
        MirrorMap {
            size: 0,
            buckets: (0..n).map(|_| Vec::new()).collect(),
        }
    }

    /// The Lean map `m` (a `Std.HashMap FVarId V`), cell for cell.
    pub(crate) fn of_lean(m: &Obj) -> Self {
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
        let mut out = Vec::with_capacity(buckets.len());
        for b in buckets.iter() {
            let mut cells = Vec::new();
            let mut l = b;
            while l.unbox() != Some(0) {
                let Some(c) = l.ctor().filter(|c| c.tag() == 1) else {
                    not_a_map(m)
                };
                let [k, v, tail] = c.fields() else {
                    not_a_map(m)
                };
                let key = FVarId::cast_ref(k).clone();
                cells.push(Cell {
                    hash: key.key_hash(),
                    key,
                    val: v.clone(),
                });
                l = tail;
            }
            cells.reverse();
            out.push(cells);
        }
        MirrorMap { size, buckets: out }
    }

    /// The Lean map: `{ size, buckets }`, each bucket's cells consed from its tail. An untouched
    /// `{}` is the shared `{}`.
    pub(crate) fn to_lean(&self) -> Obj {
        let default =
            lean_containers::hash_map::bucket_count(lean_containers::hash_map::DEFAULT_CAPACITY);
        if self.size == 0 && self.buckets.len() == default {
            return HashMap::<FVarId, Obj>::empty().into_obj();
        }
        let buckets: Vec<Obj> = self
            .buckets
            .iter()
            .map(|cells| {
                cells.iter().fold(Obj::boxed(0), |tail, c| {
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
    pub(crate) fn get(&self, k: &FVarId) -> Option<&Obj> {
        let hash = k.key_hash();
        self.buckets[mk_idx(hash, self.buckets.len())]
            .iter()
            .rev()
            .find(|c| c.hash == hash && c.key.key_eq(k))
            .map(|c| &c.val)
    }

    /// `m.insert k v`: an existing key's cell gets the new key and value in place; a new key goes
    /// at the head of its bucket, and the buckets double once the size passes three quarters of
    /// their count (`expandIfNecessary`).
    pub(crate) fn insert(&mut self, key: FVarId, val: Obj) {
        let hash = key.key_hash();
        let n = self.buckets.len();
        let bucket = &mut self.buckets[mk_idx(hash, n)];
        if let Some(c) = bucket
            .iter_mut()
            .rev()
            .find(|c| c.hash == hash && c.key.key_eq(&key))
        {
            c.key = key;
            c.val = val;
            return;
        }
        bucket.push(Cell { hash, key, val });
        self.size += 1;
        if self.size * 4 / 3 > n {
            self.expand();
        }
    }

    /// `expand`: twice the buckets, each cell moved to the head of its new bucket, the old buckets
    /// in order and each from its head (`reinsertAux`).
    fn expand(&mut self) {
        let n2 = self.buckets.len() * 2;
        let old = std::mem::replace(&mut self.buckets, (0..n2).map(|_| Vec::new()).collect());
        for cells in old {
            for c in cells.into_iter().rev() {
                let j = mk_idx(c.hash, n2);
                self.buckets[j].push(c);
            }
        }
    }

    /// `m.erase k`.
    pub(crate) fn erase(&mut self, k: &FVarId) {
        let hash = k.key_hash();
        let n = self.buckets.len();
        let bucket = &mut self.buckets[mk_idx(hash, n)];
        if let Some(i) = bucket
            .iter()
            .rposition(|c| c.hash == hash && c.key.key_eq(k))
        {
            bucket.remove(i);
            self.size -= 1;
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

/// `f` on the maps of `m`'s run, when it has an active store.
#[inline]
fn with_maps<R>(m: &CompilerM<'_>, f: impl FnOnce(&mut Maps) -> R) -> Option<R> {
    let cell = m.state_addr();
    STORES.with(|s| {
        let mut s = s.borrow_mut();
        let st = s.iter_mut().rev().find(|st| st.cell == cell)?;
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
    slean_version::if_lt_4_36! {
        return f(m);
    }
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
    with_maps(m, |maps| maps.to_lean()).unwrap_or_else(|| m.with_state(|s| s.lctx().clone()))
}

/// The local context of the run whose `ST.Ref` is at `cell`, built from its store, when it has an
/// active one (an export handed the state's reference itself).
pub(crate) fn lctx_of_cell(cell: usize) -> Option<LCtx> {
    STORES.with(|s| {
        s.borrow()
            .iter()
            .rev()
            .find(|st| st.cell == cell)
            .and_then(|st| st.maps.as_ref().map(Maps::to_lean))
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
    match with_maps(m, |maps| maps.0[slot(kind, pu)].get(f).cloned()) {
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
/// arguments, again): every hop's two lookups in one visit of the store.
pub(crate) fn follow_fun_decl(m: &CompilerM<'_>, pu: Purity, f: &FVarId) -> Option<FunDecl> {
    use lean_types::lean::compiler::lcnf::basic::LetValueView;
    let follow = |find: &dyn Fn(Kind, &FVarId) -> Option<Obj>| {
        let mut f = f.clone();
        loop {
            if let Some(d) = find(Kind::Fun, &f) {
                return Some(FunDecl::from_obj(d));
            }
            let d = LetDecl::from_obj(find(Kind::Let, &f)?);
            match d.value().view() {
                LetValueView::Fvar { fvar_id, args } if args.is_empty() => f = fvar_id.clone(),
                _ => return None,
            }
        }
    };
    match with_maps(m, |maps| {
        follow(&|k, f| maps.0[slot(k, pu)].get(f).cloned())
    }) {
        Some(r) => r,
        None => follow(&|k, f| find(m, k, pu, f)),
    }
}

/// Whether `m`'s run has an active store.
pub(crate) fn active(m: &CompilerM<'_>) -> bool {
    with_maps(m, |_| ()).is_some()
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

#[cfg(test)]
mod tests {
    use super::*;

    fn fvar(i: u64) -> FVarId {
        use lean_types::init::prelude::NameApi as _;
        use lean_types::lean::expr::FVarIdApi as _;
        FVarId::mk(lean_types::init::prelude::Name::num(
            lean_types::init::prelude::Name::str(
                lean_types::init::prelude::Name::anonymous(),
                lean_obj::LString::new("_uniq"),
            ),
            Nat::from_u64(i),
        ))
    }

    /// The Lean map's buckets, each from its head, as `(key index, value)` pairs.
    fn cells(m: &Obj) -> (usize, Vec<Vec<(Obj, Obj)>>) {
        let c = m.ctor().expect("a map");
        let [size, buckets] = c.fields() else {
            panic!("a map")
        };
        let size = Nat::cast_ref(size).to_small().expect("small");
        let out = LArray::<Obj>::cast_ref(buckets)
            .iter()
            .map(|b| {
                let mut v = Vec::new();
                let mut l = b;
                while l.unbox() != Some(0) {
                    let c = l.ctor().expect("a cell");
                    let [k, x, tail] = c.fields() else {
                        panic!("a cell")
                    };
                    v.push((k.clone(), x.clone()));
                    l = tail;
                }
                v
            })
            .collect();
        (size, out)
    }

    fn same(a: &Obj, b: &Obj) {
        let (sa, ca) = cells(a);
        let (sb, cb) = cells(b);
        assert_eq!(sa, sb, "sizes");
        assert_eq!(ca.len(), cb.len(), "bucket counts");
        for (i, (x, y)) in ca.iter().zip(cb.iter()).enumerate() {
            assert_eq!(x.len(), y.len(), "bucket {i}'s length");
            for ((k1, v1), (k2, v2)) in x.iter().zip(y.iter()) {
                assert!(k1.ptr_eq(k2) && v1.ptr_eq(v2), "bucket {i}'s cells");
            }
        }
    }

    /// spec 019 FR6: a mirror and the Lean map agree, bucket for bucket and cell for cell, after
    /// any sequence of inserts (new keys, existing keys) and erases (present keys, absent ones),
    /// across the expansions; and a mirror read back from the Lean map builds it again.
    #[test]
    fn mirror_map_builds_leans_map() {
        let keys: Vec<FVarId> = (0..300).map(fvar).collect();
        let mut lean: HashMap<FVarId, Obj> = HashMapExt::empty();
        let mut mirror = MirrorMap::of_lean(lean.obj());
        // A fixed pseudo-random walk (an LCG): inserts twice as likely as erases.
        let mut x: u64 = 12345;
        for step in 0..5000u64 {
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let k = &keys[((x >> 33) % keys.len() as u64) as usize];
            if (x >> 20) % 3 == 0 {
                lean = lean.erase(k);
                mirror.erase(k);
            } else {
                let v = Nat::from_u64(step).into_obj();
                lean = lean.insert(k.clone(), v.clone());
                mirror.insert(k.clone(), v);
            }
            if step % 997 == 0 {
                same(lean.obj(), &mirror.to_lean());
                same(lean.obj(), &MirrorMap::of_lean(lean.obj()).to_lean());
            }
        }
        same(lean.obj(), &mirror.to_lean());
        let imported = MirrorMap::of_lean(lean.obj());
        for k in &keys {
            let want = lean.get(k).map(|v| v.addr());
            assert_eq!(want, mirror.get(k).map(|v| v.addr()), "lookups agree");
            assert_eq!(
                want,
                imported.get(k).map(|v| v.addr()),
                "an imported mirror's too"
            );
        }
    }

    /// spec 019 FR8: an empty mirror is Lean's `{}`, and the inserts the dead-branch pass makes (new
    /// keys, then existing ones replaced) build the map Lean's inserts build, across the expansions.
    #[test]
    fn an_empty_mirror_builds_leans_map_by_inserts() {
        let mut lean: HashMap<FVarId, Obj> = HashMapExt::empty();
        let mut mirror = MirrorMap::empty();
        same(lean.obj(), &mirror.to_lean());
        for round in 0..3u64 {
            for i in 0..200 {
                let k = fvar(i * 7 % 200);
                let v = Nat::from_u64(round * 1000 + i).into_obj();
                lean = lean.insert(k.clone(), v.clone());
                mirror.insert(k, v);
            }
            same(lean.obj(), &mirror.to_lean());
        }
    }
}
