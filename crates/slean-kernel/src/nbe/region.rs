//! spec 014 FR30: regions of a declaration's check, whose values are given back when they end.
//!
//! A worker's values live until its session ends: a declaration whose check computes (a
//! `decide +kernel` certificate) holds every value of the computation at once, most of them
//! dead as soon as they were used (the instances and recursor steps between a closed
//! predicate's application and its `Bool`: the CFSG closure's certificates held up to 8.7 GiB a
//! worker). Once a session holds [`region_from`] values (2^20 by default), the weak head normal form of a
//! closed value is computed in a region: its marks are the lengths of the arenas (values, their
//! memos and spines, environments and frames, big numbers, the local context) and
//! of an undo log, which records from then on every write to what was there before (a memo field
//! of an older value, a memo map entry, a cache slot, a table entry). When the region ends with a
//! result that does not need what it made (an older value, or a literal, sort or constant, or an
//! application of older values), and it made [`region_min`] values or more, it is rolled back:
//! the log is undone newest first (an entry it wrote that names what it made is dropped, an older
//! value's memo field restored; one that names only older values stays, logged still for the
//! regions around it, which may have made those), the index entries of the values and
//! environments it made are removed, the arenas are truncated, and the result is made again past
//! them. What the computation found about what it made is then forgotten (a later region computes
//! it again): what it returns is all the caller sees,
//! because every value the caller holds is older than the region (the Rust stack below the region
//! was there before it) and the result is carried out.
//!
//! The level substitutions a region made stay: the substituted levels are cached by substitution
//! (`sub_level`, `sub_levels`), and a substitution's id must not name another one after it.
//!
//! A region is kept (its log stays for the regions around it) when it made little, when its
//! result is a closure or a neutral term over what it made, after an error, or when it did
//! something the log cannot undo (a derived rule, spec 014 FR22, or a free variable still in
//! scope, or a free variable of a local declaration from before it that it opened and that is
//! still in scope): then none of the regions around it rolls back either. `debug_assertions` builds check
//! after each rollback that no table, cache, memo or node names a value, environment or
//! substitution past the arenas ([`Vk::verify_after_rollback`]).

use super::*;

/// The values a region must have made to be rolled back (`SLEAN_TUNE=nbe-region-min`, default 8):
/// below, the rollback costs more than the memory it gives back.
pub(super) fn region_min() -> usize {
    static S: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *S.get_or_init(|| slean_config::tune::<usize>("nbe-region-min").unwrap_or(8))
}

/// The bytes of big numbers' digits a session holds from which regions open whatever its values
/// (when regions are on, [`region_from`]).
const REGION_BIG_FROM: usize = 64 << 20;

/// The bytes of big numbers' digits a region makes that are worth its rollback, whatever its
/// values ([`region_min`]).
const REGION_BIG_MIN: usize = 64 << 10;

/// The memo fields of older values a rollback carries, at most.
const MAX_CARRIED_MEMOS: usize = 64;

/// The regions open at once, at most (one per nested weak head normal form).
const MAX_REGIONS: u32 = 256;

/// The values a session holds before its weak head normal forms of closed values are regions
/// (`SLEAN_TUNE=nbe-region-from`; 2^20 by default, a value past every session's size for none).
/// From 2^20 values (on one quiet 88-core box): the RH export
/// (`--cold-proofs`, 8 threads) 12.99 → 11.00 GiB and 5:56 → 5:45; the FLT export (32 threads)
/// 15.53 → 14.55 GiB at the same check time; a CFSG run's certificates gave back 1.2 G values in
/// four declarations; a `C2013N` certificate of `Fin` values over proofs its regions made (which
/// they keep) 8% to 13% slower. The Mathlib export at -j 8: 417.0–418.3 G instructions:u without,
/// 418.1–418.4 G with.
pub(super) fn region_from() -> usize {
    static S: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *S.get_or_init(|| slean_config::tune::<usize>("nbe-region-from").unwrap_or(1 << 20))
}

/// A region's marks: the lengths it rolls back to. (Not the level substitutions: see the module's documentation.)
#[derive(Clone, Copy, Debug)]
pub(super) struct RegionMark {
    vals: u32,
    spine: u32,
    envs: u32,
    frame_vals: u32,
    bigs: u32,
    lctx: u32,
    closed_noted: u32,
    undo: u32,
    big_bytes: usize,
    /// The mark of the region around it ([`Vk::region_vals`] while it is open).
    outer_vals: u32,
}

/// A write a region's rollback undoes.
#[derive(Clone, Copy, Debug)]
pub(super) enum Undo {
    /// The memo fields of an older value, before the write.
    Memo(u32, Memo),
    EvalMemo(MemoKey),
    InferMemo(u8, MemoKey),
    DeqMemo((u32, u32)),
    DeqFail((u32, u32)),
    /// A slot of a direct-mapped cache.
    EvalOpen(u32),
    EvalClosed(u32),
    Inst(u32),
    Infer(u32),
    InferProj(u32),
    Trim(u32),
    PiTyped(u32),
    ConstTy(NameId, LevelsId),
    Delta(NameId, LevelsId),
    Rule(NameId, u32, LevelsId),
    Collapsed(u32, u32),
    /// A local declaration pushed on `canon`'s list for its type and value.
    Canon(V, V),
}

/// A region's result, kept across its rollback.
enum Carry {
    Old(V),
    Node(Node),
    /// A big number the region made, by its index: moved across the rollback, not copied (a
    /// certificate of numbers of 10^5 digits spent a tenth of its time copying and hashing
    /// them again).
    Big(u32),
    App(V, SmallVec<[V; 8]>),
    /// A memo field's data values the region made (literals, constants, big numbers, neutral
    /// applications and projections), children first: what a region found about an older value
    /// (a list a `List.set` brought to a constructor, over values it made) carried with it.
    Graph(Vec<Fresh>),
}

/// A value a region made that a carried memo field names: its children are older values or
/// earlier ones.
enum Fresh {
    Node(Node),
    Big(u32),
    App(Ref, SmallVec<[Ref; 4]>),
    Proj(u32, u32, Ref),
}

/// A child of a [`Fresh`] value: an older value, or a fresh one by its index.
#[derive(Clone, Copy)]
enum Ref {
    Old(V),
    New(u32),
}

/// The fresh values a carried memo field may name, at most.
const MAX_CARRY: usize = 64;

/// The big numbers carried across a rollback: index, digits (until made again), hash, and the
/// value made again.
type Moved = SmallVec<[(u32, Option<num_bigint::BigUint>, u64, V); 2]>;

impl<'a, const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader>
    Vk<'a, OVERLAY, FLAT, L>
{
    /// Records a write for the open regions to undo.
    #[inline(always)]
    pub(super) fn log(&mut self, u: Undo) {
        if self.regions != 0 {
            self.undo.push(u);
        }
    }

    /// Makes the open regions keep what they made: something they did cannot be undone.
    #[inline]
    pub(super) fn region_keep(&mut self) {
        // The regions open now: those opened later are not.
        self.region_kept = self.region_kept.max(self.regions);
    }

    /// Opens a region for the weak head normal form of `v`, when the session holds
    /// [`region_from`] values and `v` is closed.
    #[inline]
    pub(super) fn region_open(&mut self, v: V) -> Option<RegionMark> {
        // A session of few values holding big numbers of many digits opens them too: a CFSG
        // certificate's worker held 6 GiB of them in 572 k values (below 2^20).
        if (self.vals.len() < self.region_from
            && (self.region_from == usize::MAX || self.big_bytes < REGION_BIG_FROM))
            || self.regions >= MAX_REGIONS
            || self.debug
            || self.derived.exploring
            || self.open(v)
        {
            return None;
        }
        Some(self.region_mark())
    }

    #[cold]
    #[inline(never)]
    pub(super) fn region_mark(&mut self) -> RegionMark {
        if self.regions == 0 {
            self.region_base = (self.vals.len() as u32, self.envs.len() as u32);
        }
        let m = RegionMark {
            vals: self.vals.len() as u32,
            spine: self.spine.len() as u32,
            envs: self.envs.len() as u32,
            frame_vals: self.frame_vals.len() as u32,
            bigs: self.big_nats.len() as u32,
            lctx: self.lctx.len() as u32,
            closed_noted: self.closed_noted.len() as u32,
            undo: self.undo.len() as u32,
            big_bytes: self.big_bytes,
            outer_vals: self.region_vals,
        };
        self.regions += 1;
        self.region_vals = m.vals;
        m
    }

    /// Ends region `m`, whose value's weak head normal form is `r` (or an error): rolled back
    /// when it made [`region_min`] values and its result can be carried out. Returns the result,
    /// made again past the rollback if it was new.
    #[inline(never)]
    pub(super) fn region_close(&mut self, m: RegionMark, r: R<V>) -> R<V> {
        let depth = self.regions;
        self.regions -= 1;
        self.region_vals = m.outer_vals;
        // Kept if it was open when something it cannot undo happened; then so is the region
        // around it, which holds it.
        let kept = self.region_kept >= depth;
        if kept {
            self.region_kept = depth - 1;
        }
        let mut out = r;
        if let Ok(v) = out
            && (self.vals.len() - m.vals as usize >= region_min()
                || self.big_bytes.saturating_sub(m.big_bytes) >= REGION_BIG_MIN)
            && !kept
            && !self.in_scope[m.lctx as usize..].iter().any(|&b| b)
            // A free variable in scope that the region made (a local declaration from before it,
            // opened again in it): its value would go.
            && !self.scope.iter().any(|v| v.0 >= m.vals)
            && let Some(c) = self.carry(v, &m)
            && let Some(memos) = self.carry_memos(&m)
        {
            self.region_rollbacks += 1;
            self.region_freed += (self.vals.len() - m.vals as usize) as u64;
            let mut moved = Moved::new();
            self.take_big(&c, &mut moved);
            for (_, _, c) in &memos {
                self.take_big(c, &mut moved);
            }
            self.rollback(&m);
            out = Ok(self.recreate(c, &mut moved));
            for (x, field, c) in memos {
                let r = self.recreate(c, &mut moved);
                let mm = self.memo_mut(V(x));
                match field {
                    0 => mm.whnf_core = r,
                    1 => mm.whnf = r,
                    2 => mm.ty = r,
                    _ => mm.unfold = r,
                }
            }
        }
        if self.regions == 0 {
            self.undo.clear();
        }
        out
    }

    /// What the region found about older values (their memo fields naming values it made), to
    /// carry across its rollback: none if one of them cannot be carried, or there are too many
    /// (the region is then kept). Forgetting it made checks compute it again: a projection of a
    /// value its region brought to normal form (`Rat.num`, then `Rat.den`, of a rational
    /// computation) computed the value again, and again for each projection after (a Mathlib
    /// declaration of rational arithmetic, `E₆_qExpansion_coeff_one`, made 41.5 M values for
    /// its 42 k).
    fn carry_memos(&self, m: &RegionMark) -> Option<Vec<(u32, u8, Carry)>> {
        let mut out = Vec::new();
        let mut seen: FxHashMap<u32, ()> = FxHashMap::default();
        for u in &self.undo[m.undo as usize..] {
            let Undo::Memo(x, _) = *u else { continue };
            if x >= m.vals || seen.insert(x, ()).is_some() {
                continue;
            }
            let mm = *self.memo(V(x));
            for (field, f) in [
                (0u8, mm.whnf_core),
                (1, mm.whnf),
                (2, mm.ty),
                (3, mm.unfold),
            ] {
                if f == V::NONE || f == NO_UNFOLD || f.0 < m.vals {
                    continue;
                }
                if out.len() >= MAX_CARRIED_MEMOS {
                    return None;
                }
                let c = match self.carry(f, m) {
                    Some(c) => c,
                    None => self.carry_graph(f, m)?,
                };
                out.push((x, field, c));
            }
        }
        Some(out)
    }

    /// What of `v` a rollback to `mark` values keeps, if it can.
    fn carry(&self, v: V, m: &RegionMark) -> Option<Carry> {
        let mark = m.vals;
        if v.0 < mark {
            return Some(Carry::Old(v));
        }
        let n = self.node(v);
        match n.tag {
            Tag::Nat | Tag::Str | Tag::Sort | Tag::Const => Some(Carry::Node(n)),
            Tag::NatBig if n.a < m.bigs => Some(Carry::Node(n)),
            Tag::NatBig => Some(Carry::Big(n.a)),
            Tag::App => {
                let args = &self.spine[n.b as usize..(n.b + n.c) as usize];
                (n.a < mark && args.iter().all(|a| a.0 < mark))
                    .then(|| Carry::App(V(n.a), SmallVec::from_slice(args)))
            }
            _ => None,
        }
    }

    /// Takes the digits of the big number `c` carries out of the session, before the rollback
    /// drops them.
    fn take_big(&mut self, c: &Carry, moved: &mut Moved) {
        if let Carry::Graph(g) = c {
            for f in g {
                if let Fresh::Big(i) = *f {
                    self.take_big(&Carry::Big(i), moved);
                }
            }
            return;
        }
        if let Carry::Big(i) = *c
            && !moved.iter().any(|e| e.0 == i)
        {
            let b = std::mem::take(&mut self.big_nats[i as usize]);
            // The rollback gives back the rest (`push_big`'s 16).
            self.big_bytes -= (b.bits() as usize).div_ceil(8);
            moved.push((i, Some(b), self.big_hashes[i as usize], V::NONE));
        }
    }

    fn recreate(&mut self, c: Carry, moved: &mut Moved) -> V {
        match c {
            Carry::Old(v) => v,
            Carry::Node(n) => self.intern(n),
            Carry::Big(i) => {
                let e = moved
                    .iter_mut()
                    .find(|e| e.0 == i)
                    .expect("a big number taken");
                if e.3 == V::NONE {
                    let (b, h) = (e.1.take().expect("its digits"), e.2);
                    let id = match self.find_big(&b, h) {
                        Some(id) => id,
                        None => self.push_big(b, h),
                    };
                    e.3 = self.intern(Node::new(Tag::NatBig, false, id, 0, 0, 0));
                }
                e.3
            }
            Carry::App(head, args) => self.mk_apps(head, &args),
            Carry::Graph(g) => {
                let mut made: Vec<V> = Vec::with_capacity(g.len());
                let get = |made: &Vec<V>, r: Ref| match r {
                    Ref::Old(v) => v,
                    Ref::New(i) => made[i as usize],
                };
                for f in g {
                    let v = match f {
                        Fresh::Node(n) => self.intern(n),
                        Fresh::Big(i) => self.recreate(Carry::Big(i), moved),
                        Fresh::App(head, args) => {
                            let h = get(&made, head);
                            let args: SmallVec<[V; 8]> =
                                args.iter().map(|&a| get(&made, a)).collect();
                            self.mk_apps(h, &args)
                        }
                        Fresh::Proj(s, i, x) => {
                            let x = get(&made, x);
                            let open = self.open(x);
                            self.intern(Node::new(Tag::Proj, open, s, i, x.0, 0))
                        }
                    };
                    made.push(v);
                }
                *made.last().expect("a carried value")
            }
        }
    }

    /// The data values the region made that `v` is, children first ([`Carry::Graph`]), if there
    /// are at most [`MAX_CARRY`] and none is a closure or a free variable.
    fn carry_graph(&self, v: V, m: &RegionMark) -> Option<Carry> {
        let mut out: Vec<Fresh> = Vec::new();
        let mut index: FxHashMap<u32, u32> = FxHashMap::default();
        match self.carry_value(v, m, &mut out, &mut index)? {
            Ref::Old(v) => Some(Carry::Old(v)),
            Ref::New(_) => Some(Carry::Graph(out)),
        }
    }

    fn carry_value(
        &self,
        v: V,
        m: &RegionMark,
        out: &mut Vec<Fresh>,
        index: &mut FxHashMap<u32, u32>,
    ) -> Option<Ref> {
        if v.0 < m.vals {
            return Some(Ref::Old(v));
        }
        if let Some(&i) = index.get(&v.0) {
            return Some(Ref::New(i));
        }
        if out.len() >= MAX_CARRY {
            return None;
        }
        // A value the region brought to its normal form is carried as that form: a copy of the
        // value would have no memo, and computing it again for each use made a certificate of
        // `Fin` steps 22 times the instructions.
        let w = self.memo(v).whnf;
        if w != V::NONE && w != v {
            let r = self.carry_value(w, m, out, index)?;
            if let Ref::New(i) = r {
                index.insert(v.0, i);
            }
            return Some(r);
        }
        let n = self.node(v);
        let f = match n.tag {
            Tag::Nat | Tag::Str | Tag::Sort | Tag::Const => Fresh::Node(n),
            Tag::NatBig if n.a < m.bigs => Fresh::Node(n),
            Tag::NatBig => Fresh::Big(n.a),
            Tag::App => {
                let head = self.carry_value(V(n.a), m, out, index)?;
                let mut args = SmallVec::new();
                for i in n.b..n.b + n.c {
                    args.push(self.carry_value(self.spine[i as usize], m, out, index)?);
                }
                Fresh::App(head, args)
            }
            Tag::Proj => Fresh::Proj(n.a, n.b, self.carry_value(V(n.c), m, out, index)?),
            _ => return None,
        };
        if out.len() >= MAX_CARRY {
            return None;
        }
        let i = out.len() as u32;
        out.push(f);
        index.insert(v.0, i);
        Some(Ref::New(i))
    }

    /// Rolls back to `m`: undoes the log newest first, removes the index entries of what was
    /// made since, and truncates the arenas.
    fn rollback(&mut self, m: &RegionMark) {
        // A write this rollback keeps (it names only what was there before this region) may name
        // what a region around it made: it stays in the log for them.
        let (bv, be) = self.region_base;
        let mut relog: Vec<Undo> = Vec::new();
        while self.undo.len() > m.undo as usize {
            let Some(u) = self.undo.pop() else { break };
            self.undo_one(u, m.vals, m.envs);
            if self.regions > 0 && self.names_fresh(&u, bv, be) {
                relog.push(u);
            }
        }
        self.undo.extend(relog.into_iter().rev());
        for id in (m.vals..self.vals.len() as u32).rev() {
            let h = val_hash32(&self.vals[id as usize]);
            self.val_index.remove(h, id);
        }
        for id in (m.envs..self.envs.len() as u32).rev() {
            let h = env_hash32(&self.envs[id as usize], &self.frame_vals);
            self.env_index.remove(h, id);
        }
        for i in (m.bigs..self.big_nats.len() as u32).rev() {
            self.big_bytes -= (self.big_nats[i as usize].bits() as usize).div_ceil(8) + 16;
            let h = self.big_hashes[i as usize];
            if let Ok(e) = self.big_index.find_entry(h, |&j| j == i) {
                e.remove();
            }
        }
        self.vals.truncate(m.vals as usize);
        self.memo.truncate(m.vals as usize);
        self.spine.truncate(m.spine as usize);
        self.envs.truncate(m.envs as usize);
        self.frame_vals.truncate(m.frame_vals as usize);
        self.big_nats.truncate(m.bigs as usize);
        self.big_hashes.truncate(m.bigs as usize);
        self.lctx.truncate(m.lctx as usize);
        self.in_scope.truncate(m.lctx as usize);
        self.closed_noted.truncate(m.closed_noted as usize);
        // Each rollback of a small session, and every 256th past it, is checked.
        #[cfg(debug_assertions)]
        if self.vals.len() < 1 << 16 || self.region_rollbacks % 256 == 0 {
            self.verify_after_rollback();
        }
    }

    /// Whether what write `u` left names a value past `bv` or an environment past `be`.
    fn names_fresh(&self, u: &Undo, bv: u32, be: u32) -> bool {
        let fresh = |v: V| v != V::NONE && v != NO_UNFOLD && v.0 >= bv;
        match *u {
            Undo::Memo(v, _) => self.memo.get(v as usize).is_some_and(|m| {
                fresh(m.whnf_core) || fresh(m.whnf) || fresh(m.ty) || fresh(m.unfold)
            }),
            Undo::EvalMemo(k) => self
                .eval_memo
                .get(&k)
                .is_some_and(|&v| k.1 >= be || fresh(v)),
            Undo::InferMemo(i, k) => self.infer_memo[usize::from(i)]
                .get(&k)
                .is_some_and(|&(t, _)| k.1 >= be || fresh(t)),
            Undo::DeqMemo(k) => (k.0 >= bv || k.1 >= bv) && self.deq_memo.contains_key(&k),
            Undo::DeqFail(k) => (k.0 >= bv || k.1 >= bv) && self.deq_fail.contains_key(&k),
            Undo::EvalOpen(s) => {
                let c = self.eval_open[s as usize];
                c.0 != u32::MAX && (c.1 >= be || fresh(V(c.3)))
            }
            Undo::EvalClosed(s) => {
                let c = self.eval_closed[s as usize];
                c.0 != u32::MAX && fresh(V(c.2))
            }
            Undo::Inst(s) => {
                let c = self.inst_cache[s as usize];
                c.0 != u32::MAX && (c.0 >= bv || c.1 >= bv || fresh(V(c.2)))
            }
            Undo::Infer(s) => {
                let c = self.infer_cache[s as usize];
                c.e != u32::MAX && (c.env >= be || fresh(c.t))
            }
            Undo::InferProj(s) => {
                let c = self.infer_proj[s as usize];
                c.e != u32::MAX && (c.env >= be || fresh(c.t))
            }
            Undo::Trim(s) => {
                let c = self.trim_cache[s as usize];
                c.0 != u32::MAX && (c.0 >= be || c.2 >= be)
            }
            Undo::PiTyped(k) => self
                .pi_typed_ty
                .get(&k)
                .is_some_and(|&t| k >= bv || fresh(t)),
            Undo::ConstTy(c, ls) => self.const_ty.get(&(c, ls)).is_some_and(|&t| fresh(t)),
            Undo::Delta(c, ls) => self.delta.get(&(c, ls)).is_some_and(|&t| fresh(t)),
            Undo::Rule(c, i, ls) => self.rules.get(&(c, i, ls)).is_some_and(|&t| fresh(t)),
            Undo::Collapsed(v, e) => self
                .collapsed
                .get(&(v, e))
                .is_some_and(|r| v >= bv || e >= be || r.0 >= be),
            // Undone whole.
            Undo::Canon(..) => false,
        }
    }

    /// Undoes write `u` of a region rolled back to `nv` values and `ne` environments: an entry
    /// that names only what was there before stays (what the region found about older values is
    /// still true, and computing it again is what made checks that roll back many regions
    /// slow); one that names what the region made goes.
    fn undo_one(&mut self, u: Undo, nv: u32, ne: u32) {
        let fresh = |v: V| v != V::NONE && v != NO_UNFOLD && v.0 >= nv;
        match u {
            Undo::Memo(v, old) => {
                if let Some(m) = self.memo.get_mut(v as usize) {
                    if fresh(m.whnf_core) {
                        m.whnf_core = old.whnf_core;
                    }
                    if fresh(m.whnf) {
                        m.whnf = old.whnf;
                    }
                    if fresh(m.ty) {
                        m.ty = old.ty;
                    }
                    if fresh(m.unfold) {
                        m.unfold = old.unfold;
                    }
                }
            }
            Undo::EvalMemo(k) => {
                if self
                    .eval_memo
                    .get(&k)
                    .is_some_and(|&v| k.1 >= ne || fresh(v))
                {
                    self.eval_memo.remove(&k);
                }
            }
            Undo::InferMemo(i, k) => {
                let m = &mut self.infer_memo[usize::from(i)];
                if m.get(&k).is_some_and(|&(t, _)| k.1 >= ne || fresh(t)) {
                    m.remove(&k);
                }
            }
            Undo::DeqMemo(k) => {
                if k.0 >= nv || k.1 >= nv {
                    self.deq_memo.remove(&k);
                }
            }
            Undo::DeqFail(k) => {
                if k.0 >= nv || k.1 >= nv {
                    self.deq_fail.remove(&k);
                }
            }
            Undo::EvalOpen(s) => {
                let c = &mut self.eval_open[s as usize];
                if c.0 != u32::MAX && (c.1 >= ne || fresh(V(c.3))) {
                    c.0 = u32::MAX;
                }
            }
            Undo::EvalClosed(s) => {
                let c = &mut self.eval_closed[s as usize];
                if c.0 != u32::MAX && fresh(V(c.2)) {
                    c.0 = u32::MAX;
                }
            }
            Undo::Inst(s) => {
                let c = &mut self.inst_cache[s as usize];
                if c.0 != u32::MAX && (c.0 >= nv || c.1 >= nv || fresh(V(c.2))) {
                    c.0 = u32::MAX;
                }
            }
            Undo::Infer(s) => {
                let c = &mut self.infer_cache[s as usize];
                if c.e != u32::MAX && (c.env >= ne || fresh(c.t)) {
                    c.e = u32::MAX;
                }
            }
            Undo::InferProj(s) => {
                let c = &mut self.infer_proj[s as usize];
                if c.e != u32::MAX && (c.env >= ne || fresh(c.t)) {
                    c.e = u32::MAX;
                }
            }
            Undo::Trim(s) => {
                let c = &mut self.trim_cache[s as usize];
                if c.0 != u32::MAX && (c.0 >= ne || c.2 >= ne) {
                    c.0 = u32::MAX;
                }
            }
            Undo::PiTyped(k) => {
                if k >= nv || self.pi_typed_ty.get(&k).is_some_and(|&t| fresh(t)) {
                    self.pi_typed_ty.remove(&k);
                }
            }
            Undo::ConstTy(c, ls) => {
                if self.const_ty.get(&(c, ls)).is_some_and(|&t| fresh(t)) {
                    self.const_ty.remove(&(c, ls));
                }
            }
            Undo::Delta(c, ls) => {
                if self.delta.get(&(c, ls)).is_some_and(|&t| fresh(t)) {
                    self.delta.remove(&(c, ls));
                }
            }
            Undo::Rule(c, i, ls) => {
                if self.rules.get(&(c, i, ls)).is_some_and(|&t| fresh(t)) {
                    self.rules.remove(&(c, i, ls));
                }
            }
            Undo::Collapsed(v, e) => {
                if v >= nv || e >= ne || self.collapsed.get(&(v, e)).is_some_and(|r| r.0 >= ne) {
                    self.collapsed.remove(&(v, e));
                }
            }
            Undo::Canon(ty, val) => {
                // The local declaration pushed is the region's: the local context goes back.
                if let Some(list) = self.canon.get_mut(&(ty, val)) {
                    list.pop();
                    if list.is_empty() {
                        self.canon.remove(&(ty, val));
                    }
                }
            }
        }
    }

    /// spec 014 FR30: after a rollback, nothing names a value, environment, substitution, big
    /// number or local declaration past the arenas.
    #[cfg(debug_assertions)]
    pub(super) fn verify_after_rollback(&self) {
        let (nv, ne, ns) = (
            self.vals.len() as u32,
            self.envs.len() as u32,
            self.sub_args.len() as u32,
        );
        let nb = self.big_nats.len() as u32;
        let nl = self.lctx.len() as u32;
        let val = |v: V, what: &str| {
            assert!(
                v.is_none() || v == NO_UNFOLD || v.0 < nv,
                "{what} names value {} of {nv}",
                v.0
            );
        };
        let env = |e: u32, what: &str| assert!(e < ne, "{what} names environment {e} of {ne}");
        let sub = |s: u32, what: &str| assert!(s < ns, "{what} names substitution {s} of {ns}");
        for (i, n) in self.vals.iter().enumerate() {
            match n.tag {
                Tag::App => {
                    val(V(n.a), "an application's head");
                    assert!(n.b + n.c <= self.spine.len() as u32, "value {i}'s spine");
                }
                Tag::Lam | Tag::Pi | Tag::PiTyped => {
                    env(n.b, "a closure");
                    sub(n.c, "a closure");
                    if n.tag != Tag::Lam {
                        val(V(n.d), "a Pi's domain");
                    }
                }
                Tag::Proj => val(V(n.c), "a projection"),
                Tag::NatBig => assert!(n.a < nb, "value {i}'s big number"),
                Tag::FVar => assert!(n.a < nl, "value {i}'s local declaration"),
                _ => {}
            }
        }
        for m in &self.memo {
            val(m.whnf_core, "a memo");
            val(m.whnf, "a memo");
            val(m.ty, "a memo");
            val(m.unfold, "a memo");
        }
        for &v in &self.spine[..] {
            val(v, "a spine");
        }
        for &v in &self.frame_vals {
            val(v, "a frame");
        }
        for e in &self.envs {
            if e.frame {
                let n = if e.sparse { u32::from(e.depth) } else { e.len };
                assert!(
                    e.head.0 + n <= self.frame_vals.len() as u32,
                    "a frame's values"
                );
            } else if e.len > 0 {
                val(e.head, "an environment");
                env(e.tail.0, "an environment's tail");
                env(e.base.0, "an environment's base");
            }
        }
        for d in &self.lctx {
            val(d.ty, "a local declaration");
            val(d.val, "a local declaration");
        }
        for &v in &self.scope {
            val(v, "the scope");
            let n = self.vals[v.0 as usize];
            assert!(
                n.tag == Tag::FVar && self.in_scope[n.a as usize],
                "the scope's free variable {}",
                v.0
            );
        }
        for (&(_, en, s), &v) in self.eval_memo.entries() {
            env(en, "the evaluation memo");
            sub(s, "the evaluation memo");
            val(v, "the evaluation memo");
        }
        for m in &self.infer_memo {
            for (&(_, e, s), &(t, _)) in m.entries() {
                env(e, "the inference memo");
                sub(s, "the inference memo");
                val(t, "the inference memo");
            }
        }
        for (&(a, b), _) in self.deq_memo.entries() {
            val(V(a), "the definitional-equality memo");
            val(V(b), "the definitional-equality memo");
        }
        for (&(a, b), _) in self.deq_fail.entries() {
            val(V(a), "the definitional-equality failures");
            val(V(b), "the definitional-equality failures");
        }
        for &(e, en, s, v) in self.eval_open.iter() {
            if e != u32::MAX {
                env(en, "the open evaluation cache");
                sub(s, "the open evaluation cache");
                val(V(v), "the open evaluation cache");
            }
        }
        for &(e, s, v) in self.eval_closed.iter() {
            if e != u32::MAX {
                sub(s, "the closed evaluation cache");
                val(V(v), "the closed evaluation cache");
            }
        }
        for &(c, x, r) in self.inst_cache.iter() {
            if c != u32::MAX {
                val(V(c), "the instantiation cache");
                val(V(x), "the instantiation cache");
                val(V(r), "the instantiation cache");
            }
        }
        for c in self.infer_cache.iter().chain(self.infer_proj.iter()) {
            if c.e != u32::MAX {
                env(c.env, "the inference cache");
                sub(c.sub, "the inference cache");
                val(c.t, "the inference cache");
            }
        }
        for &(e, _, out) in self.trim_cache.iter() {
            if e != u32::MAX {
                env(e, "the trim cache");
                env(out, "the trim cache");
            }
        }
        for (&k, &v) in &self.pi_typed_ty {
            val(V(k), "the lambda types");
            val(v, "the lambda types");
        }
        for v in self
            .const_ty
            .values()
            .chain(self.delta.values())
            .chain(self.rules.values())
        {
            val(*v, "a constant's value");
        }
        for (&(v, e), &r) in &self.collapsed {
            val(V(v), "the collapsed environments");
            env(e, "the collapsed environments");
            env(r.0, "the collapsed environments");
        }
        for (&(ty, v), list) in &self.canon {
            val(ty, "the local declarations by value");
            val(v, "the local declarations by value");
            assert!(
                list.iter().all(|&i| i < nl),
                "the local declarations by value"
            );
        }
        for &s in self.sub_index.values() {
            sub(s, "the substitution index");
        }
        for id in self.val_index.ids() {
            val(V(id), "the value index");
        }
        for id in self.env_index.ids() {
            env(id, "the environment index");
        }
        for &i in self.big_index.iter() {
            assert!(i < nb, "the big-number index");
        }
        for n in &self.closed_noted {
            val(n.whnf(), "a noted closed value");
        }
        for v in [
            self.w.nat,
            self.w.nat_zero,
            self.w.nat_succ,
            self.w.string,
            self.w.bool_true,
            self.w.bool_false,
            self.w.dummy,
            self.w.sort0,
            self.w.sort1,
        ] {
            val(v, "a well-known value");
        }
    }
}
