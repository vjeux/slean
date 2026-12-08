//! Definitional equality of values. Follows Lean 4's `is_def_eq_core` (v4.36.0, as ported
//! in [`crate::tc`]): quick checks, `whnf_core` with cheap projections, proof irrelevance,
//! lazy delta reduction by definitional height, then congruence, eta, structure eta,
//! string literal expansion and unit-like types.

use slean_term::decl::*;
use slean_term::*;

use super::Vk;
use super::value::*;
use crate::tc::{R, reject};

enum Status {
    Continue,
    Unknown,
    Equal,
    Diff,
}

/// Lean's `compare` on reducibility hints: negative unfolds the left side.
fn compare_hints(h1: ReducibilityHints, h2: ReducibilityHints) -> i32 {
    use ReducibilityHints::*;
    match (h1, h2) {
        (Regular(a), Regular(b)) => {
            if a == b {
                0
            } else if a > b {
                -1
            } else {
                1
            }
        }
        (Opaque, Opaque) | (Abbrev, Abbrev) => 0,
        (Opaque, _) => 1,
        (_, Opaque) => -1,
        (Abbrev, _) => -1,
        (_, Abbrev) => 1,
    }
}

#[inline]
fn pair(a: V, b: V) -> (u32, u32) {
    if a.0 <= b.0 { (a.0, b.0) } else { (b.0, a.0) }
}

/// One side of [`Vk::same_term`]: a term in an environment and substitution, under `base`
/// binders of its own.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Side {
    e: ExprId,
    env: EnvId,
    sub: Sub,
    base: u32,
}

impl Side {
    #[inline]
    fn at(self, e: ExprId) -> Side {
        Side { e, ..self }
    }
}

/// An entry of the visited table of term pairs ([`Vk::first_visit_terms`]).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct SeenTerm {
    stamp: u32,
    a: Side,
    b: Side,
    depth: u32,
}

impl SeenTerm {
    pub(super) const EMPTY: SeenTerm = SeenTerm {
        stamp: 0,
        a: Side {
            e: ExprId(0),
            env: EnvId(0),
            sub: Sub(0),
            base: 0,
        },
        b: Side {
            e: ExprId(0),
            env: EnvId(0),
            sub: Sub(0),
            base: 0,
        },
        depth: 0,
    };
}

/// Entries of each visited table of [`Vk::same`] (direct-mapped, stamped per comparison).
pub(super) const SEEN_SLOTS: usize = 1 << 10;

/// Entries of the table of failed top-level comparisons (direct-mapped).
pub(super) const SAME_FAIL_SLOTS: usize = 1 << 14;

/// Steps a comparison of two closures of different terms may take ([`Vk::same_term`]).
const TERM_FUEL: u32 = 1 << 9;

/// Steps of [`Vk::same`] before it gives up.
const SAME_FUEL: u32 = 1 << 12;

/// Steps of a comparison before [`Vk::same`] records the pairs it visits (a DAG shared
/// below a small comparison costs at most this many repeated steps).
const SEEN_AFTER: u32 = 64;

/// Steps for comparing the arguments of two applications of the same abbreviation or
/// opaque constant before unfolding them.
const ABBREV_PROBE: u64 = 1024;

impl Vk<'_> {
    /// Definitional equality.
    pub(super) fn def_eq(&mut self, t: V, s: V) -> R<bool> {
        if t == s {
            return Ok(true);
        }
        let key = pair(t, s);
        stat!(self.def_eqs);
        if let Some(&r) = self.deq_memo.get(&key)
            && (r || !self.eager)
        {
            return Ok(r);
        }
        stat!(self.def_eq_misses);
        self.guard()?;
        self.tick()?;
        let r = self.def_eq_core(t, s)?;
        if !self.eager {
            self.deq_memo.insert(key, r);
        }
        Ok(r)
    }

    fn quick(&mut self, t: V, s: V) -> R<Option<bool>> {
        if t == s {
            return Ok(Some(true));
        }
        if let Some(&true) = self.deq_memo.get(&pair(t, s)) {
            return Ok(Some(true));
        }
        // A structural comparison first, for values other than closures (two closures go
        // to `def_eq_binding`, which compares their bodies under one local anyway).
        let closure = |g: Tag| matches!(g, Tag::Lam | Tag::Pi | Tag::PiTyped);
        let (nt, ns) = (self.node(t), self.node(s));
        let worth = match (nt.tag, ns.tag) {
            (a, b) if closure(a) && closure(b) => false,
            // Applications: only of the same head and arity.
            (Tag::App, Tag::App) => nt.a == ns.a && nt.c == ns.c,
            (Tag::App, _) | (_, Tag::App) => false,
            _ => true,
        };
        let same = worth && self.same_top(t, s);
        stat!(self.same_calls);
        if same {
            stat!(self.same_hits);
        }
        #[cfg(feature = "nbe-stats")]
        {
            (self.stats.same_steps_ok, self.stats.same_steps_fail) = self.same_steps.get();
        }
        if same {
            self.deq_memo.insert(pair(t, s), true);
            return Ok(Some(true));
        }
        let (nt, ns) = (self.node(t), self.node(s));
        let binder = |g: Tag| matches!(g, Tag::Pi | Tag::PiTyped);
        let lit = |g: Tag| matches!(g, Tag::Nat | Tag::NatBig | Tag::Str);
        Ok(match (nt.tag, ns.tag) {
            (Tag::Lam, Tag::Lam) => Some(self.def_eq_binding(t, s)?),
            (a, b) if binder(a) && binder(b) => Some(self.def_eq_binding(t, s)?),
            (Tag::Sort, Tag::Sort) => Some(self.level_equiv(LevelId(nt.a), LevelId(ns.a))),
            (a, b) if lit(a) && lit(b) => Some(false),
            _ => None,
        })
    }

    /// [`Vk::same`] from the top: a fresh budget and a fresh set of visited pairs (a new
    /// stamp: entries of earlier comparisons no longer count). A pair that failed stays
    /// failed (values do not change), so failures are remembered, lossily.
    fn same_top(&self, t: V, s: V) -> bool {
        let fslot = (mix2(u64::from(t.0), u64::from(s.0)) as usize) & (SAME_FAIL_SLOTS - 1);
        if self.same_fail[fslot].get() == (t.0, s.0) {
            return false;
        }
        let stamp = self.same_stamp.get().wrapping_add(1);
        if stamp == 0 {
            // The stamp wrapped: forget every entry.
            for c in self.same_seen.iter() {
                c.set((0, 0, 0));
            }
            for c in self.same_seen_terms.iter() {
                c.set(SeenTerm::EMPTY);
            }
            self.same_stamp.set(1);
        } else {
            self.same_stamp.set(stamp);
        }
        let mut fuel = SAME_FUEL;
        let r = self.same(t, s, &mut fuel);
        if !r {
            self.same_fail[fslot].set((t.0, s.0));
        }
        #[cfg(feature = "nbe-stats")]
        {
            let steps = u64::from(SAME_FUEL - fuel);
            let st = &self.same_steps;
            st.set((
                st.get().0 + steps * u64::from(r),
                st.get().1 + steps * u64::from(!r),
            ));
        }
        r
    }

    /// Records a pair of compound values as visited; false if it was visited before (in a
    /// DAG, a pair met again was compared successfully, or the comparison would have
    /// stopped). The table is direct-mapped and keeps full keys: it can forget a visit
    /// (the pair is compared again) but never claims one that did not happen.
    #[inline]
    fn first_visit(&self, a: V, b: V) -> bool {
        let stamp = self.same_stamp.get();
        let slot = (mix2(u64::from(a.0), u64::from(b.0)) as usize) & (SEEN_SLOTS - 1);
        let c = &self.same_seen[slot];
        if c.get() == (stamp, a.0, b.0) {
            return false;
        }
        c.set((stamp, a.0, b.0));
        true
    }

    /// [`Vk::first_visit`] for pairs of terms in environments, at a binder depth.
    #[inline]
    fn first_visit_terms(&self, a: Side, b: Side, depth: u32) -> bool {
        let stamp = self.same_stamp.get();
        let h = mix2(
            u64::from(a.e.0) | (u64::from(b.e.0) << 32),
            u64::from(a.env.0) ^ (u64::from(b.env.0) << 32) ^ u64::from(depth) << 20,
        );
        let slot = (h as usize) & (SEEN_SLOTS - 1);
        let key = SeenTerm { stamp, a, b, depth };
        let c = &self.same_seen_terms[slot];
        if c.get() == key {
            return false;
        }
        c.set(key);
        true
    }

    /// Bounded structural equality of values: equal up to the parts of closure
    /// environments their terms do not read (Lean's `==` on the terms they denote). False
    /// means "not shown".
    fn same(&self, a: V, b: V, fuel: &mut u32) -> bool {
        if a == b {
            return true;
        }
        if *fuel == 0 {
            return false;
        }
        *fuel -= 1;
        let (na, nb) = (self.node(a), self.node(b));
        if na.tag != nb.tag {
            return false;
        }
        if !matches!(
            na.tag,
            Tag::App | Tag::Lam | Tag::Pi | Tag::PiTyped | Tag::Proj
        ) {
            return false;
        }
        if SAME_FUEL - *fuel > SEEN_AFTER && !self.first_visit(a, b) {
            return true;
        }
        match na.tag {
            Tag::App => {
                if na.a != nb.a && !self.same(V(na.a), V(nb.a), fuel) || na.c != nb.c {
                    return false;
                }
                (0..na.c).all(|i| {
                    let (x, y) = (
                        self.spine[(na.b + i) as usize],
                        self.spine[(nb.b + i) as usize],
                    );
                    self.same(x, y, fuel)
                })
            }
            Tag::Lam | Tag::Pi | Tag::PiTyped => {
                if na.a != nb.a || na.c != nb.c {
                    if self.deq_memo.get(&pair(a, b)) == Some(&true) {
                        return true;
                    }
                    // Different terms: equal when they denote the same term after
                    // substitution (what Lean's `==` sees on instantiated terms), shown
                    // within a small budget: a deep comparison of different terms is
                    // the expensive kind, and comparing the closures' bodies under one
                    // local (def_eq_binding) usually decides it faster. A pair of
                    // closures found different stays different (values never change).
                    let fslot =
                        (mix2(u64::from(a.0), u64::from(b.0)) as usize) & (SAME_FAIL_SLOTS - 1);
                    if self.same_fail[fslot].get() == (a.0, b.0) {
                        return false;
                    }
                    if self.same_ok[fslot].get() == (a.0, b.0) {
                        return true;
                    }
                    let mut sub_fuel = (*fuel).min(TERM_FUEL);
                    let before = sub_fuel;
                    let side = |n: &Node| Side {
                        e: ExprId(n.a),
                        env: EnvId(n.b),
                        sub: Sub(n.c),
                        base: 0,
                    };
                    let r = self.same_term(side(&na), side(&nb), 0, &mut sub_fuel);
                    *fuel -= before - sub_fuel;
                    if r {
                        self.same_ok[fslot].set((a.0, b.0));
                    } else {
                        self.same_fail[fslot].set((a.0, b.0));
                    }
                    return r;
                }
                if na.tag != Tag::Lam && !self.same(V(na.d), V(nb.d), fuel) {
                    return false;
                }
                let k = self.ex(ExprId(na.a)).loose_bvar_range();
                self.same_env(EnvId(na.b), EnvId(nb.b), k, fuel)
            }
            Tag::Proj => na.a == nb.a && na.b == nb.b && self.same(V(na.c), V(nb.c), fuel),
            _ => false,
        }
    }

    /// Whether two environments hold the same values in their first `k` slots.
    fn same_env(&self, a: EnvId, b: EnvId, k: u32, fuel: &mut u32) -> bool {
        let (mut ca, mut cb) = ((a, 0), (b, 0));
        for _ in 0..k {
            if ca == cb {
                return true;
            }
            match (self.env_next(ca), self.env_next(cb)) {
                (Some((x, na)), Some((y, nb))) => {
                    if !self.same(x, y, fuel) {
                        return false;
                    }
                    ca = na;
                    cb = nb;
                }
                _ => return false,
            }
        }
        true
    }

    /// Bounded structural equality of two terms in their environments, after
    /// substitution: Lean's `==` on the instantiated terms, without building them. `depth`
    /// binders have been crossed in both terms; each side also sits under `base` binders of
    /// its own that the other side does not have (a reference to one is "not equal").
    /// False means "not shown".
    fn same_term(&self, a: Side, b: Side, depth: u32, fuel: &mut u32) -> bool {
        if *fuel == 0 {
            return false;
        }
        *fuel -= 1;
        let (a, b) = (self.strip_mdata(a), self.strip_mdata(b));
        let (n1, n2) = (self.ex(a.e), self.ex(b.e));
        if a.e == b.e && a.sub == b.sub && a.base == 0 && b.base == 0 {
            let k = n1.loose_bvar_range().saturating_sub(depth);
            return k == 0 || self.same_env(a.env, b.env, k, fuel);
        }
        if SAME_FUEL - *fuel > SEEN_AFTER && !self.first_visit_terms(a, b, depth) {
            return true;
        }
        match (n1.view(), n2.view()) {
            (ExprView::BVar(i), ExprView::BVar(j)) if i < depth || j < depth => i == j,
            (ExprView::BVar(i), _) => match self.side_var(a, i, depth) {
                Some(v) => self.same_val_term(v, b, depth, fuel),
                None => false,
            },
            (_, ExprView::BVar(j)) => match self.side_var(b, j, depth) {
                Some(w) => self.same_val_term(w, a, depth, fuel),
                None => false,
            },
            (ExprView::App(f1, x1), ExprView::App(f2, x2)) => {
                self.same_term(a.at(f1), b.at(f2), depth, fuel)
                    && self.same_term(a.at(x1), b.at(x2), depth, fuel)
            }
            (ExprView::Lam(_, t1, b1, _), ExprView::Lam(_, t2, b2, _))
            | (ExprView::Pi(_, t1, b1, _), ExprView::Pi(_, t2, b2, _)) => {
                self.same_term(a.at(t1), b.at(t2), depth, fuel)
                    && self.same_term(a.at(b1), b.at(b2), depth + 1, fuel)
            }
            (ExprView::Let(_, t1, v1, b1, d1), ExprView::Let(_, t2, v2, b2, d2)) => {
                d1 == d2
                    && self.same_term(a.at(t1), b.at(t2), depth, fuel)
                    && self.same_term(a.at(v1), b.at(v2), depth, fuel)
                    && self.same_term(a.at(b1), b.at(b2), depth + 1, fuel)
            }
            (ExprView::Const(c1, l1), ExprView::Const(c2, l2)) => {
                c1 == c2 && self.same_levels_sub((l1, a.sub), (l2, b.sub))
            }
            (ExprView::Sort(l1), ExprView::Sort(l2)) => {
                self.same_level_sub((l1, a.sub), (l2, b.sub))
            }
            (ExprView::Proj(s1, i1, x1), ExprView::Proj(s2, i2, x2)) => {
                s1 == s2 && i1 == i2 && self.same_term(a.at(x1), b.at(x2), depth, fuel)
            }
            (v1 @ (ExprView::NatSmall(_) | ExprView::NatBig(_) | ExprView::Str(_)), v2) => v1 == v2,
            _ => false,
        }
    }

    /// The value a bound variable of a side denotes at `depth`, or None for a variable bound
    /// by one of the side's own binders.
    fn side_var(&self, s: Side, i: u32, depth: u32) -> Option<V> {
        let k = i.checked_sub(depth + s.base)?;
        self.env_get(s.env, k).ok()
    }

    fn strip_mdata(&self, mut s: Side) -> Side {
        while let ExprView::MData(_, x) = self.ex(s.e).view() {
            s.e = x;
        }
        s
    }

    /// Whether the application of `head` to `args` is the instantiation of the term of side
    /// `t` (already shifted past its binders, as in [`Vk::same_val_term`]): the term's
    /// application spine is matched from its last argument, and a variable must denote the
    /// same application.
    fn same_spine_term(&self, head: V, args: &[V], t: Side, fuel: &mut u32) -> bool {
        let Some((&last, rest)) = args.split_last() else {
            return self.same_val_term(head, t, 0, fuel);
        };
        if *fuel == 0 {
            return false;
        }
        *fuel -= 1;
        let t = self.strip_mdata(t);
        match self.ex(t.e).view() {
            ExprView::App(f, x) => {
                self.same_val_term(last, t.at(x), 0, fuel)
                    && self.same_spine_term(head, rest, t.at(f), fuel)
            }
            ExprView::BVar(j) => match self.side_var(t, j, 0) {
                Some(w) => {
                    let wn = self.node(w);
                    wn.tag == Tag::App
                        && wn.c as usize == args.len()
                        && (wn.a == head.0 || self.same(V(wn.a), head, fuel))
                        && (0..wn.c).all(|i| {
                            let x = self.spine[(wn.b + i) as usize];
                            self.same(x, args[i as usize], fuel)
                        })
                }
                None => false,
            },
            _ => false,
        }
    }

    /// Whether value `v` is the instantiation of the term of side `t` at `depth` (the
    /// value lives outside those binders, so the term must not use them).
    fn same_val_term(&self, v: V, t: Side, depth: u32, fuel: &mut u32) -> bool {
        if *fuel == 0 {
            return false;
        }
        *fuel -= 1;
        let t = self.strip_mdata(t);
        let n = self.ex(t.e);
        let t = Side {
            base: t.base + depth,
            ..t
        };
        let nv = self.node(v);
        match n.view() {
            ExprView::BVar(j) => match self.side_var(t, j, 0) {
                Some(w) => self.same(v, w, fuel),
                None => false,
            },
            ExprView::Lam(..) | ExprView::Pi(..) => {
                let lam = matches!(n.view(), ExprView::Lam(..));
                matches!(nv.tag, Tag::Lam | Tag::Pi)
                    && (nv.tag == Tag::Lam) == lam
                    && self.same_term(
                        Side {
                            e: ExprId(nv.a),
                            env: EnvId(nv.b),
                            sub: Sub(nv.c),
                            base: 0,
                        },
                        t,
                        0,
                        fuel,
                    )
            }
            ExprView::App(..) => {
                nv.tag == Tag::App && self.same_spine_term(V(nv.a), self.spine_of(v), t, fuel)
            }
            ExprView::Const(c, ls) => {
                nv.tag == Tag::Const
                    && nv.a == c.0
                    && self.same_levels_sub((LevelsId(nv.b), Sub::ID), (ls, t.sub))
            }
            ExprView::Sort(l) => {
                nv.tag == Tag::Sort && self.same_level_sub((LevelId(nv.a), Sub::ID), (l, t.sub))
            }
            ExprView::Proj(sn, i, x) => {
                nv.tag == Tag::Proj
                    && nv.a == sn.0
                    && nv.b == i
                    && self.same_val_term(V(nv.c), t.at(x), 0, fuel)
            }
            ExprView::NatSmall(x) => self.nat_small(v) == Some(x),
            _ => false,
        }
    }

    /// Whether two level lists are equal after their substitutions (read-only: a list not
    /// already substituted in this session is "not shown" unless both substitutions agree).
    fn same_levels_sub(&self, (l1, s1): (LevelsId, Sub), (l2, s2): (LevelsId, Sub)) -> bool {
        if s1 == s2 && l1 == l2 {
            return true;
        }
        let a = self.st.levels(l1);
        let b = self.st.levels(l2);
        a.len() == b.len()
            && a.iter()
                .zip(b)
                .all(|(&x, &y)| self.same_level_sub((x, s1), (y, s2)))
    }

    fn same_level_sub(&self, (l1, s1): (LevelId, Sub), (l2, s2): (LevelId, Sub)) -> bool {
        let x = self.subst_level_ro(s1, l1);
        let y = self.subst_level_ro(s2, l2);
        matches!((x, y), (Some(x), Some(y)) if x == y)
    }

    /// A level after a substitution, if it is known without making new levels.
    fn subst_level_ro(&self, sub: Sub, l: LevelId) -> Option<LevelId> {
        if sub == Sub::ID || !self.st.level(l).has_param() {
            return Some(l);
        }
        if let Some(&r) = self.sub_level.get(&(sub.0, l)) {
            return Some(r);
        }
        // A parameter maps to its value directly.
        if let LevelView::Param(p) = self.st.level_view(l) {
            let e = self.subs[sub.0 as usize];
            let ps = self.st.levels(e.params);
            let vs = self.st.levels(e.values);
            for (&q, &v) in ps.iter().zip(vs) {
                if self.st.level_view(q) == LevelView::Param(p) {
                    return Some(v);
                }
            }
            return Some(l);
        }
        None
    }

    /// Both sides are lambdas, or both are `Pi`s: domains, then bodies under a shared
    /// free variable.
    fn def_eq_binding(&mut self, mut t: V, mut s: V) -> R<bool> {
        // No structural comparison of the closures first: comparing their bodies under
        // one local reaches equal values quickly (they are hash-consed), and a structural
        // comparison of different closures is the expensive kind (mathlib-kernel-grh).
        let lam = self.tag(t) == Tag::Lam;
        let mut opened: smallvec::SmallVec<[V; 8]> = smallvec::SmallVec::new();
        let r = loop {
            let dt = self.dom(t)?;
            let ds = self.dom(s)?;
            if dt != ds && !self.def_eq(dt, ds)? {
                break Ok(false);
            }
            let x = if self.uses_arg(t) || self.uses_arg(s) {
                let x = self.open_local(ds, V::NONE);
                opened.push(x);
                x
            } else {
                self.w.dummy
            };
            t = self.inst(t, x)?;
            s = self.inst(s, x)?;
            let same = if lam {
                self.tag(t) == Tag::Lam && self.tag(s) == Tag::Lam
            } else {
                matches!(self.tag(t), Tag::Pi | Tag::PiTyped)
                    && matches!(self.tag(s), Tag::Pi | Tag::PiTyped)
            };
            if !same {
                break self.def_eq(t, s);
            }
        };
        for x in opened {
            self.close(x);
        }
        r
    }

    fn def_eq_core(&mut self, t: V, s: V) -> R<bool> {
        if let Some(r) = self.quick(t, s)? {
            return Ok(r);
        }
        if (!self.open(t) || self.eager) && self.is_const(s, self.names.bool_true) {
            if self.debug {
                self.debug_ctx.push("bool-true");
            }
            let w = self.whnf(t)?;
            if self.debug {
                self.debug_ctx.pop();
            }
            if self.is_const(w, self.names.bool_true) {
                return Ok(true);
            }
        }
        let mut t_n = super::dbg_scope!(self, "whnf_core1", self.whnf_core(t, true))?;
        let mut s_n = self.whnf_core(s, true)?;
        if (t_n != t || s_n != s)
            && let Some(r) = self.quick(t_n, s_n)?
        {
            return Ok(r);
        }
        if let Some(r) = self.proof_irrel(t_n, s_n)? {
            return Ok(r);
        }
        if let Some(r) = self.lazy_delta(&mut t_n, &mut s_n)? {
            return Ok(r);
        }
        let (nt, ns) = (self.node(t_n), self.node(s_n));
        if nt.tag == Tag::Const
            && ns.tag == Tag::Const
            && nt.a == ns.a
            && self.levels_equiv(LevelsId(nt.b), LevelsId(ns.b))
        {
            return Ok(true);
        }
        if nt.tag == Tag::FVar && ns.tag == Tag::FVar && nt.a == ns.a {
            return Ok(true);
        }
        if nt.tag == Tag::Proj
            && ns.tag == Tag::Proj
            && nt.a == ns.a
            && nt.b == ns.b
            && self.lazy_delta_proj(V(nt.c), V(ns.c), NameId(nt.a), nt.b)?
        {
            return Ok(true);
        }
        let t_nn = super::dbg_scope!(self, "whnf_core2", self.whnf_core(t_n, false))?;
        let s_nn = self.whnf_core(s_n, false)?;
        if t_nn != t_n || s_nn != s_n {
            return self.def_eq_core(t_nn, s_nn);
        }
        if self.def_eq_app(t_n, s_n)? {
            return Ok(true);
        }
        if self.eta(t_n, s_n)? || self.eta(s_n, t_n)? {
            return Ok(true);
        }
        if self.eta_struct(t_n, s_n)? || self.eta_struct(s_n, t_n)? {
            return Ok(true);
        }
        if let Some(r) = self.string_lit_expansion(t_n, s_n)? {
            return Ok(r);
        }
        if let Some(r) = self.string_lit_expansion(s_n, t_n)? {
            return Ok(r);
        }
        self.unit_like(t_n, s_n)
    }

    /// Whether a value is certainly not a proof (a type or a literal), so that proof
    /// irrelevance needs no type inference.
    fn statically_not_proof(&self, v: V) -> bool {
        matches!(
            self.tag(v),
            Tag::Sort | Tag::Pi | Tag::PiTyped | Tag::Nat | Tag::NatBig | Tag::Str
        )
    }

    fn proof_irrel(&mut self, t: V, s: V) -> R<Option<bool>> {
        if self.statically_not_proof(t) {
            return Ok(None);
        }
        let tt = super::dbg_scope!(self, "proof-irrel", self.type_of(t))?;
        if !self.is_prop(tt)? {
            return Ok(None);
        }
        let st = self.type_of(s)?;
        Ok(Some(self.def_eq(tt, st)?))
    }

    fn is_nat_zero(&self, v: V) -> bool {
        v == self.w.nat_zero || self.nat_small(v) == Some(0)
    }

    fn nat_pred(&mut self, v: V) -> Option<V> {
        let n = self.node(v);
        match n.tag {
            Tag::Nat => {
                let x = u64::from(n.a) | (u64::from(n.b) << 32);
                (x > 0).then(|| self.mk_nat_small(x - 1))
            }
            Tag::NatBig => {
                let x = self.big(n.a).clone() - 1u32;
                Some(self.mk_nat(&x))
            }
            Tag::App if n.c == 1 && V(n.a) == self.w.nat_succ => Some(self.arg(v, 0)),
            _ => None,
        }
    }

    fn def_eq_offset(&mut self, t: V, s: V) -> R<Option<bool>> {
        if self.is_nat_zero(t) && self.is_nat_zero(s) {
            return Ok(Some(true));
        }
        let pt = self.nat_pred(t);
        let ps = self.nat_pred(s);
        if let (Some(a), Some(b)) = (pt, ps) {
            return Ok(Some(self.def_eq_core(a, b)?));
        }
        Ok(None)
    }

    /// `try_unfold_proj_app`: a projection (applied or not) at the head reduces.
    fn unfold_proj_app(&mut self, v: V) -> R<Option<V>> {
        let (h, _) = self.head(v);
        if self.tag(h) == Tag::Proj {
            let n = self.whnf_core(v, false)?;
            return Ok((n != v).then_some(n));
        }
        Ok(None)
    }

    fn unfold_cheap(&mut self, v: V) -> R<V> {
        match self.unfold(v)? {
            Some(u) => super::dbg_scope!(self, "lazy-unfold", self.whnf_core(u, true)),
            None => reject("internal error: a delta head that does not unfold"),
        }
    }

    fn lazy_delta_step(&mut self, t_n: &mut V, s_n: &mut V) -> R<Status> {
        if self.debug {
            self.debug_pairs.push((*t_n, *s_n));
        }
        let r = self.lazy_delta_step_in(t_n, s_n);
        if self.debug {
            self.debug_pairs.pop();
        }
        r
    }

    fn lazy_delta_step_in(&mut self, t_n: &mut V, s_n: &mut V) -> R<Status> {
        if crate::trace_delta() {
            let h = |c: &Self, v: V| {
                let (hd, k) = c.head(v);
                let n = c.node(hd);
                let name = if n.tag == Tag::Const {
                    c.name_str(NameId(n.a))
                } else {
                    format!("{:?}", n.tag)
                };
                format!("{name} {k}")
            };
            let hint = |c: &Self, v: V| c.delta_info(v).map(|(_, h)| format!("{h:?}"));
            eprintln!(
                "delta {} =?= {} [{:?} {:?}] #{} #{}",
                h(self, *t_n),
                h(self, *s_n),
                hint(self, *t_n),
                hint(self, *s_n),
                t_n.0,
                s_n.0
            );
            if std::env::var_os("SLEAN_TRACE_PP").is_some() {
                eprintln!("    {}\n    {}", self.pp(*t_n, 6), self.pp(*s_n, 6));
            }
        }
        let ht = self.delta_info(*t_n).map(|(_, h)| h);
        let hs = self.delta_info(*s_n).map(|(_, h)| h);
        match (ht, hs) {
            (None, None) => return Ok(Status::Unknown),
            (Some(_), None) => {
                if let Some(s2) = self.unfold_proj_app(*s_n)? {
                    *s_n = s2;
                } else {
                    *t_n = self.unfold_cheap(*t_n)?;
                }
            }
            (None, Some(_)) => {
                if let Some(t2) = self.unfold_proj_app(*t_n)? {
                    *t_n = t2;
                } else {
                    *s_n = self.unfold_cheap(*s_n)?;
                }
            }
            (Some(ht), Some(hs)) => {
                let c = compare_hints(ht, hs);
                if c < 0 {
                    *t_n = self.unfold_cheap(*t_n)?;
                } else if c > 0 {
                    *s_n = self.unfold_cheap(*s_n)?;
                } else {
                    // Lean compares the arguments of a common head first only for regular
                    // definitions.
                    if let (Some((ct, lt, kt)), Some((cs, ls, ks))) =
                        (self.const_head(*t_n), self.const_head(*s_n))
                        && kt > 0
                        && ks > 0
                        && ct == cs
                    {
                        let regular = matches!(ht, ReducibilityHints::Regular(_));
                        let key = pair(*t_n, *s_n);
                        if regular && !self.deq_fail.contains(&key) {
                            if self.levels_equiv(lt, ls) && self.def_eq_args(*t_n, *s_n)? {
                                return Ok(Status::Equal);
                            }
                            self.deq_fail.insert(key);
                        } else if !regular
                            && !self.deq_fail.contains(&key)
                            && self.levels_equiv(lt, ls)
                        {
                            // Lean unfolds abbreviations and opaque heads without looking at
                            // their arguments; comparing them first, on a small budget, finds
                            // the common case where they are equal before both sides are
                            // unfolded (nano-lean's argument probe).
                            let (t0, s0) = (*t_n, *s_n);
                            let r = self.probe(ABBREV_PROBE, |k| k.def_eq_args(t0, s0))?;
                            if r == Some(true) {
                                return Ok(Status::Equal);
                            }
                            self.deq_fail.insert(key);
                        }
                    }
                    *t_n = self.unfold_cheap(*t_n)?;
                    *s_n = self.unfold_cheap(*s_n)?;
                }
            }
        }
        Ok(match self.quick(*t_n, *s_n)? {
            Some(true) => Status::Equal,
            Some(false) => Status::Diff,
            None => Status::Continue,
        })
    }

    /// `lazy_delta_reduction`; updates both sides even when it returns `None`.
    fn lazy_delta(&mut self, t_n: &mut V, s_n: &mut V) -> R<Option<bool>> {
        loop {
            if let Some(r) = self.def_eq_offset(*t_n, *s_n)? {
                return Ok(Some(r));
            }
            if (!self.open(*t_n) && !self.open(*s_n)) || self.eager {
                if self.debug {
                    self.debug_ctx.push("lazy-nat");
                }
                let rt = self.reduce_nat(*t_n);
                if self.debug {
                    self.debug_ctx.pop();
                }
                if let Some(tv) = rt? {
                    return Ok(Some(self.def_eq_core(tv, *s_n)?));
                } else if let Some(sv) = self.reduce_nat(*s_n)? {
                    return Ok(Some(self.def_eq_core(*t_n, sv)?));
                }
            }
            match self.lazy_delta_step(t_n, s_n)? {
                Status::Continue => {}
                Status::Unknown => return Ok(None),
                Status::Equal => return Ok(Some(true)),
                Status::Diff => return Ok(Some(false)),
            }
        }
    }

    /// `lazy_delta_proj_reduction`: `t.i =?= s.i` by unfolding the structures lazily.
    fn lazy_delta_proj(&mut self, mut t_n: V, mut s_n: V, sname: NameId, idx: u32) -> R<bool> {
        loop {
            match self.lazy_delta_step(&mut t_n, &mut s_n)? {
                Status::Continue => {}
                Status::Equal => return Ok(true),
                Status::Unknown | Status::Diff => {
                    if let Some(t) = self.reduce_proj_core(sname, idx, t_n)?
                        && let Some(s) = self.reduce_proj_core(sname, idx, s_n)?
                    {
                        return self.def_eq_core(t, s);
                    }
                    return self.def_eq_core(t_n, s_n);
                }
            }
        }
    }

    /// The arguments of two applications with the same number of arguments, pairwise, first
    /// to last (Lean goes last to first; this order lets a function argument be found equal,
    /// and remembered, before the structures built from it are compared).
    fn def_eq_args(&mut self, t: V, s: V) -> R<bool> {
        let ta = self.args(t);
        let sa = self.args(s);
        if ta.len() != sa.len() {
            return Ok(false);
        }
        for (i, (&a, &b)) in ta.iter().zip(&sa).enumerate() {
            if !self.def_eq(a, b)? {
                if crate::trace_delta() {
                    eprintln!(
                        "args: arg {i} differs: {} =?= {}",
                        self.pp(a, 3),
                        self.pp(b, 3)
                    );
                }
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `is_def_eq_app`: same head and pairwise equal arguments.
    fn def_eq_app(&mut self, t: V, s: V) -> R<bool> {
        let (nt, ns) = (self.node(t), self.node(s));
        if nt.tag != Tag::App || ns.tag != Tag::App || nt.c != ns.c {
            return Ok(false);
        }
        let (ht, hs) = (V(nt.a), V(ns.a));
        if !self.def_eq(ht, hs)? {
            return Ok(false);
        }
        let ta = self.args(t);
        let sa = self.args(s);
        for (&a, &b) in ta.iter().zip(&sa) {
            if !self.def_eq(a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Lambda eta: `t` a lambda, `s` not.
    fn eta(&mut self, t: V, s: V) -> R<bool> {
        if self.tag(t) != Tag::Lam || self.tag(s) == Tag::Lam {
            return Ok(false);
        }
        let st = self.type_of(s)?;
        let s_type = self.whnf(st)?;
        if !matches!(self.tag(s_type), Tag::Pi | Tag::PiTyped) {
            return Ok(false);
        }
        let d = V(self.node(s_type).d);
        let dt = self.dom(t)?;
        if dt != d && !self.def_eq(dt, d)? {
            return Ok(false);
        }
        let x = self.open_local(d, V::NONE);
        let r = (|| {
            let a = self.inst(t, x)?;
            let b = self.apply(s, &[x])?;
            self.def_eq(a, b)
        })();
        self.close(x);
        r
    }

    /// Structure eta: `s` a constructor application of a non-recursive structure.
    fn eta_struct(&mut self, t: V, s: V) -> R<bool> {
        let Some((c, _, k)) = self.const_head(s) else {
            return Ok(false);
        };
        let Some(ConstantInfo::Ctor(cv)) = self.decl(c) else {
            return Ok(false);
        };
        if k != cv.num_params + cv.num_fields || self.structure_ctor(cv.induct).is_none() {
            return Ok(false);
        }
        let (np, induct) = (cv.num_params as usize, cv.induct);
        let tt = self.type_of(t)?;
        let ts = self.type_of(s)?;
        if !self.def_eq(tt, ts)? {
            return Ok(false);
        }
        let args = self.args(s);
        for (i, &a) in args.iter().enumerate().skip(np) {
            let p = self.proj(induct, (i - np) as u32, t);
            if !self.def_eq(p, a)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn string_lit_expansion(&mut self, t: V, s: V) -> R<Option<bool>> {
        if self.tag(t) == Tag::Str
            && let Some((c, _, 1)) = self.const_head(s)
            && c == self.names.string_of_list
        {
            let e = self.str_to_ctor(t)?;
            let w = self.whnf(e)?;
            return Ok(Some(self.def_eq_core(w, s)?));
        }
        Ok(None)
    }

    /// `is_def_eq_unit_like`: values of a structure without fields are equal.
    fn unit_like(&mut self, t: V, s: V) -> R<bool> {
        let tt = self.type_of(t)?;
        let t_type = self.whnf(tt)?;
        let Some((i, _, _)) = self.const_head(t_type) else {
            return Ok(false);
        };
        match self.structure_ctor(i) {
            Some(cv) if cv.num_fields == 0 => {}
            _ => return Ok(false),
        }
        let ts = self.type_of(s)?;
        self.def_eq_core(t_type, ts)
    }
}
