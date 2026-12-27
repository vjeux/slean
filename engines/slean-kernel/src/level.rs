//! Universe levels: normalization, equivalence and the `≥` test.
//!
//! Ported from Lean 4's `src/kernel/level.cpp` (v4.37.0; since v4.38.0 the kernel asks the Lean functions) and, where these find no answer,
//! from `src/Lean/Level.lean` (v4.38.0, [`canonical`]). `proofs/kernel-levels` proves these functions right, step by step as they are here (spec 014
//! FR106): whoever changes one changes its model there, and `the_levels_are_the_proved_ones` holds the two together.

use slean_term::*;
use smallvec::SmallVec;

/// Universe level operations on a store.
pub trait LevelOps: TermsMut + Sized {
    /// `succ^k l` decomposed as `(l, k)` with `l` not a successor.
    fn to_offset(&self, mut l: LevelId) -> (LevelId, u32) {
        let mut k = 0;
        while let LevelView::Succ(p) = self.level_view(l) {
            l = p;
            k += 1;
        }
        (l, k)
    }

    /// Whether the level is a numeral (`succ^k 0`).
    fn is_explicit(&self, l: LevelId) -> bool {
        let (b, _) = self.to_offset(l);
        b == LevelId::ZERO
    }

    /// Depth of an explicit level (its value).
    fn explicit_depth(&self, l: LevelId) -> u32 {
        self.to_offset(l).1
    }

    /// Lean's `is_not_zero`: the level is not zero for any assignment.
    fn is_not_zero(&self, l: LevelId) -> bool {
        match self.level_view(l) {
            LevelView::Zero | LevelView::Param(_) | LevelView::MVar(_) => false,
            LevelView::Succ(_) => true,
            LevelView::Max(a, b) => self.is_not_zero(a) || self.is_not_zero(b),
            LevelView::IMax(_, b) => self.is_not_zero(b),
        }
    }

    /// Lean's `normalizes_to_zero`.
    fn normalizes_to_zero(&self, l: LevelId) -> bool {
        match self.level_view(l) {
            LevelView::Zero => true,
            LevelView::Param(_) | LevelView::MVar(_) | LevelView::Succ(_) => false,
            LevelView::Max(a, b) => self.normalizes_to_zero(a) && self.normalizes_to_zero(b),
            LevelView::IMax(_, b) => self.normalizes_to_zero(b),
        }
    }

    /// `succ^k l`
    fn mk_succ_n(&mut self, mut l: LevelId, k: u32) -> LevelId {
        for _ in 0..k {
            l = self.mk_succ(l);
        }
        l
    }

    /// Lean's simplifying `mk_max`.
    fn mk_max_simp(&mut self, l1: LevelId, l2: LevelId) -> LevelId {
        if self.is_explicit(l1) && self.is_explicit(l2) {
            return if self.explicit_depth(l1) >= self.explicit_depth(l2) {
                l1
            } else {
                l2
            };
        }
        if l1 == l2 {
            return l1;
        }
        if l1 == LevelId::ZERO {
            return l2;
        }
        if l2 == LevelId::ZERO {
            return l1;
        }
        if let LevelView::Max(a, b) = self.level_view(l2)
            && (a == l1 || b == l1)
        {
            return l2;
        }
        if let LevelView::Max(a, b) = self.level_view(l1)
            && (a == l2 || b == l2)
        {
            return l1;
        }
        let (b1, k1) = self.to_offset(l1);
        let (b2, k2) = self.to_offset(l2);
        if b1 == b2 {
            return if k1 > k2 { l1 } else { l2 };
        }
        self.mk_max(l1, l2)
    }

    /// Lean's simplifying `mk_imax`.
    fn mk_imax_simp(&mut self, l1: LevelId, l2: LevelId) -> LevelId {
        if self.is_not_zero(l2) {
            return self.mk_max_simp(l1, l2);
        }
        if l2 == LevelId::ZERO {
            return l2;
        }
        let one = self.mk_succ(LevelId::ZERO);
        if l1 == LevelId::ZERO || l1 == one {
            return l2;
        }
        if l1 == l2 {
            return l1;
        }
        self.mk_imax(l1, l2)
    }

    /// Lean's `is_norm_lt`, by which `normalize` sorts the arguments of a `max`. Which levels are equivalent depends on the order: what
    /// `mk_max` leaves out of `max a (max b c)` depends on what stands beside what (spec 014 FR106).
    fn is_norm_lt(&self, a: LevelId, b: LevelId) -> bool {
        if a == b {
            return false;
        }
        let (l1, k1) = self.to_offset(a);
        let (l2, k2) = self.to_offset(b);
        if l1 != l2 {
            let (n1, n2) = (self.level(l1), self.level(l2));
            if n1.kind() != n2.kind() {
                return (n1.kind() as u8) < (n2.kind() as u8);
            }
            match (n1.view(), n2.view()) {
                (LevelView::Param(x), LevelView::Param(y))
                | (LevelView::MVar(x), LevelView::MVar(y)) => {
                    slean_term::form::name_cmp_core(self, x, y).is_lt()
                }
                (LevelView::Max(a1, b1), LevelView::Max(a2, b2))
                | (LevelView::IMax(a1, b1), LevelView::IMax(a2, b2)) => {
                    if a1 != a2 {
                        self.is_norm_lt(a1, a2)
                    } else {
                        self.is_norm_lt(b1, b2)
                    }
                }
                _ => false,
            }
        } else {
            k1 < k2
        }
    }

    /// Pushes the arguments of nested `max` applications.
    fn push_max_args(&self, l: LevelId, out: &mut SmallVec<[LevelId; 8]>) {
        if let LevelView::Max(a, b) = self.level_view(l) {
            self.push_max_args(a, out);
            self.push_max_args(b, out);
        } else {
            out.push(l);
        }
    }

    /// `max a₁ (max a₂ (… aₙ))` built with the simplifying `mk_max`.
    fn mk_max_list(&mut self, args: &[LevelId]) -> LevelId {
        let n = args.len();
        if n == 1 {
            return args[0];
        }
        let mut r = self.mk_max_simp(args[n - 2], args[n - 1]);
        let mut i = n - 2;
        while i > 0 {
            i -= 1;
            r = self.mk_max_simp(args[i], r);
        }
        r
    }

    /// Lean's `normalize`.
    fn normalize(&mut self, l: LevelId) -> LevelId {
        let (r, k) = self.to_offset(l);
        match self.level_view(r) {
            LevelView::Succ(_) => unreachable!("to_offset strips successors"),
            LevelView::Zero | LevelView::Param(_) | LevelView::MVar(_) => l,
            LevelView::IMax(a, b) => {
                let l1 = self.normalize(a);
                let l2 = self.normalize(b);
                let im = self.mk_imax_simp(l1, l2);
                self.mk_succ_n(im, k)
            }
            LevelView::Max(_, _) => {
                // spec 014 FR53: on the stack up to eight arguments.
                let mut todo: SmallVec<[LevelId; 8]> = SmallVec::new();
                self.push_max_args(r, &mut todo);
                let mut args: SmallVec<[LevelId; 8]> = SmallVec::new();
                for a in todo {
                    let na = self.normalize(a);
                    self.push_max_args(na, &mut args);
                }
                // Insertion-stable sort with the normalization order.
                // order: two that are neither less than the other are the same level
                args.sort_by(|&x, &y| {
                    if self.is_norm_lt(x, y) {
                        std::cmp::Ordering::Less
                    } else if self.is_norm_lt(y, x) {
                        std::cmp::Ordering::Greater
                    } else {
                        std::cmp::Ordering::Equal
                    }
                });
                let mut rargs: SmallVec<[LevelId; 8]> = SmallVec::new();
                let mut i = 0;
                if self.is_explicit(args[i]) {
                    while i + 1 < args.len() && self.is_explicit(args[i + 1]) {
                        i += 1;
                    }
                    let kk = self.to_offset(args[i]).1;
                    let mut j = i + 1;
                    while j < args.len() {
                        if self.to_offset(args[j]).1 >= kk {
                            break;
                        }
                        j += 1;
                    }
                    if j < args.len() {
                        i += 1;
                    }
                }
                rargs.push(args[i]);
                let mut p_prev = self.to_offset(args[i]);
                i += 1;
                while i < args.len() {
                    let p_curr = self.to_offset(args[i]);
                    if p_prev.0 == p_curr.0 {
                        if p_prev.1 < p_curr.1 {
                            p_prev = p_curr;
                            rargs.pop();
                            rargs.push(args[i]);
                        }
                    } else {
                        p_prev = p_curr;
                        rargs.push(args[i]);
                    }
                    i += 1;
                }
                for a in rargs.iter_mut() {
                    *a = self.mk_succ_n(*a, k);
                }
                self.mk_max_list(&rargs)
            }
        }
    }

    /// Lean's `is_equivalent` (`Level.isEquiv`): whether the two are one universe, whatever their parameters are. Where the normal forms
    /// aren't one, the canonical ones say it (spec 014 FR106): `imax u 1` is `max u 1`.
    fn level_equiv(&mut self, a: LevelId, b: LevelId) -> bool {
        a == b || {
            let na = self.normalize(a);
            let nb = self.normalize(b);
            na == nb || canonical::same(&canonical::form(self, na), &canonical::form(self, nb))
        }
    }

    /// Lean's `is_geq` (`Level.geq`): whether `a` is at least `b`, whatever their parameters are.
    fn level_geq(&mut self, a: LevelId, b: LevelId) -> bool {
        let na = self.normalize(a);
        let nb = self.normalize(b);
        self.level_geq_core(na, nb)
            || canonical::at_most(&canonical::form(self, nb), &canonical::form(self, na))
    }

    /// Whether a side of a level is at least one of another's ([`LevelOps::level_geq_core`]).
    fn level_geq_part(&mut self, a: LevelId, b: LevelId) -> bool {
        let na = self.normalize(a);
        let nb = self.normalize(b);
        self.level_geq_core(na, nb)
    }

    /// `is_geq_core` of Lean's kernel until v4.37 (on normalized levels; recursive calls normalize again). It misses some.
    fn level_geq_core(&mut self, l1: LevelId, l2: LevelId) -> bool {
        if l1 == l2 || l2 == LevelId::ZERO {
            return true;
        }
        if let LevelView::Max(a, b) = self.level_view(l2) {
            return self.level_geq_part(l1, a) && self.level_geq_part(l1, b);
        }
        if let LevelView::Max(a, b) = self.level_view(l1)
            && (self.level_geq_part(a, l2) || self.level_geq_part(b, l2))
        {
            return true;
        }
        if let LevelView::IMax(a, b) = self.level_view(l2) {
            return self.level_geq_part(l1, a) && self.level_geq_part(l1, b);
        }
        if let LevelView::IMax(_, b) = self.level_view(l1) {
            return self.level_geq_part(b, l2);
        }
        let (b1, k1) = self.to_offset(l1);
        let (b2, k2) = self.to_offset(l2);
        if b1 == b2 || b2 == LevelId::ZERO {
            return k1 >= k2;
        }
        if k1 == k2 && k1 > 0 {
            return self.level_geq_part(b1, b2);
        }
        false
    }

    /// The first universe parameter of `l` not in `ps`.
    fn undef_param(&self, l: LevelId, ps: &[NameId]) -> Option<NameId> {
        let n = self.level(l);
        if !n.has_param() {
            return None;
        }
        match n.view() {
            LevelView::Param(p) => {
                if ps.contains(&p) {
                    None
                } else {
                    Some(p)
                }
            }
            LevelView::Succ(a) => self.undef_param(a, ps),
            LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                self.undef_param(a, ps).or_else(|| self.undef_param(b, ps))
            }
            LevelView::Zero | LevelView::MVar(_) => None,
        }
    }

    /// `mkLevelMax' u v` (Lean/Level.lean's `mkLevelMaxCore`): Meta's cheap simplifications,
    /// which differ from [`LevelOps::mk_max_simp`]'s (`max 1 (u+1)` is `u+1` here, an explicit
    /// level being subsumed by any offset at least its own).
    fn mk_level_max_prime(&mut self, u: LevelId, v: LevelId) -> LevelId {
        let subsumes = |st: &Self, u: LevelId, v: LevelId| {
            if st.is_explicit(v) && st.to_offset(u).1 >= st.to_offset(v).1 {
                return true;
            }
            matches!(st.level_view(u), LevelView::Max(u1, u2) if v == u1 || v == u2)
        };
        if u == v {
            u
        } else if u == LevelId::ZERO {
            v
        } else if v == LevelId::ZERO || subsumes(self, u, v) {
            u
        } else if subsumes(self, v, u) {
            v
        } else {
            let ((bu, ku), (bv, kv)) = (self.to_offset(u), self.to_offset(v));
            if bu == bv {
                if ku >= kv { u } else { v }
            } else {
                self.mk_max(u, v)
            }
        }
    }

    /// `mkLevelIMax' u v` (Lean/Level.lean's `mkLevelIMaxCore`).
    fn mk_level_imax_prime(&mut self, u: LevelId, v: LevelId) -> LevelId {
        if self.is_not_zero(v) {
            self.mk_level_max_prime(u, v)
        } else if v == LevelId::ZERO || u == LevelId::ZERO {
            v
        } else if u == v {
            u
        } else {
            self.mk_imax(u, v)
        }
    }

    /// Whether the level `l` names one of the parameters `ps`.
    fn names_one_of(&self, l: LevelId, ps: &[NameId]) -> bool {
        let n = self.level(l);
        n.has_param()
            && match n.view() {
                LevelView::Param(p) => ps.contains(&p),
                LevelView::Succ(a) => self.names_one_of(a, ps),
                LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                    self.names_one_of(a, ps) || self.names_one_of(b, ps)
                }
                LevelView::Zero | LevelView::MVar(_) => false,
            }
    }

    /// Replaces universe parameters `ps[i]` by `ls[i]`: the kernel's `instantiate` on levels, which
    /// makes every `max`/`imax` that names one of `ps` again with the simplifying `mk_max`/`mk_imax`,
    /// also where a parameter is replaced by itself (`update_max` keeps a level only when its sides are
    /// the same objects, and a parameter's value is another), or with `meta` Meta's `Level.substParams`
    /// (Lean/Level.lean), whose `updateMax!`/`updateIMax!` simplify them (`mkLevelMax'`, or
    /// `simpLevelMax'` keeping the level when neither side changed: the same level).
    fn instantiate_level(
        &mut self,
        l: LevelId,
        ps: &[NameId],
        ls: &[LevelId],
        meta: bool,
    ) -> LevelId {
        let n = *self.level(l);
        if !n.has_param() {
            return l;
        }
        match n.view() {
            LevelView::Param(p) => match ps.iter().position(|&q| q == p) {
                Some(i) if i < ls.len() => ls[i],
                _ => l,
            },
            LevelView::Succ(a) => {
                let a2 = self.instantiate_level(a, ps, ls, meta);
                if a2 == a { l } else { self.mk_succ(a2) }
            }
            LevelView::Max(a, b) => {
                let (a2, b2) = (
                    self.instantiate_level(a, ps, ls, meta),
                    self.instantiate_level(b, ps, ls, meta),
                );
                if meta {
                    self.mk_level_max_prime(a2, b2)
                } else if a2 == a && b2 == b && !self.names_one_of(l, ps) {
                    l
                } else {
                    self.mk_max_simp(a2, b2)
                }
            }
            LevelView::IMax(a, b) => {
                let (a2, b2) = (
                    self.instantiate_level(a, ps, ls, meta),
                    self.instantiate_level(b, ps, ls, meta),
                );
                if meta {
                    self.mk_level_imax_prime(a2, b2)
                } else if a2 == a && b2 == b && !self.names_one_of(l, ps) {
                    l
                } else {
                    self.mk_imax_simp(a2, b2)
                }
            }
            LevelView::Zero | LevelView::MVar(_) => l,
        }
    }
}

impl<T: TermsMut> LevelOps for T {}

/// Lean's canonical forms of universe levels (`Lean.Level.Canonical`, `src/Lean/Level.lean`, v4.38.0), after Yoan Géran, "A Canonical Form
/// for Universe Levels in Impredicative Type Theory".
///
/// A level is the largest of its parts. A part is a number, or a parameter and a number, and is there only where none of some parameters is
/// 0: `imax u v` is `v`, and `u` where `v` isn't 0. Of two levels each part that another one always covers is left out, and then they are
/// one universe exactly if they have the same parts. Lean has the parts in the order of the names; here they're as they came, and which
/// is asked first changes no answer.
mod canonical {
    use slean_term::*;

    /// A parameter, or a metavariable: one number for each.
    type Var = u64;

    /// The parts that are there under one condition (`Node`).
    #[derive(Clone, Debug, Default, PartialEq, Eq)]
    pub struct Parts {
        /// A number; 0 for none.
        number: u64,
        /// Parameters, in order, and what's added to each.
        vars: Vec<(Var, u64)>,
    }

    /// A level's parts, by the parameters that must not be 0, in order (`NormLevel`). Each condition stands there once.
    pub type Form = Vec<(Vec<Var>, Parts)>;

    /// `f` as `proofs/kernel-levels/Tie.lean` reads it, with `place`'s number for each name.
    #[cfg(test)]
    pub fn said(f: &Form, place: &dyn Fn(u32) -> u32) -> String {
        let var = |v: Var| u64::from(place((v >> 1) as u32)) << 1 | v & 1;
        let mut out = String::from(";");
        for (path, parts) in f {
            let path: Vec<String> = path.iter().map(|&v| var(v).to_string()).collect();
            let vars = parts.vars.iter().map(|&(v, k)| format!("{}+{k}", var(v)));
            let vars: Vec<String> = vars.collect();
            out += &format!("{}:{}:{};", path.join("."), parts.number, vars.join(","));
        }
        out
    }

    impl Parts {
        fn is_empty(&self) -> bool {
            self.number == 0 && self.vars.is_empty()
        }

        /// `VarNode.addVar`: `v + k` as well.
        fn add(&mut self, v: Var, k: u64) {
            match self.vars.iter_mut().find(|x| x.0 >= v) {
                Some(x) if x.0 == v => x.1 = x.1.max(k),
                _ => {
                    let at = self.vars.iter().take_while(|x| x.0 < v).count();
                    self.vars.insert(at, (v, k));
                }
            }
        }
    }

    /// `orderedInsert`: `path` and `v`; `None` where it's there already.
    fn with(path: &[Var], v: Var) -> Option<Vec<Var>> {
        if path.contains(&v) {
            return None;
        }
        let mut path = path.to_vec();
        path.insert(path.iter().take_while(|&&x| x < v).count(), v);
        Some(path)
    }

    /// The parts at `path`, made if there are none.
    fn at<'f>(to: &'f mut Form, path: &[Var]) -> &'f mut Parts {
        let i = to.iter().position(|(p, _)| p == path).unwrap_or(to.len());
        if i == to.len() {
            to.push((path.to_vec(), Parts::default()));
        }
        &mut to[i].1
    }

    /// `NormLevel.addConst`. (Where a parameter isn't 0, the level is 1 at least: whoever puts one into `path` adds it as a part.)
    fn add_number(to: &mut Form, k: u64, path: &[Var]) {
        if k > 1 || k == 1 && path.is_empty() {
            let parts = at(to, path);
            parts.number = parts.number.max(k);
        }
    }

    /// `normalizeAux`: the parts of `l + k` where none of `path` is 0.
    fn add<T: Terms + ?Sized>(st: &T, l: LevelId, path: &[Var], mut k: u64, to: &mut Form) {
        let mut l = l;
        while let LevelView::Succ(u) = st.level_view(l) {
            (l, k) = (u, k + 1);
        }
        match st.level_view(l) {
            LevelView::Zero | LevelView::Succ(_) => add_number(to, k, path),
            LevelView::Max(u, v) => {
                add(st, u, path, k, to);
                add(st, v, path, k, to);
            }
            LevelView::IMax(u, v) => add_imax(st, u, v, path, k, to),
            LevelView::Param(n) => add_var(st, None, var(n, false), path, k, to),
            LevelView::MVar(n) => add_var(st, None, var(n, true), path, k, to),
        }
    }

    fn var(n: NameId, is_mvar: bool) -> Var {
        u64::from(n.raw()) << 1 | u64::from(is_mvar)
    }

    /// `normalizeAux` of `imax u v`.
    fn add_imax<T: Terms + ?Sized>(
        st: &T,
        u: LevelId,
        v: LevelId,
        path: &[Var],
        k: u64,
        to: &mut Form,
    ) {
        match st.level_view(v) {
            LevelView::Zero => add_number(to, k, path),
            LevelView::Succ(_) => {
                add(st, u, path, k, to);
                add(st, v, path, k, to);
            }
            LevelView::Max(v, w) => {
                add_imax(st, u, v, path, k, to);
                add_imax(st, u, w, path, k, to);
            }
            LevelView::IMax(v, w) => {
                add_imax(st, u, w, path, k, to);
                add_imax(st, v, w, path, k, to);
            }
            LevelView::Param(n) => add_var(st, Some(u), var(n, false), path, k, to),
            LevelView::MVar(n) => add_var(st, Some(u), var(n, true), path, k, to),
        }
    }

    /// `normalizeAux` of `v`, or of `imax u v`.
    fn add_var<T: Terms + ?Sized>(
        st: &T,
        u: Option<LevelId>,
        v: Var,
        path: &[Var],
        k: u64,
        to: &mut Form,
    ) {
        let longer = with(path, v);
        if longer.is_some() {
            add_number(to, k, path);
        }
        let path = longer.as_deref().unwrap_or(path);
        at(to, path).add(v, k);
        if let Some(u) = u {
            add(st, u, path, k, to);
        }
    }

    /// `subset`: whether each of `p` is one of `q`.
    fn within(p: &[Var], q: &[Var]) -> bool {
        p.iter().all(|v| q.contains(v))
    }

    /// `Node.subsumeBy`: `a` without what `b` covers, which is there whenever `a` is. `is_own`: `b` is what stands at `a`'s own condition, where
    /// a parameter covers the number, and nothing itself. (A parameter of a condition isn't 0, so `v + k` is `k + 1` at least.)
    fn without(mut a: Parts, b: &Parts, is_own: bool) -> Parts {
        let number = if is_own { 0 } else { b.number };
        let most = b.vars.iter().map(|x| x.1 + 1).max().unwrap_or(0);
        if a.number <= number.max(most) {
            a.number = 0;
        }
        if !is_own {
            a.vars
                .retain(|&(v, k)| !b.vars.iter().any(|&(w, l)| w == v && k <= l));
        }
        a
    }

    /// `Canonical.normalize`: the parts of `l`, without those that others cover.
    pub fn form<T: Terms + ?Sized>(st: &T, l: LevelId) -> Form {
        let mut all = Form::new();
        add(st, l, &[], 0, &mut all);
        let mut i = 0;
        while i < all.len() {
            let mut left = all[i].1.clone();
            for (p, other) in &all {
                if within(p, &all[i].0) {
                    left = without(left, other, p.len() == all[i].0.len());
                }
            }
            if left.is_empty() {
                all.remove(i);
            } else {
                all[i].1 = left;
                i += 1;
            }
        }
        all
    }

    /// Whether two levels have the same parts.
    pub fn same(a: &Form, b: &Form) -> bool {
        a.iter().all(|x| b.contains(x)) && b.iter().all(|x| a.contains(x))
    }

    /// `NormLevel.le`: whether what's in `b` covers each part of `a`.
    pub fn at_most(a: &Form, b: &Form) -> bool {
        a.iter().all(|(path, parts)| {
            let there = b.iter().filter(|(p, _)| within(p, path));
            let left = there.fold(parts.clone(), |left, (_, b)| without(left, b, false));
            left.is_empty()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::random::Random;

    #[test]
    fn normalization() {
        let store = Store::new();
        let frozen = store.freeze();
        let mut s = frozen.local();
        let u = s.mk_name_from_dotted("u");
        let v = s.mk_name_from_dotted("v");
        let (pu, pv) = (s.mk_param(u), s.mk_param(v));
        let one = s.mk_succ(LevelId::ZERO);
        let su = s.mk_succ(pu);
        // max u (u+1) ~ u+1
        let m = s.mk_max(pu, su);
        assert!(s.level_equiv(m, su));
        // max u v ~ max v u
        let m1 = s.mk_max(pu, pv);
        let m2 = s.mk_max(pv, pu);
        assert!(s.level_equiv(m1, m2));
        // imax u 0 ~ 0, imax 1 u ~ u
        let im = s.mk_imax(pu, LevelId::ZERO);
        assert!(s.level_equiv(im, LevelId::ZERO));
        let im2 = s.mk_imax(one, pu);
        assert!(s.level_equiv(im2, pu));
        assert!(s.normalizes_to_zero(im));
        // u+1 >= u, max u v >= v, not (u >= v)
        assert!(s.level_geq(su, pu));
        assert!(s.level_geq(m1, pv));
        assert!(!s.level_geq(pu, pv));
        // max 1 (u+1) ~ u+1
        let m3 = s.mk_max(one, su);
        assert!(s.level_equiv(m3, su));
        assert!(!s.level_equiv(pu, pv));
    }

    /// spec 014 FR106: `normalize` puts the parameters in the order of their names, as Lean's kernel does, whichever the store met first.
    /// By hand, with `a < b`: `max b (a+1)` is sorted to `max (a+1) b`, and `imax b (a+1)`, which only `mk_max` sees, stays
    /// `max b (a+1)`: two normal forms of one universe, which the canonical ones find. `max a (b+1)` is sorted already, so `imax a (b+1)` has
    /// its normal form.
    #[test]
    fn a_max_is_sorted_by_the_names() {
        for first in ["a", "b"] {
            let store = Store::new();
            let frozen = store.freeze();
            let mut s = frozen.local();
            s.mk_name_from_dotted(first);
            let [a, b] = ["a", "b"].map(|n| {
                let n = s.mk_name_from_dotted(n);
                s.mk_param(n)
            });
            let [a1, b1] = [a, b].map(|l| s.mk_succ(l));
            let (max, imax) = (s.mk_max(b, a1), s.mk_imax(b, a1));
            assert_ne!(s.normalize(max), s.normalize(imax), "{first}");
            assert!(s.level_equiv(max, imax), "{first}");
            let (max, imax) = (s.mk_max(a, b1), s.mk_imax(a, b1));
            assert_eq!(s.normalize(max), s.normalize(imax), "{first}");
        }
    }

    /// `ids`, each after a space.
    fn list(ids: impl IntoIterator<Item = u32>) -> String {
        ids.into_iter().map(|i| format!(" {i}")).collect()
    }

    /// spec 014 FR106, spec 006 FR19: the functions of this file are those that `proofs/kernel-levels` proves right: `normalize`,
    /// `instantiate_level` and the `mk_…` keep the universe that a level is, a canonical form is that one, and `level_equiv` and `level_geq` say
    /// yes only of levels that are so whatever their parameters are. The proof holds in stock Lean, on its three axioms. Its model gives the answer that this code
    /// gives to each question here, about levels made at random, with names that the store met in another order than Lean's; and the store
    /// has each level once.
    #[test]
    fn the_levels_are_the_proved_ones() {
        let store = Store::new();
        let frozen = store.freeze();
        let mut s = frozen.local();
        // `[anonymous].7`, `u`, `u.2`, `u.10`, `u.a`, `u_1`, `v`: in the order that Lean's `name::cmp_core` has, by hand. (A number is less
        // than a string, and a name less than one that goes on where it ends.)
        let v = s.mk_name_from_dotted("v");
        let u = s.mk_name_from_dotted("u");
        let [u10, u2] = [10, 2].map(|i| s.mk_name_num(u, i));
        let [ua, u1] = ["u.a", "u_1"].map(|n| s.mk_name_from_dotted(n));
        let names = [s.mk_name_num(NameId::ANONYMOUS, 7), u, u2, u10, ua, u1, v];
        let place = |n: NameId| names.iter().position(|&m| m == n).expect("one of these");
        let place = |n: NameId| u32::try_from(place(n)).expect("few");
        let mut trace = String::new();
        // how often each question that has two answers has which
        let mut answers = [[0; 2]; 8];
        for case in 0..600 {
            let r = &mut Random::of_case(106, case);
            let mut made = vec![LevelId::ZERO];
            for _ in 0..1 + r.below(4) {
                made.push(s.mk_param(*r.pick(&names)));
            }
            if r.chance(1, 3) {
                made.extend([0; 2].map(|_| s.mk_level_mvar(*r.pick(&names))));
            }
            for _ in 0..24 {
                // (of the last ones more often than of those before)
                let recent = made.len() - made.len().min(12);
                let from = |r: &mut Random| if r.chance(1, 3) { 0 } else { recent };
                let (a, b) = (from(r), from(r));
                let (a, b) = (*r.pick(&made[a..]), *r.pick(&made[b..]));
                made.push(match r.below(8) {
                    0..=1 => s.mk_succ(a),
                    2..=4 => s.mk_max(a, b),
                    5..=6 => s.mk_imax(a, b),
                    _ => s.mk_succ_n(a, 1 + r.below(3)),
                });
            }
            for i in 0..40 {
                let (a, b) = (*r.pick(&made), *r.pick(&made));
                let ps: Vec<NameId> = names.into_iter().filter(|_| r.chance(1, 2)).collect();
                // (a parameter's value is often the parameter itself, and now and then there are too few of them)
                let value = |&p: &NameId| match r.chance(1, 3) {
                    true => s.mk_param(p),
                    false => *r.pick(&made),
                };
                let mut ls: Vec<LevelId> = ps.iter().map(value).collect();
                ls.truncate(ps.len() - usize::from(i % 8 == 0 && !ps.is_empty()));
                let (one, two) = (list([a.0]), list([a.0, b.0]));
                let of_names = one.clone() + &list(ps.iter().map(|&p| place(p)));
                let by = of_names.clone() + " by" + &list(ls.iter().map(|l| l.0));

                let (fa, fb) = (canonical::form(&s, a), canonical::form(&s, b));
                let by_id = |id: u32| {
                    let n = names.iter().find(|n| n.raw() == id);
                    place(*n.expect("one of these"))
                };
                trace += &format!("form {}{one}\n", canonical::said(&fa, &by_id));
                let says = [
                    ("level_equiv", &two, s.level_equiv(a, b)),
                    ("level_geq", &two, s.level_geq(a, b)),
                    ("same", &two, canonical::same(&fa, &fb)),
                    ("at_most", &two, canonical::at_most(&fa, &fb)),
                    ("is_norm_lt", &two, s.is_norm_lt(a, b)),
                    ("is_not_zero", &one, s.is_not_zero(a)),
                    ("normalizes_to_zero", &one, s.normalizes_to_zero(a)),
                    ("names_one_of", &of_names, s.names_one_of(a, &ps)),
                ];
                for (i, (what, of, says)) in says.into_iter().enumerate() {
                    answers[i][usize::from(says)] += 1;
                    trace += &format!("{what} {}{of}\n", u8::from(says));
                }
                let makes = [
                    ("normalize", &one, s.normalize(a)),
                    ("mk_max_simp", &two, s.mk_max_simp(a, b)),
                    ("mk_imax_simp", &two, s.mk_imax_simp(a, b)),
                    ("mk_level_max_prime", &two, s.mk_level_max_prime(a, b)),
                    ("mk_level_imax_prime", &two, s.mk_level_imax_prime(a, b)),
                    (
                        "instantiate_level",
                        &by,
                        s.instantiate_level(a, &ps, &ls, false),
                    ),
                    (
                        "instantiate_level'",
                        &by,
                        s.instantiate_level(a, &ps, &ls, true),
                    ),
                ];
                for (what, of, makes) in makes {
                    trace += &format!("{what} {}{of}\n", makes.0);
                }
                let undef = s
                    .undef_param(a, &ps)
                    .map_or("none".into(), |p| place(p).to_string());
                trace += &format!("undef_param {undef}{of_names}\n");
            }
        }
        // each level of the store, its parts first
        let mut levels = String::new();
        let local = |i: usize| LevelId(LOCAL_BIT | u32::try_from(i).expect("an id"));
        for l in std::iter::once(LevelId::ZERO).chain((0..s.num_local_levels()).map(local)) {
            let node = match s.level_view(l) {
                LevelView::Zero => "zero".into(),
                LevelView::Succ(a) => format!("succ {}", a.0),
                LevelView::Max(a, b) => format!("max {} {}", a.0, b.0),
                LevelView::IMax(a, b) => format!("imax {} {}", a.0, b.0),
                LevelView::Param(n) => format!("param {}", place(n)),
                LevelView::MVar(n) => format!("mvar {}", place(n)),
            };
            let has_param = u8::from(s.level(l).has_param());
            levels += &format!("level {} {has_param} {node}\n", l.0);
        }
        let (theorems, said) = slean_test_env::tied("kernel-levels", &(levels + &trace));
        // (some rest on two of the three)
        let of_lean = |l: &str| ["propext", "Classical.choice", "Quot.sound"].contains(&l);
        let right = |l: &String| {
            let (_, axioms) = l
                .rsplit_once("' depends on axioms: [")
                .expect("a theorem's");
            axioms.trim_end_matches(']').split(", ").all(of_lean)
        };
        assert!(
            theorems.len() == 10 && theorems.iter().all(right),
            "{theorems:?}"
        );
        println!("{said}{answers:?}");
        assert!(said.ends_with("; 0 differ\n"), "{said}");
        assert!(answers.iter().flatten().all(|&n| n > 500), "{answers:?}");
    }

    /// spec 027 FR20: Meta instantiates universe parameters with `mkLevelMax'`, the kernel with
    /// C++'s `mk_max`: `max 1 v` at `v := u+1` is `u+1` for Meta and stays `max 1 (u+1)` for the
    /// kernel; `max v w` with neither instantiated stays as it was for both, and `max v v` with
    /// neither instantiated is `v` for Meta (`simpLevelMax'`).
    #[test]
    fn meta_level_instantiation() {
        let store = Store::new();
        let frozen = store.freeze();
        let mut s = frozen.local();
        let (u, v, w) = (
            s.mk_name_from_dotted("u"),
            s.mk_name_from_dotted("v"),
            s.mk_name_from_dotted("w"),
        );
        let (pu, pv, pw) = (s.mk_param(u), s.mk_param(v), s.mk_param(w));
        let one = s.mk_succ(LevelId::ZERO);
        let su = s.mk_succ(pu);
        let m = s.mk_max(one, pv);
        let raw = s.mk_max(one, su);
        assert_eq!(s.instantiate_level(m, &[v], &[su], true), su);
        assert_eq!(s.instantiate_level(m, &[v], &[su], false), raw);
        let kept = s.mk_max(pv, pw);
        assert_eq!(s.instantiate_level(kept, &[u], &[one], true), kept);
        let twice = s.mk_max(pv, pv);
        assert_eq!(s.instantiate_level(twice, &[u], &[one], true), pv);
        assert_eq!(s.instantiate_level(twice, &[u], &[one], false), twice);
        // The kernel makes it again once `v` is instantiated, by itself too.
        assert_eq!(s.instantiate_level(twice, &[v], &[pv], false), pv);
        // `mkLevelIMax'`: a never-zero right side makes it a `max`.
        let im = s.mk_imax(pw, pv);
        let im2 = s.instantiate_level(im, &[v], &[su], true);
        let mx = s.mk_max(pw, su);
        assert_eq!(im2, mx);
    }
}
