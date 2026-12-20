//! Universe levels: normalization, equivalence and the `≥` test.
//!
//! Ported from Lean 4's `src/kernel/level.cpp` (v4.37.0).

use slean_term::*;

/// Universe level operations on a store.
pub(crate) trait LevelOps: TermsMut {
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

    /// The order used to sort the arguments of `max` during normalization
    /// (`is_norm_lt`). Any total order gives the same equivalence classes.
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
                | (LevelView::MVar(x), LevelView::MVar(y)) => self.name_lt(x, y),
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

    /// A total order on names. Any fixed total order gives the same normal forms up to
    /// equivalence, so ids (unique per name within a store) suffice.
    fn name_lt(&self, x: NameId, y: NameId) -> bool {
        x.raw() < y.raw()
    }

    /// Pushes the arguments of nested `max` applications.
    fn push_max_args(&self, l: LevelId, out: &mut Vec<LevelId>) {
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
                let mut todo = Vec::new();
                self.push_max_args(r, &mut todo);
                let mut args = Vec::new();
                for a in todo {
                    let na = self.normalize(a);
                    self.push_max_args(na, &mut args);
                }
                // Insertion-stable sort with the normalization order.
                args.sort_by(|&x, &y| {
                    if self.is_norm_lt(x, y) {
                        std::cmp::Ordering::Less
                    } else if self.is_norm_lt(y, x) {
                        std::cmp::Ordering::Greater
                    } else {
                        std::cmp::Ordering::Equal
                    }
                });
                let mut rargs: Vec<LevelId> = Vec::new();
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

    /// Lean's `is_equivalent` (v4.38: falls back to `Level.Canonical.normalize` when structural
    /// normalization does not already agree).
    fn level_equiv(&mut self, a: LevelId, b: LevelId) -> bool {
        if a == b {
            return true;
        }
        let na = self.normalize(a);
        let nb = self.normalize(b);
        na == nb || canonical_norm(self, na) == canonical_norm(self, nb)
    }

    /// Lean's `is_geq`.
    fn level_geq(&mut self, a: LevelId, b: LevelId) -> bool {
        let na = self.normalize(a);
        let nb = self.normalize(b);
        self.level_geq_core(na, nb)
    }

    /// Lean's `is_geq_core` (on normalized levels; recursive calls normalize again).
    fn level_geq_core(&mut self, l1: LevelId, l2: LevelId) -> bool {
        if l1 == l2 || l2 == LevelId::ZERO {
            return true;
        }
        if let LevelView::Max(a, b) = self.level_view(l2) {
            return self.level_geq(l1, a) && self.level_geq(l1, b);
        }
        if let LevelView::Max(a, b) = self.level_view(l1)
            && (self.level_geq(a, l2) || self.level_geq(b, l2))
        {
            return true;
        }
        if let LevelView::IMax(a, b) = self.level_view(l2) {
            return self.level_geq(l1, a) && self.level_geq(l1, b);
        }
        if let LevelView::IMax(_, b) = self.level_view(l1) {
            return self.level_geq(b, l2);
        }
        let (b1, k1) = self.to_offset(l1);
        let (b2, k2) = self.to_offset(l2);
        if b1 == b2 || b2 == LevelId::ZERO {
            return k1 >= k2;
        }
        if k1 == k2 && k1 > 0 {
            return self.level_geq(b1, b2);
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

    /// Replaces universe parameters `ps[i]` by `ls[i]` (Lean's `instantiate` on levels,
    /// which rebuilds with the simplifying `mk_max`/`mk_imax`).
    fn instantiate_level(&mut self, l: LevelId, ps: &[NameId], ls: &[LevelId]) -> LevelId {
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
                let a2 = self.instantiate_level(a, ps, ls);
                if a2 == a { l } else { self.mk_succ(a2) }
            }
            LevelView::Max(a, b) => {
                let (a2, b2) = (
                    self.instantiate_level(a, ps, ls),
                    self.instantiate_level(b, ps, ls),
                );
                if a2 == a && b2 == b {
                    l
                } else {
                    self.mk_max_simp(a2, b2)
                }
            }
            LevelView::IMax(a, b) => {
                let (a2, b2) = (
                    self.instantiate_level(a, ps, ls),
                    self.instantiate_level(b, ps, ls),
                );
                if a2 == a && b2 == b {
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

// ---------------------------------------------------------------------------------------------
// Lean v4.38 `Level.Canonical` normal form for `is_equivalent` (`src/Lean/Level.lean`).

#[derive(Clone, Default, PartialEq, Eq)]
struct CanonNode {
    k: u64,
    vars: Vec<(u32, u64)>,
}

impl CanonNode {
    fn is_empty(&self) -> bool {
        self.k == 0 && self.vars.is_empty()
    }
    fn add_var(&mut self, v: u32, offset: u64) {
        match self.vars.binary_search_by_key(&v, |&(x, _)| x) {
            Ok(i) => self.vars[i].1 = self.vars[i].1.max(offset),
            Err(i) => self.vars.insert(i, (v, offset)),
        }
    }
    fn subsume_by(&self, same: bool, other: &CanonNode) -> CanonNode {
        let max_other_var = other.vars.iter().map(|&(_, o)| o).max().unwrap_or(0);
        let keep_const = self.k == 0
            || ((same || self.k > other.k)
                && (other.vars.is_empty() || self.k > max_other_var.saturating_add(1)));
        let k = if keep_const { self.k } else { 0 };
        let vars = if same || other.vars.is_empty() {
            self.vars.clone()
        } else {
            let mut out = Vec::with_capacity(self.vars.len());
            let (mut i, mut j) = (0, 0);
            while i < self.vars.len() && j < other.vars.len() {
                match self.vars[i].0.cmp(&other.vars[j].0) {
                    std::cmp::Ordering::Less => {
                        out.push(self.vars[i]);
                        i += 1;
                    }
                    std::cmp::Ordering::Equal => {
                        if self.vars[i].1 > other.vars[j].1 {
                            out.push(self.vars[i]);
                        }
                        i += 1;
                        j += 1;
                    }
                    std::cmp::Ordering::Greater => j += 1,
                }
            }
            out.extend_from_slice(&self.vars[i..]);
            out
        };
        CanonNode { k, vars }
    }
}

fn sorted_insert_u32(path: &[u32], v: u32) -> Option<Vec<u32>> {
    match path.binary_search(&v) {
        Ok(_) => None,
        Err(i) => {
            let mut out = Vec::with_capacity(path.len() + 1);
            out.extend_from_slice(&path[..i]);
            out.push(v);
            out.extend_from_slice(&path[i..]);
            Some(out)
        }
    }
}

fn is_subset_u32(sub: &[u32], sup: &[u32]) -> bool {
    let (mut i, mut j) = (0, 0);
    while i < sub.len() && j < sup.len() {
        match sub[i].cmp(&sup[j]) {
            std::cmp::Ordering::Less => return false,
            std::cmp::Ordering::Equal => {
                i += 1;
                j += 1;
            }
            std::cmp::Ordering::Greater => j += 1,
        }
    }
    i == sub.len()
}

type CanonMap = std::collections::BTreeMap<Vec<u32>, CanonNode>;

fn canon_add_const(acc: &mut CanonMap, path: &[u32], k: u64) {
    if k == 0 || (k == 1 && !path.is_empty()) {
        return;
    }
    let entry = acc.entry(path.to_vec()).or_default();
    entry.k = entry.k.max(k);
}

fn canon_aux<T: Terms + ?Sized>(st: &T, l: LevelId, path: &[u32], k: u64, acc: &mut CanonMap) {
    match st.level_view(l) {
        LevelView::Zero => canon_add_const(acc, path, k),
        LevelView::Succ(u) => canon_aux(st, u, path, k.saturating_add(1), acc),
        LevelView::Max(u, v) => {
            canon_aux(st, u, path, k, acc);
            canon_aux(st, v, path, k, acc);
        }
        LevelView::IMax(u, v) => canon_aux_imax(st, u, v, path, k, acc),
        LevelView::Param(p) | LevelView::MVar(p) => {
            let id = p.0;
            if let Some(path2) = sorted_insert_u32(path, id) {
                canon_add_const(acc, path, k);
                acc.entry(path2).or_default().add_var(id, k);
            } else if k != 0 {
                if let Some(n) = acc.get_mut(path) {
                    n.add_var(id, k);
                }
            }
        }
    }
}

fn canon_aux_imax<T: Terms + ?Sized>(
    st: &T,
    u: LevelId,
    v: LevelId,
    path: &[u32],
    k: u64,
    acc: &mut CanonMap,
) {
    match st.level_view(v) {
        LevelView::Zero => canon_add_const(acc, path, k),
        LevelView::Succ(v2) => {
            canon_aux(st, u, path, k, acc);
            canon_aux(st, v2, path, k.saturating_add(1), acc);
        }
        LevelView::Max(v1, v2) => {
            canon_aux_imax(st, u, v1, path, k, acc);
            canon_aux_imax(st, u, v2, path, k, acc);
        }
        LevelView::IMax(v1, v2) => {
            canon_aux_imax(st, u, v2, path, k, acc);
            canon_aux_imax(st, v1, v2, path, k, acc);
        }
        LevelView::Param(p) | LevelView::MVar(p) => {
            let id = p.0;
            if let Some(path2) = sorted_insert_u32(path, id) {
                canon_add_const(acc, path, k);
                acc.entry(path2.clone()).or_default().add_var(id, k);
                canon_aux(st, u, &path2, k, acc);
            } else {
                if k != 0 {
                    if let Some(n) = acc.get_mut(path) {
                        n.add_var(id, k);
                    }
                }
                canon_aux(st, u, path, k, acc);
            }
        }
    }
}

fn canonical_norm<T: Terms + ?Sized>(st: &T, l: LevelId) -> CanonMap {
    let mut acc = CanonMap::new();
    canon_aux(st, l, &[], 0, &mut acc);
    let keys: Vec<Vec<u32>> = acc.keys().cloned().collect();
    for p1 in keys {
        let Some(mut n1) = acc.get(&p1).cloned() else {
            continue;
        };
        for (p2, n2) in &acc {
            if is_subset_u32(p2, &p1) {
                n1 = n1.subsume_by(p1.len() == p2.len(), n2);
            }
        }
        if n1.is_empty() {
            acc.remove(&p1);
        } else {
            acc.insert(p1, n1);
        }
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
