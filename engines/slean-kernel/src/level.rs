//! Universe levels: normalization, equivalence and the `≥` test.
//!
//! Ported from Lean 4's `src/kernel/level.cpp` (v4.37.0), and the complete comparison Lean 4.38's
//! kernel falls back to from `src/Lean/Level.lean` (`Level.Canonical`, v4.38.0-rc1).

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

    /// Lean's `is_equivalent` (Lean 4.38's `Level.isEquiv`): syntactic equality, then equal
    /// normal forms, then equal canonical forms ([`canonical`], spec 014 FR62), complete where the
    /// normal forms of `imax` are not (`imax u 1` and `max u 1`).
    fn level_equiv(&mut self, a: LevelId, b: LevelId) -> bool {
        a == b || {
            let na = self.normalize(a);
            let nb = self.normalize(b);
            na == nb || canonical::normalize(self, na) == canonical::normalize(self, nb)
        }
    }

    /// Lean's `is_geq` (Lean 4.38's `Level.geq`): the normal forms' comparison, then the canonical
    /// forms' (spec 014 FR62).
    fn level_geq(&mut self, a: LevelId, b: LevelId) -> bool {
        let na = self.normalize(a);
        let nb = self.normalize(b);
        self.level_geq_core(na, nb)
            || canonical::le(
                &canonical::normalize(self, nb),
                &canonical::normalize(self, na),
            )
    }

    /// [`LevelOps::level_geq`] without the canonical forms: the recursion of
    /// [`LevelOps::level_geq_core`] (Lean 4.38's `Level.geq.go`).
    fn level_geq_fast(&mut self, a: LevelId, b: LevelId) -> bool {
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
            return self.level_geq_fast(l1, a) && self.level_geq_fast(l1, b);
        }
        if let LevelView::Max(a, b) = self.level_view(l1)
            && (self.level_geq_fast(a, l2) || self.level_geq_fast(b, l2))
        {
            return true;
        }
        if let LevelView::IMax(a, b) = self.level_view(l2) {
            return self.level_geq_fast(l1, a) && self.level_geq_fast(l1, b);
        }
        if let LevelView::IMax(_, b) = self.level_view(l1) {
            return self.level_geq_fast(b, l2);
        }
        let (b1, k1) = self.to_offset(l1);
        let (b2, k2) = self.to_offset(l2);
        if b1 == b2 || b2 == LevelId::ZERO {
            return k1 >= k2;
        }
        if k1 == k2 && k1 > 0 {
            return self.level_geq_fast(b1, b2);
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
    /// `mkLevelMax' u v` (Lean/Level.lean's `mkLevelMaxCore`).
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

    /// Replaces universe parameters `ps[i]` by `ls[i]`.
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
                } else if a2 == a && b2 == b {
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
                } else if a2 == a && b2 == b {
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

/// `mkLevelMax' u v` on a store ([`LevelOps::mk_level_max_prime`]), for Meta's engine.
pub fn mk_level_max_prime<T: TermsMut>(st: &mut T, u: LevelId, v: LevelId) -> LevelId {
    st.mk_level_max_prime(u, v)
}

/// `mkLevelIMax' u v` on a store ([`LevelOps::mk_level_imax_prime`]), for Meta's engine.
pub fn mk_level_imax_prime<T: TermsMut>(st: &mut T, u: LevelId, v: LevelId) -> LevelId {
    st.mk_level_imax_prime(u, v)
}

/// Lean 4.38's canonical forms of universe levels (`Lean.Level.Canonical`, src/Lean/Level.lean,
/// v4.38.0-rc1), after Yoan Géran, "A Canonical Form for Universe Levels in Impredicative Type
/// Theory": a level as the map from sets of universe parameters (the condition that each is
/// nonzero) to the sublevels that hold under them, with the dominated ones removed. Two levels are
/// equal for every assignment of their parameters exactly when their canonical forms are, and one
/// is at most another when each of its sublevels is dominated by the other's (Theorem 39 of the
/// paper). Parameters are ordered by their name ids: any total order gives the same comparisons.
pub(crate) mod canonical {
    use slean_term::*;
    use std::collections::BTreeMap;

    /// `v + offset` (`VarNode`).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct VarNode {
        var: u32,
        offset: u64,
    }

    /// The max of a constant and of variables with offsets, under a condition set (`Node`).
    #[derive(Clone, Debug, Default, PartialEq, Eq)]
    pub struct Node {
        konst: u64,
        var: Vec<VarNode>,
    }

    impl Node {
        fn is_empty(&self) -> bool {
            self.konst == 0 && self.var.is_empty()
        }
    }

    /// A level's canonical form (`NormLevel`): condition sets (sorted parameter ids) to nodes.
    pub type NormLevel = BTreeMap<Vec<u32>, Node>;

    /// `orderedInsert`: `path` with `v` inserted, `None` when it holds it.
    fn ordered_insert(v: u32, path: &[u32]) -> Option<Vec<u32>> {
        match path.binary_search(&v) {
            Ok(_) => None,
            Err(i) => {
                let mut p = Vec::with_capacity(path.len() + 1);
                p.extend_from_slice(&path[..i]);
                p.push(v);
                p.extend_from_slice(&path[i..]);
                Some(p)
            }
        }
    }

    /// `subset`: whether sorted `a` is a subset of sorted `b`.
    fn subset(a: &[u32], b: &[u32]) -> bool {
        let (mut i, mut j) = (0, 0);
        while i < a.len() {
            if j == b.len() || a[i] < b[j] {
                return false;
            }
            if a[i] == b[j] {
                i += 1;
            }
            j += 1;
        }
        true
    }

    /// `VarNode.addVar`.
    fn var_add(v: u32, k: u64, l: &mut Vec<VarNode>) {
        match l.binary_search_by(|x| x.var.cmp(&v)) {
            Ok(i) => l[i].offset = l[i].offset.max(k),
            Err(i) => l.insert(i, VarNode { var: v, offset: k }),
        }
    }

    /// `NormLevel.addConst`.
    fn add_const(acc: &mut NormLevel, k: u64, path: &[u32]) {
        if k == 0 || (k == 1 && !path.is_empty()) {
            return;
        }
        let n = acc.entry(path.to_vec()).or_default();
        n.konst = n.konst.max(k);
    }

    /// `NormLevel.addVar`: only into an existing node.
    fn add_var(acc: &mut NormLevel, v: u32, k: u64, path: &[u32]) {
        if let Some(n) = acc.get_mut(path) {
            var_add(v, k, &mut n.var);
        }
    }

    /// `NormLevel.addNode`.
    fn add_node(acc: &mut NormLevel, v: u32, k: u64, path: Vec<u32>) {
        var_add(v, k, &mut acc.entry(path).or_default().var);
    }

    /// A variable `v` (a parameter, or a metavariable by its name) at offset `k` (the
    /// `.param v` arm of `normalizeAux`), and for an `imax u v` its left side `u` under `v`.
    fn var<T: Terms + ?Sized>(
        st: &T,
        v: u32,
        imax_lhs: Option<LevelId>,
        path: &[u32],
        k: u64,
        acc: &mut NormLevel,
    ) {
        match ordered_insert(v, path) {
            Some(p2) => {
                add_const(acc, k, path);
                add_node(acc, v, k, p2.clone());
                if let Some(u) = imax_lhs {
                    aux(st, u, &p2, k, acc);
                }
            }
            None => {
                if k != 0 {
                    add_var(acc, v, k, path);
                }
                if let Some(u) = imax_lhs {
                    aux(st, u, path, k, acc);
                }
            }
        }
    }

    /// `normalizeAux`.
    fn aux<T: Terms + ?Sized>(st: &T, l: LevelId, path: &[u32], k: u64, acc: &mut NormLevel) {
        match st.level_view(l) {
            LevelView::Zero => add_const(acc, k, path),
            LevelView::Succ(u) => aux(st, u, path, k + 1, acc),
            LevelView::Max(u, v) => {
                aux(st, u, path, k, acc);
                aux(st, v, path, k, acc);
            }
            LevelView::IMax(u, r) => aux_imax(st, u, r, path, k, acc),
            LevelView::Param(v) | LevelView::MVar(v) => var(st, v.raw(), None, path, k, acc),
        }
    }

    /// `normalizeAux` of `imax u r`, by `r`.
    fn aux_imax<T: Terms + ?Sized>(
        st: &T,
        u: LevelId,
        r: LevelId,
        path: &[u32],
        k: u64,
        acc: &mut NormLevel,
    ) {
        match st.level_view(r) {
            LevelView::Zero => add_const(acc, k, path),
            LevelView::Succ(v) => {
                aux(st, u, path, k, acc);
                aux(st, v, path, k + 1, acc);
            }
            LevelView::Max(v, w) => {
                aux_imax(st, u, v, path, k, acc);
                aux_imax(st, u, w, path, k, acc);
            }
            LevelView::IMax(v, w) => {
                aux_imax(st, u, w, path, k, acc);
                aux_imax(st, v, w, path, k, acc);
            }
            LevelView::Param(v) | LevelView::MVar(v) => var(st, v.raw(), Some(u), path, k, acc),
        }
    }

    /// `subsumeVars`: the variables of `xs` no variable of `ys` dominates.
    fn subsume_vars(xs: &[VarNode], ys: &[VarNode]) -> Vec<VarNode> {
        let mut out = Vec::with_capacity(xs.len());
        let (mut i, mut j) = (0, 0);
        while i < xs.len() {
            if j == ys.len() || xs[i].var < ys[j].var {
                out.push(xs[i]);
                i += 1;
            } else if xs[i].var == ys[j].var {
                if xs[i].offset > ys[j].offset {
                    out.push(xs[i]);
                }
                i += 1;
                j += 1;
            } else {
                j += 1;
            }
        }
        out
    }

    /// `Node.subsumeBy`.
    fn subsume_by(same: bool, n1: &Node, n2: &Node) -> Node {
        let top = n2.var.iter().map(|x| x.offset).max().unwrap_or(0);
        let keep = n1.konst == 0
            || ((same || n1.konst > n2.konst) && (n2.var.is_empty() || n1.konst > top + 1));
        let konst = if keep { n1.konst } else { 0 };
        let var = if same || n2.var.is_empty() {
            n1.var.clone()
        } else {
            subsume_vars(&n1.var, &n2.var)
        };
        Node { konst, var }
    }

    /// `Node.subsume`.
    fn subsume(p1: &[u32], n1: &Node, p2: &[u32], n2: &Node) -> Node {
        if subset(p2, p1) {
            subsume_by(p1.len() == p2.len(), n1, n2)
        } else {
            n1.clone()
        }
    }

    /// `NormLevel.subsumption`.
    fn subsumption(acc0: NormLevel) -> NormLevel {
        let mut acc = acc0.clone();
        for (p1, n1) in &acc0 {
            let n = acc
                .iter()
                .fold(n1.clone(), |n, (p2, n2)| subsume(p1, &n, p2, n2));
            if n.is_empty() {
                acc.remove(p1);
            } else {
                acc.insert(p1.clone(), n);
            }
        }
        acc
    }

    /// `Canonical.normalize`.
    pub fn normalize<T: Terms + ?Sized>(st: &T, l: LevelId) -> NormLevel {
        let mut acc = NormLevel::new();
        aux(st, l, &[], 0, &mut acc);
        subsumption(acc)
    }

    /// `NormLevel.le`: every sublevel of `l1` is dominated by some sublevel of `l2`.
    pub fn le(l1: &NormLevel, l2: &NormLevel) -> bool {
        l1.iter().all(|(p1, n1)| {
            let mut n = n1.clone();
            for (p2, n2) in l2 {
                if subset(p2, p1) {
                    n = subsume_by(false, &n, n2);
                    if n.is_empty() {
                        return true;
                    }
                }
            }
            false
        })
    }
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

    /// spec 014 FR62: the levels Lean 4.38's kernel finds equal or ordered only by their canonical
    /// forms (the arena's `renovation/level*` tests), and some it must not.
    #[test]
    fn imax_levels_compare_by_their_canonical_forms() {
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
        // imax u 1 ~ max u 1, under a successor too (`levelImaxRightOne`)
        let im = s.mk_imax(pu, one);
        let mx = s.mk_max(pu, one);
        let (sim, smx) = (s.mk_succ(im), s.mk_succ(mx));
        assert!(s.level_equiv(sim, smx));
        // imax (max u v) w ~ max (imax u w) (imax v w) (`levelImaxDistribLeft`)
        let muv = s.mk_max(pu, pv);
        let l = s.mk_imax(muv, pw);
        let (iuw, ivw) = (s.mk_imax(pu, pw), s.mk_imax(pv, pw));
        let r = s.mk_max(iuw, ivw);
        assert!(s.level_equiv(l, r));
        // imax v (imax u v) ~ imax u v (`levelImaxAbsorbLeft`)
        let iuv = s.mk_imax(pu, pv);
        let viuv = s.mk_imax(pv, iuv);
        assert!(s.level_equiv(viuv, iuv));
        // max (max (imax (u+1) u) 1) (u+1) ~ max (imax (u+1) u) 1 (`levelBasPair`)
        let isuu = s.mk_imax(su, pu);
        let a = s.mk_max(isuu, one);
        let b = s.mk_max(a, su);
        let (sa, sb) = (s.mk_succ(a), s.mk_succ(b));
        assert!(s.level_equiv(sa, sb));
        // and not: imax u v vs max u v, imax u v vs v, u vs imax u 1
        let m = s.mk_max(pu, pv);
        assert!(!s.level_equiv(iuv, m));
        assert!(!s.level_equiv(iuv, pv));
        assert!(!s.level_equiv(pu, im));
        // max u 1 >= imax u 1 and back, max u v >= imax u v but not the other way
        assert!(s.level_geq(mx, im) && s.level_geq(im, mx));
        assert!(s.level_geq(m, iuv));
        assert!(!s.level_geq(iuv, m));
    }
}
