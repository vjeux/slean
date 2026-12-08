//! Rules derived for hot definitions (the design of nano-lean's derived rules, Stephen
//! Diehl, MIT; this is an independent implementation over slean's values).
//!
//! A definition `f` unfolded often in weak head normal forms gets a decision tree: `f` is
//! applied to fresh free variables and reduced; when the result waits on a recursor whose
//! major premise is one of those variables, the variable is split into each constructor of
//! its type (with fresh variables for the constructor's arguments) and the exploration
//! continues, at most [`MAX_SPLITS`] deep. The leaves are the weak head normal forms of
//! `f x̄` for each case. Reduction commutes with substitution, so for arguments that match a
//! path of the tree, the leaf with the arguments substituted for the variables is a reduct
//! of the call: `whnf` continues from it instead of unfolding `f` step by step.
//!
//! The variables have a placeholder type: a reduction that needs a variable's type (K-like
//! recursors, structure eta) does not happen during the exploration, so a leaf may be less
//! reduced, never wrong. The exploration is hypothetical, so its errors only mean that `f`
//! gets no rule.

use slean_term::decl::*;
use slean_term::*;

use super::Vk;
use super::value::*;
use crate::tc::R;

/// Unfoldings in weak head normal forms before a definition gets a rule.
const HOT: u32 = 32;
/// Rules a session derives at most.
const MAX_DERIVATIONS: u32 = 256;
/// Steps an exploration may take.
const BUDGET: u64 = 1 << 16;
const MAX_ARITY: usize = 16;
const MAX_SPLITS: u32 = 3;
const MAX_CTORS: usize = 8;
/// Nodes of one decision tree.
const MAX_NODES: usize = 64;
/// Open nodes of a leaf (the work of a substitution).
const TEMPLATE_NODES: usize = 256;
/// Projections and recursors looked through to find what a result waits on.
const BLOCKER_DEPTH: usize = 8;

/// What is known about a definition (at some universe levels).
#[derive(Clone, Copy)]
pub(super) enum Hot {
    Count(u32),
    Rule(u32),
    /// Being derived: no rule fires and none is derived meanwhile.
    Deriving,
    Never,
}

#[derive(Clone, Copy)]
pub(super) struct Rule {
    arity: u32,
    /// The free variable of argument `i` is `fvar0 + i`.
    fvar0: u32,
    root: u32,
}

#[derive(Clone, Copy)]
pub(super) enum DNode {
    /// The reduct, or none when it is too large to instantiate.
    Leaf(Option<V>),
    /// Split the value bound at `slot` by constructor: `branches[start..start + len]`.
    Split { slot: u32, start: u32, len: u32 },
}

#[derive(Clone, Copy)]
pub(super) struct Branch {
    ctor: NameId,
    levels: LevelsId,
    /// The constructor's arguments (parameters and fields); bound to the free variables
    /// `fvar0..fvar0 + nargs`.
    nargs: u32,
    fvar0: u32,
    node: u32,
}

/// The tables of the derived rules of a session.
#[derive(Default)]
pub(super) struct Derived {
    pub(super) hot: rustc_hash::FxHashMap<(NameId, LevelsId), Hot>,
    rules: Vec<Rule>,
    nodes: Vec<DNode>,
    branches: Vec<Branch>,
    derivations: u32,
    /// An exploration is running.
    pub(super) exploring: bool,
    /// Scratch memo of a substitution.
    scratch: rustc_hash::FxHashMap<u32, V>,
}

impl Derived {
    pub(super) fn clear(&mut self) {
        self.hot.clear();
        self.rules.clear();
        self.nodes.clear();
        self.branches.clear();
        self.derivations = 0;
        self.exploring = false;
    }
}

/// A free variable of an exploration, and the constructor application it was split into.
struct Slot {
    fvar: V,
    /// (constructor value, index of its first argument's slot, number of arguments)
    split: Option<(V, usize, usize)>,
}

impl Vk<'_> {
    /// `v` reduced by a derived rule of its head, if one applies. Counts the unfoldings
    /// of hot definitions and derives their rules.
    pub(super) fn fire_rule(&mut self, v: V) -> R<Option<V>> {
        let Some((c, ls, k)) = self.const_head(v) else {
            return Ok(None);
        };
        if k == 0 {
            return Ok(None);
        }
        let hot = *self.derived.hot.get(&(c, ls)).unwrap_or(&Hot::Count(0));
        match hot {
            Hot::Never | Hot::Deriving => Ok(None),
            Hot::Count(n) => {
                if n + 1 < HOT || self.derived.exploring {
                    self.derived.hot.insert((c, ls), Hot::Count(n + 1));
                    return Ok(None);
                }
                let h = self.derive(c, ls)?;
                self.derived.hot.insert((c, ls), h);
                match h {
                    Hot::Rule(r) => self.fire(r, v),
                    _ => Ok(None),
                }
            }
            Hot::Rule(r) => self.fire(r, v),
        }
    }

    #[cold]
    #[inline(never)]
    fn derive(&mut self, c: NameId, ls: LevelsId) -> R<Hot> {
        if self.derived.derivations >= MAX_DERIVATIONS || self.nat_op(c).is_some() {
            // Natural number operations reduce natively on literals.
            return Ok(Hot::Never);
        }
        let Some(ConstantInfo::Defn(d)) = self.decl(c) else {
            return Ok(Hot::Never);
        };
        let mut arity = 0;
        let mut e = d.value;
        while let ExprView::Lam(_, _, b, _) = self.ex(e).view() {
            arity += 1;
            e = b;
        }
        if arity == 0 || arity > MAX_ARITY {
            return Ok(Hot::Never);
        }
        self.derived.derivations += 1;
        self.derived.hot.insert((c, ls), Hot::Deriving);
        let f = self.mk_const(c, ls);
        let fvar0 = self.lctx.len() as u32;
        let mut slots: Vec<Slot> = (0..arity)
            .map(|_| Slot {
                fvar: self.fresh_local(),
                split: None,
            })
            .collect();
        let (nodes, branches) = (self.derived.nodes.len(), self.derived.branches.len());
        // No other rule is derived during an exploration, so a failed one can drop its
        // nodes without dropping another rule's.
        self.derived.exploring = true;
        let r = self.probe_any(BUDGET, |k| k.explore(f, arity, &mut slots, 0, nodes));
        self.derived.exploring = false;
        let root = match r {
            Some(root) if !matches!(self.derived.nodes[root as usize], DNode::Leaf(None)) => root,
            _ => {
                self.derived.nodes.truncate(nodes);
                self.derived.branches.truncate(branches);
                return Ok(Hot::Never);
            }
        };
        self.derived.rules.push(Rule {
            arity: arity as u32,
            fvar0,
            root,
        });
        Ok(Hot::Rule(self.derived.rules.len() as u32 - 1))
    }

    /// A free variable for an exploration: never in scope elsewhere and never reused.
    fn fresh_local(&mut self) -> V {
        let i = self.lctx.len() as u32;
        self.lctx.push(LocalDecl {
            ty: self.w.dummy,
            val: V::NONE,
        });
        self.in_scope.push(true);
        self.mk_fvar(i)
    }

    fn explore(
        &mut self,
        f: V,
        arity: usize,
        slots: &mut Vec<Slot>,
        depth: u32,
        base: usize,
    ) -> R<u32> {
        if self.derived.nodes.len() - base >= MAX_NODES {
            return crate::tc::decline("derived rule too large");
        }
        let mut args: smallvec::SmallVec<[V; 16]> = smallvec::SmallVec::new();
        for i in 0..arity {
            args.push(self.resolve(slots, i)?);
        }
        let app = self.apply(f, &args)?;
        let r = self.whnf(app)?;
        let split = if depth < MAX_SPLITS {
            self.blocker(r, slots)?
        } else {
            None
        };
        let leaf = DNode::Leaf((self.template_size(r) <= TEMPLATE_NODES).then_some(r));
        let Some((s, induct, ls)) = split else {
            return Ok(self.dnode(leaf));
        };
        let Some(ConstantInfo::Induct(ind)) = self.decl(induct) else {
            return Ok(self.dnode(leaf));
        };
        // The recursor's levels: the inductive's, after the motive's universe if it has one.
        let nl = ind.cval.level_params.len();
        let lvls = self.st.levels(ls).to_vec();
        let cls = match lvls.len() {
            n if n == nl => ls,
            n if n == nl + 1 => self.st.intern_levels(&lvls[1..]),
            _ => return Ok(self.dnode(leaf)),
        };
        if ind.ctors.len() > MAX_CTORS {
            return Ok(self.dnode(leaf));
        }
        let mut bs: smallvec::SmallVec<[Branch; 8]> = smallvec::SmallVec::new();
        for &ctor in &ind.ctors {
            let Some(ConstantInfo::Ctor(cv)) = self.decl(ctor) else {
                return Ok(self.dnode(leaf));
            };
            let n = (cv.num_params + cv.num_fields) as usize;
            let k = slots.len();
            let fvar0 = self.lctx.len() as u32;
            for _ in 0..n {
                let fvar = self.fresh_local();
                slots.push(Slot { fvar, split: None });
            }
            let head = self.mk_const(ctor, cls);
            slots[s].split = Some((head, k, n));
            let node = self.explore(f, arity, slots, depth + 1, base);
            slots[s].split = None;
            slots.truncate(k);
            bs.push(Branch {
                ctor,
                levels: cls,
                nargs: n as u32,
                fvar0,
                node: node?,
            });
        }
        let start = self.derived.branches.len() as u32;
        let len = bs.len() as u32;
        self.derived.branches.extend(bs);
        Ok(self.dnode(DNode::Split {
            slot: s as u32,
            start,
            len,
        }))
    }

    fn dnode(&mut self, n: DNode) -> u32 {
        self.derived.nodes.push(n);
        self.derived.nodes.len() as u32 - 1
    }

    /// The value of slot `i`: its variable, or the constructor application it was split into.
    fn resolve(&mut self, slots: &[Slot], i: usize) -> R<V> {
        let Some((head, k, n)) = slots[i].split else {
            return Ok(slots[i].fvar);
        };
        let mut vs: smallvec::SmallVec<[V; 8]> = smallvec::SmallVec::new();
        for j in k..k + n {
            vs.push(self.resolve(slots, j)?);
        }
        self.apply(head, &vs)
    }

    /// The unsplit slot whose variable is the major premise a recursor in `r` waits on,
    /// with the recursor's inductive type and levels.
    fn blocker(&mut self, mut r: V, slots: &[Slot]) -> R<Option<(usize, NameId, LevelsId)>> {
        for _ in 0..BLOCKER_DEPTH {
            let (h, _) = self.head(r);
            let hn = self.node(h);
            r = match hn.tag {
                Tag::Const => {
                    let Some(ConstantInfo::Rec(rec)) = self.decl(NameId(hn.a)) else {
                        return Ok(None);
                    };
                    let major_idx =
                        (rec.num_params + rec.num_motives + rec.num_minors + rec.num_indices)
                            as usize;
                    let args = self.args(r);
                    let Some(&m) = args.get(major_idx) else {
                        return Ok(None);
                    };
                    let Some(induct) = self.major_induct(rec) else {
                        return Ok(None);
                    };
                    let m = self.whnf(m)?;
                    let mn = self.node(m);
                    if mn.tag == Tag::FVar {
                        let s = slots.iter().position(|s| s.fvar == m && s.split.is_none());
                        return Ok(s.map(|s| (s, induct, LevelsId(hn.b))));
                    }
                    m
                }
                Tag::Proj => self.whnf(V(hn.c))?,
                _ => return Ok(None),
            };
        }
        Ok(None)
    }

    /// Open nodes a substitution into `v` visits, counted up to just above the cap.
    fn template_size(&self, v: V) -> usize {
        let mut n = 0;
        let mut stack = vec![v];
        while let Some(v) = stack.pop() {
            let x = self.node(v);
            if !x.open {
                continue;
            }
            n += 1;
            if n > TEMPLATE_NODES {
                break;
            }
            match x.tag {
                Tag::App => {
                    stack.push(V(x.a));
                    stack.push(V(x.b));
                }
                Tag::Proj => stack.push(V(x.c)),
                Tag::Lam | Tag::Pi | Tag::PiTyped => {
                    if x.tag != Tag::Lam {
                        stack.push(V(x.d));
                    }
                    let mut e = EnvId(x.b);
                    loop {
                        let en = self.envs[e.0 as usize];
                        if en.len == 0 {
                            break;
                        }
                        n += 1;
                        stack.push(en.head);
                        e = en.tail;
                    }
                }
                _ => {}
            }
        }
        n
    }

    /// Fires rule `rule` on `v` (an application of its constant).
    #[inline(never)]
    fn fire(&mut self, rule: u32, v: V) -> R<Option<V>> {
        let Rule { arity, fvar0, root } = self.derived.rules[rule as usize];
        if self.debug
            && let Some((c, _, _)) = self.const_head(v)
        {
            self.debug_fires += 1;
            *self.debug_fire_counts.entry(c).or_insert(0) += 1;
            if self.debug_fires.is_multiple_of(100_000) {
                let mut counts: Vec<(u64, NameId)> = self
                    .debug_fire_counts
                    .iter()
                    .map(|(&n, &k)| (k, n))
                    .collect();
                counts.sort_unstable_by(|a, b| b.cmp(a));
                eprintln!(
                    "fire #{} ({} values): {}",
                    self.debug_fires,
                    self.vals.len(),
                    self.pp(v, 5)
                );
                for (k, n) in counts.iter().take(8) {
                    eprintln!("  {k:>9}  {}", self.name_str(*n));
                }
            }
        }
        let args = self.args(v);
        if args.len() < arity as usize {
            return Ok(None);
        }
        let mut bind: smallvec::SmallVec<[(u32, V); 24]> =
            (0..arity).map(|i| (fvar0 + i, args[i as usize])).collect();
        let mut node = root;
        loop {
            match self.derived.nodes[node as usize] {
                DNode::Leaf(None) => return Ok(None),
                DNode::Leaf(Some(t)) => {
                    let mut memo = std::mem::take(&mut self.derived.scratch);
                    memo.clear();
                    let r = self.subst(t, &bind, &mut memo);
                    self.derived.scratch = memo;
                    let r = self.apply(r?, &args[arity as usize..])?;
                    // A rule that does not reduce the call is no use (and would loop).
                    return Ok((r != v).then_some(r));
                }
                DNode::Split { slot, start, len } => {
                    let x = self.whnf(bind[slot as usize].1)?;
                    let Some(b) = self.guard_match(x, start, len, &mut bind)? else {
                        return Ok(None);
                    };
                    node = b;
                }
            }
        }
    }

    /// The branch of `branches[start..start + len]` whose constructor `x` is, binding its
    /// arguments.
    fn guard_match(
        &mut self,
        x: V,
        start: u32,
        len: u32,
        bind: &mut smallvec::SmallVec<[(u32, V); 24]>,
    ) -> R<Option<u32>> {
        let x = match self.tag(x) {
            Tag::Nat | Tag::NatBig => self.nat_to_ctor(x)?,
            _ => x,
        };
        let Some((c, ls, k)) = self.const_head(x) else {
            return Ok(None);
        };
        let range = start as usize..(start + len) as usize;
        let Some(&b) = self.derived.branches[range].iter().find(|b| b.ctor == c) else {
            return Ok(None);
        };
        if b.levels != ls || k != b.nargs {
            return Ok(None);
        }
        let xs = self.args(x);
        bind.extend(xs.iter().enumerate().map(|(j, &a)| (b.fvar0 + j as u32, a)));
        Ok(Some(b.node))
    }

    /// `v` with the free variables of `bind` replaced by their values.
    fn subst(&mut self, v: V, bind: &[(u32, V)], memo: &mut rustc_hash::FxHashMap<u32, V>) -> R<V> {
        let n = self.node(v);
        if !n.open {
            return Ok(v);
        }
        if let Some(&r) = memo.get(&v.0) {
            return Ok(r);
        }
        let r = match n.tag {
            Tag::FVar => bind.iter().find(|&&(i, _)| i == n.a).map_or(v, |&(_, x)| x),
            Tag::App => {
                let f = self.subst(V(n.a), bind, memo)?;
                let a = self.subst(V(n.b), bind, memo)?;
                self.apply(f, &[a])?
            }
            Tag::Lam | Tag::Pi | Tag::PiTyped => {
                let env = self.subst_env(EnvId(n.b), bind, memo)?;
                let d = if n.tag == Tag::Lam {
                    V(n.d)
                } else {
                    self.subst(V(n.d), bind, memo)?
                };
                let open = self.env_open(env) || (n.tag != Tag::Lam && self.open(d));
                self.intern(Node::new(n.tag, open, n.a, env.0, n.c, d.0))
            }
            Tag::Proj => {
                let x = self.subst(V(n.c), bind, memo)?;
                self.proj(NameId(n.a), n.b, x)
            }
            _ => v,
        };
        memo.insert(v.0, r);
        Ok(r)
    }

    fn subst_env(
        &mut self,
        env: EnvId,
        bind: &[(u32, V)],
        memo: &mut rustc_hash::FxHashMap<u32, V>,
    ) -> R<EnvId> {
        if !self.env_open(env) {
            return Ok(env);
        }
        let mut vals: smallvec::SmallVec<[V; 16]> = smallvec::SmallVec::new();
        let mut e = env;
        loop {
            let en = self.envs[e.0 as usize];
            if en.len == 0 {
                break;
            }
            vals.push(en.head);
            e = en.tail;
        }
        let mut out = EnvId::EMPTY;
        for &x in vals.iter().rev() {
            let y = self.subst(x, bind, memo)?;
            out = self.push(out, y);
        }
        Ok(out)
    }
}
