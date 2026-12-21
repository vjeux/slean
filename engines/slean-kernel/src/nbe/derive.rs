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
use crate::error::R;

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
    root: u32,
}

#[derive(Clone, Copy)]
pub(super) enum DNode {
    /// The reduct (a compiled template), or none when it is too large to instantiate.
    Leaf(Option<u32>),
    /// Split the value bound at `slot` by constructor: `branches[start..start + len]`.
    /// `may_be_prop` is true when the split inductive can live in `Prop`, so `fire` guards `whnf`
    /// with `!is_prop(type_of(val))` (Lean v4.37+ `src/kernel/inductive.h:109`, GitHub #25).
    Split {
        slot: u32,
        start: u32,
        len: u32,
        may_be_prop: bool,
    },
}

/// An operand of a compiled template: a value the instantiation leaves alone, a value
/// bound by the firing (by its index in the bindings), or the result of an earlier step.
#[derive(Clone, Copy)]
enum TRef {
    Val(V),
    Bind(u32),
    Op(u32),
}

/// A step of a compiled template; operands are `refs[start..start + n]`.
#[derive(Clone, Copy)]
enum TOp {
    /// `head args…` (beta-reducing when the head becomes a closure).
    App {
        head: TRef,
        args: u32,
        n: u32,
    },
    /// A closure over the term `e` with substitution `sub`, its environment's slots
    /// instantiated (`env`, `n`) or kept (`keep`), and its domain `dom`.
    Closure {
        tag: Tag,
        e: u32,
        sub: u32,
        keep: Option<EnvId>,
        env: u32,
        n: u32,
        dom: TRef,
    },
    Proj {
        s: NameId,
        i: u32,
        x: TRef,
    },
}

/// A leaf's reduct compiled to the steps that instantiate it: its open nodes in post
/// order, so an instantiation is one pass with no memo (shared nodes are one step).
#[derive(Clone, Copy)]
struct Template {
    start: u32,
    len: u32,
    root: TRef,
}

#[derive(Clone, Copy)]
pub(super) struct Branch {
    ctor: NameId,
    levels: LevelsId,
    /// The constructor's arguments (parameters and fields), bound after the bindings
    /// before the split.
    nargs: u32,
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
    /// Compiled templates and their steps and operands.
    templates: Vec<Template>,
    ops: Vec<TOp>,
    refs: Vec<TRef>,
}

impl Derived {
    pub(super) fn clear(&mut self) {
        self.hot.clear();
        self.rules.clear();
        self.nodes.clear();
        self.branches.clear();
        self.templates.clear();
        self.ops.clear();
        self.refs.clear();
        self.derivations = 0;
        self.exploring = false;
    }

    /// Gives back what a session grew these (cleared) past four times `n` entries each (spec
    /// 014 FR17).
    pub(super) fn give_back(&mut self, n: usize) {
        fn vec<T>(v: &mut Vec<T>, n: usize) {
            if v.capacity() > 4 * n {
                v.shrink_to(n);
            }
        }
        if self.hot.capacity() > 4 * n {
            self.hot.shrink_to(n);
        }
        vec(&mut self.rules, n);
        vec(&mut self.nodes, n);
        vec(&mut self.branches, n);
        vec(&mut self.templates, n);
        vec(&mut self.ops, n);
        vec(&mut self.refs, n);
    }
}

/// A free variable of an exploration, and the constructor application it was split into.
struct Slot {
    fvar: V,
    /// (constructor value, index of its first argument's slot, number of arguments)
    split: Option<(V, usize, usize)>,
}

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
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
        self.ensure_const(c)?;
        let Some(ConstantInfo::Defn(d)) = self.decl(c) else {
            return Ok(Hot::Never);
        };
        let mut arity = 0;
        let mut e = if L::LOADS {
            self.def_value(c, d.value)?
        } else {
            d.value
        };
        while let Shape::Lam(_, b) = self.ex(e).shape() {
            arity += 1;
            e = b;
        }
        if arity == 0 || arity > MAX_ARITY {
            return Ok(Hot::Never);
        }
        self.derived.derivations += 1;
        // A derived rule names values of this session: the open regions keep them (spec 014 FR30).
        self.region_keep();
        self.derived.hot.insert((c, ls), Hot::Deriving);
        let f = self.mk_const(c, ls);
        let mut slots: Vec<Slot> = (0..arity)
            .map(|_| Slot {
                fvar: self.fresh_local(),
                split: None,
            })
            .collect();
        let (nodes, branches) = (self.derived.nodes.len(), self.derived.branches.len());
        let (templates, ops, refs) = (
            self.derived.templates.len(),
            self.derived.ops.len(),
            self.derived.refs.len(),
        );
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
                self.derived.templates.truncate(templates);
                self.derived.ops.truncate(ops);
                self.derived.refs.truncate(refs);
                return Ok(Hot::Never);
            }
        };
        self.derived.rules.push(Rule {
            arity: arity as u32,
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
            name: NameId::ANONYMOUS,
            bi: BinderInfo::Default,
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
            return crate::error::decline("derived rule too large");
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
        let leaf = DNode::Leaf(if self.template_size(r) <= TEMPLATE_NODES {
            Some(self.compile(r, slots))
        } else {
            None
        });
        let Some((s, induct, ls)) = split else {
            return Ok(self.dnode(leaf));
        };
        self.ensure_const(induct)?;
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
        let may_be_prop = self.induct_may_be_prop(ind);
        if ind.ctors.len() > MAX_CTORS {
            return Ok(self.dnode(leaf));
        }
        let mut bs: smallvec::SmallVec<[Branch; 8]> = smallvec::SmallVec::new();
        for &ctor in &ind.ctors {
            self.ensure_const(ctor)?;
            let Some(ConstantInfo::Ctor(cv)) = self.decl(ctor) else {
                return Ok(self.dnode(leaf));
            };
            let n = (cv.num_params + cv.num_fields) as usize;
            let k = slots.len();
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
            may_be_prop,
        }))
    }

    fn dnode(&mut self, n: DNode) -> u32 {
        self.derived.nodes.push(n);
        self.derived.nodes.len() as u32 - 1
    }

    /// True unless `ind`'s type manifestly lands in `Type _` (`Sort (Succ _)`) — i.e., `ind`
    /// lives in `Prop` (`Sort 0`) or is sort-polymorphic (`Sort u` / `IMax` / `Max`), so `fire`
    /// must guard `whnf` with `!is_prop(type_of(val))` (Lean v4.37+ `src/kernel/inductive.h:109`).
    fn induct_may_be_prop(&self, ind: &InductiveVal) -> bool {
        let mut t = ind.cval.ty;
        loop {
            match self.ex(t).shape() {
                Shape::Pi(_, b) | Shape::MData(_, b) => t = b,
                Shape::Sort(l) => return !matches!(self.st.level_view(l), LevelView::Succ(_)),
                _ => return true,
            }
        }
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
                    self.ensure_const(NameId(hn.a))?;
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
                    let mt = self.type_of(m)?;
                    let m = if self.is_prop(mt)? { m } else { self.whnf(m)? };
                    let mn = self.node(m);
                    if mn.tag == Tag::FVar {
                        let s = slots.iter().position(|s| s.fvar == m && s.split.is_none());
                        return Ok(s.map(|s| (s, induct, LevelsId(hn.b))));
                    }
                    m
                }
                Tag::Proj => self.whnf(V::of_field(hn.c))?,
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
                    stack.push(V::of_field(x.a));
                    stack.extend_from_slice(self.spine_of(v));
                }
                Tag::Proj => stack.push(V::of_field(x.c)),
                Tag::Lam | Tag::Pi | Tag::PiTyped | Tag::Let => {
                    if x.tag != Tag::Lam && x.tag != Tag::Let {
                        stack.push(V::of_field(x.d));
                    }
                    let vals = self.env_values(EnvId::of_field(x.b));
                    n += vals.len();
                    stack.extend_from_slice(&vals);
                }
                _ => {}
            }
        }
        n
    }

    /// Fires rule `rule` on `v` (an application of its constant).
    #[inline(never)]
    fn fire(&mut self, rule: u32, v: V) -> R<Option<V>> {
        let Rule { arity, root } = self.derived.rules[rule as usize];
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
        let n = self.node(v);
        if n.tag != Tag::App || n.c < arity {
            return Ok(None);
        }
        // The firing's bindings, in slot order: the rule's arguments, then each split's
        // constructor arguments.
        let mut bind: smallvec::SmallVec<[V; 24]> =
            smallvec::SmallVec::from_slice(&self.spine[n.b as usize..(n.b + arity) as usize]);
        let mut node = root;
        loop {
            match self.derived.nodes[node as usize] {
                DNode::Leaf(None) => return Ok(None),
                DNode::Leaf(Some(t)) => {
                    let r = self.run_template(t, &bind)?;
                    let r = if n.c > arity {
                        let extra: smallvec::SmallVec<[V; 16]> = smallvec::SmallVec::from_slice(
                            &self.spine[(n.b + arity) as usize..(n.b + n.c) as usize],
                        );
                        self.apply(r, &extra)?
                    } else {
                        r
                    };
                    // A rule that does not reduce the call is no use (and would loop).
                    return Ok((r != v).then_some(r));
                }
                DNode::Split {
                    slot,
                    start,
                    len,
                    may_be_prop,
                } => {
                    let val = bind[slot as usize];
                    let x = if may_be_prop {
                        let vt = self.type_of(val)?;
                        if self.is_prop(vt)? {
                            val
                        } else {
                            self.whnf(val)?
                        }
                    } else {
                        self.whnf(val)?
                    };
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
        bind: &mut smallvec::SmallVec<[V; 24]>,
    ) -> R<Option<u32>> {
        // A small literal matches `Nat.zero` or `Nat.succ` without building `succ (n-1)`.
        if let Some(n) = self.nat_small(x) {
            let (c, pred) = if n == 0 {
                (self.names.nat_zero, None)
            } else {
                (self.names.nat_succ, Some(n - 1))
            };
            let range = start as usize..(start + len) as usize;
            let Some(&b) = self.derived.branches[range].iter().find(|b| b.ctor == c) else {
                return Ok(None);
            };
            if b.levels != LevelsId::EMPTY || b.nargs != u32::from(pred.is_some()) {
                return Ok(None);
            }
            if let Some(p) = pred {
                let p = self.mk_nat_small(p);
                bind.push(p);
            }
            return Ok(Some(b.node));
        }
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
        bind.extend_from_slice(self.spine_of(x));
        Ok(Some(b.node))
    }

    /// Compiles the reduct `t` of a leaf: its open nodes in post order (each once), so
    /// [`Vk::run_template`] instantiates it in one pass. A firing binds the leaf's free
    /// variables in the order of `slots` (the rule's arguments, then each split's
    /// constructor arguments), so a variable compiles to its index there.
    fn compile(&mut self, t: V, slots: &[Slot]) -> u32 {
        let start = self.derived.ops.len() as u32;
        let mut memo: rustc_hash::FxHashMap<u32, TRef> = rustc_hash::FxHashMap::default();
        for (i, s) in slots.iter().enumerate() {
            memo.insert(s.fvar.0, TRef::Bind(i as u32));
        }
        let root = self.compile_ref(t, &mut memo);
        self.derived.templates.push(Template {
            start,
            len: self.derived.ops.len() as u32 - start,
            root,
        });
        self.derived.templates.len() as u32 - 1
    }

    fn compile_ref(&mut self, v: V, memo: &mut rustc_hash::FxHashMap<u32, TRef>) -> TRef {
        let n = self.node(v);
        if !n.open {
            return TRef::Val(v);
        }
        if let Some(&r) = memo.get(&v.0) {
            return r;
        }
        let op = match n.tag {
            // A free variable the firing does not bind.
            Tag::FVar => {
                memo.insert(v.0, TRef::Val(v));
                return TRef::Val(v);
            }
            Tag::App => {
                let head = self.compile_ref(V::of_field(n.a), memo);
                let mut args: smallvec::SmallVec<[TRef; 16]> = smallvec::SmallVec::new();
                for i in 0..n.c {
                    let a = self.spine[(n.b + i) as usize];
                    args.push(self.compile_ref(a, memo));
                }
                let start = self.derived.refs.len() as u32;
                self.derived.refs.extend_from_slice(&args);
                TOp::App {
                    head,
                    args: start,
                    n: n.c,
                }
            }
            // spec 014 DEC-21: a lazy `let` is a closure over its environment, as a lambda is.
            Tag::Lam | Tag::Pi | Tag::PiTyped | Tag::Let => {
                let env = EnvId::of_field(n.b);
                let (keep, start, len) = if self.env_open(env) {
                    let vals = self.env_values(env);
                    let mut refs: smallvec::SmallVec<[TRef; 16]> = smallvec::SmallVec::new();
                    for &x in &vals {
                        refs.push(self.compile_ref(x, memo));
                    }
                    let start = self.derived.refs.len() as u32;
                    self.derived.refs.extend_from_slice(&refs);
                    (None, start, refs.len() as u32)
                } else {
                    (Some(env), 0, 0)
                };
                let dom = if matches!(n.tag, Tag::Lam | Tag::Let) {
                    TRef::Val(V::of_field(n.d))
                } else {
                    self.compile_ref(V::of_field(n.d), memo)
                };
                TOp::Closure {
                    tag: n.tag,
                    e: n.a,
                    sub: n.c,
                    keep,
                    env: start,
                    n: len,
                    dom,
                }
            }
            Tag::Proj => {
                let x = self.compile_ref(V::of_field(n.c), memo);
                TOp::Proj {
                    s: NameId(n.a),
                    i: n.b,
                    x,
                }
            }
            _ => {
                memo.insert(v.0, TRef::Val(v));
                return TRef::Val(v);
            }
        };
        self.derived.ops.push(op);
        let r = TRef::Op(self.derived.ops.len() as u32 - 1);
        memo.insert(v.0, r);
        r
    }

    /// The reduct of template `t` with the free variables of `bind` replaced by their
    /// values.
    fn run_template(&mut self, t: u32, bind: &[V]) -> R<V> {
        let Template { start, len, root } = self.derived.templates[t as usize];
        let mut res: smallvec::SmallVec<[V; 64]> = smallvec::SmallVec::new();
        let get = |r: TRef, res: &[V]| match r {
            TRef::Val(v) => v,
            TRef::Bind(i) => bind[i as usize],
            TRef::Op(k) => res[(k - start) as usize],
        };
        for k in start..start + len {
            let v = match self.derived.ops[k as usize] {
                TOp::App { head, args, n } => {
                    let f = get(head, &res);
                    let mut a: smallvec::SmallVec<[V; 16]> = smallvec::SmallVec::new();
                    for j in args..args + n {
                        a.push(get(self.derived.refs[j as usize], &res));
                    }
                    self.apply(f, &a)?
                }
                TOp::Closure {
                    tag,
                    e,
                    sub,
                    keep,
                    env,
                    n,
                    dom,
                } => {
                    let env = match keep {
                        Some(env) => env,
                        None => {
                            let mut vals: smallvec::SmallVec<[V; 16]> = smallvec::SmallVec::new();
                            for j in env..env + n {
                                vals.push(get(self.derived.refs[j as usize], &res));
                            }
                            self.mk_frame(&vals)
                        }
                    };
                    let d = get(dom, &res);
                    let open =
                        self.env_open(env) || (!matches!(tag, Tag::Lam | Tag::Let) && self.open(d));
                    self.intern(Node::new(tag, open, e, env.0, sub, d.0))
                }
                TOp::Proj { s, i, x } => {
                    let xv = get(x, &res);
                    self.proj(s, i, xv)
                }
            };
            res.push(v);
        }
        Ok(get(root, &res))
    }
}
