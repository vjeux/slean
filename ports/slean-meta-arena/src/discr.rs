//! Port of `src/Lean/Meta/DiscrTree/Main.lean`'s `getUnify` (Lean v4.36.0, Copyright Microsoft
//! Corporation, Apache 2.0) on slean-term's arena: the candidates a discrimination tree holds for
//! a term that may unify with them, its keys computed natively (`getUnifyKeyArgs`: `reduceDT`
//! at reducible transparency, numerals, metavariables as stars) and the trie walked in Lean's
//! order (a node's star child before the child of the term's key, the root map folded in its
//! order for a star query).
//!
//! The tree itself is Lean's (the instance extension's state): whoever decoded the question gives
//! its nodes through [`TrieSource`], lazily.

use crate::Checker;
use crate::{ArenaCtx, Transparency, decline};
use slean_kernel::R;
use slean_term::{BigUint, ExprId, ExprView, NameId, StrId, Terms as _, TermsMut as _};

/// A literal key (`Key.lit`): a natural number or a string.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum LitKey {
    /// `.natVal n`
    Nat(BigUint),
    /// `.strVal s` (the store's string)
    Str(StrId),
}

/// `DiscrTree.Key`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Key {
    /// `.const n arity`
    Const(NameId, u32),
    /// `.fvar fvarId arity`: the free variable as a term of the question.
    FVar(ExprId, u32),
    /// `.lit v`
    Lit(LitKey),
    /// `.star`
    Star,
    /// `.other`
    Other,
    /// `.arrow`
    Arrow,
    /// `.proj structName idx arity`
    Proj(NameId, u32, u32),
}

impl Key {
    /// `Key.arity`.
    pub fn arity(&self) -> usize {
        match self {
            Key::Const(_, a) | Key::FVar(_, a) => *a as usize,
            Key::Arrow => 1,
            Key::Proj(_, _, a) => 1 + *a as usize,
            _ => 0,
        }
    }
}

/// A node of the tree as [`TrieSource::view`] gives it.
#[derive(Clone)]
pub enum TrieView<N, V> {
    /// `.node vs children`: its values and its children in `Key.lt` order.
    Node(Vec<V>, Vec<(Key, N)>),
    /// `.chain key child`.
    Chain(Key, N),
    /// A key of a `.suffix keys i v`, the end of a path no other pattern shares, and the rest of it: a
    /// star there takes its argument without the argument's key (`matchesSuffix`).
    Suffix(Key, N),
}

/// The tree's nodes, decoded lazily from Lean's objects by whoever decoded the question (into
/// the checker's overlay).
pub trait TrieSource<C: ArenaCtx> {
    /// A node.
    type Node: Clone;
    /// A value (an instance entry).
    type Value: Clone;
    /// The root's child under `k` (`d.root.find? k`).
    fn root_find(&mut self, chk: &mut Checker<'_, C>, k: &Key) -> Option<Self::Node>;
    /// The root's children, in the root map's fold order (`d.root.foldl`).
    fn root_all(&mut self, chk: &mut Checker<'_, C>) -> Vec<(Key, Self::Node)>;
    /// The node `n`.
    fn view(
        &mut self,
        chk: &mut Checker<'_, C>,
        n: &Self::Node,
    ) -> std::rc::Rc<TrieView<Self::Node, Self::Value>>;

    /// The child of the node `n` (whose view is `view`) under the key `k` (`binSearch` of its
    /// children).
    fn find_child(
        &mut self,
        _chk: &mut Checker<'_, C>,
        _n: &Self::Node,
        view: &TrieView<Self::Node, Self::Value>,
        k: &Key,
    ) -> Option<Self::Node> {
        match view {
            TrieView::Node(_, cs) => cs.iter().find(|(ck, _)| ck == k).map(|(_, c)| c.clone()),
            TrieView::Chain(..) | TrieView::Suffix(..) => None,
        }
    }
}

/// Paths inserted over another tree (`insertCore`): the theorems `simp +contextual` adds for its
/// local hypotheses (`withNewLemmas`), each value a handle of the caller's.
#[derive(Clone, Debug, Default)]
pub struct Overlay {
    /// The root's children.
    root: Vec<(Key, usize)>,
    /// Each node's values and children.
    nodes: Vec<(Vec<u32>, Vec<(Key, usize)>)>,
}

impl Overlay {
    /// Whether it holds no path.
    pub fn is_empty(&self) -> bool {
        self.root.is_empty()
    }

    /// `insertCore keys v`: the path's nodes, made where missing, and `v` at its end
    /// (`insertVal`: not again when there).
    pub fn insert(&mut self, keys: &[Key], v: u32) {
        let Some((k0, rest)) = keys.split_first() else {
            return;
        };
        let mut n = match self.root.iter().find(|(k, _)| k == k0) {
            Some(&(_, n)) => n,
            None => {
                let n = self.new_node();
                self.root.push((k0.clone(), n));
                n
            }
        };
        for k in rest {
            n = match self.nodes[n].1.iter().find(|(ck, _)| ck == k) {
                Some(&(_, c)) => c,
                None => {
                    let c = self.new_node();
                    self.nodes[n].1.push((k.clone(), c));
                    c
                }
            };
        }
        if !self.nodes[n].0.contains(&v) {
            self.nodes[n].0.push(v);
        }
    }

    /// Whether one path alone goes through the node `n`: a `.suffix` in Lean's tree.
    fn is_suffix(&self, n: usize) -> bool {
        match &self.nodes[n] {
            (vs, cs) if cs.is_empty() => vs.len() == 1,
            (vs, cs) => vs.is_empty() && cs.len() == 1 && self.is_suffix(cs[0].1),
        }
    }

    fn new_node(&mut self) -> usize {
        self.nodes.push((Vec::new(), Vec::new()));
        self.nodes.len() - 1
    }
}

/// A value of a [`Merged`] tree: the base tree's, or an overlay handle.
#[derive(Clone, Debug)]
pub enum MergedValue<V> {
    /// The base tree's value.
    Base(V),
    /// The overlay's value.
    Overlay(u32),
}

/// The tree `base` with `overlay`'s paths inserted into it, as `insertCore` makes it: a node's
/// values are the base's then the overlay's (`insertVal` appends), its children the union by
/// key, a new star child first (`Key.lt` orders it first).
pub struct Merged<'a, S> {
    /// The tree.
    pub base: &'a mut S,
    /// The paths inserted.
    pub overlay: &'a Overlay,
}

impl<C: ArenaCtx, S: TrieSource<C>> TrieSource<C> for Merged<'_, S> {
    type Node = (Option<S::Node>, Option<usize>);
    type Value = MergedValue<S::Value>;

    fn root_find(&mut self, chk: &mut Checker<'_, C>, k: &Key) -> Option<Self::Node> {
        let b = self.base.root_find(chk, k);
        let o = self
            .overlay
            .root
            .iter()
            .find(|(ok, _)| ok == k)
            .map(|&(_, n)| n);
        (b.is_some() || o.is_some()).then_some((b, o))
    }

    /// The base's children in its fold order, then the overlay's new keys: the root map's fold
    /// order for those is not modeled (only `getUnify`'s star query reads it, which `simp`'s
    /// `getMatchWithExtra` never runs).
    fn root_all(&mut self, chk: &mut Checker<'_, C>) -> Vec<(Key, Self::Node)> {
        let mut out: Vec<(Key, Self::Node)> = Vec::new();
        for (k, n) in self.base.root_all(chk) {
            let o = self
                .overlay
                .root
                .iter()
                .find(|(ok, _)| *ok == k)
                .map(|&(_, x)| x);
            out.push((k, (Some(n), o)));
        }
        for (k, n) in &self.overlay.root {
            if !out.iter().any(|(ok, _)| ok == k) {
                out.push((k.clone(), (None, Some(*n))));
            }
        }
        out
    }

    fn view(
        &mut self,
        chk: &mut Checker<'_, C>,
        n: &Self::Node,
    ) -> std::rc::Rc<TrieView<Self::Node, Self::Value>> {
        let (bvals, bchildren) = match &n.0 {
            Some(b) => match (&*self.base.view(chk, b), n.1) {
                (TrieView::Node(vs, cs), _) => (vs.clone(), cs.clone()),
                (TrieView::Suffix(k, c), None) => {
                    let rest = (Some(c.clone()), None);
                    return std::rc::Rc::new(TrieView::Suffix(k.clone(), rest));
                }
                (TrieView::Chain(k, c) | TrieView::Suffix(k, c), _) => {
                    (Vec::new(), vec![(k.clone(), c.clone())])
                }
            },
            None => (Vec::new(), Vec::new()),
        };
        let (ovals, ochildren) = match n.1 {
            Some(o) => self.overlay.nodes[o].clone(),
            None => (Vec::new(), Vec::new()),
        };
        if let (None, Some(o), [(k, c)]) = (&n.0, n.1, &ochildren[..])
            && self.overlay.is_suffix(o)
        {
            return std::rc::Rc::new(TrieView::Suffix(k.clone(), (None, Some(*c))));
        }
        let mut vals: Vec<Self::Value> = bvals.into_iter().map(MergedValue::Base).collect();
        vals.extend(ovals.into_iter().map(MergedValue::Overlay));
        let mut children: Vec<(Key, Self::Node)> = bchildren
            .into_iter()
            .map(|(k, c)| {
                let o = ochildren.iter().find(|(ok, _)| *ok == k).map(|&(_, x)| x);
                (k, (Some(c), o))
            })
            .collect();
        for (k, o) in ochildren {
            if !children.iter().any(|(ck, _)| *ck == k) {
                if k == Key::Star {
                    children.insert(0, (k, (None, Some(o))));
                } else {
                    children.push((k, (None, Some(o))));
                }
            }
        }
        std::rc::Rc::new(TrieView::Node(vals, children))
    }
}

const N_NAT_SUCC: &str = "Nat.succ";
const N_NAT_ZERO: &str = "Nat.zero";
const N_OF_NAT_OF_NAT: &str = "OfNat.ofNat";

fn const_name<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> Option<NameId> {
    match chk.st.expr_view(e) {
        ExprView::Const(n, _) => Some(n),
        _ => None,
    }
}

fn is_name<C: ArenaCtx>(chk: &mut Checker<'_, C>, n: NameId, dotted: &'static str) -> bool {
    n == C::static_name(chk, dotted)
}

/// `e.getAppFn` and `e.getAppArgs`.
#[inline]
fn spine<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> (ExprId, crate::SpineArgs) {
    crate::app_spine_small(&chk.st, e)
}

/// `isNumeral e`.
fn is_numeral<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    if matches!(
        chk.st.expr_view(e),
        ExprView::NatSmall(_) | ExprView::NatBig(_)
    ) {
        return true;
    }
    let (f, args) = spine(chk, e);
    let Some(n) = const_name(chk, f) else {
        return false;
    };
    match args.len() {
        1 if is_name(chk, n, N_NAT_SUCC) => is_numeral(chk, args[0]),
        3 if is_name(chk, n, N_OF_NAT_OF_NAT) => is_numeral(chk, args[1]),
        0 => is_name(chk, n, N_NAT_ZERO),
        _ => false,
    }
}

/// `toNatLit? e`.
pub(crate) fn to_nat_lit<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<BigUint> {
    if !is_numeral(chk, e) {
        return None;
    }
    fn go<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<BigUint> {
        match chk.st.expr_view(e) {
            ExprView::NatSmall(v) => return Some(BigUint::from(v)),
            ExprView::NatBig(n) => return Some(chk.st.nat(n).clone()),
            _ => {}
        }
        let (f, args) = spine(chk, e);
        let n = const_name(chk, f)?;
        if args.len() == 1 && is_name(chk, n, N_NAT_SUCC) {
            Some(go(chk, args[0])? + 1u32)
        } else if args.len() == 3 && is_name(chk, n, N_OF_NAT_OF_NAT) {
            go(chk, args[1])
        } else if args.is_empty() && is_name(chk, n, N_NAT_ZERO) {
            Some(BigUint::from(0u32))
        } else {
            None
        }
    }
    go(chk, e)
}

/// `shouldAddAsStar fName e` (`isOffset`, Lean/Meta/DiscrTree/Main.lean) of `e`, an application of
/// the constant `c`: `Nat.add _ k`, `Add.add Nat _ _ k` or `HAdd.hAdd _ Nat _ _ k` with `isNumeral
/// k` (`Nat` after `whnf`), or `Nat.succ _`.
pub(crate) fn should_add_as_star<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    c: NameId,
    e: ExprId,
) -> R<bool> {
    let (_, args) = spine(chk, e);
    let is_nat = |chk: &mut Checker<'_, C>, t: ExprId| -> R<bool> {
        let w = chk.whnf(t)?;
        Ok(matches!(chk.st.expr_view(w), ExprView::Const(n, _) if is_name(chk, n, "Nat")))
    };
    Ok(if args.len() == 2 && is_name(chk, c, "Nat.add") {
        is_numeral(chk, args[1])
    } else if args.len() == 4 && is_name(chk, c, "Add.add") {
        is_nat(chk, args[0])? && is_numeral(chk, args[3])
    } else if args.len() == 6 && is_name(chk, c, "HAdd.hAdd") {
        is_nat(chk, args[1])? && is_numeral(chk, args[5])
    } else {
        args.len() == 1 && is_name(chk, c, N_NAT_SUCC)
    })
}

/// `isBadKey fn`.
fn is_bad_key<C: ArenaCtx>(chk: &Checker<'_, C>, f: ExprId) -> bool {
    !matches!(
        chk.st.expr_view(f),
        ExprView::NatSmall(_)
            | ExprView::NatBig(_)
            | ExprView::Str(_)
            | ExprView::Const(..)
            | ExprView::FVar(_)
            | ExprView::Proj(..)
            | ExprView::Pi(..)
    )
}

/// `e.etaExpandedStrict?` for a lambda: `fun xs => f xs` (each argument its own bound variable,
/// in order, none in `f`) is `f`.
fn eta_expanded_strict<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<ExprId> {
    let mut n = 0u32;
    let mut b = e;
    while let ExprView::Lam(_, _, body, _) = chk.st.expr_view(b) {
        n += 1;
        b = body;
    }
    if n == 0 {
        return None;
    }
    let (f, args) = spine(chk, b);
    if (args.len() as u32) < n {
        return None;
    }
    // The last `n` arguments are `#(n-1) .. #0`.
    let k = args.len() - n as usize;
    for (j, &a) in args[k..].iter().enumerate() {
        if !matches!(chk.st.expr_view(a), ExprView::BVar(i) if i == n - 1 - j as u32) {
            return None;
        }
    }
    let head = chk.st.mk_apps(f, &args[..k]);
    if chk.st.expr(head).loose_bvar_range() > 0 {
        return None;
    }
    Some(head)
}

/// `reduce e` (not at the root) and `reduceUntilBadKey e` (at the root): weak head normal form
/// with reducible unfolding and strict eta.
pub(crate) fn reduce_dt<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    mut e: ExprId,
    root: bool,
) -> R<ExprId> {
    loop {
        loop {
            e = chk.whnf_core(e, false, false)?;
            // `unfoldDefinition?`: the definition's value instantiated and beta reduced.
            match crate::defeq::unfold_definition(chk, e)? {
                Some(e2) if !root => e = e2,
                Some(e2) => {
                    let f = chk.st.app_head(e2);
                    if is_bad_key(chk, f) {
                        break;
                    }
                    e = e2;
                }
                None => break,
            }
        }
        if !matches!(chk.st.expr_view(e), ExprView::Lam(..)) {
            return Ok(e);
        }
        match eta_expanded_strict(chk, e) {
            Some(e2) => e = e2,
            None => return Ok(e),
        }
    }
}

/// `getKeyArgs e isMatch root`'s key (`getUnifyKeyArgs`: `isMatch := false`;
/// `getMatchKeyArgs`: `true`), and the reduced term whose arguments [`Todo::with_key_args`]
/// reads.
fn get_key<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    root: bool,
    is_match: bool,
) -> R<(Key, ExprId)> {
    let e = reduce_dt(chk, e, root)?;
    if !root && let Some(v) = to_nat_lit(chk, e) {
        return Ok((Key::Lit(LitKey::Nat(v)), e));
    }
    let (f, args) = spine(chk, e);
    let nargs = args.len() as u32;
    let k = match chk.st.expr_view(f) {
        ExprView::NatSmall(v) => Key::Lit(LitKey::Nat(BigUint::from(v))),
        ExprView::NatBig(n) => Key::Lit(LitKey::Nat(chk.st.nat(n).clone())),
        ExprView::Str(s) => Key::Lit(LitKey::Str(s)),
        ExprView::Const(c, _) => {
            if chk.ctx.config().is_def_eq_stuck_ex && chk.st.expr(e).has_expr_mvar() {
                // A reducible head, a matcher a discriminant of which holds a metavariable, or a
                // recursor: the resolution may succeed once they are assigned (`isDefEqStuck`).
                if C::is_reducible(chk, c) {
                    return crate::throw_stuck();
                }
                if C::is_matcher(chk, c) {
                    let Some((first, n)) = C::matcher_discrs(chk, c) else {
                        return decline("getUnify: a matcher's discriminants unknown");
                    };
                    let (first, n) = (first as usize, n as usize);
                    let stuck = args
                        .iter()
                        .skip(first)
                        .take(n)
                        .any(|&a| chk.st.expr(a).has_expr_mvar());
                    if stuck {
                        return crate::throw_stuck();
                    }
                } else if matches!(
                    chk.find_or_load_const(c).as_deref(),
                    Some(slean_term::decl::ConstantInfo::Rec(_))
                ) {
                    return crate::throw_stuck();
                }
            }
            Key::Const(c, nargs)
        }
        ExprView::FVar(_) => Key::FVar(f, nargs),
        ExprView::MVar(_) => {
            if is_match {
                Key::Other
            } else if chk.ctx.config().is_def_eq_stuck_ex {
                Key::Star
            } else {
                // `isReadOnlyOrSyntheticOpaque`: other.
                if crate::is_assignable(chk, f) {
                    Key::Star
                } else {
                    Key::Other
                }
            }
        }
        ExprView::Proj(s, i, _) => Key::Proj(s, i, nargs),
        ExprView::Pi(..) => Key::Arrow,
        _ => Key::Other,
    };
    Ok((k, e))
}

/// A traversal's work list: Lean's `todo` array as a persistent stack (its last element on top),
/// so a branch shares it.
#[derive(Clone, Default)]
struct Todo(Option<std::rc::Rc<(ExprId, Todo)>>);

impl Todo {
    fn push(self, a: ExprId) -> Todo {
        Todo(Some(std::rc::Rc::new((a, self))))
    }

    /// `todo ++ args` with the key's arguments of `e`, pushed as Lean's `getUnifyKeyArgs` lists
    /// them (the arguments reversed, a projection's structure first).
    fn with_key_args<C: ArenaCtx>(self, chk: &Checker<'_, C>, k: &Key, e: ExprId) -> Todo {
        let mut t = self;
        let rev_args = |mut e: ExprId, t: &mut Todo| {
            while let ExprView::App(f, a) = chk.st.expr_view(e) {
                *t = std::mem::take(t).push(a);
                e = f;
            }
        };
        match k {
            Key::Const(..) | Key::FVar(..) => rev_args(e, &mut t),
            Key::Proj(..) => {
                if let ExprView::Proj(_, _, s) = chk.st.expr_view(chk.st.app_head(e)) {
                    t = t.push(s);
                }
                rev_args(e, &mut t);
            }
            Key::Arrow => {
                if let ExprView::Pi(_, d, _, _) = chk.st.expr_view(e) {
                    t = t.push(d);
                }
            }
            _ => {}
        }
        t
    }

    fn pop(&self) -> Option<(ExprId, Todo)> {
        self.0.as_ref().map(|c| (c.0, c.1.clone()))
    }
}

/// `getUnify d e`: the values of the tree's paths that may unify with `e`, in Lean's order.
pub fn get_unify<C: ArenaCtx, S: TrieSource<C>>(
    chk: &mut Checker<'_, C>,
    d: &mut S,
    e: ExprId,
) -> R<Vec<S::Value>> {
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Reducible;
    C::with_config(chk, cfg, |chk| {
        let (k, e) = get_key(chk, e, true, false)?;
        let mut result = Vec::new();
        crate::trace(|| format!("getUnify root key {k:?}"));
        if k == Key::Star {
            for (k, c) in d.root_all(chk) {
                process(chk, d, k.arity(), Todo::default(), &c, &mut result)?;
            }
            return Ok(result);
        }
        if let Some(c) = d.root_find(chk, &Key::Star)
            && let TrieView::Node(vs, _) = &*d.view(chk, &c)
        {
            result.extend(vs.iter().cloned());
        }
        crate::trace(|| format!("  root child found: {}", d.root_find(chk, &k).is_some()));
        if let Some(c) = d.root_find(chk, &k) {
            let todo = Todo::default().with_key_args(chk, &k, e);
            process(chk, d, 0, todo, &c, &mut result)?;
        }
        Ok(result)
    })
}

/// `process skip todo c result` in `getUnify`.
fn process<C: ArenaCtx, S: TrieSource<C>>(
    chk: &mut Checker<'_, C>,
    d: &mut S,
    skip: usize,
    todo: Todo,
    c: &S::Node,
    result: &mut Vec<S::Value>,
) -> R<()> {
    let view = d.view(chk, c);
    if skip > 0 {
        return match &*view {
            TrieView::Chain(key, child) | TrieView::Suffix(key, child) => {
                process(chk, d, skip - 1 + key.arity(), todo, child, result)
            }
            TrieView::Node(_, children) => {
                for (k, child) in children {
                    process(chk, d, skip - 1 + k.arity(), todo.clone(), child, result)?;
                }
                Ok(())
            }
        };
    }
    crate::trace(|| {
        format!(
            "  process skip {skip} node {}",
            match &*view {
                TrieView::Chain(k, _) | TrieView::Suffix(k, _) => format!("chain {k:?}"),
                TrieView::Node(vs, cs) => format!(
                    "node {} values, keys {:?}",
                    vs.len(),
                    cs.iter().map(|(k, _)| k.clone()).collect::<Vec<_>>()
                ),
            }
        )
    });
    let Some((e, todo)) = todo.pop() else {
        if let TrieView::Node(vs, _) = &*view {
            result.extend(vs.iter().cloned());
        }
        return Ok(());
    };
    match &*view {
        TrieView::Chain(key, child) | TrieView::Suffix(key, child) => {
            // A star edge takes any argument, but Lean works out the argument's key all the same:
            // its reduction may take the generator's names (`reduceMatcher?`'s telescopes) and
            // throw `isDefEqStuck`.
            let (k, e) = get_key(chk, e, false, false)?;
            if k == Key::Star {
                process(chk, d, key.arity(), todo, child, result)
            } else if *key == Key::Star {
                process(chk, d, 0, todo, child, result)
            } else if *key == k {
                let todo = todo.with_key_args(chk, &k, e);
                process(chk, d, 0, todo, child, result)
            } else {
                Ok(())
            }
        }
        TrieView::Node(_, children) => {
            if children.is_empty() {
                return Ok(());
            }
            let (k, e) = get_key(chk, e, false, false)?;
            if k == Key::Star {
                for (ck, child) in children {
                    process(chk, d, ck.arity(), todo.clone(), child, result)?;
                }
                return Ok(());
            }
            // `visitStar`, then `visitNonStar`.
            if children[0].0 == Key::Star {
                process(chk, d, 0, todo.clone(), &children[0].1, result)?;
            }
            if let Some(child) = d.find_child(chk, c, &view, &k) {
                let todo = todo.with_key_args(chk, &k, e);
                process(chk, d, 0, todo, &child, result)?;
            }
            Ok(())
        }
    }
}

/// `getMatch d e`: the values of the tree's paths that match `e` (whose metavariables are not
/// stars: `getMatchKeyArgs`), in Lean's order: the root's star values first.
pub fn get_match<C: ArenaCtx, S: TrieSource<C>>(
    chk: &mut Checker<'_, C>,
    d: &mut S,
    e: ExprId,
) -> R<Vec<S::Value>> {
    Ok(get_match_core(chk, d, e)?.1)
}

/// `getMatchCore d e`: `e`'s root key and [`get_match`]'s values.
fn get_match_core<C: ArenaCtx, S: TrieSource<C>>(
    chk: &mut Checker<'_, C>,
    d: &mut S,
    e: ExprId,
) -> R<(Key, Vec<S::Value>)> {
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Reducible;
    C::with_config(chk, cfg, |chk| {
        let mut result = Vec::new();
        // `getStarResult d`
        if let Some(c) = d.root_find(chk, &Key::Star)
            && let TrieView::Node(vs, _) = &*d.view(chk, &c)
        {
            result.extend(vs.iter().cloned());
        }
        let (k, e) = get_key(chk, e, true, true)?;
        if k == Key::Star {
            return Ok((k, result));
        }
        if let Some(c) = d.root_find(chk, &k) {
            let todo = Todo::default().with_key_args(chk, &k, e);
            match_loop(chk, d, todo, &c, &mut result)?;
        }
        Ok((k, result))
    })
}

/// `getMatchLiberal d e` (simp's `index := false`): the root's star values, then every value
/// under `e`'s root key (`getMatchKeyRootFor`, `getAllValuesForKey`), and the number of `e`'s
/// arguments after `reduceDT`.
pub fn get_match_liberal<C: ArenaCtx, S: TrieSource<C>>(
    chk: &mut Checker<'_, C>,
    d: &mut S,
    e: ExprId,
) -> R<(Vec<S::Value>, u32)> {
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Reducible;
    C::with_config(chk, cfg, |chk| {
        let mut result = Vec::new();
        // `getStarResult d`
        if let Some(c) = d.root_find(chk, &Key::Star)
            && let TrieView::Node(vs, _) = &*d.view(chk, &c)
        {
            result.extend(vs.iter().cloned());
        }
        // `getMatchKeyRootFor e`
        let e = reduce_dt(chk, e, true)?;
        let (f, args) = spine(chk, e);
        let n = args.len() as u32;
        let k = match chk.st.expr_view(f) {
            ExprView::NatSmall(v) => Key::Lit(LitKey::Nat(BigUint::from(v))),
            ExprView::NatBig(m) => Key::Lit(LitKey::Nat(chk.st.nat(m).clone())),
            ExprView::Str(s) => Key::Lit(LitKey::Str(s)),
            ExprView::FVar(_) => Key::FVar(f, n),
            ExprView::Proj(s, i, _) => Key::Proj(s, i, n),
            ExprView::Pi(..) => Key::Arrow,
            ExprView::Const(c, _) => Key::Const(c, n),
            _ => Key::Other,
        };
        if let Some(c) = d.root_find(chk, &k) {
            all_values(chk, d, &c, &mut result);
        }
        Ok((result, n))
    })
}

/// `getAllValuesForKey`'s `go`: the values of `c` and of its children, depth first.
fn all_values<C: ArenaCtx, S: TrieSource<C>>(
    chk: &mut Checker<'_, C>,
    d: &mut S,
    c: &S::Node,
    result: &mut Vec<S::Value>,
) {
    match &*d.view(chk, c) {
        TrieView::Chain(_, child) | TrieView::Suffix(_, child) => all_values(chk, d, child, result),
        TrieView::Node(vs, cs) => {
            result.extend(vs.iter().cloned());
            for (_, child) in cs {
                all_values(chk, d, child, result);
            }
        }
    }
}

/// `getMatchWithExtra d e`: [`get_match`]'s values for `e` (no extra argument), then for each
/// prefix of its application (`e.appFn!` with one extra argument, ...) when the root may hold
/// one (`mayMatchPrefix`).
pub fn get_match_with_extra<C: ArenaCtx, S: TrieSource<C>>(
    chk: &mut Checker<'_, C>,
    d: &mut S,
    e: ExprId,
) -> R<Vec<(S::Value, u32)>> {
    let (k, result) = get_match_core(chk, d, e)?;
    let mut out: Vec<(S::Value, u32)> = result.into_iter().map(|v| (v, 0)).collect();
    let ExprView::App(mut f, _) = chk.st.expr_view(e) else {
        return Ok(out);
    };
    // `mayMatchPrefix k`
    let mut k = k;
    let may = loop {
        let next = match k {
            Key::Const(c, n) if n > 0 => Key::Const(c, n - 1),
            Key::FVar(x, n) if n > 0 => Key::FVar(x, n - 1),
            Key::Proj(s, i, n) if n > 0 => Key::Proj(s, i, n - 1),
            _ => break false,
        };
        if d.root_find(chk, &next).is_some() {
            break true;
        }
        k = next;
    };
    if !may {
        return Ok(out);
    }
    let mut n = 1;
    loop {
        let (_, r) = get_match_core(chk, d, f)?;
        out.extend(r.into_iter().map(|v| (v, n)));
        match chk.st.expr_view(f) {
            ExprView::App(g, _) => {
                f = g;
                n += 1;
            }
            _ => return Ok(out),
        }
    }
}

/// `getMatchLoop todo c result`
fn match_loop<C: ArenaCtx, S: TrieSource<C>>(
    chk: &mut Checker<'_, C>,
    d: &mut S,
    todo: Todo,
    c: &S::Node,
    result: &mut Vec<S::Value>,
) -> R<()> {
    let view = d.view(chk, c);
    match &*view {
        TrieView::Node(vs, children) => {
            let Some((e, todo)) = todo.pop() else {
                result.extend(vs.iter().cloned());
                return Ok(());
            };
            if children.is_empty() {
                return Ok(());
            }
            let (k, e) = get_key(chk, e, false, true)?;
            // `visitStar`, then `visitNonStar` (not for a star key).
            if children[0].0 == Key::Star {
                match_loop(chk, d, todo.clone(), &children[0].1, result)?;
            }
            if k == Key::Star {
                return Ok(());
            }
            if let Some(child) = d.find_child(chk, c, &view, &k) {
                let todo = todo.with_key_args(chk, &k, e);
                match_loop(chk, d, todo, &child, result)?;
            }
            Ok(())
        }
        TrieView::Chain(key, child) | TrieView::Suffix(key, child) => {
            let Some((e, todo)) = todo.pop() else {
                return Ok(());
            };
            // In a chain Lean works out the key all the same: `diagnostics` counts its unfoldings, and it
            // may save the value of a metavariable, instantiated.
            let worked_out = matches!(&*view, TrieView::Chain(..))
                && (chk.counts.is_some() || chk.st.expr(e).has_mvar());
            if *key == Key::Star && !worked_out {
                return match_loop(chk, d, todo, child, result);
            }
            let (k, e) = get_key(chk, e, false, true)?;
            if *key == Key::Star {
                return match_loop(chk, d, todo, child, result);
            }
            if k == *key {
                let todo = todo.with_key_args(chk, &k, e);
                match_loop(chk, d, todo, child, result)?;
            }
            Ok(())
        }
    }
}
