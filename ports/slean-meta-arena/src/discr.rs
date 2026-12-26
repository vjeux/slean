//! How a term becomes the keys of a discrimination tree (Lean v4.36.0's `src/Lean/Meta/DiscrTree/Main.lean`,
//! Copyright Microsoft Corporation, and the copy of it in `src/Lean/Meta/LazyDiscrTree.lean`, Copyright Lean FRO,
//! Apache 2.0), for both forms of a term (spec 027 FR66). The trees are Lean's objects, for the engine too:
//! slean-lean's `meta::discr_tree` has them.

use crate::form::{MetaForm, Param};
use crate::typing::{is_proof, is_type};
use crate::{Throw, Transparency};
use slean_base::name;
use slean_term::form::{Form, View};
use slean_term::{BinderInfo, FVarId, NameId, NatValue, StrId};

/// `DiscrTree.Key`: `N` its names, `X` a free variable, `J` an index, `I` a natural number, `S` a string.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Key<N, X, J, I, S> {
    /// `.const n arity`
    Const(N, usize),
    /// `.fvar x arity`
    FVar(X, usize),
    /// `.lit (.natVal n)`: this number, or 0, and so many more.
    Nat(Option<I>, u64),
    /// `.lit (.strVal s)`
    Str(S),
    /// `.star`
    Star,
    /// `.other`
    Other,
    /// `.arrow`
    Arrow,
    /// `.proj structName i arity`
    Proj(N, J, usize),
}

/// The keys of `F`'s terms.
pub type KeyOf<F> = Key<
    <F as Form>::Name,
    <F as Form>::FVar,
    <F as Form>::Index,
    <F as Form>::Nat,
    <F as Form>::Str,
>;

/// The keys of the engine's terms.
pub type ArenaKey = Key<NameId, FVarId, u32, NatValue, StrId>;

/// What is still to be turned into keys.
#[derive(Clone, Copy)]
pub enum Todo<E> {
    /// This term.
    Term(E),
    /// An instance, `mkNoindexAnnotation` of it: its key is a star.
    NoIndex(E),
    /// Any term (`tmpStar`).
    Star,
}

/// Whose rules the keys of a pattern follow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rules {
    /// `DiscrTree.pushArgs`
    Tree,
    /// `DiscrTree.pushArgs` with `noIndexAtArgs`: every argument of the pattern's functions is taken for a star.
    NoIndexAtArgs,
    /// `LazyDiscrTree.pushArgs`: a pattern's variables are free ones.
    Lazy,
}

/// The number that a numeral is (`isNumeral`, `toNatLit?`): a literal, `Nat.zero`, `Nat.succ n` or `OfNat.ofNat _ n _`.
pub fn to_nat_lit<F: Form>(m: &mut F, mut e: F::Expr) -> Option<KeyOf<F>> {
    let mut more = 0;
    loop {
        if let View::Nat(n) = m.view(e) {
            return Some(Key::Nat(Some(n), more));
        }
        let (f, n) = m.head(e);
        let View::Const(c, _) = m.view(f) else {
            return None;
        };
        match (n, m.app(e)) {
            (0, _) if c == m.known(name!("Nat.zero")) => return Some(Key::Nat(None, more)),
            (1, Some((_, a))) if c == m.known(name!("Nat.succ")) => (e, more) = (a, more + 1),
            (3, Some((f, _))) if c == m.known(name!("OfNat.ofNat")) => e = m.app(f)?.1,
            _ => return None,
        }
    }
}

/// `isOffset c e` (`shouldAddAsStar`), `e` the constant `c` with `args`: `Nat.succ _`, or a sum of natural numbers whose
/// last one is a numeral.
fn is_offset<M: MetaForm>(m: &mut M, c: M::Name, args: &[M::Expr]) -> Result<bool, M::Error> {
    let ty = match args.len() {
        1 => return Ok(c == m.known(name!("Nat.succ"))),
        2 if c == m.known(name!("Nat.add")) => None,
        4 if c == m.known(name!("Add.add")) => Some(args[0]),
        6 if c == m.known(name!("HAdd.hAdd")) => Some(args[1]),
        _ => return Ok(false),
    };
    if let Some(ty) = ty {
        let ty = m.whnf(ty)?;
        if !matches!(m.view(ty), View::Const(n, _) if n == m.known(name!("Nat"))) {
            return Ok(false);
        }
    }
    Ok(to_nat_lit(m, args[args.len() - 1]).is_some())
}

/// `isBadKey f`: a term with the head `f` would get the key `.other` or `.star`.
fn is_bad_key<M: MetaForm>(m: &M, f: M::Expr) -> bool {
    !matches!(
        m.view(f),
        View::Nat(_)
            | View::Str(_)
            | View::Const(..)
            | View::FVar(_)
            | View::Proj(..)
            | View::Pi(..)
    )
}

/// `e.etaExpandedStrict?`: `f` where `e` is `fun x₁ … xₙ => f x₁ … xₙ` with at least one `x`.
fn eta_expanded_strict<M: MetaForm>(m: &mut M, mut e: M::Expr) -> Option<M::Expr> {
    let mut n = 0;
    while let View::Lam(_, _, b, _) = m.view(e) {
        (e, n) = (b, n + 1);
    }
    if n == 0 {
        return None;
    }
    for i in 0..n {
        match m.view(e) {
            View::App(f, a) if matches!(m.view(a), View::BVar(j) if j == m.mk_index(i)) => e = f,
            _ => return None,
        }
    }
    (!m.has_loose_bvars(e)).then_some(e)
}

/// `reduceDT e root`: `reduceUntilBadKey e` at the root, else `reduce e`.
pub fn reduce_dt<M: MetaForm>(m: &mut M, mut e: M::Expr, root: bool) -> Result<M::Expr, M::Error> {
    loop {
        e = m.whnf_core(e)?;
        if let Some(next) = m.unfold_definition(e)?
            && !(root && is_bad_key(m, m.head(next).0))
        {
            e = next;
            continue;
        }
        match eta_expanded_strict(m, e) {
            Some(f) => e = f,
            None => return Ok(e),
        }
    }
}

/// `ignoreArg a i infos`, `param` the `i`th of `infos`: an instance, a proof, or an implicit argument that isn't a type.
fn ignore_arg<M: MetaForm>(m: &mut M, a: M::Expr, param: Option<&Param>) -> Result<bool, M::Error> {
    match param {
        Some(p) if p.is_instance => Ok(true),
        Some(p) if matches!(p.info, BinderInfo::Implicit | BinderInfo::StrictImplicit) => {
            Ok(!is_type(m, a)?)
        }
        _ => is_proof(m, a),
    }
}

/// `pushArgs root todo e`: the key of the pattern `e`, what is of it put on `todo`, and the reduced term. (Of an arrow it is
/// the caller who puts it there: the two kinds of trees take other parts of one.)
pub fn pattern_key<M: MetaForm>(
    m: &mut M,
    root: bool,
    e: M::Expr,
    rules: Rules,
    todo: &mut Vec<Todo<M::Expr>>,
) -> Result<(KeyOf<M>, M::Expr), M::Error> {
    if let View::MData(d, _) = m.view(e)
        && m.is_annotation(d, name!("noindex"))
    {
        return Ok((Key::Star, e));
    }
    let e = reduce_dt(m, e, root)?;
    let (f, args) = m.spine(e);
    let n = args.len();
    let key = match m.view(f) {
        View::Const(c, _) => {
            if !root {
                if let Some(k) = to_nat_lit(m, e) {
                    return Ok((k, e));
                }
                if is_offset(m, c, &args)? {
                    return Ok((Key::Star, e));
                }
            }
            Key::Const(c, n)
        }
        View::Proj(s, i, a) => {
            // (an instance, where `s` is a class)
            let instance = m.is_class(s);
            todo.push(if instance {
                Todo::NoIndex(a)
            } else {
                Todo::Term(a)
            });
            Key::Proj(s, i, n)
        }
        View::FVar(_) if rules == Rules::Lazy => return Ok((Key::Star, e)),
        View::FVar(x) => Key::FVar(x, n),
        View::MVar(v) => {
            let key = if v == m.known(name!("_discr_tree_tmp")) {
                Key::Star
            } else if rules == Rules::Lazy {
                // `failure`
                return Err(m.throw(Throw::Text("failed")));
            } else if m.is_read_only_or_synthetic_opaque(f)? {
                Key::Other
            } else {
                Key::Star
            };
            return Ok((key, e));
        }
        _ => return Ok((plain_key(m, f, n), e)),
    };
    // (Lean asks for the parameters whether it reads them or not.)
    let params = m.params(f, Some(n))?;
    for (i, &a) in args.iter().enumerate().rev() {
        let any = rules == Rules::NoIndexAtArgs || ignore_arg(m, a, params.get(i))?;
        todo.push(if any { Todo::Star } else { Todo::Term(a) });
    }
    Ok((key, e))
}

/// `mkPath e noIndexAtArgs`
pub fn mk_path<M: MetaForm>(
    m: &mut M,
    e: M::Expr,
    no_index_at_args: bool,
) -> Result<Vec<KeyOf<M>>, M::Error> {
    let rules = if no_index_at_args {
        Rules::NoIndexAtArgs
    } else {
        Rules::Tree
    };
    m.with_transparency(Transparency::Reducible, |m| {
        let (mut todo, mut keys) = (vec![Todo::Term(e)], Vec::new());
        while let Some(next) = todo.pop() {
            let Todo::Term(e) = next else {
                keys.push(Key::Star);
                continue;
            };
            let (key, e) = pattern_key(m, keys.is_empty(), e, rules, &mut todo)?;
            if let Key::Arrow = key {
                key_args(m, &key, e, |d| todo.push(Todo::Term(d)));
            }
            keys.push(key);
        }
        Ok(keys)
    })
}

/// `getKeyArgs e isMatch root` of a term that's looked up: its key, and the reduced term, of which [`key_args`] are the
/// arguments. A metavariable is `.other` with `is_match` (`getMatchKeyArgs`); without (`getUnifyKeyArgs`), one that can be
/// assigned is a star.
pub fn lookup_key<M: MetaForm>(
    m: &mut M,
    e: M::Expr,
    root: bool,
    is_match: bool,
) -> Result<(KeyOf<M>, M::Expr), M::Error> {
    let e = reduce_dt(m, e, root)?;
    if !root && let Some(k) = to_nat_lit(m, e) {
        return Ok((k, e));
    }
    let (f, n) = m.head(e);
    let key = match m.view(f) {
        View::Const(c, _) => {
            // `isDefEqStuckEx`: a reducible head, a matcher with a metavariable in a discriminant or a recursor may reduce
            // once the metavariables of `e` have values.
            if m.is_def_eq_stuck_ex() && m.has_expr_mvar(e) {
                let stuck = if m.is_reducible(c) {
                    true
                } else if let Some(d) = m.matcher_discrs(c, n) {
                    m.spine(e).1[d].iter().any(|&a| m.has_expr_mvar(a))
                } else {
                    m.is_rec(c)
                };
                if stuck {
                    return Err(m.throw_stuck());
                }
            }
            Key::Const(c, n)
        }
        View::MVar(_) if is_match => Key::Other,
        // (Read-only ones are like the others then: `isDefEq` throws when it is to assign one, and who asked can ask again.)
        View::MVar(_) if m.is_def_eq_stuck_ex() => Key::Star,
        View::MVar(_) if m.is_read_only_or_synthetic_opaque(f)? => Key::Other,
        View::MVar(_) => Key::Star,
        _ => plain_key(m, f, n),
    };
    Ok((key, e))
}

/// `getMatchKeyRootFor e`: `e`'s key at the root, and its number of arguments once reduced.
pub fn root_key<M: MetaForm>(m: &mut M, e: M::Expr) -> Result<(KeyOf<M>, usize), M::Error> {
    let e = reduce_dt(m, e, true)?;
    let (f, n) = m.head(e);
    Ok((plain_key(m, f, n), n))
}

/// The key of a term with the head `f` and `n` arguments, which the head alone decides.
fn plain_key<M: MetaForm>(m: &M, f: M::Expr, n: usize) -> KeyOf<M> {
    match m.view(f) {
        View::Nat(n) => Key::Nat(Some(n), 0),
        View::Str(s) => Key::Str(s),
        View::Const(c, _) => Key::Const(c, n),
        View::FVar(x) => Key::FVar(x, n),
        View::Proj(s, i, _) => Key::Proj(s, i, n),
        View::Pi(..) => Key::Arrow,
        _ => Key::Other,
    }
}

/// What `getKeyArgs` returns with the key `k` of the reduced term `e`, in that order: the arguments from the last to the
/// first, before them the structure of a projection; of an arrow, what it is from.
pub fn key_args<M: MetaForm>(m: &M, k: &KeyOf<M>, mut e: M::Expr, mut f: impl FnMut(M::Expr)) {
    match (k, m.view(m.head(e).0)) {
        (Key::Arrow, View::Pi(_, d, ..)) => return f(d),
        (Key::Proj(..), View::Proj(_, _, s)) => f(s),
        (Key::Const(..) | Key::FVar(..), _) => {}
        _ => return,
    }
    while let Some((g, a)) = m.app(e) {
        f(a);
        e = g;
    }
}
