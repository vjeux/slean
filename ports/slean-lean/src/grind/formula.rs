//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/Formula.lean`
//! (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): common consequences of `And`/`Or`
//! formulas. A solver supplies a summary for each atom and a rule for combining summaries at each
//! connective; the folds follow the binary structure of the formula, treating every proposition
//! other than `And` and `Or` as an atom, and structurally equal subformulas share a summary
//! (`foldCachedM`, `foldRelevantM`, `Summary.find?`). `prove` builds the proof of a consequence
//! from the subformulas that imply it.
//!
//! The folds are generic over the caller's context `C` (Lean's monad `m`): every callback gets it
//! mutably.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::grind::handles::Res;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::Obj;
use lean_types::Option as LOption;

crate::name! {
    AND = "And",
    OR = "Or",
    AND_IMP_OF_LEFT = "Lean.Grind.and_imp_of_left",
    AND_IMP_OF_RIGHT = "Lean.Grind.and_imp_of_right",
    OR_IMP_OF_IMP = "Lean.Grind.or_imp_of_imp",
}

/// `ExprStructMap σ`: a map keyed by structural equality (`ExprStructEq`: the same pointer or
/// `==`), hashed by `Expr.hash`.
pub(crate) struct ExprStructMap<V> {
    buckets: std::collections::HashMap<u64, Vec<(Expr, V)>>,
}

impl<V> Default for ExprStructMap<V> {
    fn default() -> Self {
        ExprStructMap {
            buckets: std::collections::HashMap::new(),
        }
    }
}

/// `ExprStructEq`'s equality: the same pointer or `==`.
pub(crate) fn struct_eq(a: &Expr, b: &Expr) -> bool {
    a.ptr_eq(b) || lean_glue::instances::lean_expr_eqv(a.obj(), b.obj())
}

impl<V> ExprStructMap<V> {
    /// `m[e]?`.
    pub(crate) fn get(&self, e: &Expr) -> Option<&V> {
        self.buckets
            .get(&crate::data::vocab::expr::hash(e))?
            .iter()
            .find(|(k, _)| struct_eq(k, e))
            .map(|(_, v)| v)
    }

    /// `m.insert e v`.
    pub(crate) fn insert(&mut self, e: Expr, v: V) {
        let bucket = self
            .buckets
            .entry(crate::data::vocab::expr::hash(&e))
            .or_default();
        match bucket.iter_mut().find(|(k, _)| struct_eq(k, &e)) {
            Some(slot) => slot.1 = v,
            None => bucket.push((e, v)),
        }
    }

    /// The entries, in no particular order.
    pub(crate) fn iter(&self) -> impl Iterator<Item = (&Expr, &V)> {
        self.buckets
            .values()
            .flat_map(|b| b.iter().map(|(k, v)| (k, v)))
    }
}

/// `match_expr (meta := false) e with | And a b`.
pub(crate) fn and_args(e: &Expr) -> Option<(Expr, Expr)> {
    let (head, args) = spine(e);
    app_of(&head, &args, AND.get(), 2).map(|ab| (ab[0].clone(), ab[1].clone()))
}

/// `match_expr (meta := false) e with | Or a b`.
pub(crate) fn or_args(e: &Expr) -> Option<(Expr, Expr)> {
    let (head, args) = spine(e);
    app_of(&head, &args, OR.get(), 2).map(|ab| (ab[0].clone(), ab[1].clone()))
}

/// `Admission` (private): cached inspection results for a subformula, which may occur as both a
/// conjunct and a disjunct.
#[derive(Clone, Copy)]
struct Admission {
    /// Whether the subformula can contribute before checking its use as a conjunct.
    supported: bool,
    /// The decision for uses as a conjunct; `None` (`.undef`) until the callback ran for it.
    conjunct: Option<bool>,
}

/// `admitConjunct child supported` (see [`fold_relevant`]).
pub(crate) type AdmitConjunct<'f, C> =
    dyn FnMut(&mut C, &Expr, &dyn Fn(&Expr) -> bool) -> Res<bool> + 'f;

/// `inspect canContribute admitConjunct e` (private): viability, bottom-up, before any atom is
/// evaluated. The extra check on a conjunction's child is memoized separately, so rejecting that
/// use preserves its viability as a disjunct.
fn inspect<C>(
    cx: &mut C,
    nodes: &mut ExprStructMap<Admission>,
    can_contribute: &dyn Fn(&Expr) -> bool,
    admit_conjunct: &mut AdmitConjunct<'_, C>,
    e: &Expr,
) -> Res<Admission> {
    if let Some(result) = nodes.get(e) {
        return Ok(*result);
    }
    let supported = if let Some((a, b)) = and_args(e) {
        let ca = conjunct(cx, nodes, can_contribute, admit_conjunct, &a)?;
        let cb = conjunct(cx, nodes, can_contribute, admit_conjunct, &b)?;
        ca || cb
    } else if let Some((a, b)) = or_args(e) {
        // One unsupported alternative rules out the disjunction. Try the shallower one first.
        let (a, b) = if crate::data::vocab::expr::approx_depth(&a)
            <= crate::data::vocab::expr::approx_depth(&b)
        {
            (a, b)
        } else {
            (b, a)
        };
        if inspect(cx, nodes, can_contribute, admit_conjunct, &a)?.supported {
            inspect(cx, nodes, can_contribute, admit_conjunct, &b)?.supported
        } else {
            false
        }
    } else {
        can_contribute(e)
    };
    let info = Admission {
        supported,
        conjunct: None,
    };
    nodes.insert(e.clone(), info);
    Ok(info)
}

/// `inspect`'s `conjunct c`: the use of `c` as a conjunct.
fn conjunct<C>(
    cx: &mut C,
    nodes: &mut ExprStructMap<Admission>,
    can_contribute: &dyn Fn(&Expr) -> bool,
    admit_conjunct: &mut AdmitConjunct<'_, C>,
    c: &Expr,
) -> Res<bool> {
    let info = inspect(cx, nodes, can_contribute, admit_conjunct, c)?;
    if !info.supported {
        return Ok(false);
    }
    if let Some(result) = info.conjunct {
        return Ok(result);
    }
    let result = {
        let snapshot = &*nodes;
        admit_conjunct(cx, c, &|sub| snapshot.get(sub).is_some_and(|a| a.supported))?
    };
    nodes.insert(
        c.clone(),
        Admission {
            conjunct: Some(result),
            ..info
        },
    );
    Ok(result)
}

/// The combining rules of a fold.
pub(crate) struct Rules<'f, C, S> {
    /// `atom e`.
    pub atom: &'f mut dyn FnMut(&mut C, &Expr) -> Res<S>,
    pub and: &'f dyn Fn(&S, &S) -> S,
    pub or: &'f dyn Fn(&S, &S) -> S,
}

/// `visit atom and or skip? skipConjunct? finishOr? e` (private): the fold over `cache`. `skip?`
/// supplies a cacheable result for a node, `skipConjunct?` a result only to the enclosing
/// conjunction, and `finishOr?` can finish a disjunction after its left child.
fn visit<C, S: Clone>(
    cx: &mut C,
    cache: &mut ExprStructMap<S>,
    rules: &mut Rules<'_, C, S>,
    skip: &dyn Fn(&Expr) -> Option<S>,
    skip_conjunct: &dyn Fn(&Expr) -> Option<S>,
    finish_or: &dyn Fn(&S) -> Option<S>,
    e: &Expr,
) -> Res<S> {
    if let Some(result) = cache.get(e) {
        return Ok(result.clone());
    }
    let result = if let Some(result) = skip(e) {
        result
    } else if let Some((a, b)) = and_args(e) {
        let ra = match skip_conjunct(&a) {
            Some(r) => r,
            None => visit(cx, cache, rules, skip, skip_conjunct, finish_or, &a)?,
        };
        let rb = match skip_conjunct(&b) {
            Some(r) => r,
            None => visit(cx, cache, rules, skip, skip_conjunct, finish_or, &b)?,
        };
        (rules.and)(&ra, &rb)
    } else if let Some((a, b)) = or_args(e) {
        let left = visit(cx, cache, rules, skip, skip_conjunct, finish_or, &a)?;
        match finish_or(&left) {
            Some(result) => result,
            None => {
                let right = visit(cx, cache, rules, skip, skip_conjunct, finish_or, &b)?;
                (rules.or)(&left, &right)
            }
        }
    } else {
        (rules.atom)(cx, e)?
    };
    cache.insert(e.clone(), result.clone());
    Ok(result)
}

/// `Summary σ`: the root result and the computed subformula summaries of a single fold.
pub(crate) struct Summary<S> {
    pub root: S,
    entries: ExprStructMap<S>,
}

impl<S> Summary<S> {
    /// The computed subformula summaries (`Summary.find?`'s domain: subformulas skipped by the
    /// fold are absent).
    pub(crate) fn entries(&self) -> impl Iterator<Item = (&Expr, &S)> {
        self.entries.iter()
    }
}

/// `foldCachedM atom and or e known?`: the fold in source order over the caller's cache. On a
/// cache miss, `known? e = some s` supplies the summary for `e` and skips its traversal.
pub(crate) fn fold_cached<C, S: Clone>(
    cx: &mut C,
    cache: &mut ExprStructMap<S>,
    rules: &mut Rules<'_, C, S>,
    e: &Expr,
    known: &dyn Fn(&Expr) -> Option<S>,
) -> Res<S> {
    visit(cx, cache, rules, known, &|_| None, &|_| None, e)
}

/// `foldRelevantM canContribute empty isEmpty atom and or e admitConjunct`: the formula inspected
/// before `atom` runs, so an irrelevant branch is skipped even when evaluating its atoms would
/// have solver effects. A conjunction needs one viable child and a disjunction needs two; the fold
/// then evaluates the surviving atoms in source order, skipping the right disjunct when the left
/// summary satisfies `isEmpty`. `admitConjunct child supported` can treat a viable child as empty
/// wherever it occurs as a conjunct (`supported` answers for the subformulas found viable so far).
pub(crate) fn fold_relevant<C, S: Clone>(
    cx: &mut C,
    can_contribute: &dyn Fn(&Expr) -> bool,
    empty: S,
    is_empty: &dyn Fn(&S) -> bool,
    rules: &mut Rules<'_, C, S>,
    e: &Expr,
    admit_conjunct: &mut AdmitConjunct<'_, C>,
) -> Res<Summary<S>> {
    let mut nodes = ExprStructMap::default();
    let root = inspect(cx, &mut nodes, can_contribute, admit_conjunct, e)?;
    if !root.supported {
        let mut entries = ExprStructMap::default();
        entries.insert(e.clone(), empty.clone());
        return Ok(Summary {
            root: empty,
            entries,
        });
    }
    // `nodes[c]!`: every node the fold reaches was inspected.
    let admission = |c: &Expr| {
        nodes.get(c).copied().unwrap_or(Admission {
            supported: false,
            conjunct: None,
        })
    };
    let skip = |c: &Expr| {
        if admission(c).supported {
            None
        } else {
            Some(empty.clone())
        }
    };
    let skip_conjunct = |c: &Expr| {
        if admission(c).conjunct == Some(false) {
            Some(empty.clone())
        } else {
            None
        }
    };
    let finish_or = |x: &S| {
        if is_empty(x) {
            Some(empty.clone())
        } else {
            None
        }
    };
    let mut entries = ExprStructMap::default();
    let root = visit(
        cx,
        &mut entries,
        rules,
        &skip,
        &skip_conjunct,
        &finish_or,
        e,
    )?;
    Ok(Summary { root, entries })
}

/// `Formula.prove source motive h support proveAtom`'s `go`, over `cache`: the implication
/// `e → motive`, cached so that occurrences of `e` under different branch hypotheses share it.
/// Each reached conjunction needs a supported child (the left is preferred), and both
/// alternatives of a reached disjunction must imply the motive. At each reached atom `e`,
/// `atom cx (support e) e` gives the implication: the abstraction over `hₑ : e` of `proveAtom a e
/// hₑ` when `support e = some a`, the error [`unsupported_atom`] otherwise.
pub(crate) fn prove_go<C, A>(
    cx: &mut C,
    cache: &mut ExprStructMap<Expr>,
    motive: &Expr,
    support: &dyn Fn(&Expr) -> Option<A>,
    atom: &mut dyn FnMut(&mut C, Option<A>, &Expr) -> Res<Expr>,
    e: &Expr,
) -> Res<Expr> {
    if let Some(result) = cache.get(e) {
        return Ok(result.clone());
    }
    let apps = |f: &lean_types::init::prelude::Name, args: Vec<Expr>| {
        args.into_iter()
            .fold(Expr::r#const(f.clone(), lean_types::List::nil()), Expr::app)
    };
    let result = if let Some((a, b)) = and_args(e) {
        if support(&a).is_some() {
            let ha = prove_go(cx, cache, motive, support, atom, &a)?;
            apps(AND_IMP_OF_LEFT.get(), vec![a, b, motive.clone(), ha])
        } else {
            let hb = prove_go(cx, cache, motive, support, atom, &b)?;
            apps(AND_IMP_OF_RIGHT.get(), vec![a, b, motive.clone(), hb])
        }
    } else if let Some((a, b)) = or_args(e) {
        let ha = prove_go(cx, cache, motive, support, atom, &a)?;
        let hb = prove_go(cx, cache, motive, support, atom, &b)?;
        apps(OR_IMP_OF_IMP.get(), vec![a, b, motive.clone(), ha, hb])
    } else {
        let value = support(e);
        atom(cx, value, e)?
    };
    cache.insert(e.clone(), result.clone());
    Ok(result)
}

/// `prove`'s error at a reached atom `e` that `support` rejects.
pub(crate) fn unsupported_atom(e: &Expr) -> lean_types::lean::message::MessageData {
    crate::m!(
        "unsupported atom in formula proof",
        crate::core::rt::message::indent_expr(e)
    )
}

/// `Summary.find? s e`: `s.entries[e]?` where `s` is `Summary σ` (`ctor 0: [root, entries]`)
/// and `entries` is `ExprStructMap σ` (`Std.HashMap ExprStructEq σ`).
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Formula.Summary.find?",
    erased = [0],
    boxed,
    red_arg(x1 borrowed, x2 borrowed),
    red_arg_boxed
)]
pub fn summary_find_q(s: &Obj, e: &Expr) -> LOption<Obj> {
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    use slean_rt::containers::hash_map::HashMapExt as _;
    let entries_obj = s.ctor().expect("Formula.Summary").field(1).clone();
    let map: HashMap<lean_types::lean::expr::ExprStructEq, Obj> = HashMap::from_obj(entries_obj);
    let key = lean_types::lean::expr::ExprStructEq::from_obj(e.clone().into_obj());
    LOption::from_option(map.get(&key).cloned())
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::ctor;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.Formula.instInhabitedAdmission.default", module = "Lean.Meta.Tactic.Grind.Formula")] pub c_l_lean_meta_grind_formula_instinhabitedadmission_default "Lean.Meta.Grind.Formula.instInhabitedAdmission.default" = {
        let x_1 = c_l_lean_meta_grind_formula_instinhabitedadmission_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_grind_formula_instinhabitedadmission_default_closed_0 "Lean.Meta.Grind.Formula.instInhabitedAdmission.default._closed_0" = {
        let x_1 = 2u8;
        let x_2 = 0u8;
        let x_3 = ctor(0, [], 2).u8(0, x_2).u8(1, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Formula.0.Lean.Meta.Grind.Formula.instInhabitedAdmission", module = "Lean.Meta.Tactic.Grind.Formula")] pub c_l_private_lean_meta_tactic_grind_formula_0_lean_meta_grind_formula_instinhabitedadmission "_private.Lean.Meta.Tactic.Grind.Formula.0.Lean.Meta.Grind.Formula.instInhabitedAdmission" = {
        let x_1 = c_l_lean_meta_grind_formula_instinhabitedadmission_default();
        x_1
    } }
}
