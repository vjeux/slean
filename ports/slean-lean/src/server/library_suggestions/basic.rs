//! Port of `Lean.LibrarySuggestions.Basic` (`src/Lean/LibrarySuggestions/Basic.lean`): the
//! relevant constants of an expression (instance arguments and proofs skipped), the `Selector`
//! combinators, the deny lists, the trivial, random and current-file selectors, the registered
//! selector and the `suggestions` tactic. The fold's state (`State`: visited pointers, visited
//! constants, the heads' argument kinds) is plain Rust data here (spec 002 FR6).

use crate::meta::basic::{LocalDeclExt, MetaOps};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::library_suggestions::basic::ArgKind;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi};
use slean_rt::containers::TreeSetExt as _;
use std::collections::{HashMap, HashSet};

type R<T> = Result<T, Exception>;

fn expr_hash(e: &Expr) -> u64 {
    <lean_types::lean::expr::kinds::Expr as lean_obj::HashEq>::lean_hash(e.as_obj())
}
fn expr_beq(a: &Expr, b: &Expr) -> bool {
    <lean_types::lean::expr::kinds::Expr as lean_obj::HashEq>::lean_beq(a.as_obj(), b.as_obj())
}
fn name_hash(n: &Name) -> u64 {
    <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_hash(n.as_obj())
}
fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

/// `argKinds fn n`: the `ArgKind` of `fn`'s first `n` parameters, from the binders of its type
/// unfolded at default transparency.
fn arg_kinds_vec(m: &mut MetaM<'_>, f: Expr, n: Option<usize>) -> R<Vec<ArgKind>> {
    let fn_type = m.infer_type(f)?;
    crate::meta::imports::with_at_least_transparency(m, TransparencyMode::Default, |m| {
        m.forall_telescope_reducing_aux(fn_type, n, false, false, |m, xs, _| {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                let decl = m.get_fvar_local_decl(x)?;
                if decl.binder_info() == BinderInfo::InstImplicit {
                    out.push(ArgKind::InstImplicit);
                    continue;
                }
                // The sort of the parameter type is the sort of the argument's type.
                let ty = decl.type_().clone();
                let kind = lean_obj::except::try_catch(
                    m,
                    |m| {
                        let s = m.infer_type(ty)?;
                        let s = m.whnf_d(s)?;
                        Ok(match s.view() {
                            ExprView::Sort { u } => {
                                if crate::data::vocab::level::is_always_zero(u) {
                                    ArgKind::Proof
                                } else if crate::data::vocab::level::is_never_zero(u) {
                                    ArgKind::Value
                                } else {
                                    ArgKind::Unknown
                                }
                            }
                            _ => ArgKind::Unknown,
                        })
                    },
                    |_, _| Ok(ArgKind::Unknown),
                )?;
                out.push(kind);
            }
            Ok(out)
        })
    })
}

/// `Lean.Expr.FoldRelevantConstantsImpl.argKinds fn n`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.argKinds",
    boxed
)]
pub fn arg_kinds(m: &mut MetaM<'_>, f: Expr, n: Nat) -> R<LArray<Boxed<ArgKind>>> {
    let n = Some(n.to_u64().map_or(usize::MAX, |v| v as usize));
    let ks = arg_kinds_vec(m, f, n)?;
    Ok(LArray::from_vec(ks.into_iter().map(Boxed::new).collect()))
}

/// `State`: the fold's visited expressions (by pointer, kept alive as `PtrSet` keeps them),
/// visited constants and the argument kinds of constant heads, by head and number of arguments.
#[derive(Default)]
struct State {
    visited: HashSet<usize>,
    alive: Vec<Expr>,
    visited_consts: HashMap<u64, Vec<Name>>,
    kinds: Kinds,
}

/// `State.kinds`: `Std.HashMap (Expr × Nat) (Array ArgKind)`, with a journal of the entries added
/// since the last [`Kinds::commit`], so that a traversal whose state Lean discards (it threw) is
/// undone in place ([`Kinds::rollback`]) instead of each traversal running on a copy.
#[derive(Default)]
struct Kinds {
    map: HashMap<(u64, usize), Vec<(Expr, Vec<ArgKind>)>>,
    added: Vec<(u64, usize)>,
}

impl Kinds {
    fn get(&self, f: &Expr, n: usize) -> Option<&Vec<ArgKind>> {
        self.map
            .get(&(expr_hash(f), n))?
            .iter()
            .find(|(g, _)| expr_beq(g, f))
            .map(|(_, k)| k)
    }
    /// `kinds.insert (f, n) ks` for a key [`Kinds::get`] did not find (as `headKinds` inserts).
    fn insert(&mut self, f: Expr, n: usize, ks: Vec<ArgKind>) {
        let key = (expr_hash(&f), n);
        debug_assert!(
            self.get(&f, n).is_none(),
            "headKinds inserts only missing keys"
        );
        self.map.entry(key).or_default().push((f, ks));
        self.added.push(key);
    }
    /// Keeps the entries added so far.
    fn commit(&mut self) {
        self.added.clear();
    }
    /// Removes the entries added since the last commit, newest first.
    fn rollback(&mut self) {
        while let Some(key) = self.added.pop() {
            if let Some(v) = self.map.get_mut(&key) {
                v.pop();
                if v.is_empty() {
                    self.map.remove(&key);
                }
            }
        }
    }
}

/// `headKinds fn n`: `argKinds`, cached for constant heads.
fn head_kinds(m: &mut MetaM<'_>, st: &mut State, f: &Expr, n: usize) -> R<Vec<ArgKind>> {
    if !matches!(f.view(), ExprView::Const { .. }) {
        return arg_kinds_vec(m, f.clone(), Some(n));
    }
    if let Some(ks) = st.kinds.get(f, n) {
        return Ok(ks.clone());
    }
    let ks = arg_kinds_vec(m, f.clone(), Some(n))?;
    st.kinds.insert(f.clone(), n, ks.clone());
    Ok(ks)
}

type Callback<'f> = dyn FnMut(&mut MetaM<'_>, Name, Obj) -> R<Obj> + 'f;

/// `fold f e acc`: `f` on every constant of `e` once, skipping instance arguments, proofs and
/// instance-reducible constants.
fn fold(m: &mut MetaM<'_>, st: &mut State, f: &mut Callback<'_>, e: Expr, acc: Obj) -> R<Obj> {
    visit(m, st, f, e, acc, true)
}

/// `fold.visit e acc mayBeProof`: `mayBeProof` is `false` where the context shows `e` is not a
/// proof, so `isProof` is skipped.
fn visit(
    m: &mut MetaM<'_>,
    st: &mut State,
    f: &mut Callback<'_>,
    e: Expr,
    acc: Obj,
    may_be_proof: bool,
) -> R<Obj> {
    let addr = e.as_obj().addr();
    if st.visited.contains(&addr) {
        return Ok(acc);
    }
    st.visited.insert(addr);
    st.alive.push(e.clone());
    if may_be_proof && crate::meta::infer_type::is_proof(m, &e)? {
        // Don't visit proofs.
        return Ok(acc);
    }
    match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        }
        | ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let r = visit(m, st, f, binder_type.clone(), acc, false)?;
            let body = body.clone();
            m.with_local_decl(
                binder_name.clone(),
                binder_info,
                binder_type.clone(),
                |m, x| {
                    let b = slean_leanobj::instantiate::instantiate1(&body, &x);
                    visit(m, st, f, b, r, false)
                },
            )
        }
        ExprView::Mdata { expr, .. } => visit(m, st, f, expr.clone(), acc, may_be_proof),
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            let r1 = visit(m, st, f, r#type.clone(), acc, false)?;
            let r2 = visit(m, st, f, value.clone(), r1, true)?;
            let body = body.clone();
            m.with_let_decl(
                decl_name.clone(),
                r#type.clone(),
                value.clone(),
                nondep,
                0,
                |m, x| {
                    let b = slean_leanobj::instantiate::instantiate1(&body, &x);
                    visit(m, st, f, b, r2, false)
                },
            )
        }
        ExprView::App { .. } => {
            // The whole spine at once, so that the head's parameter kinds are computed once.
            let head = crate::data::vocab::expr::get_app_fn(&e);
            let args: Vec<Expr> = crate::data::vocab::expr::get_app_args(e.clone())
                .iter()
                .cloned()
                .collect();
            let kinds = head_kinds(m, st, &head, args.len())?;
            let mut acc = visit(m, st, f, head.clone(), acc, false)?;
            for (i, arg) in args.iter().enumerate() {
                let kind = match kinds.get(i) {
                    Some(k) => *k,
                    // The head's type does not unfold to enough binders without the arguments.
                    None => {
                        let partial = crate::meta::imports::mk_app_range(head.clone(), 0, i, &args);
                        arg_kinds_vec(m, partial, Some(1))?
                            .first()
                            .copied()
                            .unwrap_or(ArgKind::Unknown)
                    }
                };
                match kind {
                    ArgKind::InstImplicit | ArgKind::Proof => {}
                    ArgKind::Value => acc = visit(m, st, f, arg.clone(), acc, false)?,
                    ArgKind::Unknown => acc = visit(m, st, f, arg.clone(), acc, true)?,
                }
            }
            Ok(acc)
        }
        ExprView::Proj { r#struct, .. } => visit(m, st, f, r#struct.clone(), acc, true),
        ExprView::Const { decl_name, .. } => {
            let c = decl_name.clone();
            let bucket = st.visited_consts.entry(name_hash(&c)).or_default();
            if bucket.iter().any(|d| name_beq(d, &c)) {
                return Ok(acc);
            }
            bucket.push(c.clone());
            if crate::env::reducibility_attrs::is_instance_reducible_core(m.env(), c.clone()) {
                Ok(acc)
            } else {
                f(m, c, acc)
            }
        }
        _ => Ok(acc),
    }
}

/// `Lean.Expr.FoldRelevantConstantsImpl.foldUnsafe e init f`: `(fold f e init).run' {}` (the
/// implementation of `foldRelevantConstants`).
#[lean_obj::lean_export("_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.foldUnsafe", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn fold_unsafe(m: &mut MetaM<'_>, e: Expr, init: Obj, f: Obj) -> R<Obj> {
    let f = Closure::from_obj(f);
    let mut st = State::default();
    let mut cb = |m: &mut MetaM<'_>, n: Name, acc: Obj| -> R<Obj> {
        f.clone()
            .call(m, vec![n.into_obj(), acc])
            .map_err(Exception::from_obj)
    };
    fold(m, &mut st, &mut cb, e, init)
}

/// `Lean.Expr.FoldRelevantConstantsImpl.relevantConstantsOfEachUnsafe es cancelTk?`: the relevant
/// constants of each expression, the heads' argument kinds shared; a traversal that throws gives
/// `#[]` (interrupts and runtime exceptions still propagate); the cancel token is checked every 64
/// expressions.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.relevantConstantsOfEachUnsafe",
    boxed
)]
pub fn relevant_constants_of_each_unsafe(
    m: &mut MetaM<'_>,
    es: &LArray<Expr>,
    cancel_tk_q: &lean_types::Option<lean_types::init::system::cancel_token::CancelToken>,
) -> R<LArray<LArray<Name>>> {
    let mut kinds = Kinds::default();
    let mut out: Vec<LArray<Name>> = Vec::with_capacity(es.len());
    for e in es.iter() {
        if out.len().is_multiple_of(64)
            && let Some(tk) = cancel_tk_q.get()
            && slean_init::system::init::system::cancel_token::is_set(tk)
        {
            // `throwInterruptException`.
            use lean_types::lean::exception::ExceptionApi as _;
            let id = crate::lean_globals::lean::exception::INTERRUPT_EXCEPTION_ID
                .get()
                .clone();
            return Err(Exception::internal(id, Value::from_obj(Obj::boxed(0))));
        }
        let mut st = State {
            kinds: std::mem::take(&mut kinds),
            ..State::default()
        };
        let mut consts: Vec<Name> = Vec::new();
        let r = lean_obj::except::try_catch(
            m,
            |m| {
                let mut cb = |_: &mut MetaM<'_>, n: Name, acc: Obj| -> R<Obj> {
                    consts.push(n);
                    Ok(acc)
                };
                fold(m, &mut st, &mut cb, e.clone(), Obj::boxed(0)).map(|_| true)
            },
            // For example, a statement that mentions a private auxiliary proof of a module whose
            // private part is not imported.
            |_, _| Ok(false),
        )?;
        // A traversal that threw leaves the state as it was (`try … catch`): its entries undone.
        kinds = std::mem::take(&mut st.kinds);
        if r {
            kinds.commit();
            out.push(LArray::from_vec(consts));
        } else {
            kinds.rollback();
            out.push(LArray::from_vec(vec![]));
        }
    }
    Ok(LArray::from_vec(out))
}

/// `Lean.Expr.relevantConstants e`: the constants of `e`, once each, instance arguments and proofs
/// skipped.
#[lean_obj::lean_export("Lean.Expr.relevantConstants", boxed)]
pub fn relevant_constants(m: &mut MetaM<'_>, e: Expr) -> R<LArray<Name>> {
    let mut st = State::default();
    let mut out: Vec<Name> = Vec::new();
    let mut cb = |_: &mut MetaM<'_>, n: Name, acc: Obj| -> R<Obj> {
        out.push(n);
        Ok(acc)
    };
    fold(m, &mut st, &mut cb, e, Obj::boxed(0))?;
    Ok(LArray::from_vec(out))
}

/// `Lean.Expr.relevantConstantsAsSet e`: the same, as a `NameSet`.
#[lean_obj::lean_export("Lean.Expr.relevantConstantsAsSet", boxed)]
pub fn relevant_constants_as_set(m: &mut MetaM<'_>, e: Expr) -> R<TreeSet<Name>> {
    let mut st = State::default();
    let mut set = TreeSet::<Name>::empty();
    let mut cb = |_: &mut MetaM<'_>, n: Name, acc: Obj| -> R<Obj> {
        set = std::mem::replace(&mut set, TreeSet::empty())
            .insert(slean_rt::containers::name::quick_cmp, n);
        Ok(acc)
    };
    fold(m, &mut st, &mut cb, e, Obj::boxed(0))?;
    Ok(set)
}

/// `getLocalHyps`: the local context's hypotheses, implementation details left out.
fn local_hyps(m: &mut MetaM<'_>) -> Vec<Expr> {
    use lean_types::lean::local_context::LocalContextApi as _;
    use slean_rt::containers::PersistentArrayExt as _;
    m.lctx().decls().foldl(Vec::new(), |mut v, d| {
        if let Some(d) = d.get()
            && !d.is_implementation_detail()
        {
            v.push(Expr::fvar(d.fvar_id().clone()));
        }
        v
    })
}

/// `Lean.MVarId.getConstants g`: the constants of the goal and its hypotheses' types, metavariables
/// instantiated.
#[lean_obj::lean_export("Lean.MVarId.getConstants", boxed)]
pub fn mvar_id_get_constants(
    m: &mut MetaM<'_>,
    g: lean_types::lean::expr::MVarId,
) -> R<TreeSet<Name>> {
    m.with_mvar_context(&g.clone(), |m| {
        use lean_types::lean::metavar_context::MetavarDeclApi as _;
        let ty = m.get_mvar_decl(&g)?.r#type().clone();
        let ty = m.instantiate_mvars(ty);
        let mut c = crate::data::util::fold_consts::get_used_constants_as_set(ty);
        for t in local_hyps(m) {
            let ty = m.infer_type(t)?;
            let ty = m.instantiate_mvars(ty);
            c = crate::data::data::name_map::basic::name_set_append(
                c,
                crate::data::util::fold_consts::get_used_constants_as_set(ty),
            );
        }
        Ok(c)
    })
}

/// `Lean.MVarId.getRelevantConstants g`: the relevant constants of the goal and its hypotheses'
/// types, metavariables instantiated.
#[lean_obj::lean_export("Lean.MVarId.getRelevantConstants", boxed)]
pub fn mvar_id_get_relevant_constants(
    m: &mut MetaM<'_>,
    g: lean_types::lean::expr::MVarId,
) -> R<TreeSet<Name>> {
    m.with_mvar_context(&g.clone(), |m| {
        use lean_types::lean::metavar_context::MetavarDeclApi as _;
        let ty = m.get_mvar_decl(&g)?.r#type().clone();
        let ty = m.instantiate_mvars(ty);
        let mut c = relevant_constants_as_set(m, ty)?;
        for t in local_hyps(m) {
            let ty = m.infer_type(t)?;
            let ty = m.instantiate_mvars(ty);
            let s = relevant_constants_as_set(m, ty)?;
            c = crate::data::data::name_map::basic::name_set_append(c, s);
        }
        Ok(c)
    })
}

// ## Selectors

use lean_obj::LString;
use lean_types::lean::library_suggestions::basic::{Config, Suggestion};

/// A `Selector` (`MVarId → Config → MetaM (Array Suggestion)`) run on `g` and `c`.
fn run_selector(
    m: &mut MetaM<'_>,
    selector: &Obj,
    g: &lean_types::lean::expr::MVarId,
    c: &Config,
) -> R<Vec<Suggestion>> {
    let r = Closure::from_obj(selector.clone())
        .call(m, vec![g.clone().into_obj(), c.clone().into_obj()])
        .map_err(Exception::from_obj)?;
    Ok(LArray::<Suggestion>::from_obj(r).iter().cloned().collect())
}

fn to_array(v: Vec<Suggestion>) -> LArray<Suggestion> {
    LArray::from_vec(v)
}

/// `c.maxSuggestions` as a count (a larger number keeps everything).
fn max_count(c: &Config) -> usize {
    c.max_suggestions()
        .to_u64()
        .map_or(usize::MAX, |v| v as usize)
}

/// `Lean.LibrarySuggestions.ppSelector selector g c`: `selector` on the pretty-printed goal.
#[lean_obj::lean_export("Lean.LibrarySuggestions.ppSelector", boxed)]
pub fn pp_selector(
    m: &mut MetaM<'_>,
    selector: Obj,
    g: &lean_types::lean::expr::MVarId,
    c: Config,
) -> R<LArray<Suggestion>> {
    let fmt = crate::meta::pp_goal::exports::pp_goal(m, g)?;
    // `toString` of a `Format`: `Format.pretty f defWidth`.
    let s = slean_init::core_data::init::data::format::basic::pretty(
        fmt,
        &Nat::small(120),
        Nat::small(0),
        Nat::small(0),
    );
    let r = Closure::from_obj(selector)
        .call(m, vec![s.into_obj(), c.into_obj()])
        .map_err(Exception::from_obj)?;
    Ok(LArray::from_obj(r))
}

/// `fun _ => pure true` (MetaM).
fn always_true() -> Obj {
    crate::server::support::closure_monadic_fn::<lean_types::monad::MetaFamily>(1, |_, _| {
        Ok(Obj::boxed(1))
    })
    .into_obj()
}

/// `Lean.LibrarySuggestions.Selector.postFilter selector g c`: `c.filter` applied after `selector`
/// (run without it).
#[lean_obj::lean_export("Lean.LibrarySuggestions.Selector.postFilter", boxed)]
pub fn selector_post_filter(
    m: &mut MetaM<'_>,
    selector: Obj,
    g: lean_types::lean::expr::MVarId,
    c: Config,
) -> R<LArray<Suggestion>> {
    let unfiltered = c.clone().with_filter(always_true());
    let suggestions = run_selector(m, &selector, &g, &unfiltered)?;
    let filter = Closure::from_obj(c.filter().clone());
    let mut out = Vec::with_capacity(suggestions.len());
    for s in suggestions {
        let keep = filter
            .clone()
            .call(m, vec![s.name().clone().into_obj()])
            .map_err(Exception::from_obj)?;
        if keep.unbox() == Some(1) {
            out.push(s);
        }
    }
    Ok(to_array(out))
}

/// `Lean.LibrarySuggestions.Selector.maxSuggestions selector g c`: at most `c.maxSuggestions`.
#[lean_obj::lean_export("Lean.LibrarySuggestions.Selector.maxSuggestions", boxed)]
pub fn selector_max_suggestions(
    m: &mut MetaM<'_>,
    selector: Obj,
    g: lean_types::lean::expr::MVarId,
    c: Config,
) -> R<LArray<Suggestion>> {
    let mut suggestions = run_selector(m, &selector, &g, &c)?;
    suggestions.truncate(max_count(&c));
    Ok(to_array(suggestions))
}

/// `Std.HashMap (Name × Option String) Suggestion`'s key operations (`Hashable`/`BEq` of the pair).
struct SuggestionKey;
impl slean_rt::containers::key::KeyOps for SuggestionKey {
    fn hash(&self, k: &Obj) -> u64 {
        use lean_types::derive::Hashable as _;
        let p = lean_types::Prod::<Name, lean_types::Option<LString>>::cast_ref(k);
        let h2 = match p.snd().get() {
            None => 11,
            Some(s) => lean_types::hash_eq::mix_hash(s.hash(), 13),
        };
        lean_types::hash_eq::mix_hash(name_hash(p.fst()), h2)
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        let (a, b) = (
            lean_types::Prod::<Name, lean_types::Option<LString>>::cast_ref(a),
            lean_types::Prod::<Name, lean_types::Option<LString>>::cast_ref(b),
        );
        name_beq(a.fst(), b.fst())
            && match (a.snd().get(), b.snd().get()) {
                (None, None) => true,
                (Some(x), Some(y)) => x.as_str() == y.as_str(),
                _ => false,
            }
    }
}

/// `Lean.LibrarySuggestions.Selector.combine selector₁ selector₂ g c`: both selectors' suggestions,
/// the best score kept for each name and flag, best first, at most `c.maxSuggestions`.
#[lean_obj::lean_export("Lean.LibrarySuggestions.Selector.combine", boxed)]
pub fn selector_combine(
    m: &mut MetaM<'_>,
    selector1: Obj,
    selector2: Obj,
    g: lean_types::lean::expr::MVarId,
    c: Config,
) -> R<LArray<Suggestion>> {
    use slean_rt::containers::hash_map::raw;
    let s1 = run_selector(m, &selector1, &g, &c)?;
    let s2 = run_selector(m, &selector2, &g, &c)?;
    let ops = SuggestionKey;
    let mut dedup = raw::empty(8);
    for s in s1.into_iter().chain(s2) {
        let key = lean_types::Prod::<Name, lean_types::Option<LString>>::new(
            s.name().clone(),
            s.flag().clone(),
        )
        .into_obj();
        // `alter key fun | none => some s | some s' => if s.score > s'.score then some s else some s'`.
        let v = match raw::find_entry(&ops, &dedup, &key) {
            None => s.into_obj(),
            Some((_, old)) => {
                let old = Suggestion::cast_ref(old);
                if s.score() > old.score() {
                    s.into_obj()
                } else {
                    old.clone().into_obj()
                }
            }
        };
        dedup = raw::insert(&ops, dedup, key, v, true);
    }
    let mut deduped: Vec<Suggestion> = raw::fold(&dedup, Vec::new(), |mut acc, _, v| {
        acc.push(Suggestion::cast_ref(v).clone());
        acc
    });
    crate::server::support::qsort(&mut deduped, &mut |a: &Suggestion, b: &Suggestion| {
        a.score() > b.score()
    });
    deduped.truncate(max_count(&c));
    Ok(to_array(deduped))
}

/// `Lean.LibrarySuggestions.Selector.filterGrindAnnotated selector g c`: for `grind`, the
/// suggestions from grind-annotated modules left out.
#[lean_obj::lean_export("Lean.LibrarySuggestions.Selector.filterGrindAnnotated", boxed)]
pub fn selector_filter_grind_annotated(
    m: &mut MetaM<'_>,
    selector: Obj,
    g: lean_types::lean::expr::MVarId,
    c: Config,
) -> R<LArray<Suggestion>> {
    let suggestions = run_selector(m, &selector, &g, &c)?;
    if !matches!(c.caller().get(), Some(s) if s.as_str() == "grind") {
        return Ok(to_array(suggestions));
    }
    let env = m.env();
    let out = suggestions
        .into_iter()
        .filter(
            |s| match crate::env::environment::get_module_idx_for_q(&env, s.name()).get() {
                None => true,
                Some(idx) => !crate::tactic_meta::grind_elab::annotated::is_grind_annotated_module(
                    env.clone(),
                    idx,
                ),
            },
        )
        .collect();
    Ok(to_array(out))
}

/// `Lean.LibrarySuggestions.Selector.intersperse selector₁ selector₂ ratio g c`: the two selectors'
/// suggestions interleaved so that the fraction drawn from `selector₁` stays closest to `ratio`
/// (clamped to `[0, 1]`, ties to `selector₁`), then the rest of each, at most `c.maxSuggestions`.
#[lean_obj::lean_export("Lean.LibrarySuggestions.Selector.intersperse", boxed)]
pub fn selector_intersperse(
    m: &mut MetaM<'_>,
    selector1: Obj,
    selector2: Obj,
    ratio: f64,
    g: lean_types::lean::expr::MVarId,
    c: Config,
) -> R<LArray<Suggestion>> {
    // `min 1.0 (max 0.0 ratio)` (`maxOfLe`, `minOfLe`).
    let ratio = if 0.0 <= ratio { ratio } else { 0.0 };
    let ratio = if 1.0 <= ratio { 1.0 } else { ratio };
    let s1 = run_selector(m, &selector1, &g, &c)?;
    let s2 = run_selector(m, &selector2, &g, &c)?;
    let max = max_count(&c);
    let mut result: Vec<Suggestion> = Vec::new();
    let (mut i1, mut i2) = (0usize, 0usize);
    let (mut count1, mut count2) = (0.0f64, 0.0f64);
    while i1 < s1.len() && i2 < s2.len() && result.len() < max {
        let total = count1 + count2;
        let err1 = ((count1 + 1.0) / (total + 1.0) - ratio).abs();
        let err2 = (count1 / (total + 1.0) - ratio).abs();
        if err1 <= err2 {
            result.push(s1[i1].clone());
            i1 += 1;
            count1 += 1.0;
        } else {
            result.push(s2[i2].clone());
            i2 += 1;
            count2 += 1.0;
        }
    }
    while i1 < s1.len() && result.len() < max {
        result.push(s1[i1].clone());
        i1 += 1;
    }
    while i2 < s2.len() && result.len() < max {
        result.push(s2[i2].clone());
        i2 += 1;
    }
    Ok(to_array(result))
}

// ## Deny lists

/// `ext.getState env` of a `SimplePersistentEnvExtension` whose state's default is `box(0)` (an
/// empty list, `none`).
pub(super) fn simple_ext_state(
    ext: &Obj,
    env: &lean_types::lean::environment::LeanEnvironment,
) -> Obj {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    let async_mode = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
        .to_env_extension()
        .async_mode()
        .clone();
    let inh = lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(0));
    crate::env::env_extension::simple_get_state(
        inh,
        ext,
        env.clone(),
        &async_mode,
        Name::anonymous(),
    )
}

/// `n.anyS (· == p)`: some string component of `n` is `p`.
fn any_s_eq(n: &Name, p: &str) -> bool {
    use lean_types::init::prelude::NameView;
    let mut cur = n.clone();
    loop {
        let next = match cur.view() {
            NameView::Anonymous => return false,
            NameView::Str { pre, str } => {
                if str.as_str() == p {
                    return true;
                }
                pre.clone()
            }
            NameView::Num { pre, .. } => pre.clone(),
            _ => unreachable!(),
        };
        cur = next;
    }
}

fn string_list(o: Obj) -> Vec<LString> {
    lean_types::List::<LString>::from_obj(o)
        .iter()
        .cloned()
        .collect()
}

/// `Lean.LibrarySuggestions.isDeniedModule env moduleName`: some component of the module name is on
/// the module deny list.
#[lean_obj::lean_export("Lean.LibrarySuggestions.isDeniedModule", boxed)]
pub fn is_denied_module(
    env: lean_types::lean::environment::LeanEnvironment,
    module_name: Name,
) -> bool {
    let st = simple_ext_state(
        crate::lean_globals::lean::library_suggestions::basic::MODULE_DENY_LIST_EXT.get(),
        &env,
    );
    string_list(st)
        .iter()
        .any(|p| any_s_eq(&module_name, p.as_str()))
}

/// `Lean.LibrarySuggestions.isDeniedPremise env name allowPrivate`: `sorryAx`, internal details
/// (private names allowed with `allowPrivate`), instance-reducible and deprecated declarations,
/// names and modules on the deny lists, unknown names and types headed by a denied prefix.
#[lean_obj::lean_export("Lean.LibrarySuggestions.isDeniedPremise", boxed)]
pub fn is_denied_premise(
    env: lean_types::lean::environment::LeanEnvironment,
    name: Name,
    allow_private: bool,
) -> bool {
    if name_beq(&name, &crate::data::vocab::closed::mk_name("sorryAx")) {
        return true;
    }
    if crate::data::data::name::is_internal_detail(name.clone())
        && !(allow_private && crate::core::private_name::is_private_name(&name))
    {
        return true;
    }
    if crate::env::reducibility_attrs::is_instance_reducible_core(env.clone(), name.clone()) {
        return true;
    }
    if crate::elab::linter::deprecated::entries::is_deprecated(env.clone(), name.clone()) {
        return true;
    }
    let names = simple_ext_state(
        crate::lean_globals::lean::library_suggestions::basic::NAME_DENY_LIST_EXT.get(),
        &env,
    );
    if string_list(names)
        .iter()
        .any(|p| any_s_eq(&name, p.as_str()))
    {
        return true;
    }
    if let Some(idx) = crate::env::environment::get_module_idx_for_q(&env, &name).get() {
        let header = crate::env::environment::header(&env);
        use lean_types::lean::environment::{EffectiveImportApi as _, EnvironmentHeaderApi as _};
        use lean_types::lean::setup::ImportApi as _;
        let modules = header.modules();
        let i = idx.to_u64().unwrap_or(u64::MAX) as usize;
        // `env.header.modules[moduleIdx.toNat]!.module` (`default` past the end).
        let module_name = modules
            .get(i)
            .map(|m| m.to_import().module().clone())
            .unwrap_or_else(Name::anonymous);
        if is_denied_module(env.clone(), module_name) {
            return true;
        }
    }
    let Some(ci) = crate::env::environment::find_q(env.clone(), name.clone(), false)
        .get()
        .cloned()
    else {
        return true;
    };
    let ty = crate::data::vocab::declaration::ci_type(&ci);
    let head =
        crate::data::vocab::expr::get_app_fn(&crate::data::vocab::expr::get_forall_body(&ty));
    if let ExprView::Const { decl_name, .. } = head.view() {
        let prefixes = lean_types::List::<Name>::from_obj(simple_ext_state(
            crate::lean_globals::lean::library_suggestions::basic::TYPE_PREFIX_DENY_LIST_EXT.get(),
            &env,
        ));
        if prefixes
            .iter()
            .any(|p| crate::data::data::name::is_prefix_of(p, decl_name))
        {
            return true;
        }
    }
    false
}

// ## The built-in selectors and the registered one

/// `Lean.LibrarySuggestions.empty`: no suggestions.
#[lean_obj::lean_export("Lean.LibrarySuggestions.empty", boxed, red_arg(void), red_arg_boxed)]
pub fn empty(
    _m: &mut MetaM<'_>,
    _g: &lean_types::lean::expr::MVarId,
    _c: &Config,
) -> R<LArray<Suggestion>> {
    Ok(LArray::from_vec(vec![]))
}

/// `Lean.LibrarySuggestions.random gen _ cfg`: `cfg.maxSuggestions` random imported constants that are
/// not denied premises, drawn with `IO.rand` after `IO.stdGenRef` is reset to `gen`, each scored
/// `1 / #constants`.
#[lean_obj::lean_export("Lean.LibrarySuggestions.random", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn random(
    m: &mut MetaM<'_>,
    r_gen: lean_types::init::data::random::StdGen,
    _g: &lean_types::lean::expr::MVarId,
    cfg: &Config,
) -> R<LArray<Suggestion>> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::library_suggestions::basic::ConfigApi as _;
    lean_obj::monad::LeanRef::<lean_types::init::data::random::StdGen>::new(
        slean_init::lean_globals::init::data::random::STD_GEN_REF
            .get()
            .clone(),
    )
    .expect("an IO.Ref")
    .set(r_gen);
    let env = m.env();
    let max = cfg
        .max_suggestions()
        .to_u64()
        .map_or(usize::MAX, |v| v as usize);
    // `env.const2ModIdx.keysArray`; from v4.37 `env.constants.map₁.foldl (fun cs n _ => cs.push n) #[]`
    // (the imported constants in their tries' order).
    let consts: Vec<Name> = {
        use lean_types::lean::const_map::ConstMapApi as _;
        let consts = crate::env::environment::constants(env.clone());
        slean_rt::containers::const_trie::fold(consts.map1().as_obj(), Vec::new(), |mut v, n, _| {
            v.push(n.clone());
            v
        })
    };
    let size = Nat::from_u64(consts.len() as u64);
    let mut suggestions = Vec::new();
    while suggestions.len() < max {
        let i = slean_init::core_data::init::data::random::io_rand(&Nat::small(0), &size);
        // `consts[i]!` (`i` may be `consts.size`).
        let name = match i.to_u64().and_then(|i| consts.get(i as usize)) {
            Some(n) => n.clone(),
            None => lean_types::externs::init::prelude::panic_core(
                &lean_types::init::prelude::Inhabited::<Name>::from_obj(
                    Name::anonymous().into_obj(),
                ),
                LString::new("Error: index out of bounds"),
            ),
        };
        if !is_denied_premise(env.clone(), name.clone(), false) {
            suggestions.push(Suggestion::mk(
                name,
                1.0 / consts.len() as f64,
                lean_types::Option::none(),
            ));
        }
    }
    Ok(LArray::from_vec(suggestions))
}

/// `Lean.LibrarySuggestions.currentFile _ cfg`: the current file's theorems (private ones allowed),
/// at most `cfg.maxSuggestions`, each with score 1.
#[lean_obj::lean_export("Lean.LibrarySuggestions.currentFile", boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn current_file(
    m: &mut MetaM<'_>,
    _g: &lean_types::lean::expr::MVarId,
    cfg: Config,
) -> R<LArray<Suggestion>> {
    use lean_types::lean::data::s_map::SMapApi as _;
    let env = m.env();
    let max = max_count(&cfg);
    let constants = crate::env::environment::constants(env.clone());
    let mut names: Vec<Name> = Vec::new();
    // `for (name, _) in env.constants.map₂`, in the map's order.
    slean_rt::containers::phash_map::raw::foldl(constants.map2(), (), |(), k, _| {
        names.push(Name::cast_ref(k).clone())
    });
    let mut out: Vec<Suggestion> = Vec::new();
    for name in names {
        if out.len() >= max {
            break;
        }
        if is_denied_premise(env.clone(), name.clone(), true) {
            continue;
        }
        if crate::core::original_const_kind::was_originally_theorem(env.clone(), name.clone()) {
            out.push(Suggestion::mk(name, 1.0, lean_types::Option::none()));
        }
    }
    Ok(to_array(out))
}

/// `Lean.LibrarySuggestions.getSelectorImpl`: the registered selector's value, `none` when none is
/// registered or it does not evaluate to a `Selector`.
#[lean_obj::lean_export("Lean.LibrarySuggestions.getSelectorImpl", boxed)]
pub fn get_selector_impl(m: &mut MetaM<'_>) -> R<lean_types::Option<Closure>> {
    let env = m.env();
    let st = simple_ext_state(
        crate::lean_globals::lean::library_suggestions::basic::LIBRARY_SUGGESTIONS_EXT.get(),
        &env,
    );
    let Some(decl_name) = lean_types::Option::<Name>::from_obj(st).get().cloned() else {
        return Ok(lean_types::Option::none());
    };
    // `try evalConstCheck Selector ``Selector declName catch _ => return none`.
    let opts = m.options().clone();
    let r = crate::env::environment::eval_const_check(
        env,
        &opts,
        crate::data::vocab::closed::mk_name("Lean.LibrarySuggestions.Selector"),
        decl_name,
    );
    match lean_types::init::prelude::Except::<LString, Obj>::from_obj(r).view() {
        lean_types::init::prelude::ExceptView::Ok { a0 } => {
            Ok(lean_types::Option::some(Closure::from_obj(a0.clone())))
        }
        _ => Ok(lean_types::Option::none()),
    }
}

/// `Lean.LibrarySuggestions.select g c`: the registered selector's suggestions for `g`.
#[lean_obj::lean_export("Lean.LibrarySuggestions.select", boxed)]
pub fn select(
    m: &mut MetaM<'_>,
    g: lean_types::lean::expr::MVarId,
    c: Config,
) -> R<LArray<Suggestion>> {
    let Some(selector) = get_selector_impl(m)?.get().cloned().map(Value::into_obj) else {
        return crate::meta::imports::throw_error_meta(
            m,
            crate::core::rt::message::of_str(
                "No library suggestions engine registered. (Add `import Lean.LibrarySuggestions.Default` to use Lean's built-in engine, or use `set_library_suggestions` to configure a custom one.)",
            ),
        );
    };
    Ok(to_array(run_selector(m, &selector, &g, &c)?))
}

// ## The `suggestions` tactic

/// `{}`: the default `Config` (at most 100 suggestions, no caller, every suggestion kept, no hint).
fn default_config() -> Config {
    Config::mk(
        Nat::small(100),
        lean_types::Option::none(),
        always_true(),
        lean_types::Option::none(),
    )
}

/// `logInfo msg` at `MetaM`: runtime's (`crate::core::rt::log`).
fn log_info(m: &mut MetaM<'_>, msg: lean_types::lean::message::MessageData) -> R<()> {
    crate::core::rt::log::log_info(m, msg)
}

/// `Lean.LibrarySuggestions.evalSuggestions`: the registered selector's suggestions for the main
/// goal, logged (scores shown unless all are 1, flags in brackets); the goal is left unchanged.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.suggestions",
    decl = "Lean.LibrarySuggestions.evalSuggestions",
    lean_src = "Lean/LibrarySuggestions/Basic.lean:546"
)]
#[lean_obj::lean_export("Lean.LibrarySuggestions.evalSuggestions", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_suggestions(
    t: &mut lean_types::monad::TacticM<'_>,
    _stx: &lean_types::init::prelude::Syntax,
) -> R<()> {
    use crate::core::rt::message::{MessageData, of_format, of_str, of_text};
    crate::tactic::elab::tactic::basic::lift_meta_tactic1(t, |m, g| {
        let suggestions = select(m, g.clone(), default_config())?;
        let mut msg = of_str("Library suggestions:");
        let all_scores_one = suggestions.iter().all(|s| s.score() == 1.0);
        for s in suggestions.iter() {
            msg = MessageData::compose(
                msg,
                of_format(lean_types::init::data::format::basic::Format::line()),
            );
            msg = MessageData::compose(msg, of_str("  "));
            msg = MessageData::compose(
                msg,
                crate::data::vocab::message_format::of_const_name_port(s.name().clone(), false),
            );
            if !all_scores_one {
                // `m!" (score: {s.score})"`.
                let score = MessageData::compose(
                    MessageData::compose(of_str(" (score: "), of_text(&float_to_string(s.score()))),
                    of_str(")"),
                );
                msg = MessageData::compose(msg, score);
            }
            if let Some(flag) = s.flag().get() {
                // `m!" [{flag}]"`.
                let f = MessageData::compose(
                    MessageData::compose(
                        of_str(" ["),
                        crate::core::rt::message::of_text_string(flag.clone()),
                    ),
                    of_str("]"),
                );
                msg = MessageData::compose(msg, f);
            }
        }
        log_info(m, msg)?;
        Ok(Some(g))
    })
}

/// `Float.toString` (`lean_float_to_string`): `NaN`, `inf`, `-inf`, else `std::to_string`'s `%f`.
fn float_to_string(x: f64) -> String {
    if x.is_nan() {
        "NaN".to_string()
    } else if x.is_infinite() {
        if x > 0.0 { "inf" } else { "-inf" }.to_string()
    } else {
        format!("{x:.6}")
    }
}

// ## The `set_library_suggestions` command

/// `logWarning msg` in `CommandElabM`: runtime's (`crate::core::rt::log`, with `CommandElabM`'s
/// instances).
fn log_warning_cmd(
    m: &mut lean_types::monad::CommandM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Result<Obj, Exception> {
    crate::core::rt::log::log_warning(m, msg).map(|()| Obj::boxed(0))
}

/// `Lean.LibrarySuggestions.elabSetLibrarySuggestions`: `set_library_suggestions selector` elaborates
/// `@[library_suggestions] public meta def _librarySuggestions : Selector := selector` (the name
/// hygienic), warning first when `Lean.LibrarySuggestions.Basic` is not imported.
#[lean_obj::builtin_command_elab(
    "Lean.setLibrarySuggestionsCmd",
    decl = "Lean.LibrarySuggestions.elabSetLibrarySuggestions",
    lean_src = "Lean/LibrarySuggestions/Basic.lean:535"
)]
#[lean_obj::lean_export("Lean.LibrarySuggestions.elabSetLibrarySuggestions", boxed)]
pub fn elab_set_library_suggestions(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> R<()> {
    use lean_types::init::prelude::{Preresolved, PreresolvedApi as _, Syntax, SyntaxApi as _};
    use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};

    use crate::elab::quot::{Quot, name as qn};
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &qn(&["Lean", "setLibrarySuggestionsCmd"]),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let selector = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::small(1));
    let env = m.with_state(|s| s.env().clone());
    let basic = qn(&["Lean", "LibrarySuggestions", "Basic"]);
    let header = crate::env::environment::header(&env);
    let imported = lean_types::compat::env_header_module_names(&header)
        .iter()
        .any(|n| n == &basic);
    if !imported {
        let msg = crate::core::rt::message::of_format(
            lean_types::init::data::format::basic::Format::text(LString::new(
                "Add `import Lean.LibrarySuggestions.Basic` before using the `set_library_suggestions` command.",
            )),
        );
        log_warning_cmd(m, msg)?;
    }
    // The quotation context (`MonadQuotation.getContext`): `quotContext?`, else the environment's
    // main module. `liftMacroM <| Macro.addMacroScope `_librarySuggestions` scopes the name in it too.
    let env = m.with_state(|s| s.env().clone());
    let scp = m.ctx().curr_macro_scope().clone();
    let r = m.ctx().r#ref().clone();
    let main_module = match m.ctx().quot_context_q().get() {
        Some(q) => q.clone(),
        None => crate::env::environment::main_module(&env),
    };
    let name = slean_init::core_data::init::prelude::add_macro_scope(
        main_module.clone(),
        qn(&["_librarySuggestions"]),
        scp.clone(),
    );
    let q = Quot::new(&r, main_module, scp);
    let cmd = |s: &str| qn(&["Lean", "Parser", "Command", s]);
    let null = || q.null(vec![]);
    let attr = q.node(
        qn(&["Lean", "Parser", "Term", "attrInstance"]),
        vec![
            q.node(qn(&["Lean", "Parser", "Term", "attrKind"]), vec![null()]),
            q.node(
                qn(&["Lean", "Parser", "Attr", "simple"]),
                vec![
                    q.ident_pre("library_suggestions", qn(&["library_suggestions"]), vec![]),
                    null(),
                ],
            ),
        ],
    );
    let attributes = q.node(
        qn(&["Lean", "Parser", "Term", "attributes"]),
        vec![q.atom("@["), q.null(vec![attr]), q.atom("]")],
    );
    let modifiers = q.node(
        cmd("declModifiers"),
        vec![
            null(),
            q.null(vec![attributes]),
            q.null(vec![q.node(cmd("public"), vec![q.atom("public")])]),
            null(),
            q.null(vec![q.node(cmd("meta"), vec![q.atom("meta")])]),
            null(),
            null(),
        ],
    );
    // `declId` without source information (`mkIdent name` is not quoted).
    let none_info = lean_types::init::prelude::SourceInfo::none();
    let decl_id = Syntax::node(
        none_info.clone(),
        cmd("declId"),
        LArray::from_vec(vec![
            Syntax::from_obj(slean_init::core_data::init::meta::defs::mk_ident(name).into_obj()),
            Syntax::node(
                none_info,
                crate::elab::quot::null_kind(),
                LArray::from_vec(vec![]),
            ),
        ]),
    );
    let selector_ty = qn(&["Lean", "LibrarySuggestions", "Selector"]);
    let ty = q.ident_pre(
        "Selector",
        qn(&["Selector"]),
        vec![
            Preresolved::decl(selector_ty.clone(), lean_types::List::nil()),
            Preresolved::namespace(selector_ty),
        ],
    );
    let sig = q.node(
        cmd("optDeclSig"),
        vec![
            null(),
            q.null(vec![q.node(
                qn(&["Lean", "Parser", "Term", "typeSpec"]),
                vec![q.atom(":"), ty],
            )]),
        ],
    );
    let val = q.node(
        cmd("declValSimple"),
        vec![
            q.atom(":="),
            selector,
            q.node(
                qn(&["Lean", "Parser", "Termination", "suffix"]),
                vec![null(), null()],
            ),
            null(),
        ],
    );
    let def = q.node(
        cmd("definition"),
        vec![q.atom("def"), decl_id, sig, val, null()],
    );
    let decl = q.node(cmd("declaration"), vec![modifiers, def]);
    crate::elab::command::elab_command(m, decl)?;
    Ok(())
}

/// A boxed `Float` (`lean_box_float`).
fn boxed_float(v: f64) -> lean_obj::Obj {
    use lean_types::containers::BoxedApi as _;
    lean_obj::Value::into_obj(lean_types::Boxed::<f64>::new(v))
}

/// `Selector.intersperse._closed_2._boxed_const_1`: `0.0` (`Float.ofScientific 0 true 1`, the
/// initial counts), boxed: a closed constant of the module's initializer.
#[lean_obj::lean_export(
    "Lean.LibrarySuggestions.Selector.intersperse._closed_2._boxed_const_1",
    module = "Lean.LibrarySuggestions.Basic"
)]
pub fn intersperse_closed_2_boxed_const_1() -> lean_obj::Obj {
    boxed_float(0.0)
}

/// `_librarySuggestions._closed_1._boxed_const_1` (Lean.LibrarySuggestions.Default):
/// `Float.ofScientific 15 true 1` (`1.5`), boxed.
#[lean_obj::lean_export(
    "Lean.LibrarySuggestions._librarySuggestions._closed_1._boxed_const_1._@.Lean.LibrarySuggestions.Default.2105568102._hygCtx._hyg.2",
    module = "Lean.LibrarySuggestions.Default"
)]
pub fn library_suggestions_default_closed_1_boxed_const_1() -> lean_obj::Obj {
    boxed_float(1.5)
}

/// `SineQuaNon.triggersOf._closed_0._boxed_const_1`: `default : Float` (`UInt64.toFloat 0`),
/// boxed.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.triggersOf._closed_0._boxed_const_1",
    module = "Lean.LibrarySuggestions.SineQuaNon"
)]
pub fn sine_qua_non_triggers_of_closed_0_boxed_const_1() -> lean_obj::Obj {
    boxed_float(0.0)
}

/// `SineQuaNon.sineQuaNonTriggerMap._closed_1._boxed_const_1`: `Float.ofScientific 30 true 1`
/// (`3.0`), boxed.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.sineQuaNonTriggerMap._closed_1._boxed_const_1",
    module = "Lean.LibrarySuggestions.SineQuaNon"
)]
pub fn sine_qua_non_trigger_map_closed_1_boxed_const_1() -> lean_obj::Obj {
    boxed_float(3.0)
}
