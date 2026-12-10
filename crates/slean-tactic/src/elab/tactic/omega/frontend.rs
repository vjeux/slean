//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Omega.Frontend` (Lean/Elab/Tactic/Omega/Frontend.lean):
//! collecting the facts of an `omega` problem.
//!
//! Not ported yet (the compiled originals run, called from here): `asLinearCombo` and its
//! helpers, `formatErrorMessage`, `splitDisjunction`, `omegaImpl`, `omega`, `omegaTactic` and
//! `evalOmega`.

use crate::calls;
use lean_calls::lean::elab::tactic::omega::frontend as orig;
use lean_obj::closure::Closure;
use lean_obj::{Int, LeanStatic, Nat, Obj, Value};
use lean_types::init::meta::defs::OmegaConfigApi;
use lean_types::init::omega::linear_combo::LinearComboApi;
use lean_types::init::prelude::{BEq, Hashable, Name};
use lean_types::lean::elab::tactic::omega::frontend::{MetaProblem, MetaProblemApi};
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::{MetaM, OmegaFamily, OmegaM};
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_core::rt::views::ExprExt;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;

macro_rules! names {
    ($($s:ident = [$($p:literal),*];)*) => {
        $(static $s: LeanStatic<Name> = LeanStatic::new();)*
        /// The module's closed terms, built once at initialization.
        pub fn init() {
            $($s.set(dotted(&[$($p),*]));)*
        }
    };
}

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(crate::names::anonymous(), |n, s| {
        Name::str(n, lean_obj::LString::new(s))
    })
}

names! {
    N_NAT_SUCC = ["Nat", "succ"];
    N_HADD = ["HAdd", "hAdd"];
    N_NAT = ["Nat"];
    N_INT = ["Int"];
    N_FIN = ["Fin"];
    N_EQ = ["Eq"];
    N_LE = ["LE", "le"];
    N_LT = ["LT", "lt"];
    N_GT = ["GT", "gt"];
    N_GE = ["GE", "ge"];
    N_NE = ["Ne"];
    N_DVD = ["Dvd", "dvd"];
    N_NOT = ["Not"];
    N_PROD_LEX = ["Prod", "Lex"];
    N_AND = ["And"];
    N_OR = ["Or"];
    N_IFF = ["Iff"];
    N_EXISTS = ["Exists"];
    N_SUBTYPE = ["Subtype"];
    N_PROP_DECIDABLE = ["Classical", "propDecidable"];
    N_AND_NOT_OF_NOT_IMP = ["Lean", "Omega", "Decidable", "and_not_of_not_imp"];
    N_NAT_LE_OF_NOT_LT = ["Nat", "le_of_not_lt"];
    N_INT_LE_OF_NOT_LT = ["Lean", "Omega", "Int", "le_of_not_lt"];
    N_FIN_LE_OF_NOT_LT = ["Lean", "Omega", "Fin", "le_of_not_lt"];
    N_NAT_LT_OF_NOT_LE = ["Nat", "lt_of_not_le"];
    N_INT_LT_OF_NOT_LE = ["Lean", "Omega", "Int", "lt_of_not_le"];
    N_FIN_LT_OF_NOT_LE = ["Lean", "Omega", "Fin", "lt_of_not_le"];
    N_NAT_LT_OR_GT_OF_NE = ["Nat", "lt_or_gt_of_ne"];
    N_INT_LT_OR_GT_OF_NE = ["Int", "lt_or_gt_of_ne"];
    N_FIN_LT_OR_GT_OF_NE = ["Lean", "Omega", "Fin", "lt_or_gt_of_ne"];
    N_NAT_EMOD_POS_OF_NOT_DVD = ["Nat", "emod_pos_of_not_dvd"];
    N_INT_EMOD_POS_OF_NOT_DVD = ["Int", "emod_pos_of_not_dvd"];
    N_PROD_OF_NOT_LEX = ["Lean", "Omega", "Prod", "of_not_lex"];
    N_OF_NOT_NOT = ["Decidable", "of_not_not"];
    N_OR_NOT_NOT_OF_NOT_AND = ["Lean", "Omega", "Decidable", "or_not_not_of_not_and"];
    N_AND_NOT_NOT_OF_NOT_OR = ["Lean", "Omega", "and_not_not_of_not_or"];
    N_AND_NOT_OR_NOT_AND_OF_NOT_IFF = ["Lean", "Omega", "Decidable", "and_not_or_not_and_of_not_iff"];
    N_NOT_OR_OF_IMP = ["Decidable", "not_or_of_imp"];
    N_INT_SUB_EQ_ZERO_OF_EQ = ["Int", "sub_eq_zero_of_eq"];
    N_INT_OF_NAT_CONGR = ["Lean", "Omega", "Int", "ofNat_congr"];
    N_FIN_VAL_CONGR = ["Fin", "val_congr"];
    N_INT_SUB_NONNEG_OF_LE = ["Int", "sub_nonneg_of_le"];
    N_INT_OF_NAT_LE_OF_LE = ["Lean", "Omega", "Int", "ofNat_le_of_le"];
    N_FIN_VAL_LE_OF_LE = ["Fin", "val_le_of_le"];
    N_INT_ADD_ONE_LE_OF_LT = ["Int", "add_one_le_of_lt"];
    N_INT_OF_NAT_LT_OF_LT = ["Lean", "Omega", "Int", "ofNat_lt_of_lt"];
    N_FIN_VAL_ADD_ONE_LE_OF_LT = ["Fin", "val_add_one_le_of_lt"];
    N_INT_LT_OF_GT = ["Lean", "Omega", "Int", "lt_of_gt"];
    N_NAT_LT_OF_GT = ["Lean", "Omega", "Nat", "lt_of_gt"];
    N_FIN_VAL_ADD_ONE_LE_OF_GT = ["Fin", "val_add_one_le_of_gt"];
    N_INT_LE_OF_GE = ["Lean", "Omega", "Int", "le_of_ge"];
    N_NAT_LE_OF_GE = ["Lean", "Omega", "Nat", "le_of_ge"];
    N_FIN_VAL_LE_OF_GE = ["Fin", "val_le_of_ge"];
    N_INT_EMOD_EQ_ZERO_OF_DVD = ["Int", "emod_eq_zero_of_dvd"];
    N_NAT_MOD_EQ_ZERO_OF_DVD = ["Nat", "mod_eq_zero_of_dvd"];
    N_PROD_OF_LEX = ["Lean", "Omega", "Prod", "of_lex"];
    N_AND_LEFT = ["And", "left"];
    N_AND_RIGHT = ["And", "right"];
    N_EXISTS_CHOOSE_SPEC = ["Exists", "choose_spec"];
    N_SUBTYPE_PROPERTY = ["Subtype", "property"];
    N_AND_OR_NOT_AND_NOT_OF_IFF = ["Lean", "Omega", "Decidable", "and_or_not_and_not_of_iff"];
    N_LE_OF_LE_OF_EQ = ["le_of_le_of_eq"];
    N_TRACE_OMEGA = ["omega"];
}

fn cnst(n: &LeanStatic<Name>, us: Vec<Level>) -> Expr {
    Expr::r#const(n.get().clone(), List::from_vec(us))
}

fn app(n: &LeanStatic<Name>, args: Vec<Expr>) -> Expr {
    args.into_iter().fold(cnst(n, vec![]), Expr::app)
}

fn prop_decidable(p: &Expr) -> Expr {
    Expr::app(cnst(&N_PROP_DECIDABLE, vec![]), p.clone())
}

/// `match_expr e with | f a₁ … aₙ => …`: the arguments when `e`, its annotations cleaned up at
/// each application, is `f` applied to exactly `n` arguments.
fn match_app(e: &Expr, f: &LeanStatic<Name>, n: usize) -> Option<Vec<Expr>> {
    let mut e = lean_calls::lean::expr::cleanup_annotations(e.clone());
    let mut args = Vec::with_capacity(n);
    for _ in 0..n {
        let (fun, arg) = match e.view() {
            ExprView::App { r#fn, arg } => (r#fn.clone(), arg.clone()),
            _ => return None,
        };
        args.push(arg);
        e = lean_calls::lean::expr::cleanup_annotations(fun);
    }
    match e.view() {
        ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, f.get()) => {
            args.reverse();
            Some(args)
        }
        _ => None,
    }
}

/// `match_expr α with | Int` and friends: which of `Nat`, `Int` or `Fin n` the type is.
enum Ty {
    Nat,
    Int,
    Fin(Expr),
    Other,
}

fn ty_of(a: &Expr) -> Ty {
    if match_app(a, &N_NAT, 0).is_some() {
        Ty::Nat
    } else if match_app(a, &N_INT, 0).is_some() {
        Ty::Int
    } else if let Some(args) = match_app(a, &N_FIN, 1) {
        Ty::Fin(args[0].clone())
    } else {
        Ty::Other
    }
}

/// `succ? e`: `n` for `n.succ` or `n + 1`.
pub fn succ_q(e: &Expr) -> Option<Expr> {
    let f = e.get_app_fn();
    let args = e.get_app_args();
    let ExprView::Const { decl_name, .. } = f.view() else {
        return None;
    };
    if calls::name_beq(decl_name, N_NAT_SUCC.get()) && args.len() == 1 {
        return Some(args[0].clone());
    }
    if calls::name_beq(decl_name, N_HADD.get()) && args.len() == 6 {
        let one = {
            let inst = lean_calls::lean::to_expr::INST_TO_EXPR_NAT.get();
            Expr::from_obj(
                Closure::from_obj(lean_types::lean::to_expr::ToExprApi::to_expr(inst).clone())
                    .apply1(Nat::small(1).into_obj()),
            )
        };
        return if calls::expr_eqv(&args[5], &one) {
            Some(args[4].clone())
        } else {
            None
        };
    }
    None
}

fn meta<'m, 'a>(m: &'m mut OmegaM<'a>) -> &'m mut MetaM<'a> {
    m.inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut()
}

fn is_prop(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    calls::is_prop(m, e.clone())
}

/// `MetaProblem.pushNot h P`: a more useful fact from `h : ¬ P`.
pub fn push_not(m: &mut MetaM<'_>, h: &Expr, p: &Expr) -> MetaResult<Option<Expr>> {
    let p = lean_calls::lean::meta::basic::whnf_r(m, p.clone())?;
    slean_core::rt::trace::trace(m, N_TRACE_OMEGA.get(), || {
        slean_core::m!("pushing negation: ", p.clone())
    })?;
    match p.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (t, b) = (binder_type.clone(), body.clone());
            let tp = is_prop(m, &t)?;
            let bp = is_prop(m, &b)?;
            if tp && bp {
                Ok(Some(app(
                    &N_AND_NOT_OF_NOT_IMP,
                    vec![t.clone(), b, prop_decidable(&t), h.clone()],
                )))
            } else {
                Ok(None)
            }
        }
        ExprView::App { .. } => {
            let h = h.clone();
            if let Some(a) = match_app(&p, &N_LT, 4) {
                let (x, y) = (a[2].clone(), a[3].clone());
                return Ok(match ty_of(&a[0]) {
                    Ty::Nat => Some(app(&N_NAT_LE_OF_NOT_LT, vec![x, y, h])),
                    Ty::Int => Some(app(&N_INT_LE_OF_NOT_LT, vec![x, y, h])),
                    Ty::Fin(n) => Some(app(&N_FIN_LE_OF_NOT_LT, vec![n, x, y, h])),
                    Ty::Other => None,
                });
            }
            if let Some(a) = match_app(&p, &N_LE, 4) {
                let (x, y) = (a[2].clone(), a[3].clone());
                return Ok(match ty_of(&a[0]) {
                    Ty::Nat => Some(app(&N_NAT_LT_OF_NOT_LE, vec![x, y, h])),
                    Ty::Int => Some(app(&N_INT_LT_OF_NOT_LE, vec![x, y, h])),
                    Ty::Fin(n) => Some(app(&N_FIN_LT_OF_NOT_LE, vec![n, x, y, h])),
                    Ty::Other => None,
                });
            }
            if let Some(a) = match_app(&p, &N_EQ, 3) {
                let (x, y) = (a[1].clone(), a[2].clone());
                return Ok(match ty_of(&a[0]) {
                    Ty::Nat => Some(app(&N_NAT_LT_OR_GT_OF_NE, vec![x, y, h])),
                    Ty::Int => Some(app(&N_INT_LT_OR_GT_OF_NE, vec![x, y, h])),
                    Ty::Fin(n) => Some(app(&N_FIN_LT_OR_GT_OF_NE, vec![n, x, y, h])),
                    Ty::Other => None,
                });
            }
            if let Some(a) = match_app(&p, &N_DVD, 4) {
                let (k, x) = (a[2].clone(), a[3].clone());
                return Ok(match ty_of(&a[0]) {
                    Ty::Nat => Some(app(&N_NAT_EMOD_POS_OF_NOT_DVD, vec![k, x, h])),
                    Ty::Int => Some(app(&N_INT_EMOD_POS_OF_NOT_DVD, vec![k, x, h])),
                    _ => None,
                });
            }
            if match_app(&p, &N_PROD_LEX, 6).is_some() {
                return Ok(Some(calls::mk_app_m(m, N_PROD_OF_NOT_LEX.get(), &[h])?));
            }
            if let Some(a) = match_app(&p, &N_NOT, 1) {
                let q = a[0].clone();
                return Ok(Some(app(
                    &N_OF_NOT_NOT,
                    vec![q.clone(), prop_decidable(&q), h],
                )));
            }
            if let Some(a) = match_app(&p, &N_AND, 2) {
                let (x, y) = (a[0].clone(), a[1].clone());
                return Ok(Some(app(
                    &N_OR_NOT_NOT_OF_NOT_AND,
                    vec![
                        x.clone(),
                        y.clone(),
                        prop_decidable(&x),
                        prop_decidable(&y),
                        h,
                    ],
                )));
            }
            if let Some(a) = match_app(&p, &N_OR, 2) {
                return Ok(Some(app(
                    &N_AND_NOT_NOT_OF_NOT_OR,
                    vec![a[0].clone(), a[1].clone(), h],
                )));
            }
            if let Some(a) = match_app(&p, &N_IFF, 2) {
                let (x, y) = (a[0].clone(), a[1].clone());
                return Ok(Some(app(
                    &N_AND_NOT_OR_NOT_AND_OF_NOT_IFF,
                    vec![
                        x.clone(),
                        y.clone(),
                        prop_decidable(&x),
                        prop_decidable(&y),
                        h,
                    ],
                )));
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

/// `Expr`'s `BEq` and `Hashable` instances, as closures (`Expr.eqv`, `Expr.hash`).
fn expr_beq() -> BEq<Expr> {
    BEq::from_obj(
        Closure::from_fn(2, |mut args| {
            let b = Expr::from_obj(args.pop().unwrap());
            let a = Expr::from_obj(args.pop().unwrap());
            Obj::boxed(calls::expr_eqv(&a, &b) as usize)
        })
        .into_obj(),
    )
}

fn expr_hashable() -> Hashable<Expr> {
    Hashable::from_obj(
        Closure::from_fn(1, |mut args| {
            use lean_types::BoxedApi;
            let a = Expr::from_obj(args.pop().unwrap());
            lean_types::Boxed::<u64>::new(lean_calls::lean::expr::hash_ex(a)).into_obj()
        })
        .into_obj(),
    )
}

fn processed_contains(set: &HashSet<Expr>, e: &Expr) -> bool {
    lean_calls::lean_std::data::hash_set::basic::contains(
        expr_beq(),
        expr_hashable(),
        set,
        e.clone(),
    )
}

fn processed_insert(set: HashSet<Expr>, e: Expr) -> HashSet<Expr> {
    lean_calls::lean_std::data::hash_set::basic::insert(expr_beq(), expr_hashable(), set, e)
}

/// The facts a new linear combination brings, minus the processed ones, before `facts`.
fn new_facts(p: &MetaProblem, facts: &List<Expr>) -> List<Expr> {
    let mut v: Vec<Expr> = facts
        .iter()
        .filter(|f| !processed_contains(p.processed_facts(), f))
        .cloned()
        .collect();
    v.extend(p.facts().iter().cloned());
    List::from_vec(v)
}

fn lc_string(lc: &lean_types::init::omega::linear_combo::LinearCombo) -> String {
    let inst = lean_calls::init::omega::linear_combo::INST_TO_STRING.get();
    let s = Closure::from_obj(
        lean_types::init::data::to_string::basic::ToStringApi::to_string(inst).clone(),
    )
    .apply1(lc.clone().into_obj());
    lean_obj::LString::from_obj(s).as_str().to_string()
}

/// Runs an `OmegaM Expr` closure.
fn run_proof(m: &mut OmegaM<'_>, prf: &Obj) -> Result<Expr, Obj> {
    Closure::from_obj(prf.clone())
        .call(m, Vec::new())
        .map(Expr::from_obj)
}

/// `MetaProblem.addIntEquality p h x` (`h : x = 0`).
pub fn add_int_equality(
    m: &mut OmegaM<'_>,
    p: MetaProblem,
    h: Expr,
    x: Expr,
) -> MetaResult<MetaProblem> {
    let r = orig::as_linear_combo(m, x)?;
    let (lc, prf, facts) = (
        r.fst().clone(),
        r.snd().fst().clone(),
        r.snd().snd().clone(),
    );
    let new = new_facts(&p, &facts);
    slean_core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
        slean_core::m!(
            "Adding proof of ",
            calls::string_to_message_data(&lc_string(&lc)),
            " = 0"
        )
    })?;
    let proof = Closure::from_monadic_fn::<OmegaFamily>(0, move |m, _| {
        let pr = run_proof(m, &prf)?;
        let meta = m
            .inner_mut()
            .inner_mut()
            .inner_mut()
            .inner_mut()
            .inner_mut();
        let symm =
            lean_calls::lean::meta::app_builder::mk_eq_symm(meta, pr).map_err(|e| e.into_obj())?;
        lean_calls::lean::meta::app_builder::mk_eq_trans(meta, symm, h.clone())
            .map(|e| e.into_obj())
            .map_err(|e| e.into_obj())
    });
    let problem = super::core::add_equality(
        p.problem().clone(),
        lc.r#const().clone(),
        lc.coeffs().clone(),
        Some(proof.into_obj()),
    );
    let problem = super::core::solve_equalities(m, problem)?;
    Ok(p.with_facts(new).with_problem(problem))
}

/// `MetaProblem.addIntInequality p h y` (`h : 0 ≤ y`).
pub fn add_int_inequality(
    m: &mut OmegaM<'_>,
    p: MetaProblem,
    h: Expr,
    y: Expr,
) -> MetaResult<MetaProblem> {
    let r = orig::as_linear_combo(m, y)?;
    let (lc, prf, facts) = (
        r.fst().clone(),
        r.snd().fst().clone(),
        r.snd().snd().clone(),
    );
    let new = new_facts(&p, &facts);
    slean_core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
        slean_core::m!(
            "Adding proof of ",
            calls::string_to_message_data(&lc_string(&lc)),
            " ≥ 0"
        )
    })?;
    let proof = Closure::from_monadic_fn::<OmegaFamily>(0, move |m, _| {
        let pr = run_proof(m, &prf)?;
        let meta = m
            .inner_mut()
            .inner_mut()
            .inner_mut()
            .inner_mut()
            .inner_mut();
        calls::mk_app_m(meta, N_LE_OF_LE_OF_EQ.get(), &[h.clone(), pr])
            .map(|e| e.into_obj())
            .map_err(|e| e.into_obj())
    });
    let problem = super::core::add_inequality(
        p.problem().clone(),
        lc.r#const().clone(),
        lc.coeffs().clone(),
        Some(proof.into_obj()),
    );
    let problem = super::core::solve_equalities(m, problem)?;
    Ok(p.with_facts(new).with_problem(problem))
}

/// `MetaProblem.addFact p h`: the facts `h` gives, with how many were found.
pub fn add_fact(m: &mut OmegaM<'_>, p: MetaProblem, h: Expr) -> MetaResult<(MetaProblem, Nat)> {
    use lean_types::lean::elab::tactic::omega::core::ProblemApi;
    if !p.problem().possible() {
        return Ok((p, Nat::small(0)));
    }
    let t = {
        let mm = meta(m);
        let ty = slean_meta::basic::MetaOps::infer_type(mm, h.clone())?;
        let ty = lean_calls::lean::meta::basic::whnf_r(mm, ty)?;
        mm.instantiate_mvars(ty)
    };
    slean_core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
        slean_core::m!("adding fact: ", t.clone())
    })?;
    let zero = || Nat::small(0);
    match t.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (x, y) = (binder_type.clone(), body.clone());
            let ok = lean_calls::lean::expr::is_arrow(&t)
                && is_prop(meta(m), &x)?
                && is_prop(meta(m), &y)?;
            if ok {
                return add_fact(
                    m,
                    p,
                    app(&N_NOT_OR_OF_IMP, vec![x.clone(), y, prop_decidable(&x), h]),
                );
            }
            slean_core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
                calls::string_to_message_data(
                    "rejecting forall: it's not an arrow, or not propositional",
                )
            })?;
            Ok((p, zero()))
        }
        ExprView::App { .. } => {
            if let Some(a) = match_app(&t, &N_EQ, 3) {
                let (x, y) = (a[1].clone(), a[2].clone());
                return match ty_of(&a[0]) {
                    Ty::Int => {
                        if lean_calls::lean::expr::int_q(y.clone())
                            .get()
                            .is_some_and(|i| i == &Int::from_i64(0))
                        {
                            Ok((add_int_equality(m, p, h, x)?, Nat::small(1)))
                        } else {
                            add_fact(m, p, app(&N_INT_SUB_EQ_ZERO_OF_EQ, vec![x, y, h]))
                        }
                    }
                    Ty::Nat => add_fact(m, p, app(&N_INT_OF_NAT_CONGR, vec![x, y, h])),
                    Ty::Fin(n) => add_fact(m, p, app(&N_FIN_VAL_CONGR, vec![n, x, y, h])),
                    Ty::Other => Ok((p, zero())),
                };
            }
            if let Some(a) = match_app(&t, &N_LE, 4) {
                let (x, y) = (a[2].clone(), a[3].clone());
                return match ty_of(&a[0]) {
                    Ty::Int => {
                        if lean_calls::lean::expr::int_q(x.clone())
                            .get()
                            .is_some_and(|i| i == &Int::from_i64(0))
                        {
                            Ok((add_int_inequality(m, p, h, y)?, Nat::small(1)))
                        } else {
                            add_fact(m, p, app(&N_INT_SUB_NONNEG_OF_LE, vec![y, x, h]))
                        }
                    }
                    Ty::Nat => add_fact(m, p, app(&N_INT_OF_NAT_LE_OF_LE, vec![x, y, h])),
                    Ty::Fin(n) => add_fact(m, p, app(&N_FIN_VAL_LE_OF_LE, vec![n, x, y, h])),
                    Ty::Other => Ok((p, zero())),
                };
            }
            let rel = |m: &mut OmegaM<'_>,
                       p: MetaProblem,
                       a: Vec<Expr>,
                       int: &LeanStatic<Name>,
                       nat: &LeanStatic<Name>,
                       fin: Option<&LeanStatic<Name>>,
                       h: Expr|
             -> MetaResult<(MetaProblem, Nat)> {
                let (x, y) = (a[a.len() - 2].clone(), a[a.len() - 1].clone());
                match ty_of(&a[0]) {
                    Ty::Int => add_fact(m, p, app(int, vec![x, y, h])),
                    Ty::Nat => add_fact(m, p, app(nat, vec![x, y, h])),
                    Ty::Fin(n) => match fin {
                        Some(fin) => add_fact(m, p, app(fin, vec![n, x, y, h])),
                        None => Ok((p, Nat::small(0))),
                    },
                    Ty::Other => Ok((p, Nat::small(0))),
                }
            };
            if let Some(a) = match_app(&t, &N_LT, 4) {
                return rel(
                    m,
                    p,
                    a,
                    &N_INT_ADD_ONE_LE_OF_LT,
                    &N_INT_OF_NAT_LT_OF_LT,
                    Some(&N_FIN_VAL_ADD_ONE_LE_OF_LT),
                    h,
                );
            }
            if let Some(a) = match_app(&t, &N_GT, 4) {
                return rel(
                    m,
                    p,
                    a,
                    &N_INT_LT_OF_GT,
                    &N_NAT_LT_OF_GT,
                    Some(&N_FIN_VAL_ADD_ONE_LE_OF_GT),
                    h,
                );
            }
            if let Some(a) = match_app(&t, &N_GE, 4) {
                return rel(
                    m,
                    p,
                    a,
                    &N_INT_LE_OF_GE,
                    &N_NAT_LE_OF_GE,
                    Some(&N_FIN_VAL_LE_OF_GE),
                    h,
                );
            }
            if let Some(a) = match_app(&t, &N_NE, 3) {
                return rel(
                    m,
                    p,
                    a,
                    &N_INT_LT_OR_GT_OF_NE,
                    &N_NAT_LT_OR_GT_OF_NE,
                    None,
                    h,
                );
            }
            if let Some(a) = match_app(&t, &N_DVD, 4) {
                return rel(
                    m,
                    p,
                    a,
                    &N_INT_EMOD_EQ_ZERO_OF_DVD,
                    &N_NAT_MOD_EQ_ZERO_OF_DVD,
                    None,
                    h,
                );
            }
            if let Some(a) = match_app(&t, &N_NOT, 1) {
                return match push_not(meta(m), &h, &a[0])? {
                    None => Ok((p, zero())),
                    Some(h2) => add_fact(m, p, h2),
                };
            }
            if match_app(&t, &N_PROD_LEX, 6).is_some() {
                let h2 = calls::mk_app_m(meta(m), N_PROD_OF_LEX.get(), &[h])?;
                return add_fact(m, p, h2);
            }
            if let Some(a) = match_app(&t, &N_AND, 2) {
                let (t1, t2) = (a[0].clone(), a[1].clone());
                let (p1, n1) = add_fact(
                    m,
                    p,
                    app(&N_AND_LEFT, vec![t1.clone(), t2.clone(), h.clone()]),
                )?;
                let (p2, n2) = add_fact(m, p1, app(&N_AND_RIGHT, vec![t1, t2, h]))?;
                return Ok((p2, n1.add(&n2)));
            }
            if let Some(a) = match_app(&t, &N_EXISTS, 2) {
                let u = calls::get_level(meta(m), a[0].clone())?;
                let pf = [a[0].clone(), a[1].clone(), h]
                    .into_iter()
                    .fold(cnst(&N_EXISTS_CHOOSE_SPEC, vec![u]), Expr::app);
                return add_fact(m, p, pf);
            }
            if let Some(a) = match_app(&t, &N_SUBTYPE, 2) {
                let u = calls::get_level(meta(m), a[0].clone())?;
                let pf = [a[0].clone(), a[1].clone(), h]
                    .into_iter()
                    .fold(cnst(&N_SUBTYPE_PROPERTY, vec![u]), Expr::app);
                return add_fact(m, p, pf);
            }
            if let Some(a) = match_app(&t, &N_IFF, 2) {
                let (p1, p2) = (a[0].clone(), a[1].clone());
                return add_fact(
                    m,
                    p,
                    app(
                        &N_AND_OR_NOT_AND_NOT_OF_IFF,
                        vec![p1, p2.clone(), prop_decidable(&p2), h],
                    ),
                );
            }
            if match_app(&t, &N_OR, 2).is_some() {
                if super::omega_m::cfg(m).split_disjunctions() {
                    let ds = p.disjunctions().clone();
                    let ds = if ds.iter().any(|d| calls::expr_eqv(d, &h)) {
                        ds
                    } else {
                        List::cons(h, ds)
                    };
                    return Ok((p.with_disjunctions(ds), Nat::small(1)));
                }
                return Ok((p, zero()));
            }
            Ok((p, zero()))
        }
        _ => Ok((p, zero())),
    }
}

/// `MetaProblem.processFacts p`: every pending fact processed, with how many new facts were
/// found.
pub fn process_facts(m: &mut OmegaM<'_>, mut p: MetaProblem) -> MetaResult<(MetaProblem, Nat)> {
    let mut total = Nat::small(0);
    loop {
        let facts: Vec<Expr> = p.facts().iter().cloned().collect();
        let Some((h, rest)) = facts.split_first() else {
            return Ok((p, total));
        };
        let rest = List::from_vec(rest.to_vec());
        if processed_contains(p.processed_facts(), h) {
            p = p.with_facts(rest);
            continue;
        }
        let processed = processed_insert(p.processed_facts().clone(), h.clone());
        let (p1, n1) = add_fact(
            m,
            p.with_facts(rest).with_processed_facts(processed),
            h.clone(),
        )?;
        total = total.add(&n1);
        p = p1;
    }
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    pub fn succ_q(e: Expr) -> lean_types::Option<Expr> {
        crate::init_ports();
        lean_types::Option::from_option(super::succ_q(&e))
    }

    pub fn push_not(m: &mut MetaM<'_>, h: Expr, p: Expr) -> MetaResult<lean_types::Option<Expr>> {
        crate::init_ports();
        Ok(lean_types::Option::from_option(super::push_not(m, &h, &p)?))
    }

    pub fn add_int_equality(
        m: &mut OmegaM<'_>,
        p: MetaProblem,
        h: Expr,
        x: Expr,
    ) -> MetaResult<MetaProblem> {
        crate::init_ports();
        super::add_int_equality(m, p, h, x)
    }

    pub fn add_int_inequality(
        m: &mut OmegaM<'_>,
        p: MetaProblem,
        h: Expr,
        y: Expr,
    ) -> MetaResult<MetaProblem> {
        crate::init_ports();
        super::add_int_inequality(m, p, h, y)
    }

    pub fn add_fact(
        m: &mut OmegaM<'_>,
        p: MetaProblem,
        h: Expr,
    ) -> MetaResult<Prod<MetaProblem, Nat>> {
        crate::init_ports();
        let (p, n) = super::add_fact(m, p, h)?;
        Ok(Prod::new(p, n))
    }

    pub fn process_facts(m: &mut OmegaM<'_>, p: MetaProblem) -> MetaResult<Prod<MetaProblem, Nat>> {
        crate::init_ports();
        let (p, n) = super::process_facts(m, p)?;
        Ok(Prod::new(p, n))
    }
}
