//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Omega.Frontend` (Lean/Elab/Tactic/Omega/Frontend.lean):
//! collecting the facts of an `omega` problem.
//!
//! Not ported yet (the compiled originals run, called from here): `asLinearCombo` and its
//! helpers, `formatErrorMessage`, `splitDisjunction`, `omegaImpl`, `omega`, `omegaTactic` and
//! `evalOmega`.

use super::ConstName;
use crate::core::rt::views::ExprExt;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, Nat, Obj, Value};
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

macro_rules! names {
    ($($s:ident = [$($p:literal),*];)*) => {
        $(static $s: super::ConstName = super::ConstName::new();)*
        /// The module's closed terms, built once at initialization.
        pub fn init() {
            $($s.set(dotted(&[$($p),*]));)*
        }
    };
}

fn dotted(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(crate::tactic::names::anonymous(), |n, s| {
            Name::str(n, lean_obj::LString::new(s))
        })
}

names! {
    N_NAT_SUCC = ["Nat", "succ"];
    N_HADD = ["HAdd", "hAdd"];
    N_NAT = ["Nat"];
    N_INT = ["Int"];
    N_INT_INST_DECIDABLE_EQ = ["Int", "instDecidableEq"];
    N_LIST_DECIDABLE_BALL = ["List", "decidableBAll"];
    N_INST_DECIDABLE_OR = ["instDecidableOr"];
    N_NAT_CAST_NAT_CAST = ["NatCast", "natCast"];
    N_INT_OF_NAT = ["Int", "ofNat"];
    N_INT_CAST = ["IntCast", "intCast"];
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
    N_INIT_OMEGA = ["Init", "Omega"];
    N_TERMINAL_TACTICS_AS_SORRY = ["debug", "terminalTacticsAsSorry"];
    K_OMEGA = ["Lean", "Parser", "Tactic", "omega"];
    K_OPT_CONFIG = ["Lean", "Parser", "Tactic", "optConfig"];
    N_H1 = ["h₁"];
    N_H2 = ["h₂"];
    N_OR_ELIM = ["Or", "elim"];
    N_FALSE = ["False"];
    N_LC_EVAL = ["Lean", "Omega", "LinearCombo", "eval"];
    N_LC_ADD_EVAL = ["Lean", "Omega", "LinearCombo", "add_eval"];
    N_LC_SUB_EVAL = ["Lean", "Omega", "LinearCombo", "sub_eval"];
    N_LC_NEG_EVAL = ["Lean", "Omega", "LinearCombo", "neg_eval"];
    N_LC_MUL_EVAL = ["Lean", "Omega", "LinearCombo", "mul_eval"];
    N_INT_ADD_CONGR = ["Lean", "Omega", "Int", "add_congr"];
    N_INT_SUB_CONGR = ["Lean", "Omega", "Int", "sub_congr"];
    N_INT_NEG_CONGR = ["Lean", "Omega", "Int", "neg_congr"];
    N_INT_MUL_CONGR = ["Lean", "Omega", "Int", "mul_congr"];
    N_COEFFS_IS_ZERO = ["Lean", "Omega", "Coeffs", "isZero"];
    N_HSUB = ["HSub", "hSub"];
    N_HMUL = ["HMul", "hMul"];
    N_HDIV = ["HDiv", "hDiv"];
    N_HMOD = ["HMod", "hMod"];
    N_HPOW = ["HPow", "hPow"];
    N_HSHL = ["HShiftLeft", "hShiftLeft"];
    N_HSHR = ["HShiftRight", "hShiftRight"];
    N_NEG_NEG = ["Neg", "neg"];
    N_MIN = ["Min", "min"];
    N_MAX = ["Max", "max"];
    N_NAT_CAST = ["Nat", "cast"];
    N_PROD_FST = ["Prod", "fst"];
    N_PROD_SND = ["Prod", "snd"];
    N_PROD_MK = ["Prod", "mk"];
    N_INT_NEG_SUCC = ["Int", "negSucc"];
    N_OF_NAT = ["OfNat", "ofNat"];
    N_INT_TO_NAT = ["Int", "toNat"];
    N_INT_NAT_ABS = ["Int", "natAbs"];
    N_FIN_VAL = ["Fin", "val"];
    N_INT_EMOD_DEF = ["Int", "emod_def"];
    N_INT_EDIV_ZERO = ["Int", "ediv_zero"];
    N_INT_EDIV_NEG = ["Int", "ediv_neg"];
    N_INT_MIN_DEF = ["Int", "min_def"];
    N_INT_MAX_DEF = ["Int", "max_def"];
    N_INT_POW_SUCC = ["Int", "pow_succ"];
    N_PROD_FST_MK = ["Lean", "Omega", "Prod", "fst_mk"];
    N_PROD_SND_MK = ["Lean", "Omega", "Prod", "snd_mk"];
    N_INT_NEG_SUCC_EQ = ["Int", "negSucc_eq"];
    N_INT_NAT_CAST_SUCC = ["Int", "natCast_succ"];
    N_INT_NAT_CAST_ADD = ["Int", "natCast_add"];
    N_INT_NAT_CAST_MUL = ["Int", "natCast_mul"];
    N_INT_OF_NAT_MUL_NONNEG = ["Lean", "Omega", "Int", "ofNat_mul_nonneg"];
    N_INT_NAT_CAST_EDIV = ["Int", "natCast_ediv"];
    N_INT_NAT_CAST_OF_NAT = ["Lean", "Omega", "Int", "natCast_ofNat"];
    N_INT_NAT_CAST_EMOD = ["Int", "natCast_emod"];
    N_INT_OF_NAT_SUB_SUB = ["Lean", "Omega", "Int", "ofNat_sub_sub"];
    N_INT_OF_NAT_POW = ["Lean", "Omega", "Int", "ofNat_pow"];
    N_INT_OF_NAT_FST_MK = ["Lean", "Omega", "Int", "ofNat_fst_mk"];
    N_INT_OF_NAT_SND_MK = ["Lean", "Omega", "Int", "ofNat_snd_mk"];
    N_INT_OF_NAT_MIN = ["Lean", "Omega", "Int", "ofNat_min"];
    N_INT_OF_NAT_MAX = ["Lean", "Omega", "Int", "ofNat_max"];
    N_INT_TO_NAT_EQ_MAX = ["Int", "toNat_eq_max"];
    N_INT_OF_NAT_SHL = ["Lean", "Omega", "Int", "ofNat_shiftLeft_eq"];
    N_INT_OF_NAT_SHR = ["Lean", "Omega", "Int", "ofNat_shiftRight_eq_div_pow"];
    N_INT_OF_NAT_NAT_ABS = ["Lean", "Omega", "Int", "ofNat_natAbs"];
    N_FIN_OF_NAT_VAL_ADD = ["Lean", "Omega", "Fin", "ofNat_val_add"];
    N_FIN_OF_NAT_VAL_MUL = ["Lean", "Omega", "Fin", "ofNat_val_mul"];
    N_FIN_OF_NAT_VAL_SUB = ["Lean", "Omega", "Fin", "ofNat_val_sub"];
    N_FIN_OF_NAT_VAL_NAT_CAST = ["Lean", "Omega", "Fin", "ofNat_val_natCast"];
}

fn cnst(n: &ConstName, us: Vec<Level>) -> Expr {
    n.expr(us)
}

fn app(n: &ConstName, args: Vec<Expr>) -> Expr {
    args.into_iter().fold(cnst(n, vec![]), Expr::app)
}

fn prop_decidable(p: &Expr) -> Expr {
    Expr::app(cnst(&N_PROP_DECIDABLE, vec![]), p.clone())
}

/// `match_expr e with | f a₁ … aₙ => …`: the arguments when `e`, its annotations cleaned up at
/// each application, is `f` applied to exactly `n` arguments.
fn match_app(e: &Expr, f: &ConstName, n: usize) -> Option<Vec<Expr>> {
    let mut e = crate::data::vocab::expr2::cleanup_annotations(e.clone());
    let mut args = Vec::with_capacity(n);
    for _ in 0..n {
        let (fun, arg) = match e.view() {
            ExprView::App { r#fn, arg } => (r#fn.clone(), arg.clone()),
            _ => return None,
        };
        args.push(arg);
        e = crate::data::vocab::expr2::cleanup_annotations(fun);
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

/// The type of a `match_expr α with | Int | Nat | Fin n` `do` element: as Lean's monadic
/// `match_expr` does, `α` is matched after `instantiateMVarsIfMVarApp`. An elaborated `x = y`
/// can carry its type as an assigned metavariable (a tactic `let`'s value, for one), and a
/// structural check alone then falls through to the `_` alternative.
fn ty_of(m: &mut MetaM<'_>, a: &Expr) -> Ty {
    let a = &crate::meta::offset::instantiate_mvars_if_mvar_app(m, a);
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
        let one = closed!({
            let inst = crate::lean_globals::lean::to_expr::INST_TO_EXPR_NAT.get();
            Expr::from_obj(
                Closure::from_obj(lean_types::lean::to_expr::ToExprApi::to_expr(inst).clone())
                    .apply1(Nat::small(1).into_obj()),
            )
        });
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
    let p = crate::meta::meta_basic::exports::whnf_r(m, p.clone())?;
    crate::core::rt::trace::trace(m, N_TRACE_OMEGA.get(), || {
        crate::m!("pushing negation: ", p.clone())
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
            let p = crate::meta::offset::instantiate_mvars_if_mvar_app(m, &p);
            if let Some(a) = match_app(&p, &N_LT, 4) {
                let (x, y) = (a[2].clone(), a[3].clone());
                return Ok(match ty_of(m, &a[0]) {
                    Ty::Nat => Some(app(&N_NAT_LE_OF_NOT_LT, vec![x, y, h])),
                    Ty::Int => Some(app(&N_INT_LE_OF_NOT_LT, vec![x, y, h])),
                    Ty::Fin(n) => Some(app(&N_FIN_LE_OF_NOT_LT, vec![n, x, y, h])),
                    Ty::Other => None,
                });
            }
            if let Some(a) = match_app(&p, &N_LE, 4) {
                let (x, y) = (a[2].clone(), a[3].clone());
                return Ok(match ty_of(m, &a[0]) {
                    Ty::Nat => Some(app(&N_NAT_LT_OF_NOT_LE, vec![x, y, h])),
                    Ty::Int => Some(app(&N_INT_LT_OF_NOT_LE, vec![x, y, h])),
                    Ty::Fin(n) => Some(app(&N_FIN_LT_OF_NOT_LE, vec![n, x, y, h])),
                    Ty::Other => None,
                });
            }
            if let Some(a) = match_app(&p, &N_EQ, 3) {
                let (x, y) = (a[1].clone(), a[2].clone());
                return Ok(match ty_of(m, &a[0]) {
                    Ty::Nat => Some(app(&N_NAT_LT_OR_GT_OF_NE, vec![x, y, h])),
                    Ty::Int => Some(app(&N_INT_LT_OR_GT_OF_NE, vec![x, y, h])),
                    Ty::Fin(n) => Some(app(&N_FIN_LT_OR_GT_OF_NE, vec![n, x, y, h])),
                    Ty::Other => None,
                });
            }
            if let Some(a) = match_app(&p, &N_DVD, 4) {
                let (k, x) = (a[2].clone(), a[3].clone());
                return Ok(match ty_of(m, &a[0]) {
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
            lean_types::Boxed::<u64>::new(crate::data::vocab::expr::hash_ex(a)).into_obj()
        })
        .into_obj(),
    )
}

fn processed_contains(set: &HashSet<Expr>, e: &Expr) -> bool {
    slean_init::core_data::lean_std::data::hash_set::basic::hash_set_contains(
        ::lean_obj::retype(expr_beq()),
        ::lean_obj::retype(expr_hashable()),
        ::lean_obj::retype_ref(set),
        ::lean_obj::retype(e.clone()),
    )
}

fn processed_insert(set: HashSet<Expr>, e: Expr) -> HashSet<Expr> {
    ::lean_obj::retype(
        slean_init::core_data::lean_std::data::hash_set::basic::hash_set_insert(
            ::lean_obj::retype(expr_beq()),
            ::lean_obj::retype(expr_hashable()),
            ::lean_obj::retype(set),
            ::lean_obj::retype(e),
        ),
    )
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
    let inst = slean_init::lean_globals::init::omega::linear_combo::INST_TO_STRING.get();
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
    let r = crate::tactic::elab::tactic::omega::frontend::exports::as_linear_combo(m, x)?;
    let (lc, prf, facts) = (
        r.fst().clone(),
        r.snd().fst().clone(),
        r.snd().snd().clone(),
    );
    let new = new_facts(&p, &facts);
    crate::core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
        crate::m!(
            "Adding proof of ",
            calls::string_to_message_data(&lc_string(&lc)),
            " = 0"
        )
    })?;
    let proof =
        Closure::from_monadic_fn_with::<OmegaFamily>(vec![prf, h.into_obj()], 0, |m, c, _| {
            let pr = run_proof(m, &c[0])?;
            let meta = m
                .inner_mut()
                .inner_mut()
                .inner_mut()
                .inner_mut()
                .inner_mut();
            let symm = crate::meta::app_builder::exports::mk_eq_symm(meta, pr)
                .map_err(|e| e.into_obj())?;
            crate::meta::app_builder::exports::mk_eq_trans(
                meta,
                symm,
                Expr::cast_ref(&c[1]).clone(),
            )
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
    let r = crate::tactic::elab::tactic::omega::frontend::exports::as_linear_combo(m, y)?;
    let (lc, prf, facts) = (
        r.fst().clone(),
        r.snd().fst().clone(),
        r.snd().snd().clone(),
    );
    let new = new_facts(&p, &facts);
    crate::core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
        crate::m!(
            "Adding proof of ",
            calls::string_to_message_data(&lc_string(&lc)),
            " ≥ 0"
        )
    })?;
    let proof =
        Closure::from_monadic_fn_with::<OmegaFamily>(vec![prf, h.into_obj()], 0, |m, c, _| {
            let pr = run_proof(m, &c[0])?;
            let meta = m
                .inner_mut()
                .inner_mut()
                .inner_mut()
                .inner_mut()
                .inner_mut();
            le_of_le_of_eq(meta, Expr::cast_ref(&c[1]).clone(), pr)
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
        let ty = crate::meta::basic::MetaOps::infer_type(mm, h.clone())?;
        let ty = crate::meta::meta_basic::exports::whnf_r(mm, ty)?;
        mm.instantiate_mvars(ty)
    };
    crate::core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
        crate::m!("adding fact: ", t.clone())
    })?;
    let zero = || Nat::small(0);
    match t.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (x, y) = (binder_type.clone(), body.clone());
            let ok = crate::data::vocab::expr::is_arrow(&t)
                && is_prop(meta(m), &x)?
                && is_prop(meta(m), &y)?;
            if ok {
                return add_fact(
                    m,
                    p,
                    app(&N_NOT_OR_OF_IMP, vec![x.clone(), y, prop_decidable(&x), h]),
                );
            }
            crate::core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
                calls::string_to_message_data(
                    "rejecting forall: it's not an arrow, or not propositional",
                )
            })?;
            Ok((p, zero()))
        }
        ExprView::App { .. } => {
            if let Some(a) = match_app(&t, &N_EQ, 3) {
                let (x, y) = (a[1].clone(), a[2].clone());
                return match ty_of(meta(m), &a[0]) {
                    Ty::Int => {
                        if crate::data::vocab::expr2::int_q(y.clone())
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
                return match ty_of(meta(m), &a[0]) {
                    Ty::Int => {
                        if crate::data::vocab::expr2::int_q(x.clone())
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
                       int: &ConstName,
                       nat: &ConstName,
                       fin: Option<&ConstName>,
                       h: Expr|
             -> MetaResult<(MetaProblem, Nat)> {
                let (x, y) = (a[a.len() - 2].clone(), a[a.len() - 1].clone());
                match ty_of(meta(m), &a[0]) {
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

// ---------------------------------------------------------------------------------------------
// `asLinearCombo`

type Lc = lean_types::init::omega::linear_combo::LinearCombo;

/// A linear combination, the `OmegaM Expr` closure proving that it evaluates to the expression
/// at the atoms, and the new facts.
type LcResult = (Lc, Obj, Vec<Expr>);

fn lc_to_expr(lc: &Lc) -> Expr {
    super::core::linear_combo_to_expr(lc)
}

/// `toExpr (c : Coeffs)`.
fn coeffs_to_expr(c: &List<Int>) -> Expr {
    super::core::coeffs_to_expr(c)
}

fn int_to_expr(i: &Int) -> Expr {
    let inst = crate::lean_globals::lean::to_expr::INST_TO_EXPR_INT.get();
    Expr::from_obj(
        Closure::from_obj(lean_types::lean::to_expr::ToExprApi::to_expr(inst).clone())
            .apply1(i.clone().into_obj()),
    )
}

fn nat_to_expr(n: &Nat) -> Expr {
    let inst = crate::lean_globals::lean::to_expr::INST_TO_EXPR_NAT.get();
    Expr::from_obj(
        Closure::from_obj(lean_types::lean::to_expr::ToExprApi::to_expr(inst).clone())
            .apply1(n.clone().into_obj()),
    )
}

/// An `OmegaM Expr` closure running `f` over the Lean values `caps` (the closure's own fixed
/// arguments, spec 003 FR13).
fn proof_fn_with<F>(caps: Vec<Obj>, f: F) -> Obj
where
    F: Fn(&mut OmegaM<'_>, &[Obj]) -> Result<Expr, Obj> + Send + Sync + 'static,
{
    // In a caching run, recorded with its content ([`super::proof_cache::proof_digest`]).
    let site = std::any::TypeId::of::<F>();
    let recorded = super::proof_cache::active().then(|| caps.clone());
    let f = move |m: &mut OmegaM<'_>, caps: &[Obj]| shared_proof(m, caps, &f);
    // A closure holds at most 15 captures and arguments and an `OmegaM` action takes 10 of
    // them, so more than 5 captures travel in one array.
    let closure = if caps.len() <= 5 {
        Closure::from_monadic_fn_with::<OmegaFamily>(caps, 0, move |m, caps, _| {
            f(m, caps).map(|e| e.into_obj())
        })
        .into_obj()
    } else {
        let packed = LArray::<Obj>::from_vec(caps).into_obj();
        Closure::from_monadic_fn_with::<OmegaFamily>(vec![packed], 0, move |m, c, _| {
            let caps: Vec<Obj> = LArray::<Obj>::cast_ref(&c[0]).iter().cloned().collect();
            f(m, &caps).map(|e| e.into_obj())
        })
        .into_obj()
    };
    if let Some(caps) = recorded {
        super::proof_cache::register_proof(&closure, site, &caps);
    }
    closure
}

/// `f m caps`, built once per run for the same function, arguments and atoms, and shared
/// ([`super::proof_cache::memo`]: the linear combinations' proofs, cached by `asLinearCombo`, are
/// parts of many facts' proofs).
fn shared_proof<F>(m: &mut OmegaM<'_>, caps: &[Obj], f: &F) -> Result<Expr, Obj>
where
    F: Fn(&mut OmegaM<'_>, &[Obj]) -> Result<Expr, Obj> + 'static,
{
    let Some(atoms) = super::omega_m::atoms_key(m) else {
        return f(m, caps);
    };
    let Some(content) = super::proof_cache::proof_digest(std::any::TypeId::of::<F>(), caps) else {
        return f(m, caps);
    };
    let key = super::proof_cache::Key::Proof(content, atoms);
    let keep: Vec<&Obj> = caps.iter().collect();
    super::proof_cache::memo(m, key, &keep, |m| f(m, caps))
}

fn meta_err<T>(r: MetaResult<T>) -> Result<T, Obj> {
    r.map_err(|e| e.into_obj())
}

fn app_parts(e: &Expr) -> (Option<Name>, Vec<Expr>) {
    match e.get_app_fn().view() {
        ExprView::Const { decl_name, .. } => (Some(decl_name.clone()), e.get_app_args()),
        _ => (None, e.get_app_args()),
    }
}

fn is(f: &Option<Name>, n: &ConstName) -> bool {
    f.as_ref().is_some_and(|f| calls::name_beq(f, n.get()))
}

/// `mkEvalRflProof e lc`: `rfl : e = lc.eval atoms`.
pub fn mk_eval_rfl_proof(m: &mut OmegaM<'_>, e: &Expr, lc: &Lc) -> MetaResult<Expr> {
    let atoms = super::omega_m::atoms_coeffs(m)?;
    let rhs = Expr::app(
        Expr::app(
            N_LC_EVAL.expr(vec![]),
            super::core::linear_combo_to_expr(lc),
        ),
        atoms,
    );
    super::omega_m::mk_eq_refl_with_expected_type(meta(m), e.clone(), rhs)
}

/// `mkCoordinateEvalAtomsEq e n`: for the `n`-th atom `e`, `e = (coordinate n).eval atoms`.
pub fn mk_coordinate_eval_atoms_eq(m: &mut OmegaM<'_>, e: &Expr, n: &Nat) -> MetaResult<Expr> {
    fn lc_const(s: &str) -> Expr {
        let n = lean_types::init::prelude::Name::str(
            crate::tactic::elab::deriving::dotted(&["Lean", "Omega", "LinearCombo"]),
            lean_obj::LString::new(s),
        );
        Expr::r#const(n, List::nil())
    }
    match n.to_u64() {
        Some(k) if k < 10 => {
            let k = k as usize;
            let atoms = super::omega_m::atoms(m);
            let int = N_INT.expr(vec![]);
            let rest: Vec<Expr> = atoms.iter().skip(k + 1).cloned().collect();
            let tail =
                crate::meta::app_builder::exports::mk_list_lit(meta(m), int, List::from_vec(rest))?;
            let lem = match k {
                0 => closed!(lc_const("coordinate_eval_0")),
                1 => closed!(lc_const("coordinate_eval_1")),
                2 => closed!(lc_const("coordinate_eval_2")),
                3 => closed!(lc_const("coordinate_eval_3")),
                4 => closed!(lc_const("coordinate_eval_4")),
                5 => closed!(lc_const("coordinate_eval_5")),
                6 => closed!(lc_const("coordinate_eval_6")),
                7 => closed!(lc_const("coordinate_eval_7")),
                8 => closed!(lc_const("coordinate_eval_8")),
                _ => closed!(lc_const("coordinate_eval_9")),
            };
            let mut args: Vec<Expr> = atoms.iter().take(k + 1).cloned().collect();
            args.push(tail);
            let app = args.into_iter().fold(lem, Expr::app);
            crate::meta::app_builder::exports::mk_eq_symm(meta(m), app)
        }
        _ => {
            let atoms = super::omega_m::atoms_coeffs(m)?;
            let ne = crate::data::vocab::expr::mk_nat_lit(n.clone());
            let get = Expr::app(
                Expr::app(
                    closed!(Expr::r#const(
                        crate::tactic::elab::deriving::dotted(&["Lean", "Omega", "Coeffs", "get"]),
                        List::nil(),
                    )),
                    atoms.clone(),
                ),
                ne.clone(),
            );
            let ce = Expr::app(
                Expr::app(closed!(lc_const("coordinate_eval")), ne.clone()),
                atoms.clone(),
            );
            // `(coordinate n).eval atoms`, `ce`'s left-hand side.
            let eval = Expr::app(
                Expr::app(
                    closed!(lc_const("eval")),
                    Expr::app(closed!(lc_const("coordinate")), ne),
                ),
                atoms.clone(),
            );
            if let Some((ak, prf)) = n
                .to_u64()
                .filter(|_| unfoldable_atom(e))
                .and_then(|k| atom_get_proof(&atoms, k, &get, &eval, &ce))
            {
                // `prf : aₖ = (coordinate n).eval atoms`, where the atom `aₖ` is `e` up to
                // instances.
                return Ok(if ak == *e {
                    prf
                } else {
                    let eq = crate::meta::app_builder::exports::mk_eq(meta(m), e.clone(), eval)?;
                    crate::meta::app_builder::exports::mk_expected_prop_hint_e(prf, eq)
                });
            }
            let eq = super::omega_m::mk_eq_refl_with_expected_type(meta(m), e.clone(), get)?;
            let symm = crate::meta::app_builder::exports::mk_eq_symm(meta(m), ce)?;
            crate::meta::app_builder::exports::mk_eq_trans(meta(m), eq, symm)
        }
    }
}

/// Whether a kernel checking `rfl : e = atoms.get k` may unfold the atom `e` itself: its head is a
/// definition, not a free variable or a cast (`↑x` unfolds to the constructor `Int.ofNat x`, at
/// which the kernel stops).
fn unfoldable_atom(e: &Expr) -> bool {
    let e = crate::meta::infer_type::consume_mdata(e);
    match e.get_app_fn().view() {
        ExprView::Const { decl_name, .. } => ![
            &N_NAT_CAST,
            &N_NAT_CAST_NAT_CAST,
            &N_INT_OF_NAT,
            &N_INT_CAST,
        ]
        .iter()
        .any(|n| calls::name_beq(decl_name, n.get())),
        _ => false,
    }
}

/// `Lean.Omega.IntList.<s>`.
fn intlist_const(s: &str) -> Expr {
    Expr::r#const(
        crate::tactic::elab::deriving::dotted(&["Lean", "Omega", "IntList", s]),
        List::nil(),
    )
}

/// For the `k`-th atom `aₖ` of `atoms` (`Coeffs.ofList [a₀, …]`), `aₖ` and a proof of `aₖ =
/// eval` (spec 027 FR19; `eval` is `(coordinate k).eval atoms`, `ce : eval = get`, `get` is
/// `atoms.get k`):
/// `IntList.get L₀ k = IntList.get Lₖ 0` by `rfl` (`Lⱼ` the list from its `j`-th atom), then
/// `IntList.get_cons_zero : IntList.get Lₖ 0 = aₖ`. Not Lean's `rfl : aₖ = atoms.get k`: to
/// check that, a kernel may unfold the atom itself (an `if` that `min` or `max` became, its
/// decision evaluated on symbolic numbers) before reducing `atoms.get k` to it (90,507 unfolds for
/// one atom of x86-model's `Load.lean`); both sides of this `rfl` are lookups in the list, which
/// reduce to `some aₖ` without looking into the atoms. `None` when `atoms` is not a list literal
/// of more than `k` atoms.
fn atom_get_proof(
    atoms: &Expr,
    k: u64,
    get: &Expr,
    eval: &Expr,
    ce: &Expr,
) -> Option<(Expr, Expr)> {
    let ExprView::App { arg: l0, .. } = atoms.view() else {
        return None;
    };
    let k = usize::try_from(k).ok()?;
    // `Lₖ = aₖ :: Lₖ₊₁`.
    let mut l = l0.clone();
    for _ in 0..k {
        let args = l.get_app_args();
        if args.len() != 3 {
            return None;
        }
        l = args[2].clone();
    }
    let args = l.get_app_args();
    if args.len() != 3 {
        return None;
    }
    let (lk, ak, lk1) = (l.clone(), args[1].clone(), args[2].clone());
    let int = N_INT.expr(vec![]);
    let one = Level::succ(Level::zero());
    let eq_fn = |s: &str| {
        Expr::r#const(
            crate::tactic::elab::deriving::dotted(&["Eq", s]),
            List::from_vec(vec![one.clone()]),
        )
    };
    let app_n = |f: Expr, args: Vec<Expr>| args.into_iter().fold(f, Expr::app);
    let nat = |i: usize| crate::data::vocab::expr::mk_nat_lit(Nat::from_u64(i as u64));
    let get_at = |l: &Expr, i: Expr| app_n(closed!(intlist_const("get")), vec![l.clone(), i]);
    let (get0, getk) = (get_at(&lk, nat(0)), get_at(l0, nat(k)));
    // `IntList.get L₀ k = IntList.get Lₖ 0`.
    let lookup = crate::meta::app_builder::exports::mk_expected_prop_hint_e(
        app_n(eq_fn("refl"), vec![int.clone(), getk.clone()]),
        app_n(
            Expr::r#const(
                crate::tactic::elab::deriving::dotted(&["Eq"]),
                List::from_vec(vec![one.clone()]),
            ),
            vec![int.clone(), getk.clone(), get0.clone()],
        ),
    );
    let zero = app_n(
        closed!(intlist_const("get_cons_zero")),
        vec![ak.clone(), lk1],
    );
    // `IntList.get L₀ k = aₖ`, reversed: `aₖ = IntList.get L₀ k`, which is `get` (`Coeffs.get`
    // and `Coeffs.ofList` are reducible); then `get = eval`, `ce` reversed.
    let to_ak = app_n(
        eq_fn("trans"),
        vec![int.clone(), getk.clone(), get0, ak.clone(), lookup, zero],
    );
    let from_ak = app_n(eq_fn("symm"), vec![int.clone(), getk, ak.clone(), to_ak]);
    let ce_rev = app_n(
        eq_fn("symm"),
        vec![int.clone(), eval.clone(), get.clone(), ce.clone()],
    );
    let out = app_n(
        eq_fn("trans"),
        vec![int, ak.clone(), get.clone(), eval.clone(), from_ak, ce_rev],
    );
    Some((ak, out))
}

/// `mkAtomLinearCombo e`.
fn mk_atom_linear_combo(m: &mut OmegaM<'_>, e: &Expr) -> MetaResult<LcResult> {
    let (n, facts) = super::omega_m::lookup(m, e.clone())?;
    let lc = slean_init::tactics::init::omega::linear_combo::coordinate(&n);
    let prf = proof_fn_with(vec![e.clone().into_obj(), n.into_obj()], |m, c| {
        meta_err(mk_coordinate_eval_atoms_eq(
            m,
            Expr::cast_ref(&c[0]),
            Nat::cast_ref(&c[1]),
        ))
    });
    Ok((lc, prf, facts.unwrap_or_default()))
}

/// `mkEvalRflProof e lc`, as a closure.
fn eval_rfl_proof(e: &Expr, lc: &Lc) -> Obj {
    proof_fn_with(vec![e.clone().into_obj(), lc.clone().into_obj()], |m, c| {
        meta_err(mk_eval_rfl_proof(
            m,
            Expr::cast_ref(&c[0]),
            Lc::cast_ref(&c[1]),
        ))
    })
}

fn omega_cache(m: &mut OmegaM<'_>) -> Obj {
    m.get_state()
}

/// `asLinearCombo e`: `asLinearComboImpl e` through the cache of visited expressions.
pub fn as_linear_combo(m: &mut OmegaM<'_>, e: &Expr) -> MetaResult<LcResult> {
    type CacheMap = lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Prod<Lc, Obj>>;
    let cache = CacheMap::from_obj(omega_cache(m));
    let hit: lean_types::Option<Prod<Lc, Obj>> = ::lean_obj::retype(
        slean_init::core_data::lean_std::data::hash_map::basic::hash_map_get_q(
            ::lean_obj::retype(expr_beq()),
            ::lean_obj::retype(expr_hashable()),
            ::lean_obj::retype_ref(&cache),
            e.clone().into_obj(),
        ),
    );
    if let Some(hit) = hit.get() {
        crate::core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
            crate::m!("Found in cache: ", e.clone())
        })?;
        let (lc, prf) = (hit.fst().clone(), hit.snd().clone());
        // The cached `OmegaM' Expr`, lifted to `OmegaM`.
        let lifted = proof_fn_with(vec![prf], |m, c| {
            Closure::from_obj(c[0].clone())
                .call(m.inner_mut(), Vec::new())
                .map(Expr::from_obj)
        });
        return Ok((lc, lifted, Vec::new()));
    }
    let (lc, proof, facts) = as_linear_combo_impl(m, e)?;
    // `proof.run' cache`: the proof run with the cache as it is now.
    let cache_now = omega_cache(m);
    let run_prime = Closure::from_monadic_fn_with::<lean_types::monad::OmegaPrimeFamily>(
        vec![cache_now.into_obj(), proof.clone()],
        0,
        |m, c, _| {
            let (r, _) = lean_obj::monad::StateLayer::run(
                CacheMap::from_obj(c[0].clone()),
                lean_obj::monad::MonadHandle::reborrow(m),
                |om| Closure::from_obj(c[1].clone()).call(om, Vec::new()),
            );
            r
        },
    );
    // Its result is `proof`'s, whose content keys it.
    super::proof_cache::register_alias(run_prime.as_obj(), &proof);
    let mut st = m.state();
    let (k, lc2) = (e.clone(), lc.clone());
    st.update(|c| {
        slean_init::core_data::lean_std::data::hash_map::basic::hash_map_insert(
            ::lean_obj::retype(expr_beq()),
            ::lean_obj::retype(expr_hashable()),
            ::lean_obj::retype(CacheMap::from_obj(c)),
            ::lean_obj::retype(k),
            ::lean_obj::retype(Prod::new(lc2, run_prime.into_obj())),
        )
        .into_obj()
    });
    drop(st);
    Ok((lc, proof, facts))
}

/// `asLinearComboImpl.rewrite lhs rw`: `rw : lhs = rhs` and `rhs` as a linear combination.
fn rewrite(m: &mut OmegaM<'_>, lhs: &Expr, rw: Expr) -> MetaResult<LcResult> {
    let ty = crate::meta::basic::MetaOps::infer_type(meta(m), rw.clone())?;
    crate::core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
        crate::m!(
            "rewriting ",
            lhs.clone(),
            " via ",
            rw.clone(),
            " : ",
            ty.clone()
        )
    })?;
    // `Expr.eq?`: `isAppOfArity ``Eq 3`, without cleaning annotations.
    let (head, targs) = app_parts(&ty);
    let rhs = (is(&head, &N_EQ) && targs.len() == 3).then(|| targs[2].clone());
    let Some(rhs) = rhs else {
        panic!("Invalid rewrite rule in 'asLinearCombo'");
    };
    let (lc, prf, facts) = as_linear_combo(m, &rhs)?;
    let prf2 = proof_fn_with(vec![prf, rw.into_obj()], |m, c| {
        let p = Closure::from_obj(c[0].clone())
            .call(m, Vec::new())
            .map(Expr::from_obj)?;
        meta_err(crate::meta::app_builder::exports::mk_eq_trans(
            meta(m),
            Expr::cast_ref(&c[1]).clone(),
            p,
        ))
    });
    Ok((lc, prf2, facts))
}

/// The instance of `Decidable (Coeffs.isZero x ∨ Coeffs.isZero y)` that instance synthesis finds:
/// `instDecidableOr` of `List.decidableBAll (fun x => x = 0) (fun a => Int.instDecidableEq a 0) x`
/// and of the same over `y` (spec 027 FR18: the proof of each product's linear combination
/// decides that one factor is a constant).
fn is_zero_or_instance(x: &Expr, y: &Expr) -> Expr {
    let ball = |c: &Expr| {
        [
            N_INT.expr(vec![]),
            closed!(is_zero_lambda(false)),
            closed!(is_zero_lambda(true)),
            c.clone(),
        ]
        .into_iter()
        .fold(cnst(&N_LIST_DECIDABLE_BALL, vec![Level::zero()]), Expr::app)
    };
    let is_zero = |c: &Expr| Expr::app(cnst(&N_COEFFS_IS_ZERO, vec![]), c.clone());
    [is_zero(x), is_zero(y), ball(x), ball(y)]
        .into_iter()
        .fold(cnst(&N_INST_DECIDABLE_OR, vec![]), Expr::app)
}

/// `fun x => x = 0` (`decidable`: `fun a => Int.instDecidableEq a 0`), as `Coeffs.isZero`'s
/// instance names them.
fn is_zero_lambda(decidable: bool) -> Expr {
    let int = || N_INT.expr(vec![]);
    let args = [Expr::bvar(Nat::small(0)), int_to_expr(&Int::from_i64(0))];
    let (name, body) = if decidable {
        (
            "a",
            args.into_iter()
                .fold(cnst(&N_INT_INST_DECIDABLE_EQ, vec![]), Expr::app),
        )
    } else {
        (
            "x",
            std::iter::once(int())
                .chain(args)
                .fold(cnst(&N_EQ, vec![Level::succ(Level::zero())]), Expr::app),
        )
    };
    Expr::lam(
        lean_types::init::prelude::Name::str(
            crate::tactic::names::anonymous(),
            lean_obj::LString::new(name),
        ),
        int(),
        body,
        lean_types::lean::expr::BinderInfo::Default,
    )
}

/// The sides `(a, b)` of the equation `p` proves, as its type is inferred (`Expr.eq?`, without
/// reducing it); `None` when the type is not one, or has metavariables.
fn eq_sides(m: &mut MetaM<'_>, p: &Expr) -> MetaResult<Option<(Expr, Expr)>> {
    let ty = m.infer_type(p.clone())?;
    if ty.has_mvar() {
        return Ok(None);
    }
    let (head, args) = app_parts(&ty);
    Ok((is(&head, &N_EQ) && args.len() == 3).then(|| (args[1].clone(), args[2].clone())))
}

/// `mkAppM congr prfs` for a congruence lemma `{a b c d : Int} → a = b → c = d → …` (or `{a b}`
/// with one equation): its implicit arguments are the sides of the equations, which is what the
/// application builder's unification gives them, so the term is built directly, without
/// metavariables (spec 027 FR18: each node of a linear combination's proof is one).
fn congr_app(m: &mut MetaM<'_>, congr: &ConstName, prfs: &[Expr]) -> MetaResult<Expr> {
    let mut sides = Vec::with_capacity(2 * prfs.len());
    for p in prfs {
        let Some((a, b)) = eq_sides(m, p)? else {
            return calls::mk_app_m(m, congr.get(), prfs);
        };
        sides.push(a);
        sides.push(b);
    }
    Ok(sides
        .into_iter()
        .chain(prfs.iter().cloned())
        .fold(cnst(congr, vec![]), Expr::app))
}

/// `mkAppM ``le_of_le_of_eq #[h, prf]` (`h : a ≤ b`, `prf : b = c`): `@le_of_le_of_eq α a b c inst h
/// prf`, the type, instance and sides read from the proofs' types as the application builder's
/// unification assigns them (spec 027 FR18).
fn le_of_le_of_eq(m: &mut MetaM<'_>, h: Expr, prf: Expr) -> MetaResult<Expr> {
    let ty = m.infer_type(h.clone())?;
    let le = ty.get_app_fn();
    let args = ty.get_app_args();
    if let ExprView::Const { decl_name, us } = le.view()
        && calls::name_beq(decl_name, N_LE.get())
        && args.len() == 4
        && !ty.has_mvar()
        && let Some((_, c)) = eq_sides(m, &prf)?
    {
        return Ok([
            args[0].clone(),
            args[2].clone(),
            args[3].clone(),
            c,
            args[1].clone(),
            h,
            prf,
        ]
        .into_iter()
        .fold(
            Expr::r#const(N_LE_OF_LE_OF_EQ.get().clone(), us.clone()),
            Expr::app,
        ));
    }
    calls::mk_app_m(m, N_LE_OF_LE_OF_EQ.get(), &[h, prf])
}

/// `mkEqTrans (← mkAppM congr (← prfs…)) (← mkEqSymm eval)`.
fn congr_proof(
    m: &mut OmegaM<'_>,
    congr: &ConstName,
    prfs: &[Obj],
    eval: Expr,
) -> Result<Expr, Obj> {
    let mut args = Vec::with_capacity(prfs.len());
    for p in prfs {
        args.push(
            Closure::from_obj(p.clone())
                .call(m, Vec::new())
                .map(Expr::from_obj)?,
        );
    }
    let c = meta_err(congr_app(meta(m), congr, &args))?;
    let s = meta_err(crate::meta::app_builder::exports::mk_eq_symm(meta(m), eval))?;
    meta_err(crate::meta::app_builder::exports::mk_eq_trans(
        meta(m),
        c,
        s,
    ))
}

fn atoms_coeffs_err(m: &mut OmegaM<'_>) -> Result<Expr, Obj> {
    meta_err(super::omega_m::atoms_coeffs(m))
}

/// `asLinearComboImpl e`: `e` as a linear combination, pushing casts and unfolding `%`.
pub fn as_linear_combo_impl(m: &mut OmegaM<'_>, e: &Expr) -> MetaResult<LcResult> {
    use slean_init::tactics::init::omega::linear_combo as lcf;
    crate::core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
        crate::m!("processing ", e.clone())
    })?;
    if let Some(i) = super::omega_m::ground_int_q(e) {
        let lc = Lc::mk(i, List::nil());
        let prf = eval_rfl_proof(e, &lc);
        return Ok((lc, prf, Vec::new()));
    }
    if let ExprView::Fvar { fvar_id } = e.view() {
        let v =
            crate::meta::meta_basic::exports::fvar_id_get_value_q(meta(m), fvar_id.clone(), false)?;
        return match v.get().cloned() {
            Some(v) => {
                let rw = super::omega_m::mk_eq_refl_with_expected_type(meta(m), e.clone(), v)?;
                rewrite(m, e, rw)
            }
            None => mk_atom_linear_combo(m, e),
        };
    }
    let (f, args) = app_parts(e);
    let n = args.len();
    if is(&f, &N_HADD) && n == 6 {
        let (l1, p1, f1) = as_linear_combo(m, &args[4])?;
        let (l2, p2, f2) = as_linear_combo(m, &args[5])?;
        let caps = vec![l1.clone().into_obj(), l2.clone().into_obj(), p1, p2];
        let prf = proof_fn_with(caps, |m, c| {
            let (a, b) = (Lc::cast_ref(&c[0]), Lc::cast_ref(&c[1]));
            let eval = [lc_to_expr(a), lc_to_expr(b), atoms_coeffs_err(m)?]
                .into_iter()
                .fold(cnst(&N_LC_ADD_EVAL, vec![]), Expr::app);
            congr_proof(m, &N_INT_ADD_CONGR, &[c[2].clone(), c[3].clone()], eval)
        });
        let mut facts = f1;
        facts.extend(f2);
        return Ok((lcf::add(l1, l2), prf, facts));
    }
    if is(&f, &N_HSUB) && n == 6 {
        let (l1, p1, f1) = as_linear_combo(m, &args[4])?;
        let (l2, p2, f2) = as_linear_combo(m, &args[5])?;
        let caps = vec![l1.clone().into_obj(), l2.clone().into_obj(), p1, p2];
        let prf = proof_fn_with(caps, |m, c| {
            let (a, b) = (Lc::cast_ref(&c[0]), Lc::cast_ref(&c[1]));
            let eval = [lc_to_expr(a), lc_to_expr(b), atoms_coeffs_err(m)?]
                .into_iter()
                .fold(cnst(&N_LC_SUB_EVAL, vec![]), Expr::app);
            congr_proof(m, &N_INT_SUB_CONGR, &[c[2].clone(), c[3].clone()], eval)
        });
        let mut facts = f1;
        facts.extend(f2);
        return Ok((lcf::sub(l1, l2), prf, facts));
    }
    if is(&f, &N_NEG_NEG) && n == 3 {
        let (l, p, facts) = as_linear_combo(m, &args[2])?;
        let prf = proof_fn_with(vec![l.clone().into_obj(), p], |m, c| {
            let a = Lc::cast_ref(&c[0]);
            let eval = [lc_to_expr(a), atoms_coeffs_err(m)?]
                .into_iter()
                .fold(cnst(&N_LC_NEG_EVAL, vec![]), Expr::app);
            congr_proof(m, &N_INT_NEG_CONGR, &[c[1].clone()], eval)
        });
        return Ok((lcf::neg(l), prf, facts));
    }
    if is(&f, &N_HMUL) && n == 6 {
        // `commitWhen`: the atoms and the cache are restored when the product is not linear.
        let saved_state = m.inner_mut().get_state();
        let saved_cache = m.get_state();
        let (xl, xp, xf) = as_linear_combo(m, &args[4])?;
        let (yl, yp, yf) = as_linear_combo(m, &args[5])?;
        let zero = |c: &List<Int>| c.iter().all(|x| x == &Int::from_i64(0));
        if zero(xl.coeffs()) || zero(yl.coeffs()) {
            // The proposition `mkDecideProof` gets is an argument of the action's first bind, so
            // Lean builds it once, with the coefficients' expressions, when it builds the proof
            // action, and every run of the action (the cache reruns it) shares them.
            let (cx, cy) = (coeffs_to_expr(xl.coeffs()), coeffs_to_expr(yl.coeffs()));
            let is_zero = |c: &Expr| Expr::app(cnst(&N_COEFFS_IS_ZERO, vec![]), c.clone());
            let or = app(&N_OR, vec![is_zero(&cx), is_zero(&cy)]);
            let inst = is_zero_or_instance(&cx, &cy);
            let caps = vec![
                xl.clone().into_obj(),
                yl.clone().into_obj(),
                xp,
                yp,
                or.into_obj(),
                cx.into_obj(),
                cy.into_obj(),
                inst.into_obj(),
            ];
            let prf = proof_fn_with(caps, |m, c| {
                let (a, b) = (Lc::cast_ref(&c[0]), Lc::cast_ref(&c[1]));
                let (xp, yp) = (&c[2], &c[3]);
                let h = super::core::decide_proof(
                    Expr::cast_ref(&c[4]).clone(),
                    Expr::cast_ref(&c[7]).clone(),
                );
                let xe = super::core::linear_combo_to_expr_with(
                    a.r#const(),
                    Expr::cast_ref(&c[5]).clone(),
                );
                let ye = super::core::linear_combo_to_expr_with(
                    b.r#const(),
                    Expr::cast_ref(&c[6]).clone(),
                );
                let eval = [xe, ye, atoms_coeffs_err(m)?, h]
                    .into_iter()
                    .fold(cnst(&N_LC_MUL_EVAL, vec![]), Expr::app);
                congr_proof(m, &N_INT_MUL_CONGR, &[xp.clone(), yp.clone()], eval)
            });
            let mut facts = xf;
            facts.extend(yf);
            return Ok((lcf::mul(xl, yl), prf, facts));
        }
        m.inner_mut().state().update(|_| saved_state);
        m.state().update(|_| saved_cache);
        return mk_atom_linear_combo(m, e);
    }
    if is(&f, &N_HMOD) && n == 6 {
        let (nn, k) = (args[4].clone(), args[5].clone());
        return match super::omega_m::ground_nat_q(&k) {
            Some(k2) => {
                let k2 = int_to_expr(&Int::of_nat(&k2));
                let lhs = calls::mk_app_m(meta(m), N_HMOD.get(), &[nn.clone(), k2.clone()])?;
                rewrite(m, &lhs, app(&N_INT_EMOD_DEF, vec![nn, k2]))
            }
            None => mk_atom_linear_combo(m, e),
        };
    }
    if is(&f, &N_HDIV) && n == 6 {
        let (x, z) = (args[4].clone(), args[5].clone());
        return match super::omega_m::ground_int_q(&z) {
            Some(i) if i == Int::from_i64(0) => rewrite(m, e, app(&N_INT_EDIV_ZERO, vec![x])),
            Some(i) => {
                let e2 = calls::mk_app_m(meta(m), N_HDIV.get(), &[x.clone(), int_to_expr(&i)])?;
                if i < Int::from_i64(0) {
                    rewrite(m, &e2, app(&N_INT_EDIV_NEG, vec![x, int_to_expr(&i.neg())]))
                } else {
                    mk_atom_linear_combo(m, &e2)
                }
            }
            None => mk_atom_linear_combo(m, e),
        };
    }
    if (is(&f, &N_MIN) || is(&f, &N_MAX)) && n == 4 {
        if super::omega_m::cfg(m).split_min_max() {
            let def = if is(&f, &N_MIN) {
                &N_INT_MIN_DEF
            } else {
                &N_INT_MAX_DEF
            };
            return rewrite(m, e, app(def, vec![args[2].clone(), args[3].clone()]));
        }
        return mk_atom_linear_combo(m, e);
    }
    if is(&f, &N_HPOW) && n == 6 {
        let (b, k) = (args[4].clone(), args[5].clone());
        return match succ_q(&k) {
            None => mk_atom_linear_combo(m, e),
            Some(k2) => match super::omega_m::ground_int_q(&b) {
                Some(_) => rewrite(m, e, app(&N_INT_POW_SUCC, vec![b, k2])),
                None => mk_atom_linear_combo(m, e),
            },
        };
    }
    if is(&f, &N_NAT_CAST) && n == 3 {
        return if matches!(ty_of(meta(m), &args[0]), Ty::Int) {
            handle_nat_cast(m, e, &args[1], &args[2])
        } else {
            mk_atom_linear_combo(m, e)
        };
    }
    if (is(&f, &N_PROD_FST) || is(&f, &N_PROD_SND)) && n == 3 {
        let (alpha, beta, p) = (args[0].clone(), args[1].clone(), args[2].clone());
        if let Some((us, x, y)) = prod_mk_parts(&p) {
            if us.len() == 2 {
                let lemma = if is(&f, &N_PROD_FST) {
                    &N_PROD_FST_MK
                } else {
                    &N_PROD_SND_MK
                };
                let pf = [alpha, x, beta, y]
                    .into_iter()
                    .fold(cnst(lemma, us), Expr::app);
                return rewrite(m, e, pf);
            }
        }
        return mk_atom_linear_combo(m, e);
    }
    if is(&f, &N_INT_NEG_SUCC) && n == 1 {
        return rewrite(m, e, app(&N_INT_NEG_SUCC_EQ, vec![args[0].clone()]));
    }
    mk_atom_linear_combo(m, e)
}

/// `.app (.app (.app (.app (.const ``Prod.mk us) _) _) x) y`: the levels, `x` and `y`.
fn prod_mk_parts(p: &Expr) -> Option<(Vec<Level>, Expr, Expr)> {
    let ExprView::App { r#fn: f1, arg: y } = p.view() else {
        return None;
    };
    let ExprView::App { r#fn: f2, arg: x } = f1.view() else {
        return None;
    };
    let ExprView::App { r#fn: f3, .. } = f2.view() else {
        return None;
    };
    let ExprView::App { r#fn: f4, .. } = f3.view() else {
        return None;
    };
    let ExprView::Const { decl_name, us } = f4.view() else {
        return None;
    };
    if !calls::name_beq(decl_name, N_PROD_MK.get()) {
        return None;
    }
    Some((us.iter().cloned().collect(), x.clone(), y.clone()))
}

fn is_level_zero(l: &Level) -> bool {
    matches!(l.view(), lean_types::lean::level::LevelView::Zero)
}

/// `asLinearComboImpl.handleNatCast e i n`: `((n : Nat) : Int)`, with the cast pushed inside.
fn handle_nat_cast(m: &mut OmegaM<'_>, e: &Expr, i: &Expr, n: &Expr) -> MetaResult<LcResult> {
    if let ExprView::Fvar { fvar_id } = n.view() {
        let v =
            crate::meta::meta_basic::exports::fvar_id_get_value_q(meta(m), fvar_id.clone(), false)?;
        return match v.get().cloned() {
            Some(v) => {
                let c = [cnst(&N_INT, vec![]), i.clone(), v]
                    .into_iter()
                    .fold(cnst(&N_NAT_CAST, vec![Level::zero()]), Expr::app);
                let rw = super::omega_m::mk_eq_refl_with_expected_type(meta(m), e.clone(), c)?;
                rewrite(m, e, rw)
            }
            None => mk_atom_linear_combo(m, e),
        };
    }
    let (f, a) = app_parts(n);
    let k = a.len();
    let two = |m: &mut OmegaM<'_>, lemma: &ConstName| {
        rewrite(m, e, app(lemma, vec![a[4].clone(), a[5].clone()]))
    };
    if is(&f, &N_NAT_SUCC) && k == 1 {
        return rewrite(m, e, app(&N_INT_NAT_CAST_SUCC, vec![a[0].clone()]));
    }
    if is(&f, &N_HADD) && k == 6 {
        return two(m, &N_INT_NAT_CAST_ADD);
    }
    if is(&f, &N_HMUL) && k == 6 {
        let (lc, prf, facts) = two(m, &N_INT_NAT_CAST_MUL)?;
        let fact = app(&N_INT_OF_NAT_MUL_NONNEG, vec![a[4].clone(), a[5].clone()]);
        let facts = if facts.iter().any(|f| calls::expr_eqv(f, &fact)) {
            facts
        } else {
            let mut v = vec![fact];
            v.extend(facts);
            v
        };
        return Ok((lc, prf, facts));
    }
    if is(&f, &N_HDIV) && k == 6 {
        return two(m, &N_INT_NAT_CAST_EDIV);
    }
    if is(&f, &N_OF_NAT) && k == 3 {
        return rewrite(m, e, app(&N_INT_NAT_CAST_OF_NAT, vec![a[1].clone()]));
    }
    if is(&f, &N_HMOD) && k == 6 {
        return two(m, &N_INT_NAT_CAST_EMOD);
    }
    if is(&f, &N_HSUB) && k == 6 {
        let inner = &a[4];
        let (g, b) = match inner.view() {
            ExprView::App { .. } => app_parts(inner),
            _ => (None, Vec::new()),
        };
        // `mkApp6 (.const ``HSub.hSub _) _ _ _ _ a b`: a constant head, exactly six arguments.
        if is(&g, &N_HSUB) && b.len() == 6 {
            return rewrite(
                m,
                e,
                app(
                    &N_INT_OF_NAT_SUB_SUB,
                    vec![b[4].clone(), b[5].clone(), a[5].clone()],
                ),
            );
        }
        return mk_atom_linear_combo(m, e);
    }
    if is(&f, &N_HPOW) && k == 6 {
        return match super::omega_m::ground_nat_q(&a[4]) {
            Some(_) => two(m, &N_INT_OF_NAT_POW),
            None => mk_atom_linear_combo(m, e),
        };
    }
    if (is(&f, &N_PROD_FST) || is(&f, &N_PROD_SND)) && k == 3 {
        if let Some((us, x, y)) = prod_mk_parts(&a[2]) {
            if us.len() == 2 {
                if is(&f, &N_PROD_FST) && is_level_zero(&us[0]) {
                    let pf = [a[1].clone(), x, y]
                        .into_iter()
                        .fold(cnst(&N_INT_OF_NAT_FST_MK, vec![us[1].clone()]), Expr::app);
                    return rewrite(m, e, pf);
                }
                if is(&f, &N_PROD_SND) && is_level_zero(&us[1]) {
                    let pf = [a[0].clone(), x, y]
                        .into_iter()
                        .fold(cnst(&N_INT_OF_NAT_SND_MK, vec![us[0].clone()]), Expr::app);
                    return rewrite(m, e, pf);
                }
            }
        }
        return mk_atom_linear_combo(m, e);
    }
    if is(&f, &N_MIN) && k == 4 {
        return rewrite(
            m,
            e,
            app(&N_INT_OF_NAT_MIN, vec![a[2].clone(), a[3].clone()]),
        );
    }
    if is(&f, &N_MAX) && k == 4 {
        return rewrite(
            m,
            e,
            app(&N_INT_OF_NAT_MAX, vec![a[2].clone(), a[3].clone()]),
        );
    }
    if is(&f, &N_INT_TO_NAT) && k == 1 {
        return rewrite(m, e, app(&N_INT_TO_NAT_EQ_MAX, vec![a[0].clone()]));
    }
    if is(&f, &N_HSHL) && k == 6 {
        return two(m, &N_INT_OF_NAT_SHL);
    }
    if is(&f, &N_HSHR) && k == 6 {
        return two(m, &N_INT_OF_NAT_SHR);
    }
    if is(&f, &N_INT_NAT_ABS) && k == 1 {
        if super::omega_m::cfg(m).split_nat_abs() {
            return rewrite(m, e, app(&N_INT_OF_NAT_NAT_ABS, vec![a[0].clone()]));
        }
        return mk_atom_linear_combo(m, e);
    }
    if is(&f, &N_FIN_VAL) && k == 2 {
        return handle_fin_val(m, e, i, &a[0], &a[1]);
    }
    mk_atom_linear_combo(m, e)
}

/// `asLinearComboImpl.handleFinVal e i n x`: `((x : Fin n) : Nat) : Int)`.
fn handle_fin_val(
    m: &mut OmegaM<'_>,
    e: &Expr,
    i: &Expr,
    n: &Expr,
    x: &Expr,
) -> MetaResult<LcResult> {
    if let ExprView::Fvar { fvar_id } = x.view() {
        let v =
            crate::meta::meta_basic::exports::fvar_id_get_value_q(meta(m), fvar_id.clone(), false)?;
        return match v.get().cloned() {
            Some(v) => {
                let val = app(&N_FIN_VAL, vec![n.clone(), v]);
                let c = [cnst(&N_INT, vec![]), i.clone(), val]
                    .into_iter()
                    .fold(cnst(&N_NAT_CAST, vec![Level::zero()]), Expr::app);
                let rw = super::omega_m::mk_eq_refl_with_expected_type(meta(m), e.clone(), c)?;
                rewrite(m, e, rw)
            }
            None => mk_atom_linear_combo(m, e),
        };
    }
    let (f, a) = app_parts(x);
    let nat = crate::data::vocab::expr2::nat_q(n.clone()).get().cloned();
    if is(&f, &N_HADD) && a.len() == 6 {
        return rewrite(
            m,
            e,
            app(
                &N_FIN_OF_NAT_VAL_ADD,
                vec![n.clone(), a[4].clone(), a[5].clone()],
            ),
        );
    }
    if is(&f, &N_HMUL) && a.len() == 6 {
        return rewrite(
            m,
            e,
            app(
                &N_FIN_OF_NAT_VAL_MUL,
                vec![n.clone(), a[4].clone(), a[5].clone()],
            ),
        );
    }
    if is(&f, &N_HSUB) && a.len() == 6 && nat.is_some() {
        return rewrite(
            m,
            e,
            app(
                &N_FIN_OF_NAT_VAL_SUB,
                vec![n.clone(), a[4].clone(), a[5].clone()],
            ),
        );
    }
    if is(&f, &N_OF_NAT) && a.len() == 3 {
        if let Some(mm) = nat {
            if mm.is_zero() {
                return mk_atom_linear_combo(m, e);
            }
            if let ExprView::Lit { a0: lit } = a[1].view() {
                if let lean_types::lean::expr::LiteralView::NatVal { val: y } = lit.view() {
                    let y = y.clone();
                    let r = y.modulo(&mm);
                    let refl =
                        crate::meta::app_builder::exports::mk_eq_refl(meta(m), nat_to_expr(&r))?;
                    let pf = app(
                        &N_FIN_OF_NAT_VAL_NAT_CAST,
                        vec![
                            nat_to_expr(&mm.sub(&Nat::small(1))),
                            nat_to_expr(&y),
                            Expr::lit(lean_types::lean::expr::Literal::nat_val(r)),
                            refl,
                        ],
                    );
                    return rewrite(m, e, pf);
                }
            }
            return mk_atom_linear_combo(m, e);
        }
    }
    mk_atom_linear_combo(m, e)
}

// ---------------------------------------------------------------------------------------------
// `formatErrorMessage` and `omega`

/// `formatErrorMessage.varNameOf i`: `a`…`z`, then `a_1`….
pub fn var_name_of(i: usize) -> String {
    let c = char::from(b'a' + (i % 26) as u8);
    if i < 26 {
        c.to_string()
    } else {
        format!("{c}_{}", i / 26)
    }
}

/// `formatErrorMessage.inScope s`: whether the simple name `s` resolves to a global
/// (`resolveGlobalName`, with its private-in-public warning) or names a local hypothesis.
fn in_scope(m: &mut MetaM<'_>, s: &str) -> MetaResult<bool> {
    use crate::meta::basic::MetaOps as _;
    let n = lean_types::init::prelude::Name::str(
        lean_types::init::prelude::Name::anonymous(),
        lean_obj::LString::new(s),
    );
    let res = crate::env::resolve_name::direct::resolve_global_name(m, &n, true)?;
    if res.iter().next().is_none()
        && crate::data::vocab::local_context::find_from_user_name_q(m.lctx(), &n)
            .get()
            .is_none()
    {
        return Ok(false);
    }
    Ok(true)
}

/// `formatErrorMessage.varNames mask`: ascending names `a`, `b`, …, `z`, `a_1`, … for the atoms
/// the mask keeps, skipping names in the local or global scope; `(masked)` for the others.
fn var_names(m: &mut MetaM<'_>, mask: &[bool]) -> MetaResult<Vec<String>> {
    let mut names = Vec::with_capacity(mask.len());
    let mut next = 0usize;
    for &keep in mask {
        if keep {
            while in_scope(m, &var_name_of(next))? {
                next += 1;
            }
            names.push(var_name_of(next));
            next += 1;
        } else {
            names.push("(masked)".to_string());
        }
    }
    Ok(names)
}

/// `formatErrorMessage.prettyConstraint e c`.
pub fn pretty_constraint(e: &str, c: &lean_types::init::omega::constraint::Constraint) -> String {
    use lean_types::init::omega::constraint::ConstraintApi;
    match (c.lower_bound().get(), c.upper_bound().get()) {
        (None, None) => format!("{e} is unconstrained"),
        (None, Some(y)) => format!("{e} ≤ {y}"),
        (Some(x), None) => format!("{e} ≥ {x}"),
        (Some(x), Some(y)) => {
            if y < x {
                "∅".to_string()
            } else {
                format!("{x} ≤ {e} ≤ {y}")
            }
        }
    }
}

/// `formatErrorMessage.prettyCoeffs names coeffs`: `2*a - b + c`, skipping zero coefficients.
pub fn pretty_coeffs(names: &[String], coeffs: &List<Int>) -> String {
    let zero = Int::from_i64(0);
    let one = Nat::small(1);
    let mut out = String::new();
    for (j, (i, c)) in coeffs
        .iter()
        .enumerate()
        .filter(|(_, c)| *c != &zero)
        .enumerate()
    {
        out.push_str(match (j > 0, c > &zero) {
            (true, true) => " + ",
            (true, false) => " - ",
            (false, true) => "",
            (false, false) => "- ",
        });
        let name = names.get(i).map(String::as_str).unwrap_or("");
        if c.nat_abs() == one {
            out.push_str(name);
        } else {
            out.push_str(&format!("{}*{}", c.nat_abs(), name));
        }
    }
    out
}

/// `formatErrorMessage.prettyConstraints names constraints`: one line per constraint, in
/// lexicographic order of the coefficients.
pub fn pretty_constraints(
    names: &[String],
    constraints: &lean_types::lean_std::data::hash_map::basic::HashMap<
        List<Int>,
        lean_types::lean::elab::tactic::omega::core::Fact,
    >,
) -> String {
    use lean_types::lean::elab::tactic::omega::core::FactApi;
    let mut entries = super::core::constraints_entries(constraints);
    let key = |c: &List<Int>| c.iter().cloned().collect::<Vec<Int>>();
    entries.sort_by(|a, b| key(&a.0).cmp(&key(&b.0)));
    entries
        .iter()
        .map(|(coeffs, f)| {
            format!(
                "  {}",
                pretty_constraint(&pretty_coeffs(names, coeffs), f.constraint())
            )
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// `formatErrorMessage.mentioned atoms constraints`: which atoms some constraint mentions.
pub fn mentioned(
    atoms: usize,
    constraints: &lean_types::lean_std::data::hash_map::basic::HashMap<
        List<Int>,
        lean_types::lean::elab::tactic::omega::core::Fact,
    >,
) -> Vec<bool> {
    let zero = Int::from_i64(0);
    let mut mask = vec![false; atoms];
    for (coeffs, _) in super::core::constraints_entries(constraints) {
        for (i, c) in coeffs.iter().enumerate() {
            if c != &zero {
                if let Some(b) = mask.get_mut(i) {
                    *b = true;
                }
            }
        }
    }
    mask
}

/// `formatErrorMessage.prettyAtoms names atoms mask`: ` a := x` lines for the mentioned atoms.
pub fn pretty_atoms(
    names: &[String],
    atoms: &[Expr],
    mask: &[bool],
) -> lean_types::lean::message::MessageData {
    let lines: Vec<lean_types::lean::message::MessageData> = names
        .iter()
        .zip(atoms.iter())
        .enumerate()
        .filter(|(i, _)| mask.get(*i).copied().unwrap_or(false))
        .map(|(_, (n, a))| crate::m!(" ", calls::string_to_message_data(n), " := ", a.clone()))
        .collect();
    crate::data::vocab::message::message_join_sep(
        List::from_vec(lines),
        calls::string_to_message_data("\n"),
    )
}

/// `formatErrorMessage p`: why `omega` failed.
pub fn format_error_message(
    m: &mut OmegaM<'_>,
    p: &lean_types::lean::elab::tactic::omega::core::Problem,
) -> MetaResult<lean_types::lean::message::MessageData> {
    use lean_types::lean::elab::tactic::omega::core::ProblemApi;
    if !p.possible() {
        return Ok(calls::string_to_message_data("it is trivially solvable"));
    }
    if super::core::is_empty(p) {
        return Ok(calls::string_to_message_data(
            "No usable constraints found. You may need to unfold definitions so `omega` can see linear arithmetic facts about `Nat` and `Int`, which may also involve multiplication, division, and modular remainder by constants.",
        ));
    }
    let atoms = lean_obj::LArray::from_vec(super::omega_m::atoms(m));
    let constraints = p.constraints().clone();
    let caps = vec![atoms.clone().into_obj(), constraints.into_obj()];
    let lazy =
        Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(caps, 0, |m, c, _| {
            let constraints = lean_types::lean_std::data::hash_map::basic::HashMap::<
                List<Int>,
                lean_types::lean::elab::tactic::omega::core::Fact,
            >::cast_ref(&c[1]);
            let atoms: Vec<Expr> = lean_obj::LArray::<Expr>::cast_ref(&c[0])
                .iter()
                .cloned()
                .collect();
            let mask = mentioned(atoms.len(), constraints);
            let names = var_names(m, &mask).map_err(|e| e.into_obj())?;
            let msg = crate::m!(
                calls::string_to_message_data(
                    "a possible counterexample may satisfy the constraints\n"
                ),
                calls::string_to_message_data(&pretty_constraints(&names, constraints)),
                "\nwhere\n",
                pretty_atoms(&names, &atoms, &mask)
            );
            Ok(msg.into_obj())
        });
    Ok(crate::meta::basic_misc::exports::message_data_of_lazy_m(
        lazy.into_obj(),
        atoms,
    ))
}

/// `omega facts g cfg`: closes `g` with the proof of `False` from `facts`.
pub fn omega(
    m: &mut MetaM<'_>,
    facts: List<Expr>,
    g: &lean_types::lean::expr::MVarId,
    cfg: lean_types::init::meta::defs::OmegaConfig,
) -> MetaResult<()> {
    let g2 = g.clone();
    m.with_mvar_context(g, move |m| {
        use lean_types::init::meta_types::NameGeneratorApi;
        use lean_types::lean::core_m::StateApi;
        let mp = meta_problem_trivial().with_facts(facts);
        // With a trace class enabled, nothing is shared: Lean's repeated builds repeat their trace
        // messages.
        let tracing = crate::core::rt::core_m::CoreOps::options(m.core()).has_trace();
        // spec 001 FR2: with `SLEAN_DEBUG=omega-check`, the proof is first built without sharing,
        // and the whole core and Meta state then put back: the shared build must give the same term
        // and leave the name generator where it left it.
        let check = if slean_base::debug("omega-check") && !tracing {
            let core0 = m.inner().with_state(|s| s.clone());
            let meta0 = m.with_state(|s| s.clone());
            let mp = mp.clone();
            let plain: Expr = super::omega_m::run(m, cfg.clone(), move |m| omega_impl(m, mp))?;
            let ngen = m.inner().with_state(|s| s.ngen().clone());
            m.inner_mut().state().update(|_| core0);
            m.state().update(|_| meta0);
            Some((plain, ngen))
        } else {
            None
        };
        // One run: its proofs share their parts (`proof_cache`).
        let prf: Expr = if tracing {
            super::omega_m::run(m, cfg, move |m| omega_impl(m, mp))?
        } else {
            super::proof_cache::with_run(|| {
                // The local context's big number objects are the same in every build (read only
                // when proofs holding big literals are built afresh at each use).
                if super::proof_cache::fresh_big_literals() {
                    for d in calls::lctx_decls(m.lctx()) {
                        use lean_types::lean::local_context::LocalDeclView as V;
                        match d.view() {
                            V::Cdecl { r#type, .. } => super::proof_cache::note_preexisting(r#type),
                            V::Ldecl { r#type, value, .. } => {
                                super::proof_cache::note_preexisting(r#type);
                                super::proof_cache::note_preexisting(value);
                            }
                        }
                    }
                }
                super::omega_m::run(m, cfg, move |m| omega_impl(m, mp))
            })?
        };
        if let Some((plain, ngen)) = check {
            let now = m.inner().with_state(|s| s.ngen().clone());
            let same_names = now.idx() == ngen.idx()
                && slean_leanobj::obj::name_eq(
                    now.name_prefix().as_obj(),
                    ngen.name_prefix().as_obj(),
                );
            if !calls::expr_equal(&prf, &plain) || !same_names {
                let what = if same_names {
                    "the proof built with shared parts differs from the one built without"
                } else {
                    "the build with shared parts drew another number of fresh names"
                };
                return throw_error(
                    m,
                    calls::string_to_message_data(&format!("omega-check: {what}")),
                );
            }
        }
        calls::assign(m, &g2, prf);
        Ok(())
    })
}

lean_obj::import! {
    /// `Thunk.get` (Init/Core.lean's boxed entry: the type argument is erased).
    fn thunk_get_boxed(alpha: Obj, t: Obj) -> Obj = "l_Thunk_get___boxed";
}

/// `MetaM`'s context replaced by `ctx` for `f`, seen from `OmegaM` (a reader change four layers
/// down: `OmegaM`'s cache, `OmegaM'`'s state, `Omega.Context`, then `CanonM`).
fn with_meta_ctx<R>(
    m: &mut OmegaM<'_>,
    ctx: &lean_types::lean::meta::basic::Context,
    f: impl FnOnce(&mut OmegaM<'_>) -> R,
) -> R {
    let mut h = m.map_inner(|p| {
        p.map_inner(|r| r.map_inner(|c| c.map_inner(|s| s.map_inner(|meta| meta.rebind(ctx)))))
    });
    f(&mut h)
}

/// `withLocalDeclD n type k` in `OmegaM`: the declaration is made by `MetaM`'s `withLocalDecl`
/// (its fresh id and local-instance check), whose context `k` then runs under.
fn with_local_decl_d<R>(
    m: &mut OmegaM<'_>,
    n: &Name,
    ty: &Expr,
    k: impl FnOnce(&mut OmegaM<'_>, Expr) -> MetaResult<R>,
) -> MetaResult<R> {
    let (ctx, fvar) = meta(m).with_local_decl(
        n.clone(),
        lean_types::lean::expr::BinderInfo::Default,
        ty.clone(),
        |m, x| Ok((m.ctx().clone(), x)),
    )?;
    with_meta_ctx(m, &ctx, |m| k(m, fvar))
}

/// `Omega.withoutModifyingState t`: `t` with `OmegaM`'s state and cache restored afterwards
/// (when `t` succeeds).
fn without_modifying_state<R>(
    m: &mut OmegaM<'_>,
    t: impl FnOnce(&mut OmegaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    let state = m.inner().get_state();
    let cache = m.get_state();
    let a = t(m)?;
    m.inner_mut().state().set(state);
    m.state().set(cache);
    Ok(a)
}

fn assuming_fact(
    m: &mut OmegaM<'_>,
    ty: &Expr,
) -> crate::core::rt::CoreResult<lean_types::lean::message::MessageData> {
    let _ = m;
    Ok(crate::m!(
        "Assuming fact:",
        crate::data::vocab::message_format::indent_expr_port(ty.clone())
    ))
}

/// `splitDisjunction m`: case splits on the first disjunction; a branch that adds a usable fact
/// is solved by `omegaImpl`, and the other branch must be too.
pub fn split_disjunction(m: &mut OmegaM<'_>, p: MetaProblem) -> MetaResult<Expr> {
    let disjunctions: Vec<Expr> = p.disjunctions().iter().cloned().collect();
    let Some((h, rest)) = disjunctions.split_first() else {
        let msg = format_error_message(m, p.problem())?;
        return throw_error(meta(m), crate::m!("omega could not prove the goal:\n", msg));
    };
    let t = List::from_vec(rest.to_vec());
    let h_ty = meta(m).infer_type(h.clone())?;
    let h_type = crate::meta::meta_basic::exports::whnf_d(meta(m), h_ty)?;
    crate::core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
        crate::m!("Case splitting on ", h_type.clone())
    })?;
    // `let_expr Or hType₁ hType₂ := hType`: a monadic `match_expr`, so on
    // `instantiateMVarsIfMVarApp hType`.
    let h_type_m = crate::meta::offset::instantiate_mvars_if_mvar_app(meta(m), &h_type);
    let Some(args) = match_app(&h_type_m, &N_OR, 2) else {
        return throw_error(
            meta(m),
            crate::m!("Unexpected disjunction ", h_type.clone()),
        );
    };
    let (ty1, ty2) = (args[0].clone(), args[1].clone());
    let p1 = without_modifying_state(m, |m| {
        with_local_decl_d(m, N_H1.get(), &ty1, |m, h1| {
            crate::core::rt::trace::with_trace_node(
                m,
                N_TRACE_OMEGA.get(),
                crate::core::rt::trace::option_trace_result,
                |m, _| assuming_fact(m, &ty1),
                |m| {
                    let m1 = p
                        .clone()
                        .with_facts(List::from_vec(vec![h1.clone()]))
                        .with_disjunctions(t.clone());
                    super::proof_cache::in_branch(&h1, || {
                        let (m1, n) = process_facts(m, m1)?;
                        if !n.is_zero() {
                            let p1 = omega_impl(m, m1)?;
                            let p1 =
                                match super::proof_cache::lambda_branch(N_H1.get(), &ty1, &h1, &p1)
                                {
                                    Some(l) => l,
                                    None => calls::mk_lambda_fvars(meta(m), &[h1.clone()], p1)?,
                                };
                            Ok(Some(p1))
                        } else {
                            Ok(None)
                        }
                    })
                },
                false,
                "",
            )
        })
    })?;
    if let Some(p1) = p1 {
        with_local_decl_d(m, N_H2.get(), &ty2, |m, h2| {
            crate::core::rt::trace::with_trace_node(
                m,
                N_TRACE_OMEGA.get(),
                crate::core::rt::trace::default_trace_result,
                |m, _| assuming_fact(m, &ty2),
                |m| {
                    let m2 = p
                        .clone()
                        .with_facts(List::from_vec(vec![h2.clone()]))
                        .with_disjunctions(t.clone());
                    let p2 = super::proof_cache::in_branch(&h2, || {
                        let p2 = omega_impl(m, m2)?;
                        match super::proof_cache::lambda_branch(N_H2.get(), &ty2, &h2, &p2) {
                            Some(l) => Ok(l),
                            None => calls::mk_lambda_fvars(meta(m), &[h2.clone()], p2),
                        }
                    })?;
                    Ok(crate::data::vocab::expr::mk_app_n(
                        cnst(&N_OR_ELIM, vec![]),
                        &LArray::from_vec(vec![
                            ty1.clone(),
                            ty2.clone(),
                            cnst(&N_FALSE, vec![]),
                            h.clone(),
                            p1.clone(),
                            p2,
                        ]),
                    ))
                },
                false,
                "",
            )
        })
    } else {
        crate::core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
            calls::string_to_message_data("No new facts found.")
        })?;
        split_disjunction(m, p.with_disjunctions(t))
    }
}

/// `isTracingEnabledFor `omega`: what `trace[omega]` checks before building its message.
fn tracing_omega(m: &mut OmegaM<'_>) -> bool {
    crate::core::rt::trace::is_tracing_enabled_for(meta(m).core(), N_TRACE_OMEGA.get())
}

/// `omegaImpl m`: processes the facts, runs the omega algorithm, and splits disjunctions while
/// no contradiction is found.
pub fn omega_impl(m: &mut OmegaM<'_>, p: MetaProblem) -> MetaResult<Expr> {
    use lean_types::lean::elab::tactic::omega::core::ProblemApi;
    let (p, _) = process_facts(m, p)?;
    if p.facts().iter().next().is_some() {
        return throw_error(meta(m), calls::string_to_message_data("failed"));
    }
    let prob = p.problem().clone();
    // `trace[omega] m!"… {← atomsList} …"`: the atoms listed only when the class is enabled.
    if tracing_omega(m) {
        let atoms = super::omega_m::atoms_list(m)?;
        crate::core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
            crate::m!(
                "Extracted linear arithmetic problem:\nAtoms: ",
                atoms.clone(),
                "\n",
                super::core::problem_msg(&prob)
            )
        })?;
    }
    // In a caching run without the trace, slean-omega runs it over flat integers when it can.
    let native = if prob.possible() && super::proof_cache::active() && !tracing_omega(m) {
        super::native::elimination(&prob)
    } else {
        None
    };
    let prob2 = match native {
        Some(p2) => p2,
        None if prob.possible() => super::core::elimination(m, prob)?,
        None => prob,
    };
    if tracing_omega(m) {
        let atoms = super::omega_m::atoms_list(m)?;
        crate::core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
            crate::m!(
                "After elimination:\nAtoms: ",
                atoms.clone(),
                "\n",
                super::core::problem_msg(&prob2)
            )
        })?;
    }
    if prob2.possible() {
        return split_disjunction(m, p);
    }
    let Some(prf) = prob2.prove_false_q().get().cloned() else {
        unreachable!("an impossible problem carries its proof of `False`")
    };
    let explanation = prob2.explanation_q().clone();
    crate::core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
        let s = lean_obj::LString::from_obj(thunk_get_boxed(Obj::boxed(0), explanation.into_obj()));
        crate::m!(
            "Justification:\n",
            calls::string_to_message_data(s.as_str())
        )
    })?;
    let prf = Closure::from_obj(prf)
        .call(m, Vec::new())
        .map(Expr::from_obj)
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    let prf = meta(m).instantiate_mvars(prf);
    // `trace[omega] m!"… {← inferType prf}"`: the type inferred only when the class is enabled
    // (it walked every leaf's proof, a cache key the size of the proof).
    if tracing_omega(m) {
        let prf_ty = meta(m).infer_type(prf.clone())?;
        crate::core::rt::trace::trace(meta(m), N_TRACE_OMEGA.get(), || {
            crate::m!("omega found a contradiction, proving ", prf_ty.clone())
        })?;
    }
    Ok(prf)
}

/// `omegaTactic cfg`: closes the main goal with `omega`, as an auxiliary theorem.
pub fn omega_tactic(
    t: &mut lean_types::monad::TacticM<'_>,
    cfg: lean_types::init::meta::defs::OmegaConfig,
) -> crate::tactic::runtime::TacticResult<()> {
    // `recordExtraModUse `Init.Omega false`: unless it is the main module.
    {
        let module = N_INIT_OMEGA.get().clone();
        let main = crate::env::environment::main_module(&crate::core::rt::core_m::CoreOps::env(
            t.inner().inner().inner(),
        ));
        if !lean_types::externs::init::prelude::name_beq(&module, &main) {
            let before = crate::core::rt::core_m::CoreOps::env(t.inner().inner().inner());
            crate::env::extra_mod_uses::record_extra_mod_use_core(
                t,
                module,
                false,
                &lean_types::init::prelude::Name::anonymous(),
            )?;
            crate::tactic::elab::tactic::basic::reset_meta_cache_if_env_changed(t, &before);
        }
    }
    crate::tactic::elab::tactic::basic::lift_meta_finishing_tactic(t, move |m, g| {
        if crate::core::rt::options::get_bool(m.options(), N_TERMINAL_TACTICS_AS_SORRY.get(), false)
        {
            return crate::tactic::meta::tactic::util::admit(m, &g, true);
        }
        let Some(g) =
            crate::tactic::elab::tactic::false_or_by_contra::false_or_by_contra(m, &g, None)?
        else {
            return Ok(());
        };
        let g2 = g.clone();
        m.with_mvar_context(&g, move |m| {
            let ty = crate::tactic::meta::tactic::util::get_type(m, &g2)?;
            let g_new = crate::tactic::meta::tactic::util::mk_fresh_expr_synthetic_opaque_mvar(
                m,
                ty.clone(),
                crate::tactic::names::anonymous(),
            )?;
            let hyps: Vec<Expr> = get_local_hyps(m);
            let mut hyp_types = Vec::with_capacity(hyps.len());
            for h in &hyps {
                hyp_types.push(m.infer_type(h.clone())?);
            }
            crate::core::rt::trace::trace(m, N_TRACE_OMEGA.get(), || {
                let n =
                    slean_init::core_data::init::data::repr::nat_repr_fast(Nat::small(hyps.len()));
                let types: Vec<lean_types::lean::message::MessageData> = hyp_types
                    .iter()
                    .map(|e| crate::data::vocab::message_format::of_expr_port(e.clone()))
                    .collect();
                crate::m!(
                    "analyzing ",
                    crate::data::vocab::message::message_of_format(
                        lean_types::init::data::format::basic::Format::text(n)
                    ),
                    " hypotheses:\n",
                    crate::data::vocab::message::message_of_list(List::from_vec(types))
                )
            })?;
            omega(
                m,
                List::from_vec(hyps),
                &crate::data::vocab::expr::mvar_id_bang(&g_new),
                cfg,
            )?;
            let value = crate::meta::basic_misc::exports::instantiate_mvars_profiling(m, g_new)?;
            let e = crate::meta::closure::mk_aux_theorem(
                m,
                &ty,
                &value,
                true,
                lean_types::Option::none(),
                true,
            )?;
            calls::assign(m, &g2, e);
            Ok(())
        })
    })
}

/// `omegaDefault`: `omegaTactic {}`.
pub fn omega_default(
    t: &mut lean_types::monad::TacticM<'_>,
) -> crate::tactic::runtime::TacticResult<()> {
    omega_tactic(t, default_omega_config())
}

fn default_omega_config() -> lean_types::init::meta::defs::OmegaConfig {
    lean_types::init::meta::defs::OmegaConfig::mk(true, true, true, true)
}

/// `evalOmega`: `omega` tries `assumption` (with reducible and instance transparency) first, then
/// runs `omegaTactic` with the elaborated configuration.
pub fn eval_omega(
    t: &mut lean_types::monad::TacticM<'_>,
    stx: &lean_types::init::prelude::Syntax,
) -> crate::tactic::runtime::TacticResult<()> {
    use crate::tactic::runtime::TacticCtxOps;
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), K_OMEGA.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let cfg = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(1));
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(cfg.clone(), K_OPT_CONFIG.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let tk = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(0));
    let unit = |r: crate::tactic::runtime::TacticResult<()>| {
        r.map(|()| Obj::boxed(0)).map_err(|e| e.into_obj())
    };
    let first = Closure::from_monadic_fn_with::<lean_types::monad::TacticFamily>(
        vec![tk.into_obj()],
        0,
        move |t, c, _| {
            let tk = lean_types::init::prelude::Syntax::cast_ref(&c[0]);
            unit(
                t.with_transparency_tactic(crate::meta::basic::TransparencyMode::Instances, |t| {
                    crate::tactic::elab::tactic::builtin_tactic::exports::eval_assumption(t, tk)
                        .map(drop)
                }),
            )
        },
    );
    let second = Closure::from_monadic_fn_with::<lean_types::monad::TacticFamily>(
        vec![cfg.into_obj()],
        1,
        move |t, caps, _| {
            unit((|| {
                let c = crate::tactic::elab::tactic::config_elabs::elab_omega_config(
                    t,
                    lean_types::init::prelude::Syntax::cast_ref(&caps[0]).clone(),
                    default_omega_config(),
                    true,
                )?;
                omega_tactic(t, c)
            })())
        },
    );
    crate::tactic::elab::tactic::basic::exports::or_else(t, first.into_obj(), second.into_obj())?;
    Ok(())
}

lean_obj::import! {
    // `Thunk.pure` (Init/Core.lean's boxed entry: the type argument is erased).
    fn thunk_pure_boxed(alpha: Obj, a: Obj) -> Obj = "l_Thunk_pure___boxed";
}

/// `{}` for `Problem`: every field at its default (`∅` maps and sets at the default capacity, an
/// empty explanation).
fn problem_default() -> lean_types::lean::elab::tactic::omega::core::Problem {
    use lean_types::lean::elab::tactic::omega::core::{Problem, ProblemApi};
    let cap = Nat::small(8);
    let (beq, hashable) = (super::core::coeffs_beq(), super::core::coeffs_hashable());
    let explanation = thunk_pure_boxed(Obj::boxed(0), lean_obj::LString::new("").into_obj());
    Problem::mk(
        LArray::new(),
        Nat::small(0),
        ::lean_obj::retype(
            slean_init::core_data::lean_std::data::hash_map::basic::hash_map_empty_with_capacity(
                ::lean_obj::retype_ref(&beq),
                ::lean_obj::retype_ref(&hashable),
                &cap,
            ),
        ),
        ::lean_obj::retype(
            slean_init::core_data::lean_std::data::hash_set::basic::hash_set_empty_with_capacity(
                ::lean_obj::retype_ref(&beq),
                ::lean_obj::retype_ref(&hashable),
                &cap,
            ),
        ),
        List::nil(),
        true,
        lean_types::Option::none(),
        lean_types::Thunk::from_obj(explanation),
    )
}

static META_PROBLEM_TRIVIAL: lean_obj::LeanLazy<
    lean_types::lean::elab::tactic::omega::frontend::MetaProblem,
> = lean_obj::LeanLazy::new(|| {
    use lean_types::lean::elab::tactic::omega::frontend::{MetaProblem, MetaProblemApi};
    let processed = ::lean_obj::retype(
        slean_init::core_data::lean_std::data::hash_set::basic::hash_set_empty_with_capacity(
            ::lean_obj::retype_ref(crate::lean_globals::lean::expr::EXPR_INST_B_EQ.get()),
            ::lean_obj::retype_ref(crate::lean_globals::lean::expr::EXPR_INST_HASHABLE.get()),
            &Nat::small(8),
        ),
    );
    MetaProblem::mk(problem_default(), List::nil(), List::nil(), processed)
});

/// `MetaProblem.trivial`: `{ problem := {} }`, the other fields at their defaults.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.MetaProblem.trivial",
    module = "Lean.Elab.Tactic.Omega.Frontend"
)]
pub fn meta_problem_trivial() -> lean_types::lean::elab::tactic::omega::frontend::MetaProblem {
    META_PROBLEM_TRIVIAL.get().clone()
}

/// `MetaProblem.instInhabited`: `⟨trivial⟩`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.MetaProblem.instInhabited",
    module = "Lean.Elab.Tactic.Omega.Frontend"
)]
pub fn meta_problem_inst_inhabited() -> lean_types::init::prelude::Inhabited<
    lean_types::lean::elab::tactic::omega::frontend::MetaProblem,
> {
    lean_types::init::prelude::Inhabited::from_obj(META_PROBLEM_TRIVIAL.get().clone().into_obj())
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.commitWhen", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn commit_when(m: &mut OmegaM<'_>, t: Obj) -> MetaResult<Obj> {
        crate::tactic::init_ports();
        let t = lean_obj::closure::Closure::from_obj(t);
        let state = m.inner().get_state();
        let cache = m.get_state();
        let r = t
            .call(m, Vec::new())
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
        let r = lean_types::Prod::<Obj, lean_types::Boxed<bool>>::from_obj(r);
        if !r.snd().get() {
            m.inner_mut().state().set(state);
            m.state().set(cache);
        }
        Ok(r.fst().clone())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.withoutModifyingState", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn without_modifying_state(m: &mut OmegaM<'_>, t: Obj) -> MetaResult<Obj> {
        crate::tactic::init_ports();
        let t = lean_obj::closure::Closure::from_obj(t);
        super::without_modifying_state(m, |m| {
            t.call(m, Vec::new())
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.mkEvalRflProof", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn mk_eval_rfl_proof(m: &mut OmegaM<'_>, e: Expr, lc: &Lc) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::mk_eval_rfl_proof(m, &e, lc)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.mkCoordinateEvalAtomsEq", boxed, red_arg(x0, x1, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn mk_coordinate_eval_atoms_eq(m: &mut OmegaM<'_>, e: Expr, n: Nat) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::mk_coordinate_eval_atoms_eq(m, &e, &n)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.omegaTactic", boxed)]
    pub fn omega_tactic(
        t: &mut lean_types::monad::TacticM<'_>,
        cfg: lean_types::init::meta::defs::OmegaConfig,
    ) -> crate::tactic::runtime::TacticResult<()> {
        crate::tactic::init_ports();
        super::omega_tactic(t, cfg)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.omegaDefault", boxed)]
    pub fn omega_default(
        t: &mut lean_types::monad::TacticM<'_>,
    ) -> crate::tactic::runtime::TacticResult<()> {
        crate::tactic::init_ports();
        super::omega_default(t)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.omega",
        decl = "Lean.Elab.Tactic.Omega.evalOmega",
        lean_src = "Lean/Elab/Tactic/Omega/Frontend.lean:694",
        range = "694:0-698:31",
        selection = "694:4-694:13"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.evalOmega", boxed)]
    pub fn eval_omega(
        t: &mut lean_types::monad::TacticM<'_>,
        stx: lean_types::init::prelude::Syntax,
    ) -> crate::tactic::runtime::TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_omega(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.omegaImpl", boxed)]
    pub fn omega_impl(m: &mut OmegaM<'_>, p: MetaProblem) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::omega_impl(m, p)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.splitDisjunction", boxed)]
    pub fn split_disjunction(m: &mut OmegaM<'_>, p: MetaProblem) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::split_disjunction(m, p)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.succ?")]
    pub fn succ_q(e: Expr) -> lean_types::Option<Expr> {
        crate::tactic::init_ports();
        lean_types::Option::from_option(super::succ_q(&e))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.MetaProblem.pushNot", boxed)]
    pub fn push_not(m: &mut MetaM<'_>, h: Expr, p: Expr) -> MetaResult<lean_types::Option<Expr>> {
        crate::tactic::init_ports();
        Ok(lean_types::Option::from_option(super::push_not(m, &h, &p)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.MetaProblem.addIntEquality", boxed)]
    pub fn add_int_equality(
        m: &mut OmegaM<'_>,
        p: MetaProblem,
        h: Expr,
        x: Expr,
    ) -> MetaResult<MetaProblem> {
        crate::tactic::init_ports();
        super::add_int_equality(m, p, h, x)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.MetaProblem.addIntInequality", boxed)]
    pub fn add_int_inequality(
        m: &mut OmegaM<'_>,
        p: MetaProblem,
        h: Expr,
        y: Expr,
    ) -> MetaResult<MetaProblem> {
        crate::tactic::init_ports();
        super::add_int_inequality(m, p, h, y)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.MetaProblem.addFact", boxed)]
    pub fn add_fact(
        m: &mut OmegaM<'_>,
        p: MetaProblem,
        h: Expr,
    ) -> MetaResult<Prod<MetaProblem, Nat>> {
        crate::tactic::init_ports();
        let (p, n) = super::add_fact(m, p, h)?;
        Ok(Prod::new(p, n))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.MetaProblem.processFacts", boxed)]
    pub fn process_facts(m: &mut OmegaM<'_>, p: MetaProblem) -> MetaResult<Prod<MetaProblem, Nat>> {
        crate::tactic::init_ports();
        let (p, n) = super::process_facts(m, p)?;
        Ok(Prod::new(p, n))
    }

    fn lc_result(r: LcResult) -> Prod<Lc, Prod<Obj, List<Expr>>> {
        Prod::new(r.0, Prod::new(r.1, List::from_vec(r.2)))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.asLinearCombo", boxed)]
    pub fn as_linear_combo(
        m: &mut OmegaM<'_>,
        e: Expr,
    ) -> MetaResult<Prod<Lc, Prod<Obj, List<Expr>>>> {
        crate::tactic::init_ports();
        Ok(lc_result(super::as_linear_combo(m, &e)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.asLinearComboImpl", boxed)]
    pub fn as_linear_combo_impl(
        m: &mut OmegaM<'_>,
        e: Expr,
    ) -> MetaResult<Prod<Lc, Prod<Obj, List<Expr>>>> {
        crate::tactic::init_ports();
        Ok(lc_result(super::as_linear_combo_impl(m, &e)?))
    }

    /// `asLinearComboImpl.rewrite lhs rw` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.asLinearComboImpl.rewrite",
        boxed
    )]
    pub fn rewrite(
        m: &mut OmegaM<'_>,
        lhs: Expr,
        rw: Expr,
    ) -> MetaResult<Prod<Lc, Prod<Obj, List<Expr>>>> {
        crate::tactic::init_ports();
        Ok(lc_result(super::rewrite(m, &lhs, rw)?))
    }

    /// `asLinearComboImpl.handleNatCast e i n` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.asLinearComboImpl.handleNatCast",
        boxed
    )]
    pub fn handle_nat_cast(
        m: &mut OmegaM<'_>,
        e: Expr,
        i: Expr,
        n: Expr,
    ) -> MetaResult<Prod<Lc, Prod<Obj, List<Expr>>>> {
        crate::tactic::init_ports();
        Ok(lc_result(super::handle_nat_cast(m, &e, &i, &n)?))
    }

    /// `asLinearComboImpl.handleFinVal e i n x` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.asLinearComboImpl.handleFinVal",
        boxed
    )]
    pub fn handle_fin_val(
        m: &mut OmegaM<'_>,
        e: Expr,
        i: Expr,
        n: Expr,
        x: Expr,
    ) -> MetaResult<Prod<Lc, Prod<Obj, List<Expr>>>> {
        crate::tactic::init_ports();
        Ok(lc_result(super::handle_fin_val(m, &e, &i, &n, &x)?))
    }

    fn strings(a: &lean_obj::LArray<lean_obj::LString>) -> Vec<String> {
        a.iter().map(|s| s.as_str().to_owned()).collect()
    }

    /// `formatErrorMessage.prettyConstraints names constraints` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.formatErrorMessage.prettyConstraints",
        boxed
    )]
    pub fn pretty_constraints(
        names: &lean_obj::LArray<lean_obj::LString>,
        constraints: &lean_types::lean_std::data::hash_map::basic::HashMap<
            List<Int>,
            lean_types::lean::elab::tactic::omega::core::Fact,
        >,
    ) -> lean_obj::LString {
        lean_obj::LString::new(&super::pretty_constraints(&strings(names), constraints))
    }

    /// `formatErrorMessage.prettyAtoms names atoms mask` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.formatErrorMessage.prettyAtoms",
        boxed
    )]
    pub fn pretty_atoms(
        names: &lean_obj::LArray<lean_obj::LString>,
        atoms: &lean_obj::LArray<Expr>,
        mask: &lean_obj::LArray<lean_types::Boxed<bool>>,
    ) -> lean_types::lean::message::MessageData {
        let atoms: Vec<Expr> = atoms.iter().cloned().collect();
        let mask: Vec<bool> = mask.iter().map(|b| b.get()).collect();
        super::pretty_atoms(&strings(names), &atoms, &mask)
    }

    /// `formatErrorMessage.mentioned atoms constraints` (private, at `MetaM`).
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.formatErrorMessage.mentioned", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
    pub fn mentioned(
        _m: &mut MetaM<'_>,
        atoms: &lean_obj::LArray<Expr>,
        constraints: &lean_types::lean_std::data::hash_map::basic::HashMap<
            List<Int>,
            lean_types::lean::elab::tactic::omega::core::Fact,
        >,
    ) -> MetaResult<lean_obj::LArray<lean_types::Boxed<bool>>> {
        Ok(lean_obj::LArray::from_vec(
            super::mentioned(atoms.len(), constraints)
                .into_iter()
                .map(lean_types::Boxed::new)
                .collect(),
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.mkAtomLinearCombo", boxed)]
    pub fn mk_atom_linear_combo(
        m: &mut OmegaM<'_>,
        e: Expr,
    ) -> MetaResult<Prod<Lc, Prod<Obj, List<Expr>>>> {
        crate::tactic::init_ports();
        Ok(lc_result(super::mk_atom_linear_combo(m, &e)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.formatErrorMessage.inScope",
        boxed
    )]
    pub fn in_scope(m: &mut MetaM<'_>, s: lean_obj::LString) -> MetaResult<bool> {
        crate::tactic::init_ports();
        super::in_scope(m, s.as_str())
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.formatErrorMessage.varNames",
        boxed
    )]
    pub fn var_names(
        m: &mut MetaM<'_>,
        mask: &lean_obj::LArray<lean_types::Boxed<bool>>,
    ) -> MetaResult<lean_obj::LArray<lean_obj::LString>> {
        crate::tactic::init_ports();
        let mask: Vec<bool> = mask.iter().map(|b| b.get()).collect();
        let names = super::var_names(m, &mask)?;
        Ok(lean_obj::LArray::from_vec(
            names.iter().map(|n| lean_obj::LString::new(n)).collect(),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.formatErrorMessage.varNameOf",
        boxed
    )]
    pub fn var_name_of(i: &Nat) -> lean_obj::LString {
        crate::tactic::init_ports();
        lean_obj::LString::new(&super::var_name_of(calls::nat_to_usize(i)))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.formatErrorMessage.prettyConstraint",
        boxed
    )]
    pub fn pretty_constraint(
        e: lean_obj::LString,
        c: &lean_types::init::omega::constraint::Constraint,
    ) -> lean_obj::LString {
        crate::tactic::init_ports();
        lean_obj::LString::new(&super::pretty_constraint(e.as_str(), c))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.formatErrorMessage.prettyCoeffs",
        boxed
    )]
    pub fn pretty_coeffs(
        names: &lean_obj::LArray<lean_obj::LString>,
        coeffs: List<Int>,
    ) -> lean_obj::LString {
        crate::tactic::init_ports();
        let names: Vec<String> = names.iter().map(|s| s.as_str().to_string()).collect();
        lean_obj::LString::new(&super::pretty_coeffs(&names, &coeffs))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.formatErrorMessage", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn format_error_message(
        m: &mut OmegaM<'_>,
        p: lean_types::lean::elab::tactic::omega::core::Problem,
    ) -> MetaResult<lean_types::lean::message::MessageData> {
        crate::tactic::init_ports();
        super::format_error_message(m, &p)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.omega", boxed)]
    pub fn omega(
        m: &mut MetaM<'_>,
        facts: List<Expr>,
        g: lean_types::lean::expr::MVarId,
        cfg: lean_types::init::meta::defs::OmegaConfig,
    ) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::omega(m, facts, &g, cfg)
    }
}

/// `getLocalHyps` at `MetaM`: the local context's declarations other than implementation details,
/// in order, as free variables.
fn get_local_hyps(m: &MetaM<'_>) -> Vec<Expr> {
    use crate::meta::basic::{LocalDeclExt as _, MetaOps as _};
    crate::tactic::calls::lctx_decls(m.lctx())
        .iter()
        .filter(|d| !d.is_implementation_detail())
        .map(|d| Expr::fvar(d.fvar_id().clone()))
        .collect()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_private_lean_elab_tactic_omega_frontend_0_lean_elab_tactic_omega_instevalexpromegaconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Omega_Frontend_0__Lean_Elab_Tactic_Omega_instEvalExprOmegaConfig_evalExpr___boxed" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.instEvalExprOmegaConfig", module = "Lean.Elab.Tactic.Omega.Frontend")] pub c_l_private_lean_elab_tactic_omega_frontend_0_lean_elab_tactic_omega_instevalexpromegaconfig "_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.instEvalExprOmegaConfig" = {
        let v2062_x_1 = boxed(0);
        let v2069_x_1 = s("OmegaConfig");
        let v2069_x_2 = s("Omega");
        let v2069_x_3 = s("Meta");
        let v2069_x_4 = s("Lean");
        let v2062_x_2 = f_l_lean_name_mkstr4(v2069_x_4.clone(), v2069_x_3.clone(), v2069_x_2.clone(), v2069_x_1.clone());
        let v2063_x_1 = f_l_lean_expr_const_override(v2062_x_2.clone(), v2062_x_1.clone());
        let v2064_x_1 = ctor(1, [v2063_x_1.clone()], 0).finish();
        let v2064_x_2 = obj(p_l_private_lean_elab_tactic_omega_frontend_0_lean_elab_tactic_omega_instevalexpromegaconfig_evalexpr_boxed_0());
        ctor(0, [v2064_x_2.clone(), v2064_x_1.clone()], 0).finish()
    } }
}
