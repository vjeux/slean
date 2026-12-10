//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Omega.Core` (Lean/Elab/Tactic/Omega/Core.lean): the
//! `omega` problem and its algorithm (solving equalities, then Fourier-Motzkin elimination).
//!
//! Not ported yet (the compiled originals run, called from here): the proof term builders
//! (`Justification.tidyProof`, `combineProof`, `comboProof`, `bmodProof`, `proof`,
//! `Problem.proveFalse`, `addInequality_proof`, `addEquality_proof`), `Justification.toString`
//! and the `ToExpr`/`ToString` instances. The proofs a problem holds are `OmegaM Expr` closures;
//! the ones built here call those originals.

use crate::calls;
use lean_calls::init::omega::{coeffs as coeffs_calls, constraint as cst};
use lean_calls::lean::elab::tactic::omega::core as orig;
use lean_calls::lean_std::data::hash_map::basic as hm;
use lean_calls::lean_std::data::hash_set::basic as hs;
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, LeanStatic, Nat, Obj, Value};
use lean_types::init::omega::constraint::{Constraint, ConstraintApi};
use lean_types::init::prelude::{BEq, Hashable, Name};
use lean_types::lean::elab::tactic::omega::core::{
    Fact, FactApi, FourierMotzkinData, FourierMotzkinDataApi, Justification, JustificationApi,
    Problem, ProblemApi,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::{MetaM, OmegaFamily, OmegaM};
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_meta::imports::MetaResult;

type Coeffs = List<Int>;

static NAME_TRACE_OMEGA: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    let d = |parts: &[&str]| {
        parts.iter().fold(crate::names::anonymous(), |n, s| {
            Name::str(n, lean_obj::LString::new(s))
        })
    };
    NAME_TRACE_OMEGA.set(d(&["omega"]));
}

/// `mixHash h k` (Lean's runtime `lean_uint64_mix_hash`, `hash` in its `hash.h`).
fn mix_hash(mut h: u64, mut k: u64) -> u64 {
    const M: u64 = 0xc6a4a7935bd1e995;
    k = k.wrapping_mul(M);
    k ^= k >> 47;
    k ^= M;
    h ^= k;
    h.wrapping_mul(M)
}

/// `hash (i : Int)` (Init/Data/Hashable.lean): `UInt64.ofNat (2 * n)` for `ofNat n`,
/// `UInt64.ofNat (2 * n + 1)` for `negSucc n`.
fn int_hash(i: &Int) -> u64 {
    if let Some(v) = i.to_i64() {
        return if v >= 0 {
            (v as u64).wrapping_mul(2)
        } else {
            // `negSucc n` with `n = -v - 1`.
            ((-(v + 1)) as u64).wrapping_mul(2).wrapping_add(1)
        };
    }
    let two64 = Nat::from_u64(u64::MAX).add(&Nat::small(1));
    let (n, odd) = if i >= &Int::from_i64(0) {
        (i.nat_abs(), false)
    } else {
        (i.nat_abs().sub(&Nat::small(1)), true)
    };
    let twice = n.mul(&Nat::small(2));
    let v = if odd {
        twice.add(&Nat::small(1))
    } else {
        twice
    };
    v.modulo(&two64).to_u64().unwrap_or(0)
}

/// `hash (xs : List Int)`: `xs.foldl (fun r a => mixHash r (hash a)) 7`.
fn coeffs_hash(xs: &Coeffs) -> u64 {
    xs.iter().fold(7u64, |r, a| mix_hash(r, int_hash(a)))
}

/// `Coeffs`' `BEq` (structural, `List Int`'s) and `Hashable` (`List`'s over `Int`'s) instances,
/// as closures.
pub(crate) fn coeffs_beq() -> BEq<Coeffs> {
    BEq::from_obj(
        Closure::from_fn(2, |mut args| {
            let b = Coeffs::from_obj(args.pop().unwrap());
            let a = Coeffs::from_obj(args.pop().unwrap());
            Obj::boxed(coeffs_eq(&a, &b) as usize)
        })
        .into_obj(),
    )
}

pub(crate) fn coeffs_hashable() -> Hashable<Coeffs> {
    Hashable::from_obj(
        Closure::from_fn(1, |mut args| {
            use lean_types::BoxedApi;
            let a = Coeffs::from_obj(args.pop().unwrap());
            lean_types::Boxed::<u64>::new(coeffs_hash(&a)).into_obj()
        })
        .into_obj(),
    )
}

fn coeffs_eq(a: &Coeffs, b: &Coeffs) -> bool {
    let (mut x, mut y) = (a.iter(), b.iter());
    loop {
        match (x.next(), y.next()) {
            (None, None) => return true,
            (Some(p), Some(q)) if p == q => {}
            _ => return false,
        }
    }
}

fn get_q(map: &HashMap<Coeffs, Fact>, c: &Coeffs) -> Option<Fact> {
    hm::get_q(coeffs_beq(), coeffs_hashable(), map, c.clone())
        .get()
        .cloned()
}

pub(crate) fn constraints_entries(map: &HashMap<Coeffs, Fact>) -> Vec<(Coeffs, Fact)> {
    hm::to_array(&coeffs_beq(), &coeffs_hashable(), map.clone())
        .iter()
        .map(|p| (p.fst().clone(), p.snd().clone()))
        .collect()
}

fn equalities_entries(set: &HashSet<Coeffs>) -> Vec<Coeffs> {
    hs::to_array(&coeffs_beq(), &coeffs_hashable(), set.clone())
        .iter()
        .cloned()
        .collect()
}

fn to_result(
    r: Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception>,
) -> Result<Obj, Obj> {
    r.map(|e| e.into_obj()).map_err(|e| e.into_obj())
}

/// `Justification.tidy? j` (for `j : Justification s c`): `tidy j` with its new indices when
/// `tidy? (s, c)` changes them.
pub fn justification_tidy_q(
    s: &Constraint,
    c: &Coeffs,
    j: &Justification,
) -> Option<(Constraint, Coeffs, Justification)> {
    let r = cst::tidy_q(Prod::new(s.clone(), c.clone()));
    if r.get().is_none() {
        return None;
    }
    Some((
        cst::tidy_constraint(s.clone(), c.clone()),
        cst::tidy_coeffs(s.clone(), c.clone()),
        Justification::tidy(s.clone(), c.clone(), j.clone()),
    ))
}

/// `Fact.tidy f`.
pub fn fact_tidy(f: Fact) -> Fact {
    match justification_tidy_q(f.constraint(), f.coeffs(), f.justification()) {
        Some((constraint, coeffs, justification)) => Fact::mk(coeffs, constraint, justification),
        None => f,
    }
}

/// `Fact.combo a f b g`.
pub fn fact_combo(a: &Int, f: &Fact, b: &Int, g: &Fact) -> Fact {
    Fact::mk(
        coeffs_calls::combo(a, f.coeffs().clone(), b, g.coeffs().clone()),
        cst::combo(
            a.clone(),
            f.constraint().clone(),
            b.clone(),
            g.constraint().clone(),
        ),
        Justification::combo(
            f.constraint().clone(),
            g.constraint().clone(),
            f.coeffs().clone(),
            g.coeffs().clone(),
            a.clone(),
            f.justification().clone(),
            b.clone(),
            g.justification().clone(),
        ),
    )
}

/// `Problem.isEmpty p`.
pub fn is_empty(p: &Problem) -> bool {
    hm::is_empty(&coeffs_beq(), &coeffs_hashable(), p.constraints())
}

/// `{ assumptions, eliminations }` with the other fields at their defaults.
fn fresh_problem(
    assumptions: LArray<Obj>,
    eliminations: lean_types::List<Prod<Fact, Prod<Nat, Int>>>,
) -> Problem {
    use lean_types::lean::elab::tactic::omega::frontend::MetaProblemApi;
    super::frontend::meta_problem_trivial()
        .problem()
        .clone()
        .with_assumptions(assumptions)
        .with_eliminations(eliminations)
}

/// `Problem.insertConstraint p f`: `f` stored without combining with an existing constraint.
pub fn insert_constraint(p: Problem, f: Fact) -> Problem {
    let x = f.coeffs().clone();
    let s = f.constraint().clone();
    if cst::is_impossible(&s) {
        // The compiled original: its proof of `False` and explanation thunk.
        return orig::insert_constraint(p, f);
    }
    let num_vars = {
        let len = coeffs_calls::length(&x);
        if p.num_vars() < &len {
            len
        } else {
            p.num_vars().clone()
        }
    };
    let exact = cst::is_exact(f.constraint());
    let constraints = hm::insert(
        coeffs_beq(),
        coeffs_hashable(),
        p.constraints().clone(),
        x.clone(),
        f,
    );
    let equalities = if exact {
        hs::insert(coeffs_beq(), coeffs_hashable(), p.equalities().clone(), x)
    } else {
        p.equalities().clone()
    };
    p.with_num_vars(num_vars)
        .with_constraints(constraints)
        .with_equalities(equalities)
}

/// `Problem.addConstraint p f`: `f` combined with any existing constraint on its coefficients.
pub fn add_constraint(p: Problem, f: Fact) -> Problem {
    if !p.possible() {
        return p;
    }
    let x = f.coeffs().clone();
    let s = f.constraint().clone();
    match get_q(p.constraints(), &x) {
        None => {
            // `.trivial`: neither bound.
            if s.lower_bound().get().is_none() && s.upper_bound().get().is_none() {
                p
            } else {
                insert_constraint(p, f)
            }
        }
        Some(g) => {
            let t = g.constraint().clone();
            if !coeffs_eq(&x, g.coeffs()) {
                return p; // unreachable
            }
            let r = cst::combine(s.clone(), t.clone());
            if constraint_eq(&r, &t) {
                p
            } else if constraint_eq(&r, &s) {
                insert_constraint(p, f)
            } else {
                let j = Justification::combine(
                    s.clone(),
                    t.clone(),
                    x.clone(),
                    f.justification().clone(),
                    g.justification().clone(),
                );
                insert_constraint(p, Fact::mk(x, r, j))
            }
        }
    }
}

fn constraint_eq(a: &Constraint, b: &Constraint) -> bool {
    let opt_eq = |x: &lean_types::Option<Int>, y: &lean_types::Option<Int>| match (x.get(), y.get())
    {
        (None, None) => true,
        (Some(p), Some(q)) => p == q,
        _ => false,
    };
    opt_eq(a.lower_bound(), b.lower_bound()) && opt_eq(a.upper_bound(), b.upper_bound())
}

fn min_nat_abs(c: &Coeffs) -> Nat {
    super::min_nat_abs::min_nat_abs(c.iter())
}

fn max_nat_abs(c: &Coeffs) -> Nat {
    super::min_nat_abs::max_nat_abs(c.iter())
}

/// `Problem.selectEquality p`: the first equality with a `±1` coefficient, else the one with the
/// least `(minNatAbs, maxNatAbs)`, with its `minNatAbs`.
pub fn select_equality(p: &Problem) -> Option<(Coeffs, Nat)> {
    let two = Nat::small(2);
    let mut acc: Option<(Coeffs, Nat)> = None;
    for c in equalities_entries(p.equalities()) {
        acc = match acc {
            None => {
                let m = min_nat_abs(&c);
                Some((c, m))
            }
            Some((r, m)) => {
                if two <= m {
                    let m2 = min_nat_abs(&c);
                    if m2 < m || (m2 == m && max_nat_abs(&c) < max_nat_abs(&r)) {
                        Some((c, m2))
                    } else {
                        Some((r, m))
                    }
                } else {
                    Some((r, m))
                }
            }
        };
    }
    acc
}

/// `Problem.replayEliminations p f`: the solved equalities applied to `f` (oldest first).
pub fn replay_eliminations(p: &Problem, f: Fact) -> Fact {
    let elims: Vec<Prod<Fact, Prod<Nat, Int>>> = p.eliminations().iter().cloned().collect();
    elims.iter().rev().fold(f, |g, e| {
        let (f, i, s) = (e.fst(), e.snd().fst(), e.snd().snd());
        let y = coeffs_calls::get(g.coeffs(), i.clone());
        if y == Int::from_i64(0) {
            g
        } else {
            let k = Int::from_i64(-1).mul(s).mul(&y);
            fact_combo(&k, f, &Int::from_i64(1), &g)
        }
    })
}

/// `Problem.solveEasyEquality p c`: the variable with a `±1` coefficient in the equality at `c`
/// eliminated from every constraint.
pub fn solve_easy_equality(p: Problem, c: &Coeffs) -> Problem {
    let one = Nat::small(1);
    let i = c
        .iter()
        .position(|a| a.nat_abs() == one)
        .map(Nat::small)
        .unwrap_or_else(|| Nat::small(0));
    let ci = coeffs_calls::get(c, i.clone());
    let zero = Int::from_i64(0);
    let sign = if ci > zero {
        Int::from_i64(1)
    } else if ci < zero {
        Int::from_i64(-1)
    } else {
        zero.clone()
    };
    let Some(f) = get_q(p.constraints(), c) else {
        return p; // unreachable
    };
    let elims = lean_types::List::cons(
        Prod::new(f.clone(), Prod::new(i.clone(), sign.clone())),
        p.eliminations().clone(),
    );
    let mut p2 = fresh_problem(p.assumptions().clone(), elims);
    for (coeffs, g) in constraints_entries(p.constraints()) {
        let x = coeffs_calls::get(&coeffs, i.clone());
        if x == zero {
            p2 = add_constraint(p2, g);
        } else {
            let k = Int::from_i64(-1).mul(&sign).mul(&x);
            p2 = add_constraint(p2, fact_tidy(fact_combo(&k, &f, &Int::from_i64(1), &g)));
        }
    }
    p2
}

/// `Problem.dealWithHardEquality p c` (the compiled original: its `toExpr` terms).
pub fn deal_with_hard_equality(m: &mut OmegaM<'_>, p: Problem, c: &Coeffs) -> MetaResult<Problem> {
    orig::deal_with_hard_equality(m, p, c.clone())
}

/// `Problem.solveEquality p c m`.
pub fn solve_equality(m: &mut OmegaM<'_>, p: Problem, c: &Coeffs, n: &Nat) -> MetaResult<Problem> {
    if n == &Nat::small(1) {
        Ok(solve_easy_equality(p, c))
    } else {
        deal_with_hard_equality(m, p, c)
    }
}

/// `Problem.solveEqualities p`.
pub fn solve_equalities(m: &mut OmegaM<'_>, mut p: Problem) -> MetaResult<Problem> {
    loop {
        if !p.possible() {
            return Ok(p);
        }
        match select_equality(&p) {
            Some((c, n)) => p = solve_equality(m, p, &c, &n)?,
            None => return Ok(p),
        }
    }
}

/// `do mkSorry (← mkFreshExprMVar none) false`: the default proof of an assumption.
fn sorry_proof() -> Obj {
    Closure::from_monadic_fn::<OmegaFamily>(0, |m, _| {
        let meta = m
            .inner_mut()
            .inner_mut()
            .inner_mut()
            .inner_mut()
            .inner_mut();
        let ty = lean_calls::lean::meta::basic::mk_fresh_expr_m_var(
            meta,
            lean_types::Option::none(),
            lean_types::lean::metavar_context::MetavarKind::Natural as u8,
            crate::names::anonymous(),
        );
        let ty = match ty {
            Ok(t) => t,
            Err(e) => return Err(e.into_obj()),
        };
        to_result(lean_calls::lean::meta::sorry::mk_sorry(meta, ty, false))
    })
    .into_obj()
}

fn add_assumption(
    p: Problem,
    r_const: Int,
    coeffs: Coeffs,
    prf: Option<Obj>,
    equality: bool,
) -> Problem {
    let prf = prf.unwrap_or_else(sorry_proof);
    let i = Nat::small(p.assumptions().len());
    let (c1, x1) = (r_const.clone(), coeffs.clone());
    let proof = Closure::from_monadic_fn::<OmegaFamily>(0, move |m, _| {
        to_result(if equality {
            orig::add_equality_proof(m, &c1, &x1, prf.clone())
        } else {
            orig::add_inequality_proof(m, &c1, &x1, prf.clone())
        })
    });
    let assumptions = p.assumptions().clone().push(proof.into_obj());
    let neg = r_const.neg();
    let constraint = Constraint::mk(
        lean_types::Option::some(neg.clone()),
        if equality {
            lean_types::Option::some(neg)
        } else {
            lean_types::Option::none()
        },
    );
    let f = Fact::mk(
        coeffs.clone(),
        constraint.clone(),
        Justification::assumption(constraint, coeffs, i),
    );
    let f = replay_eliminations(&p, f);
    let f = fact_tidy(f);
    add_constraint(p.with_assumptions(assumptions), f)
}

/// `Problem.addInequality p const coeffs prf?`: `const + coeffs ⬝ atoms ≥ 0`.
pub fn add_inequality(p: Problem, r_const: Int, coeffs: Coeffs, prf: Option<Obj>) -> Problem {
    add_assumption(p, r_const, coeffs, prf, false)
}

/// `Problem.addEquality p const coeffs prf?`: `const + coeffs ⬝ atoms = 0`.
pub fn add_equality(p: Problem, r_const: Int, coeffs: Coeffs, prf: Option<Obj>) -> Problem {
    add_assumption(p, r_const, coeffs, prf, true)
}

type Entry = Prod<Int, Prod<Coeffs, lean_types::Option<Obj>>>;

/// `Problem.addInequalities p ineqs`.
pub fn add_inequalities(p: Problem, ineqs: &lean_types::List<Entry>) -> Problem {
    ineqs.iter().fold(p, |p, e| {
        add_inequality(
            p,
            e.fst().clone(),
            e.snd().fst().clone(),
            e.snd().snd().get().cloned(),
        )
    })
}

/// `Problem.addEqualities p eqs`.
pub fn add_equalities(p: Problem, eqs: &lean_types::List<Entry>) -> Problem {
    eqs.iter().fold(p, |p, e| {
        add_equality(
            p,
            e.fst().clone(),
            e.snd().fst().clone(),
            e.snd().snd().get().cloned(),
        )
    })
}

/// One variable's Fourier-Motzkin data, built in Rust and converted at the end.
struct FmData {
    var: usize,
    irrelevant: Vec<Fact>,
    lower: Vec<(Fact, Int)>,
    upper: Vec<(Fact, Int)>,
    lower_exact: bool,
    upper_exact: bool,
}

/// `Problem.fourierMotzkinData p`: the Fourier-Motzkin data of each variable.
pub fn fourier_motzkin_data(p: &Problem) -> Vec<FourierMotzkinData> {
    let n = calls::nat_to_usize(p.num_vars());
    let mut data: Vec<FmData> = (0..n)
        .map(|var| FmData {
            var,
            irrelevant: Vec::new(),
            lower: Vec::new(),
            upper: Vec::new(),
            lower_exact: true,
            upper_exact: true,
        })
        .collect();
    let zero = Int::from_i64(0);
    let one = Nat::small(1);
    for (_, f) in constraints_entries(p.constraints()) {
        let xs = f.coeffs().clone();
        let s = f.constraint().clone();
        for (i, d) in data.iter_mut().enumerate() {
            let x = coeffs_calls::get(&xs, Nat::small(i));
            if x == zero {
                // `f :: d.irrelevant`.
                d.irrelevant.push(f.clone());
            } else {
                let s2 = cst::scale(x.clone(), s.clone());
                if s2.lower_bound().get().is_some() {
                    d.lower.push((f.clone(), x.clone()));
                    d.lower_exact = d.lower_exact && x.nat_abs() == one;
                }
                if s2.upper_bound().get().is_some() {
                    d.upper.push((f.clone(), x.clone()));
                    d.upper_exact = d.upper_exact && x.nat_abs() == one;
                }
            }
        }
    }
    // The lists were built by consing: newest first.
    data.into_iter()
        .map(|d| {
            let pairs = |v: Vec<(Fact, Int)>| {
                List::from_vec(v.into_iter().rev().map(|(f, x)| Prod::new(f, x)).collect())
            };
            FourierMotzkinData::mk(
                Nat::small(d.var),
                List::from_vec(d.irrelevant.into_iter().rev().collect()),
                pairs(d.lower),
                pairs(d.upper),
                d.lower_exact,
                d.upper_exact,
            )
        })
        .collect()
}

fn fm_is_empty(d: &FourierMotzkinData) -> bool {
    d.lower_bounds().is_nil() && d.upper_bounds().is_nil()
}

fn fm_size(d: &FourierMotzkinData) -> Nat {
    Nat::small(d.lower_bounds().iter().count()).mul(&Nat::small(d.upper_bounds().iter().count()))
}

fn fm_exact(d: &FourierMotzkinData) -> bool {
    d.lower_exact() || d.upper_exact()
}

/// `Problem.fourierMotzkinSelect data` (the compiled original: its trace formats tuples).
pub fn fourier_motzkin_select(
    m: &mut MetaM<'_>,
    data: Vec<FourierMotzkinData>,
) -> MetaResult<FourierMotzkinData> {
    orig::fourier_motzkin_select(m, &LArray::from_vec(data))
}

/// `Problem.fourierMotzkin p`: one variable eliminated.
pub fn fourier_motzkin(m: &mut MetaM<'_>, p: &Problem) -> MetaResult<Problem> {
    let data = fourier_motzkin_data(p);
    let d = fourier_motzkin_select(m, data)?;
    let mut r = fresh_problem(p.assumptions().clone(), p.eliminations().clone());
    for f in d.irrelevant().iter() {
        r = insert_constraint(r, f.clone());
    }
    let upper: Vec<Prod<Fact, Int>> = d.upper_bounds().iter().cloned().collect();
    for lb in d.lower_bounds().iter() {
        let (f, b) = (lb.fst(), lb.snd());
        for ub in &upper {
            let (g, a) = (ub.fst(), ub.snd());
            r = add_constraint(r, fact_tidy(fact_combo(a, f, &b.neg(), g)));
        }
    }
    Ok(r)
}

pub(crate) fn problem_msg(p: &Problem) -> lean_types::lean::message::MessageData {
    calls::string_to_message_data(&problem_to_string(p))
}

/// `Problem.runOmega p`.
pub fn run_omega(m: &mut OmegaM<'_>, p: Problem) -> MetaResult<Problem> {
    let meta = m
        .inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut();
    slean_core::rt::trace::trace(meta, NAME_TRACE_OMEGA.get(), || {
        slean_core::m!("Running omega on:\n", problem_msg(&p))
    })?;
    if p.possible() {
        let p2 = solve_equalities(m, p)?;
        elimination(m, p2)
    } else {
        Ok(p)
    }
}

/// `Problem.elimination p`: as `runOmega`, after a first round of solving equalities.
pub fn elimination(m: &mut OmegaM<'_>, p: Problem) -> MetaResult<Problem> {
    if !p.possible() || is_empty(&p) {
        return Ok(p);
    }
    let meta = m
        .inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut();
    slean_core::rt::trace::trace(meta, NAME_TRACE_OMEGA.get(), || {
        slean_core::m!("Running Fourier-Motzkin elimination on:\n", problem_msg(&p))
    })?;
    let meta = m
        .inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut();
    let p2 = fourier_motzkin(meta, &p)?;
    run_omega(m, p2)
}

// ---- The module's constants, built in Rust (spec 002 FR16) ----

fn dotted_name(parts: &[&str]) -> Name {
    parts.iter().fold(crate::names::anonymous(), |n, s| {
        Name::str(n, lean_obj::LString::new(s))
    })
}

fn const0(parts: &[&str]) -> lean_types::lean::expr::Expr {
    lean_types::lean::expr::Expr::r#const(dotted_name(parts), List::nil())
}

/// `mkApp (mkConst c [levelZero]) (.const ``Int [])`: `List`/`Option` constructors at `Int`, as
/// `ToExpr (List Int)` and `ToExpr (Option Int)` build them.
fn ctor_at_int(parts: &[&str]) -> lean_types::lean::expr::Expr {
    use lean_types::lean::level::Level;
    let c = lean_types::lean::expr::Expr::r#const(
        dotted_name(parts),
        List::cons(Level::zero(), List::nil()),
    );
    lean_types::lean::expr::Expr::app(c, const0(&["Int"]))
}

static LINEAR_COMBO_MK: lean_obj::LeanLazy<lean_types::lean::expr::Expr> =
    lean_obj::LeanLazy::new(|| const0(&["Lean", "Omega", "LinearCombo", "mk"]));
static LINEAR_COMBO: lean_obj::LeanLazy<lean_types::lean::expr::Expr> =
    lean_obj::LeanLazy::new(|| const0(&["Lean", "Omega", "LinearCombo"]));
static CONSTRAINT_MK: lean_obj::LeanLazy<lean_types::lean::expr::Expr> =
    lean_obj::LeanLazy::new(|| const0(&["Lean", "Omega", "Constraint", "mk"]));
static CONSTRAINT: lean_obj::LeanLazy<lean_types::lean::expr::Expr> =
    lean_obj::LeanLazy::new(|| const0(&["Lean", "Omega", "Constraint"]));
static LIST_NIL_INT: lean_obj::LeanLazy<lean_types::lean::expr::Expr> =
    lean_obj::LeanLazy::new(|| ctor_at_int(&["List", "nil"]));
static LIST_CONS_INT: lean_obj::LeanLazy<lean_types::lean::expr::Expr> =
    lean_obj::LeanLazy::new(|| ctor_at_int(&["List", "cons"]));
static OPTION_NONE_INT: lean_obj::LeanLazy<lean_types::lean::expr::Expr> =
    lean_obj::LeanLazy::new(|| ctor_at_int(&["Option", "none"]));
static OPTION_SOME_INT: lean_obj::LeanLazy<lean_types::lean::expr::Expr> =
    lean_obj::LeanLazy::new(|| ctor_at_int(&["Option", "some"]));

/// `toExpr (i : Int)` (`instToExprInt`).
fn int_to_expr(i: &Int) -> lean_types::lean::expr::Expr {
    let inst = lean_calls::lean::to_expr::INST_TO_EXPR_INT.get();
    lean_types::lean::expr::Expr::from_obj(
        Closure::from_obj(lean_types::lean::to_expr::ToExprApi::to_expr(inst).clone())
            .apply1(i.clone().into_obj()),
    )
}

/// `toExpr (c : List Int)` (`List.toExprAux` with `ToExpr (List Int)`'s `nil` and `cons`).
fn coeffs_to_expr(c: &Coeffs) -> lean_types::lean::expr::Expr {
    use lean_types::lean::expr::Expr;
    let items: Vec<Int> = c.iter().cloned().collect();
    items
        .iter()
        .rev()
        .fold(LIST_NIL_INT.get().clone(), |acc, a| {
            Expr::app(Expr::app(LIST_CONS_INT.get().clone(), int_to_expr(a)), acc)
        })
}

/// `toExpr (o : Option Int)`.
fn option_int_to_expr(o: &lean_types::Option<Int>) -> lean_types::lean::expr::Expr {
    use lean_types::lean::expr::Expr;
    match o.get() {
        None => OPTION_NONE_INT.get().clone(),
        Some(a) => Expr::app(OPTION_SOME_INT.get().clone(), int_to_expr(a)),
    }
}

/// `toExpr lc` (`instToExprLinearCombo`).
pub fn linear_combo_to_expr(
    lc: &lean_types::init::omega::linear_combo::LinearCombo,
) -> lean_types::lean::expr::Expr {
    use lean_types::init::omega::linear_combo::LinearComboApi;
    use lean_types::lean::expr::Expr;
    Expr::app(
        Expr::app(LINEAR_COMBO_MK.get().clone(), int_to_expr(lc.r#const())),
        coeffs_to_expr(lc.coeffs()),
    )
}

/// `toExpr s` (`instToExprConstraint`).
pub fn constraint_to_expr(s: &Constraint) -> lean_types::lean::expr::Expr {
    use lean_types::lean::expr::Expr;
    Expr::app(
        Expr::app(
            CONSTRAINT_MK.get().clone(),
            option_int_to_expr(s.lower_bound()),
        ),
        option_int_to_expr(s.upper_bound()),
    )
}

/// `instToExprLinearCombo`: its `toExpr` the ported lambda over `instToExprInt`.
pub fn inst_to_expr_linear_combo()
-> lean_types::lean::to_expr::ToExpr<lean_types::init::omega::linear_combo::LinearCombo> {
    use lean_types::lean::to_expr::{ToExpr, ToExprApi};
    let f = to_expr_linear_combo_pap(lean_calls::lean::to_expr::INST_TO_EXPR_INT.get().clone());
    ToExpr::mk(f.into_obj(), LINEAR_COMBO.get().clone())
}

/// `instToExprConstraint`: its `toExpr` the ported lambda.
pub fn inst_to_expr_constraint() -> lean_types::lean::to_expr::ToExpr<Constraint> {
    use lean_types::lean::to_expr::{ToExpr, ToExprApi};
    ToExpr::mk(
        to_expr_constraint_pap().into_obj(),
        CONSTRAINT.get().clone(),
    )
}

lean_obj::import! {
    // `instToExprLinearCombo._lam_0` (ported below) over the `ToExpr Int` instance.
    pub pap fn to_expr_linear_combo_pap(inst: lean_types::lean::to_expr::ToExpr<Int>) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0" / 2;
    // `instToExprConstraint._lam_0` (ported below).
    pub pap fn to_expr_constraint_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___boxed" / 1;
}

/// `toString p` (`Problem.instToString`): the constraints, one per line, or `trivial` or
/// `impossible`.
pub fn problem_to_string(p: &Problem) -> String {
    if !p.possible() {
        return "impossible".to_string();
    }
    let entries = hm::to_list(&coeffs_beq(), &coeffs_hashable(), p.constraints().clone());
    if entries.iter().next().is_none() {
        return "trivial".to_string();
    }
    let lines: Vec<String> = entries
        .iter()
        .map(|e| {
            let coeffs: Coeffs = e.fst().clone();
            let fact: Fact = e.snd().clone();
            format!(
                "{} ∈ {}",
                int_list_to_string(&coeffs),
                constraint_to_string(fact.constraint())
            )
        })
        .collect();
    lines.join("\n")
}

/// `toString (l : List Int)`.
fn int_list_to_string(l: &Coeffs) -> String {
    let items: Vec<String> = l.iter().map(|i| i.to_string()).collect();
    format!("[{}]", items.join(", "))
}

/// `toString (c : Constraint)` (`Constraint.instToString`).
fn constraint_to_string(c: &Constraint) -> String {
    let f = Closure::from_obj(
        lean_types::init::data::to_string::basic::ToStringApi::to_string(cst::INST_TO_STRING.get())
            .clone(),
    );
    lean_obj::LString::from_obj(f.apply1(c.clone().into_obj()))
        .as_str()
        .to_string()
}

/// `Problem.proveFalse?_spec._autoParam`: the syntax of the field's `by rfl` (source info
/// dropped, as `quoteAutoTactic` stores it).
pub fn prove_false_spec_auto_param() -> lean_types::init::prelude::Syntax {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi, Syntax, SyntaxApi};
    let node = |k: &[&str], args: Vec<Syntax>| {
        Syntax::node(SourceInfo::none(), dotted_name(k), LArray::from_vec(args))
    };
    let rfl = node(
        &["Lean", "Parser", "Tactic", "tacticRfl"],
        vec![Syntax::atom(
            SourceInfo::none(),
            lean_obj::LString::new("rfl"),
        )],
    );
    let null = Syntax::node(
        SourceInfo::none(),
        // Read at initialization: a closed name, not a crate static (whose initializer may not
        // have run yet).
        dotted_name(&["null"]),
        LArray::from_vec(vec![rfl]),
    );
    node(
        &["Lean", "Parser", "Tactic", "tacticSeq"],
        vec![node(
            &["Lean", "Parser", "Tactic", "tacticSeq1Indented"],
            vec![null],
        )],
    )
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    pub fn to_expr_linear_combo_lam(inst: Obj, lc: Obj) -> Obj {
        crate::init_ports();
        let _ = inst;
        let lc = lean_types::init::omega::linear_combo::LinearCombo::from_obj(lc);
        super::linear_combo_to_expr(&lc).into_obj()
    }

    pub fn to_expr_constraint_lam(s: &Obj) -> Obj {
        crate::init_ports();
        super::constraint_to_expr(&Constraint::from_obj(s.clone())).into_obj()
    }

    pub fn fact_tidy(f: Fact) -> Fact {
        crate::init_ports();
        super::fact_tidy(f)
    }

    pub fn fact_combo(a: Int, f: Fact, b: Int, g: Fact) -> Fact {
        crate::init_ports();
        super::fact_combo(&a, &f, &b, &g)
    }

    pub fn is_empty(p: &Problem) -> bool {
        crate::init_ports();
        super::is_empty(p)
    }

    pub fn add_constraint(p: Problem, f: Fact) -> Problem {
        crate::init_ports();
        super::add_constraint(p, f)
    }

    pub fn select_equality(p: &Problem) -> lean_types::Option<Prod<Coeffs, Nat>> {
        crate::init_ports();
        lean_types::Option::from_option(super::select_equality(p).map(|(c, n)| Prod::new(c, n)))
    }

    pub fn replay_eliminations(p: Problem, f: Fact) -> Fact {
        crate::init_ports();
        super::replay_eliminations(&p, f)
    }

    pub fn solve_easy_equality(p: Problem, c: &Coeffs) -> Problem {
        crate::init_ports();
        super::solve_easy_equality(p, c)
    }

    pub fn solve_equality(
        m: &mut OmegaM<'_>,
        p: Problem,
        c: Coeffs,
        n: &Nat,
    ) -> MetaResult<Problem> {
        crate::init_ports();
        super::solve_equality(m, p, &c, n)
    }

    pub fn solve_equalities(m: &mut OmegaM<'_>, p: Problem) -> MetaResult<Problem> {
        crate::init_ports();
        super::solve_equalities(m, p)
    }

    pub fn add_inequality(
        p: Problem,
        r_const: Int,
        coeffs: Coeffs,
        prf: lean_types::Option<Obj>,
    ) -> Problem {
        crate::init_ports();
        super::add_inequality(p, r_const, coeffs, prf.get().cloned())
    }

    pub fn add_equality(
        p: Problem,
        r_const: Int,
        coeffs: Coeffs,
        prf: lean_types::Option<Obj>,
    ) -> Problem {
        crate::init_ports();
        super::add_equality(p, r_const, coeffs, prf.get().cloned())
    }

    pub fn add_inequalities(p: Problem, ineqs: lean_types::List<Entry>) -> Problem {
        crate::init_ports();
        super::add_inequalities(p, &ineqs)
    }

    pub fn add_equalities(p: Problem, eqs: lean_types::List<Entry>) -> Problem {
        crate::init_ports();
        super::add_equalities(p, &eqs)
    }

    pub fn fm_is_empty(d: &FourierMotzkinData) -> bool {
        crate::init_ports();
        super::fm_is_empty(d)
    }

    pub fn fm_size(d: &FourierMotzkinData) -> Nat {
        crate::init_ports();
        super::fm_size(d)
    }

    pub fn fm_exact(d: &FourierMotzkinData) -> bool {
        crate::init_ports();
        super::fm_exact(d)
    }

    pub fn fourier_motzkin_data(p: Problem) -> LArray<FourierMotzkinData> {
        crate::init_ports();
        LArray::from_vec(super::fourier_motzkin_data(&p))
    }

    pub fn fourier_motzkin(m: &mut MetaM<'_>, p: Problem) -> MetaResult<Problem> {
        crate::init_ports();
        super::fourier_motzkin(m, &p)
    }

    pub fn run_omega(m: &mut OmegaM<'_>, p: Problem) -> MetaResult<Problem> {
        crate::init_ports();
        super::run_omega(m, p)
    }

    pub fn elimination(m: &mut OmegaM<'_>, p: Problem) -> MetaResult<Problem> {
        crate::init_ports();
        super::elimination(m, p)
    }
}
