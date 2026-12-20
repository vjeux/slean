//! Port of Lean v4.37.0's `Lean.Elab.Tactic.Omega.Core` (Lean/Elab/Tactic/Omega/Core.lean): the
//! `omega` problem and its algorithm (solving equalities, then Fourier-Motzkin elimination).
//! The proofs a problem holds are `OmegaM Expr` closures (`Proof`), built from the proof term
//! builders here (`Justification.proof`, `Problem.proveFalse`, `addInequality_proof`, ...).

use crate::m;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, LeanStatic, Nat, Obj, Value};
use lean_types::init::omega::constraint::{Constraint, ConstraintApi};
use lean_types::init::prelude::{BEq, Hashable, Name};
use lean_types::lean::elab::tactic::omega::core::{
    Fact, FactApi, FourierMotzkinData, FourierMotzkinDataApi, Justification, JustificationApi,
    Problem, ProblemApi,
};
use lean_types::lean::expr::Expr;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::{MetaM, OmegaFamily, OmegaM};
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_init::core_data::lean_std::data::hash_map::basic as hm;
use slean_init::core_data::lean_std::data::hash_set::basic as hs;
use slean_init::tactics::init::omega::{coeffs as coeffs_calls, constraint as cst};

type Coeffs = List<Int>;

static NAME_TRACE_OMEGA: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    let d = |parts: &[&str]| {
        parts
            .iter()
            .fold(crate::tactic::names::anonymous(), |n, s| {
                Name::str(n, lean_obj::LString::new(s))
            })
    };
    NAME_TRACE_OMEGA.set(d(&["omega"]));
}

// `mixHash` (`lean_uint64_mix_hash`): the workspace's one copy.
use slean_base::hash::mix_hash;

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
    // A big integer, from its lowest limb alone (allocating nothing): `2 * n mod 2^64` for
    // `ofNat n`, and `2 * (m - 1) + 1 = 2 * m - 1 mod 2^64` for `-m = negSucc (m - 1)`.
    let Some((neg, mag)) = i.parts() else {
        return 0;
    };
    let low = mag.first().copied().unwrap_or(0).wrapping_mul(2);
    if neg { low.wrapping_sub(1) } else { low }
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
    hm::hash_map_get_q(
        ::lean_obj::retype(coeffs_beq()),
        ::lean_obj::retype(coeffs_hashable()),
        ::lean_obj::retype_ref(map),
        c.clone().into_obj(),
    )
    .get()
    .cloned()
    .map(Fact::from_obj)
}

pub(crate) fn constraints_entries(map: &HashMap<Coeffs, Fact>) -> Vec<(Coeffs, Fact)> {
    hm::hash_map_to_array(
        ::lean_obj::retype_ref(&coeffs_beq()),
        ::lean_obj::retype_ref(&coeffs_hashable()),
        ::lean_obj::retype(map.clone()),
    )
    .iter()
    .map(|p| {
        (
            Coeffs::from_obj(p.fst().clone()),
            Fact::from_obj(p.snd().clone()),
        )
    })
    .collect()
}

fn equalities_entries(set: &HashSet<Coeffs>) -> Vec<Coeffs> {
    hs::hash_set_to_array(
        ::lean_obj::retype_ref(&coeffs_beq()),
        ::lean_obj::retype_ref(&coeffs_hashable()),
        ::lean_obj::retype(set.clone()),
    )
    .iter()
    .cloned()
    .map(Coeffs::from_obj)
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
    hm::hash_map_is_empty(
        ::lean_obj::retype_ref(&coeffs_beq()),
        ::lean_obj::retype_ref(&coeffs_hashable()),
        ::lean_obj::retype_ref(p.constraints()),
    )
}

/// `{ assumptions, eliminations }` with the other fields at their defaults.
pub(crate) fn fresh_problem(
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

// ----- The proof terms (Lean/Elab/Tactic/Omega/Core.lean) -----

lean_obj::import! {
    // `Thunk.mk fn` (the boxed form: the erased type first).
    fn thunk_mk_boxed(alpha: Obj, f: Obj) -> Obj = "l_Thunk_mk___boxed";
}

fn omega_const(parts: &[&str]) -> lean_types::lean::expr::Expr {
    lean_types::lean::expr::Expr::r#const(dotted_name(parts), lean_types::List::nil())
}

fn nat_to_expr(n: &Nat) -> lean_types::lean::expr::Expr {
    crate::data::vocab::expr::mk_nat_lit(n.clone())
}

fn app_n(
    f: lean_types::lean::expr::Expr,
    args: Vec<lean_types::lean::expr::Expr>,
) -> lean_types::lean::expr::Expr {
    args.into_iter().fold(f, lean_types::lean::expr::Expr::app)
}

/// `Justification.tidyProof s x v prf`.
pub fn tidy_proof(s: &Constraint, x: &Coeffs, v: &Expr, prf: Expr) -> Expr {
    app_n(
        closed!(omega_const(&["Lean", "Omega", "tidy_sat"])),
        vec![constraint_to_expr(s), coeffs_to_expr(x), v.clone(), prf],
    )
}

/// `Justification.combineProof s t x v ps pt`.
pub fn combine_proof(
    s: &Constraint,
    t: &Constraint,
    x: &Coeffs,
    v: &Expr,
    ps: Expr,
    pt: Expr,
) -> Expr {
    app_n(
        closed!(omega_const(&[
            "Lean",
            "Omega",
            "Constraint",
            "combine_sat'"
        ])),
        vec![
            constraint_to_expr(s),
            constraint_to_expr(t),
            coeffs_to_expr(x),
            v.clone(),
            ps,
            pt,
        ],
    )
}

/// `Justification.comboProof s t a x b y v px py`.
#[allow(clippy::too_many_arguments)]
pub fn combo_proof(
    s: &Constraint,
    t: &Constraint,
    a: &Int,
    x: &Coeffs,
    b: &Int,
    y: &Coeffs,
    v: &Expr,
    px: Expr,
    py: Expr,
) -> Expr {
    app_n(
        closed!(omega_const(&["Lean", "Omega", "combo_sat'"])),
        vec![
            constraint_to_expr(s),
            constraint_to_expr(t),
            int_to_expr(a),
            coeffs_to_expr(x),
            int_to_expr(b),
            coeffs_to_expr(y),
            v.clone(),
            px,
            py,
        ],
    )
}

/// `mkDecideProof p`, with `inst` the instance of `Decidable p` that instance synthesis finds:
/// `of_decide_eq_true (id (Eq.refl true) : decide p = true)`, Lean's term, built without the
/// application builder's metavariables and instance synthesis (spec 027 FR18: each leaf of an
/// `omega` proof decides that its constraint is impossible).
pub(super) fn decide_proof(
    p: lean_types::lean::expr::Expr,
    inst: lean_types::lean::expr::Expr,
) -> lean_types::lean::expr::Expr {
    use lean_types::lean::expr::Expr as E;
    use lean_types::lean::level::Level;
    let bool_ty = closed!(E::r#const(dotted_name(&["Bool"]), lean_types::List::nil()));
    let tt = closed!(E::r#const(
        dotted_name(&["Bool", "true"]),
        lean_types::List::nil()
    ));
    let decide = app_n(
        closed!(E::r#const(
            dotted_name(&["Decidable", "decide"]),
            lean_types::List::nil()
        )),
        vec![p.clone(), inst.clone()],
    );
    let ty = app_n(
        closed!(E::r#const(
            dotted_name(&["Eq"]),
            lean_types::List::cons(Level::succ(Level::zero()), lean_types::List::nil())
        )),
        vec![bool_ty.clone(), decide, tt.clone()],
    );
    let refl = app_n(
        closed!(E::r#const(
            dotted_name(&["Eq", "refl"]),
            lean_types::List::cons(Level::succ(Level::zero()), lean_types::List::nil())
        )),
        vec![bool_ty, tt],
    );
    let hint = app_n(
        closed!(E::r#const(
            dotted_name(&["id"]),
            lean_types::List::cons(Level::zero(), lean_types::List::nil())
        )),
        vec![ty, refl],
    );
    app_n(
        closed!(E::r#const(
            dotted_name(&["of_decide_eq_true"]),
            lean_types::List::nil()
        )),
        vec![p, inst, hint],
    )
}

/// `Justification.bmodProof m r i x v w`.
pub fn bmod_proof(
    mm: &mut MetaM<'_>,
    m: &Nat,
    r: &Int,
    i: &Nat,
    x: &Coeffs,
    v: &Expr,
    w: Expr,
) -> MetaResult<Expr> {
    use lean_types::lean::expr::Expr as E;
    let m = nat_to_expr(m);
    let r = int_to_expr(r);
    let i = nat_to_expr(i);
    let x = coeffs_to_expr(x);
    let le = app_n(
        closed!(E::r#const(
            dotted_name(&["LE", "le"]),
            lean_types::List::cons(
                lean_types::lean::level::Level::zero(),
                lean_types::List::nil(),
            ),
        )),
        vec![
            closed!(E::r#const(dotted_name(&["Nat"]), lean_types::List::nil())),
            closed!(E::r#const(
                dotted_name(&["instLENat"]),
                lean_types::List::nil()
            )),
            E::app(
                closed!(omega_const(&["Lean", "Omega", "Coeffs", "length"])),
                x.clone(),
            ),
            i.clone(),
        ],
    );
    // `Decidable (x.length ≤ i)`: the instance synthesis finds.
    let inst = app_n(
        closed!(E::r#const(
            dotted_name(&["Nat", "decLe"]),
            lean_types::List::nil()
        )),
        vec![
            E::app(
                closed!(omega_const(&["Lean", "Omega", "Coeffs", "length"])),
                x.clone(),
            ),
            i.clone(),
        ],
    );
    let h = decide_proof(le, inst);
    let lhs = app_n(
        closed!(omega_const(&["Lean", "Omega", "Coeffs", "get"])),
        vec![v.clone(), i.clone()],
    );
    let rhs = app_n(
        closed!(omega_const(&["Lean", "Omega", "bmod_div_term"])),
        vec![m.clone(), x.clone(), v.clone()],
    );
    let p = super::omega_m::mk_eq_refl_with_expected_type(mm, lhs, rhs)?;
    Ok(app_n(
        closed!(omega_const(&["Lean", "Omega", "bmod_sat"])),
        vec![m, r, i, x, v.clone(), h, p, w],
    ))
}

/// Runs a delayed proof (`OmegaM Expr`).
fn run_proof(m: &mut OmegaM<'_>, p: &Obj) -> MetaResult<Expr> {
    Closure::from_obj(p.clone())
        .call(m, vec![])
        .map(Expr::from_obj)
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

fn meta_of<'m, 'a>(m: &'m mut OmegaM<'a>) -> &'m mut MetaM<'a> {
    m.inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut()
}

/// `Justification.proof v assumptions j`: the proof that `s.sat' c v = true`, built once per
/// justification and atoms term in an `omega` run ([`super::proof_cache`]: Lean's builds the same
/// term once per use, expanding the justification DAG as a tree).
pub fn justification_proof(
    m: &mut OmegaM<'_>,
    v: &Expr,
    assumptions: &LArray<Obj>,
    j: &Justification,
) -> MetaResult<Expr> {
    use super::proof_cache::{Key, memo};
    memo(
        m,
        Key::justification(j.as_obj(), v),
        &[j.as_obj(), v.as_obj()],
        |m| justification_proof_uncached(m, v, assumptions, j),
    )
}

fn justification_proof_uncached(
    m: &mut OmegaM<'_>,
    v: &Expr,
    assumptions: &LArray<Obj>,
    j: &Justification,
) -> MetaResult<Expr> {
    use super::proof_cache::{Key, memo};
    use lean_types::lean::elab::tactic::omega::core::JustificationView as J;
    match j.view() {
        J::Assumption { i, .. } => match assumptions.get(calls::nat_to_usize(i)) {
            Some(p) => memo(m, Key::assumption(p, v), &[p, v.as_obj()], |m| {
                run_proof(m, p)
            }),
            None => {
                calls::lean_panic("index out of bounds");
                Ok(lean_types::lean::expr::Expr::bvar(Nat::small(0)))
            }
        },
        J::Tidy { s, c, j } => {
            let prf = justification_proof(m, v, assumptions, j)?;
            Ok(tidy_proof(s, c, v, prf))
        }
        J::Combine { s, t, c, j, k } => {
            let pj = justification_proof(m, v, assumptions, j)?;
            let pk = justification_proof(m, v, assumptions, k)?;
            Ok(combine_proof(s, t, c, v, pj, pk))
        }
        J::Combo {
            s,
            t,
            x,
            y,
            a,
            j,
            b,
            k,
        } => {
            let pj = justification_proof(m, v, assumptions, j)?;
            let pk = justification_proof(m, v, assumptions, k)?;
            Ok(combo_proof(s, t, a, x, b, y, v, pj, pk))
        }
        J::Bmod { m: mm, r, i, x, j } => {
            let w = justification_proof(m, v, assumptions, j)?;
            bmod_proof(meta_of(m), mm, r, i, x, v, w)
        }
    }
}

/// `Problem.proveFalse j assumptions`: the proof of `False` from an impossible constraint.
pub fn prove_false(
    m: &mut OmegaM<'_>,
    s: &Constraint,
    x: &Coeffs,
    j: &Justification,
    assumptions: &LArray<Obj>,
) -> MetaResult<Expr> {
    use lean_types::lean::expr::Expr as E;
    let v = super::omega_m::atoms_coeffs(m)?;
    let prf = justification_proof(m, &v, assumptions, j)?;
    let x = coeffs_to_expr(x);
    let s = constraint_to_expr(s);
    let mm = meta_of(m);
    let lhs = E::app(
        closed!(omega_const(&[
            "Lean",
            "Omega",
            "Constraint",
            "isImpossible"
        ])),
        s.clone(),
    );
    let eq = calls::mk_eq(
        mm,
        lhs.clone(),
        closed!(E::r#const(
            dotted_name(&["Bool", "true"]),
            lean_types::List::nil()
        )),
    )?;
    // `Decidable (s.isImpossible = true)`: the instance synthesis finds.
    let inst = app_n(
        closed!(E::r#const(
            dotted_name(&["instDecidableEqBool"]),
            lean_types::List::nil()
        )),
        vec![
            lhs.clone(),
            closed!(E::r#const(
                dotted_name(&["Bool", "true"]),
                lean_types::List::nil()
            )),
        ],
    );
    let impossible = decide_proof(eq, inst);
    Ok(app_n(
        closed!(omega_const(&[
            "Lean",
            "Omega",
            "Constraint",
            "not_sat'_of_isImpossible"
        ])),
        vec![s, impossible, x, v, prf],
    ))
}

fn bullet(s: &str) -> String {
    format!("• {}", s.replace('\n', "\n  "))
}

/// `Justification.toString j` (for `j : Justification s x`): the justification as an indented tree.
pub fn justification_to_string(s: &Constraint, x: &Coeffs, j: &Justification) -> String {
    use lean_types::lean::elab::tactic::omega::core::JustificationView as J;
    let (xs, ss) = (int_list_to_string(x), constraint_to_string(s));
    match j.view() {
        J::Assumption { i, .. } => format!("{xs} ∈ {ss}: assumption {i}"),
        J::Tidy { s: s2, c: x2, j } => {
            let inner = justification_to_string(s2, x2, j);
            if constraint_eq(s, s2) && coeffs_eq(x, x2) {
                inner
            } else {
                format!("{xs} ∈ {ss}: tidying up:\n{}", bullet(&inner))
            }
        }
        J::Combine { s: s1, t, c, j, k } => format!(
            "{xs} ∈ {ss}: combination of:\n{}\n{}",
            bullet(&justification_to_string(s1, c, j)),
            bullet(&justification_to_string(t, c, k))
        ),
        J::Combo {
            s: s1,
            t,
            x: x1,
            y,
            a,
            j,
            b,
            k,
        } => format!(
            "{xs} ∈ {ss}: {a} * x + {b} * y combo of:\n{}\n{}",
            bullet(&justification_to_string(s1, x1, j)),
            bullet(&justification_to_string(t, y, k))
        ),
        J::Bmod { m, r, i, x: x1, j } => format!(
            "{xs} ∈ {ss}: bmod with m={m} and i={i} of:\n{}",
            bullet(&justification_to_string(
                &Constraint::mk(
                    lean_types::Option::some(r.clone()),
                    lean_types::Option::some(r.clone())
                ),
                x1,
                j
            ))
        ),
    }
}

/// `Problem.addInequality_proof c x p`.
pub fn add_inequality_proof(m: &mut OmegaM<'_>, c: &Int, x: &Coeffs, p: &Obj) -> MetaResult<Expr> {
    let v = super::omega_m::atoms_coeffs(m)?;
    let prf = run_proof(m, p)?;
    Ok(app_n(
        closed!(omega_const(&[
            "Lean",
            "Omega",
            "Constraint",
            "addInequality_sat"
        ])),
        vec![int_to_expr(c), coeffs_to_expr(x), v, prf],
    ))
}

/// `Problem.addEquality_proof c x p`.
pub fn add_equality_proof(m: &mut OmegaM<'_>, c: &Int, x: &Coeffs, p: &Obj) -> MetaResult<Expr> {
    let v = super::omega_m::atoms_coeffs(m)?;
    let prf = run_proof(m, p)?;
    Ok(app_n(
        closed!(omega_const(&[
            "Lean",
            "Omega",
            "Constraint",
            "addEquality_sat"
        ])),
        vec![int_to_expr(c), coeffs_to_expr(x), v, prf],
    ))
}

/// `Problem.insertConstraint p f`: `f` stored without combining with an existing constraint.
pub fn insert_constraint(p: Problem, f: Fact) -> Problem {
    let x = f.coeffs().clone();
    let s = f.constraint().clone();
    if cst::is_impossible(&s) {
        // `proveFalse? := some (proveFalse j p.assumptions)` (a delayed proof) and
        // `explanation? := Thunk.mk fun _ => j.toString`.
        let j = f.justification().clone();
        let assumptions = p.assumptions().clone();
        let caps = vec![s.into_obj(), x.into_obj(), j.into_obj()];
        let mut prove_caps = caps.clone();
        prove_caps.push(assumptions.into_obj());
        let prove = Closure::from_monadic_fn_with::<OmegaFamily>(prove_caps, 0, |m, caps, _| {
            let (s, x, j) = (
                Constraint::cast_ref(&caps[0]),
                Coeffs::cast_ref(&caps[1]),
                Justification::cast_ref(&caps[2]),
            );
            to_result(prove_false(m, s, x, j, LArray::<Obj>::cast_ref(&caps[3])))
        });
        let explain = Closure::from_fn_with(caps, 1, |caps, _| {
            let (s, x, j) = (
                Constraint::cast_ref(&caps[0]),
                Coeffs::cast_ref(&caps[1]),
                Justification::cast_ref(&caps[2]),
            );
            lean_obj::LString::new(&justification_to_string(s, x, j)).into_obj()
        });
        let thunk = lean_types::Thunk::<lean_obj::LString>::from_obj(thunk_mk_boxed(
            Obj::boxed(0),
            explain.into_obj(),
        ));
        return p
            .with_possible(false)
            .with_prove_false_q(lean_types::Option::some(prove.into_obj()))
            .with_explanation_q(thunk);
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
    let constraints = ::lean_obj::retype(hm::hash_map_insert(
        ::lean_obj::retype(coeffs_beq()),
        ::lean_obj::retype(coeffs_hashable()),
        ::lean_obj::retype(p.constraints().clone()),
        x.clone().into_obj(),
        f.into_obj(),
    ));
    let equalities = if exact {
        ::lean_obj::retype(hs::hash_set_insert(
            ::lean_obj::retype(coeffs_beq()),
            ::lean_obj::retype(coeffs_hashable()),
            ::lean_obj::retype(p.equalities().clone()),
            x.into_obj(),
        ))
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

/// `Problem.dealWithHardEquality p c`: a new atom for the balanced-mod quotient, and the
/// equality's `bmod` step.
pub fn deal_with_hard_equality(m: &mut OmegaM<'_>, p: Problem, c: &Coeffs) -> MetaResult<Problem> {
    use lean_types::init::omega::constraint::ConstraintApi;
    let Some(f) = get_q(p.constraints(), c) else {
        return Ok(p);
    };
    let s = f.constraint().clone();
    let (Some(r), Some(r2)) = (
        s.lower_bound().get().cloned(),
        s.upper_bound().get().cloned(),
    ) else {
        return Ok(p);
    };
    let j = f.justification().clone();
    let mm = min_nat_abs(c).add(&Nat::small(1));
    let v = super::omega_m::atoms_coeffs(m)?;
    let x = app_n(
        closed!(omega_const(&["Lean", "Omega", "bmod_div_term"])),
        vec![nat_to_expr(&mm), coeffs_to_expr(c), v],
    );
    let (i, facts) = super::omega_m::lookup(m, x)?;
    if r2 != r {
        return crate::tactic::meta::tactic::util::throw_error(
            meta_of(m),
            calls::string_to_message_data("Invalid constraint, expected an equation."),
        );
    }
    match facts {
        None => {
            return crate::tactic::meta::tactic::util::throw_error(
                meta_of(m),
                calls::string_to_message_data(
                    "When solving hard equality, new atom had been seen before!",
                ),
            );
        }
        Some(facts) if !facts.is_empty() => {
            return crate::tactic::meta::tactic::util::throw_error(
                meta_of(m),
                calls::string_to_message_data(
                    "When solving hard equality, there were unexpected new facts!",
                ),
            );
        }
        Some(_) => {}
    }
    let j2 = Justification::bmod(mm.clone(), r.clone(), i.clone(), c.clone(), j);
    let b = slean_init::arith::init::data::int::div_mod::basic::bmod(&r, mm.clone());
    let fact = Fact::mk(
        slean_init::tactics::init::omega::constraint::bmod_coeffs(mm, &i, c.clone()),
        Constraint::mk(
            lean_types::Option::some(b.clone()),
            lean_types::Option::some(b),
        ),
        j2,
    );
    Ok(add_constraint(p, fact))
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
        let ty = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
            meta,
            lean_types::Option::none(),
            lean_types::lean::metavar_context::MetavarKind::Natural,
            crate::tactic::names::anonymous(),
        );
        let ty = match ty {
            Ok(t) => t,
            Err(e) => return Err(e.into_obj()),
        };
        to_result(crate::meta::sorry::exports::mk_sorry(meta, ty, false))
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
    let caps = vec![r_const.clone().into_obj(), coeffs.clone().into_obj(), prf];
    let proof = Closure::from_monadic_fn_with::<OmegaFamily>(caps, 0, move |m, caps, _| {
        let (c, x, prf) = (
            Int::cast_ref(&caps[0]),
            Coeffs::cast_ref(&caps[1]),
            &caps[2],
        );
        to_result(if equality {
            add_equality_proof(m, c, x, prf)
        } else {
            add_inequality_proof(m, c, x, prf)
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
        let s = f.constraint();
        let (has_lower, has_upper) = (
            s.lower_bound().get().is_some(),
            s.upper_bound().get().is_some(),
        );
        // `IntList.get xs i` (`xs[i]?.getD 0`) for each variable, from one walk of the list.
        let xs: Vec<Int> = f.coeffs().iter().take(n).cloned().collect();
        for (i, d) in data.iter_mut().enumerate() {
            let x = xs.get(i).cloned().unwrap_or_else(|| zero.clone());
            if x == zero {
                // `f :: d.irrelevant`.
                d.irrelevant.push(f.clone());
            } else {
                // `(s.scale x).lowerBound.isSome` and `upperBound`: `scale` maps the bounds for a
                // positive `x` and swaps them for a negative one (Init/Omega/Constraint.lean).
                let positive = x > zero;
                let (lower, upper) = if positive {
                    (has_lower, has_upper)
                } else {
                    (has_upper, has_lower)
                };
                if lower {
                    d.lower.push((f.clone(), x.clone()));
                    d.lower_exact = d.lower_exact && x.nat_abs() == one;
                }
                if upper {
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

/// `Problem.fourierMotzkinSelect data`: the variable to eliminate, preferring eliminations
/// adding no new inequalities, then exact ones, then the fewest new inequalities.
pub fn fourier_motzkin_select(
    m: &mut MetaM<'_>,
    data: Vec<FourierMotzkinData>,
) -> MetaResult<FourierMotzkinData> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let data: Vec<FourierMotzkinData> = data.into_iter().filter(|d| !fm_is_empty(d)).collect();
    // `ToMessageData (α × β)`: `.paren (a ++ "," ++ Format.line ++ b)`, nested for triples.
    let pair = |a: lean_types::lean::message::MessageData,
                b: lean_types::lean::message::MessageData| {
        crate::data::vocab::message::message_paren(m!(
            a,
            ",",
            crate::data::vocab::message::message_of_format(Format::line()),
            b
        ))
    };
    let fmt = |s: String| {
        crate::data::vocab::message::message_of_format(Format::text(lean_obj::LString::new(&s)))
    };
    let triples: Vec<lean_types::lean::message::MessageData> = data
        .iter()
        .map(|d| {
            pair(
                fmt(d.var().to_string()),
                pair(fmt(fm_size(d).to_string()), fmt(fm_exact(d).to_string())),
            )
        })
        .collect();
    crate::core::rt::trace::trace(m, NAME_TRACE_OMEGA.get(), || {
        m!(
            "Selecting variable to eliminate from (idx, size, exact) triples:\n",
            crate::data::vocab::message::message_of_list(lean_types::List::from_vec(triples))
        )
    })?;
    let get = |i: usize| -> FourierMotzkinData {
        data.get(i).cloned().unwrap_or_else(|| {
            calls::lean_panic("index out of bounds");
            crate::lean_globals::lean::elab::tactic::omega::core::INST_INHABITED_FOURIER_MOTZKIN_DATA
                .get()
                .default()
                .clone()
        })
    };
    let first = get(0);
    let mut best_idx = 0;
    let mut best_size = fm_size(&first);
    let mut best_exact = fm_exact(&first);
    if best_size == Nat::small(0) {
        let v = first.var().clone();
        crate::core::rt::trace::trace(m, NAME_TRACE_OMEGA.get(), || {
            m!("Selected variable ", fmt(v.to_string()), ".")
        })?;
        return Ok(first);
    }
    for (i, d) in data.iter().enumerate().skip(1) {
        let exact = fm_exact(d);
        let size = fm_size(d);
        if size == Nat::small(0)
            || (!best_exact && exact)
            || (best_exact == exact && size < best_size)
        {
            if size == Nat::small(0) {
                let v = d.var().clone();
                crate::core::rt::trace::trace(m, NAME_TRACE_OMEGA.get(), || {
                    m!("Selected variable ", fmt(v.to_string()))
                })?;
                return Ok(d.clone());
            }
            best_idx = i;
            best_exact = exact;
            best_size = size;
        }
    }
    let best = get(best_idx);
    let v = best.var().clone();
    crate::core::rt::trace::trace(m, NAME_TRACE_OMEGA.get(), || {
        m!("Selected variable ", fmt(v.to_string()), ".")
    })?;
    Ok(best)
}

/// What `fourierMotzkinSelect` reads of a variable's `FourierMotzkinData`: its bounds' counts and
/// exactness, and how many facts do not mention it.
struct FmStats {
    lower: usize,
    upper: usize,
    irrelevant: usize,
    lower_exact: bool,
    upper_exact: bool,
}

impl FmStats {
    fn is_empty(&self) -> bool {
        self.lower == 0 && self.upper == 0
    }
    fn size(&self) -> usize {
        self.lower * self.upper
    }
    fn exact(&self) -> bool {
        self.lower_exact || self.upper_exact
    }
}

/// [`fourier_motzkin_data`]'s counts, from one walk of each fact's coefficients.
fn fourier_motzkin_stats(p: &Problem, n: usize) -> Vec<FmStats> {
    let mut stats: Vec<FmStats> = (0..n)
        .map(|_| FmStats {
            lower: 0,
            upper: 0,
            irrelevant: 0,
            lower_exact: true,
            upper_exact: true,
        })
        .collect();
    let zero = Int::from_i64(0);
    let one = Nat::small(1);
    for (_, f) in constraints_entries(p.constraints()) {
        let s = f.constraint();
        let (has_lower, has_upper) = (
            s.lower_bound().get().is_some(),
            s.upper_bound().get().is_some(),
        );
        let mut coeffs = f.coeffs().iter();
        for d in stats.iter_mut() {
            match coeffs.next() {
                Some(x) if *x != zero => {
                    let (lower, upper) = if *x > zero {
                        (has_lower, has_upper)
                    } else {
                        (has_upper, has_lower)
                    };
                    let unit = || x.nat_abs() == one;
                    if lower {
                        d.lower += 1;
                        d.lower_exact = d.lower_exact && unit();
                    }
                    if upper {
                        d.upper += 1;
                        d.upper_exact = d.upper_exact && unit();
                    }
                }
                _ => d.irrelevant += 1,
            }
        }
    }
    stats
}

/// [`fourier_motzkin_data`] of the variable `var` alone.
fn fourier_motzkin_data_of(p: &Problem, var: usize) -> FourierMotzkinData {
    let zero = Int::from_i64(0);
    let one = Nat::small(1);
    let mut d = FmData {
        var,
        irrelevant: Vec::new(),
        lower: Vec::new(),
        upper: Vec::new(),
        lower_exact: true,
        upper_exact: true,
    };
    for (_, f) in constraints_entries(p.constraints()) {
        let s = f.constraint();
        let (has_lower, has_upper) = (
            s.lower_bound().get().is_some(),
            s.upper_bound().get().is_some(),
        );
        match f.coeffs().iter().nth(var) {
            Some(x) if *x != zero => {
                let (lower, upper) = if *x > zero {
                    (has_lower, has_upper)
                } else {
                    (has_upper, has_lower)
                };
                if lower {
                    d.lower.push((f.clone(), x.clone()));
                    d.lower_exact = d.lower_exact && x.nat_abs() == one;
                }
                if upper {
                    d.upper.push((f.clone(), x.clone()));
                    d.upper_exact = d.upper_exact && x.nat_abs() == one;
                }
            }
            _ => d.irrelevant.push(f.clone()),
        }
    }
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
}

/// [`fourier_motzkin_select`] over [`fourier_motzkin_data`], with only the selected variable's
/// data built: the others' lists, which `fourierMotzkinSelect` only counts, are counted
/// (`fourierMotzkin` on many variables built every variable's lists to keep one). Their
/// allocations are charged as heartbeats, as building them would have counted (spec 001 FR5),
/// and the trace of the triples is formatted only when it is on.
fn fourier_motzkin_select_data(m: &mut MetaM<'_>, p: &Problem) -> MetaResult<FourierMotzkinData> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let n = calls::nat_to_usize(p.num_vars());
    let stats = fourier_motzkin_stats(p, n);
    let candidates: Vec<usize> = (0..n).filter(|&v| !stats[v].is_empty()).collect();
    if candidates.is_empty() {
        // `data[0]!` on no data: the full path's panic and default.
        let data = fourier_motzkin_data(p);
        return fourier_motzkin_select(m, data);
    }
    crate::core::rt::trace::trace(m, NAME_TRACE_OMEGA.get(), || {
        let fmt = |s: String| {
            crate::data::vocab::message::message_of_format(Format::text(lean_obj::LString::new(&s)))
        };
        // `ToMessageData (α × β)`: `.paren (a ++ "," ++ Format.line ++ b)`, nested for triples.
        let pair = |a: lean_types::lean::message::MessageData,
                    b: lean_types::lean::message::MessageData| {
            crate::data::vocab::message::message_paren(m!(
                a,
                ",",
                crate::data::vocab::message::message_of_format(Format::line()),
                b
            ))
        };
        let triples: Vec<lean_types::lean::message::MessageData> = candidates
            .iter()
            .map(|&v| {
                pair(
                    fmt(v.to_string()),
                    pair(
                        fmt(stats[v].size().to_string()),
                        fmt(stats[v].exact().to_string()),
                    ),
                )
            })
            .collect();
        m!(
            "Selecting variable to eliminate from (idx, size, exact) triples:\n",
            crate::data::vocab::message::message_of_list(lean_types::List::from_vec(triples))
        )
    })?;
    let first = candidates[0];
    let mut best = first;
    let mut best_size = stats[first].size();
    let mut best_exact = stats[first].exact();
    // `Selected variable v` ends with a period except after a zero-size variable found later.
    let mut period = true;
    if best_size != 0 {
        for &v in &candidates[1..] {
            let (exact, size) = (stats[v].exact(), stats[v].size());
            if size == 0 || (!best_exact && exact) || (best_exact == exact && size < best_size) {
                best = v;
                if size == 0 {
                    period = false;
                    break;
                }
                best_exact = exact;
                best_size = size;
            }
        }
    }
    let skipped: usize = (0..n)
        .filter(|&v| v != best)
        .map(|v| 1 + stats[v].irrelevant + 2 * (stats[v].lower + stats[v].upper))
        .sum();
    slean_leanobj::abi::add_heartbeats(skipped as u64);
    let v = Nat::small(best);
    crate::core::rt::trace::trace(m, NAME_TRACE_OMEGA.get(), || {
        let text = format!("{}", v);
        let msg = crate::data::vocab::message::message_of_format(Format::text(
            lean_obj::LString::new(&text),
        ));
        if period {
            m!("Selected variable ", msg, ".")
        } else {
            m!("Selected variable ", msg)
        }
    })?;
    Ok(fourier_motzkin_data_of(p, best))
}

/// `Problem.fourierMotzkin p`: one variable eliminated.
pub fn fourier_motzkin(m: &mut MetaM<'_>, p: &Problem) -> MetaResult<Problem> {
    let d = fourier_motzkin_select_data(m, p)?;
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
    crate::core::rt::trace::trace(meta, NAME_TRACE_OMEGA.get(), || {
        crate::m!("Running omega on:\n", problem_msg(&p))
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
    crate::core::rt::trace::trace(meta, NAME_TRACE_OMEGA.get(), || {
        crate::m!("Running Fourier-Motzkin elimination on:\n", problem_msg(&p))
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
    parts
        .iter()
        .fold(crate::tactic::names::anonymous(), |n, s| {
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
    super::proof_cache::int_expr(i, || {
        let inst = crate::lean_globals::lean::to_expr::INST_TO_EXPR_INT.get();
        lean_types::lean::expr::Expr::from_obj(
            Closure::from_obj(lean_types::lean::to_expr::ToExprApi::to_expr(inst).clone())
                .apply1(i.clone().into_obj()),
        )
    })
}

/// `toExpr (c : List Int)` (`List.toExprAux` with `ToExpr (List Int)`'s `nil` and `cons`).
pub(crate) fn coeffs_to_expr(c: &Coeffs) -> lean_types::lean::expr::Expr {
    use lean_types::lean::expr::Expr;
    super::proof_cache::coeffs_expr(c, || {
        let items: Vec<Int> = c.iter().cloned().collect();
        items
            .iter()
            .rev()
            .fold(LIST_NIL_INT.get().clone(), |acc, a| {
                Expr::app(Expr::app(LIST_CONS_INT.get().clone(), int_to_expr(a)), acc)
            })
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

/// `toExpr lc` with `toExpr lc.coeffs` already built (`coeffs`), shared with its other uses.
pub(crate) fn linear_combo_to_expr_with(
    c: &Int,
    coeffs: lean_types::lean::expr::Expr,
) -> lean_types::lean::expr::Expr {
    use lean_types::lean::expr::Expr;
    Expr::app(
        Expr::app(LINEAR_COMBO_MK.get().clone(), int_to_expr(c)),
        coeffs,
    )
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
    super::proof_cache::constraint_expr(s, || {
        Expr::app(
            Expr::app(
                CONSTRAINT_MK.get().clone(),
                option_int_to_expr(s.lower_bound()),
            ),
            option_int_to_expr(s.upper_bound()),
        )
    })
}

/// `instToExprLinearCombo`: its `toExpr` the ported lambda over `instToExprInt`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.instToExprLinearCombo",
    module = "Lean.Elab.Tactic.Omega.Core"
)]
pub fn inst_to_expr_linear_combo()
-> lean_types::lean::to_expr::ToExpr<lean_types::init::omega::linear_combo::LinearCombo> {
    use lean_types::lean::to_expr::{ToExpr, ToExprApi};
    let f = to_expr_linear_combo_pap(
        crate::lean_globals::lean::to_expr::INST_TO_EXPR_INT
            .get()
            .clone(),
    );
    ToExpr::mk(f.into_obj(), LINEAR_COMBO.get().clone())
}

/// `instToExprConstraint`: its `toExpr` the ported lambda.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.instToExprConstraint",
    module = "Lean.Elab.Tactic.Omega.Core"
)]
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
    let entries: lean_types::List<lean_types::Prod<Coeffs, Fact>> =
        ::lean_obj::retype(hm::hash_map_to_list(
            ::lean_obj::retype_ref(&coeffs_beq()),
            ::lean_obj::retype_ref(&coeffs_hashable()),
            ::lean_obj::retype(p.constraints().clone()),
        ));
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
        lean_types::init::data::to_string::basic::ToStringApi::to_string(
            slean_init::lean_globals::init::omega::constraint::INST_TO_STRING.get(),
        )
        .clone(),
    );
    lean_obj::LString::from_obj(f.apply1(c.clone().into_obj()))
        .as_str()
        .to_string()
}

/// `Problem.proveFalse?_spec._autoParam`: the syntax of the field's `by rfl` (source info
/// dropped, as `quoteAutoTactic` stores it).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.Problem.proveFalse?_spec._autoParam",
    module = "Lean.Elab.Tactic.Omega.Core"
)]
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

// ----- The ToString instances (Lean/Elab/Tactic/Omega/Core.lean) -----

/// `toString d` of `instance : ToString FourierMotzkinData`.
pub fn fourier_motzkin_data_to_string(d: &FourierMotzkinData) -> String {
    let fact_line = |f: &Fact| {
        format!(
            "{} ∈ {}",
            int_list_to_string(f.coeffs()),
            constraint_to_string(f.constraint())
        )
    };
    let list = |items: Vec<String>| format!("[{}]", items.join(", "));
    let irrelevant: Vec<String> = d.irrelevant().iter().map(fact_line).collect();
    let lower: Vec<String> = d
        .lower_bounds()
        .iter()
        .map(|p| fact_line(p.fst()))
        .collect();
    let upper: Vec<String> = d
        .upper_bounds()
        .iter()
        .map(|p| fact_line(p.fst()))
        .collect();
    format!(
        "Fourier-Motzkin elimination data for variable {}\n• irrelevant: {}\n• lowerBounds: {}\n• upperBounds: {}",
        d.var(),
        list(irrelevant),
        list(lower),
        list(upper)
    )
}

lean_obj::import! {
    // The instances' lambdas (ported below), their fixed helper closures (unused by the Rust
    // lambdas) passed as `()`.
    pub pap fn fact_to_string_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Omega_Fact_instToString___lam__0" / 1;
    pub pap fn problem_to_string_pap(f1: Obj, f2: Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3" / 3;
    pub pap fn fm_data_to_string_pap(f1: Obj, f2: Obj, f3: Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2" / 4;
}

/// `instance : ToString Fact` (`toString f.justification`).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.Fact.instToString",
    module = "Lean.Elab.Tactic.Omega.Core"
)]
pub fn inst_to_string_fact() -> Obj {
    fact_to_string_pap().into_obj()
}

/// `instance : ToString Problem`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.Problem.instToString",
    module = "Lean.Elab.Tactic.Omega.Core"
)]
pub fn inst_to_string_problem() -> Obj {
    problem_to_string_pap(Obj::boxed(0), Obj::boxed(0)).into_obj()
}

/// `instance : ToString FourierMotzkinData`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.Problem.instToStringFourierMotzkinData",
    module = "Lean.Elab.Tactic.Omega.Core"
)]
pub fn inst_to_string_fourier_motzkin_data() -> Obj {
    fm_data_to_string_pap(Obj::boxed(0), Obj::boxed(0), Obj::boxed(0)).into_obj()
}

pub mod exports {
    use super::*;

    lean_obj::import! {
        // `Justification.toString` (exported above) awaiting the justification.
        pub pap fn justification_to_string_pap(s: Obj, x: Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Omega_Justification_toString" / 3;
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Justification.instToString")]
    pub fn justification_inst_to_string(
        s: Constraint,
        x: Coeffs,
    ) -> lean_types::init::data::to_string::basic::ToString<Justification> {
        crate::tactic::init_ports();
        lean_types::init::data::to_string::basic::ToString::from_obj(
            justification_to_string_pap(s.into_obj(), x.into_obj()).into_obj(),
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Justification.tidy?")]
    pub fn justification_tidy_q(
        s: Constraint,
        c: Coeffs,
        j: Justification,
    ) -> lean_types::Option<Obj> {
        crate::tactic::init_ports();
        // `Σ s' c', Justification s' c'`: nested `Sigma.mk`s.
        lean_types::Option::from_option(super::justification_tidy_q(&s, &c, &j).map(
            |(s2, c2, j2)| lean_types::Prod::new(s2, lean_types::Prod::new(c2, j2)).into_obj(),
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Fact.instToString._lam_0")]
    pub fn fact_to_string_lam(f: Obj) -> Obj {
        crate::tactic::init_ports();
        let f = Fact::from_obj(f);
        lean_obj::LString::new(&super::justification_to_string(
            f.constraint(),
            f.coeffs(),
            f.justification(),
        ))
        .into_obj()
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.instToString._lam_3")]
    pub fn problem_to_string_lam(f1: Obj, f2: Obj, p: Obj) -> Obj {
        crate::tactic::init_ports();
        let _ = (f1, f2);
        lean_obj::LString::new(&super::problem_to_string(&Problem::from_obj(p))).into_obj()
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.instToStringFourierMotzkinData._lam_2")]
    pub fn fm_data_to_string_lam(f1: Obj, f2: Obj, f3: Obj, d: Obj) -> Obj {
        crate::tactic::init_ports();
        let _ = (f1, f2, f3);
        lean_obj::LString::new(&super::fourier_motzkin_data_to_string(
            &FourierMotzkinData::from_obj(d),
        ))
        .into_obj()
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Justification.tidyProof", boxed)]
    pub fn tidy_proof(s: &Constraint, x: &Coeffs, v: Expr, prf: Expr) -> Expr {
        crate::tactic::init_ports();
        super::tidy_proof(s, x, &v, prf)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Justification.combineProof", boxed)]
    pub fn combine_proof(
        s: &Constraint,
        t: &Constraint,
        x: &Coeffs,
        v: Expr,
        ps: Expr,
        pt: Expr,
    ) -> Expr {
        crate::tactic::init_ports();
        super::combine_proof(s, t, x, &v, ps, pt)
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Justification.comboProof", boxed)]
    pub fn combo_proof(
        s: &Constraint,
        t: &Constraint,
        a: &Int,
        x: &Coeffs,
        b: &Int,
        y: &Coeffs,
        v: Expr,
        px: Expr,
        py: Expr,
    ) -> Expr {
        crate::tactic::init_ports();
        super::combo_proof(s, t, a, x, b, y, &v, px, py)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Justification.bmodProof", boxed)]
    pub fn bmod_proof(
        mm: &mut MetaM<'_>,
        m: Nat,
        r: &Int,
        i: Nat,
        x: &Coeffs,
        v: Expr,
        w: Expr,
    ) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::bmod_proof(mm, &m, r, &i, x, &v, w)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Justification.proof", boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
    pub fn justification_proof(
        m: &mut OmegaM<'_>,
        s: &Constraint,
        c: &Coeffs,
        v: Expr,
        assumptions: &LArray<Obj>,
        j: Justification,
    ) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        let _ = (s, c);
        super::justification_proof(m, &v, assumptions, &j)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.proveFalse", boxed)]
    pub fn prove_false(
        m: &mut OmegaM<'_>,
        s: &Constraint,
        x: &Coeffs,
        j: Justification,
        assumptions: &LArray<Obj>,
    ) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::prove_false(m, s, x, &j, assumptions)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.insertConstraint")]
    pub fn insert_constraint(p: Problem, f: Fact) -> Problem {
        crate::tactic::init_ports();
        super::insert_constraint(p, f)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.addInequality_proof", boxed)]
    pub fn add_inequality_proof(
        m: &mut OmegaM<'_>,
        c: &Int,
        x: &Coeffs,
        p: Obj,
    ) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::add_inequality_proof(m, c, x, &p)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.addEquality_proof", boxed)]
    pub fn add_equality_proof(m: &mut OmegaM<'_>, c: &Int, x: &Coeffs, p: Obj) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::add_equality_proof(m, c, x, &p)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.dealWithHardEquality", boxed)]
    pub fn deal_with_hard_equality(
        m: &mut OmegaM<'_>,
        p: Problem,
        c: Coeffs,
    ) -> MetaResult<Problem> {
        crate::tactic::init_ports();
        super::deal_with_hard_equality(m, p, &c)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.fourierMotzkinSelect", boxed)]
    pub fn fourier_motzkin_select(
        m: &mut MetaM<'_>,
        data: &LArray<FourierMotzkinData>,
    ) -> MetaResult<FourierMotzkinData> {
        crate::tactic::init_ports();
        super::fourier_motzkin_select(m, data.iter().cloned().collect())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Justification.toString")]
    pub fn justification_to_string(
        s: Constraint,
        x: Coeffs,
        j: Justification,
    ) -> lean_obj::LString {
        crate::tactic::init_ports();
        lean_obj::LString::new(&super::justification_to_string(&s, &x, &j))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.instToExprLinearCombo._lam_0")]
    pub fn to_expr_linear_combo_lam(inst: Obj, lc: Obj) -> Obj {
        crate::tactic::init_ports();
        let _ = inst;
        let lc = lean_types::init::omega::linear_combo::LinearCombo::from_obj(lc);
        super::linear_combo_to_expr(&lc).into_obj()
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.instToExprConstraint._lam_0", boxed)]
    pub fn to_expr_constraint_lam(s: &Obj) -> Obj {
        crate::tactic::init_ports();
        super::constraint_to_expr(&Constraint::from_obj(s.clone())).into_obj()
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Fact.tidy")]
    pub fn fact_tidy(f: Fact) -> Fact {
        crate::tactic::init_ports();
        super::fact_tidy(f)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Fact.combo")]
    pub fn fact_combo(a: Int, f: Fact, b: Int, g: Fact) -> Fact {
        crate::tactic::init_ports();
        super::fact_combo(&a, &f, &b, &g)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.isEmpty", boxed)]
    pub fn is_empty(p: &Problem) -> bool {
        crate::tactic::init_ports();
        super::is_empty(p)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.addConstraint")]
    pub fn add_constraint(p: Problem, f: Fact) -> Problem {
        crate::tactic::init_ports();
        super::add_constraint(p, f)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.selectEquality", boxed)]
    pub fn select_equality(p: &Problem) -> lean_types::Option<Prod<Coeffs, Nat>> {
        crate::tactic::init_ports();
        lean_types::Option::from_option(super::select_equality(p).map(|(c, n)| Prod::new(c, n)))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.replayEliminations")]
    pub fn replay_eliminations(p: Problem, f: Fact) -> Fact {
        crate::tactic::init_ports();
        super::replay_eliminations(&p, f)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.solveEasyEquality", boxed)]
    pub fn solve_easy_equality(p: Problem, c: &Coeffs) -> Problem {
        crate::tactic::init_ports();
        super::solve_easy_equality(p, c)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.solveEquality", boxed)]
    pub fn solve_equality(
        m: &mut OmegaM<'_>,
        p: Problem,
        c: Coeffs,
        n: &Nat,
    ) -> MetaResult<Problem> {
        crate::tactic::init_ports();
        super::solve_equality(m, p, &c, n)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.solveEqualities", boxed)]
    pub fn solve_equalities(m: &mut OmegaM<'_>, p: Problem) -> MetaResult<Problem> {
        crate::tactic::init_ports();
        super::solve_equalities(m, p)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.addInequality")]
    pub fn add_inequality(
        p: Problem,
        r_const: Int,
        coeffs: Coeffs,
        prf: lean_types::Option<Obj>,
    ) -> Problem {
        crate::tactic::init_ports();
        super::add_inequality(p, r_const, coeffs, prf.get().cloned())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.addEquality")]
    pub fn add_equality(
        p: Problem,
        r_const: Int,
        coeffs: Coeffs,
        prf: lean_types::Option<Obj>,
    ) -> Problem {
        crate::tactic::init_ports();
        super::add_equality(p, r_const, coeffs, prf.get().cloned())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.addInequalities")]
    pub fn add_inequalities(p: Problem, ineqs: lean_types::List<Entry>) -> Problem {
        crate::tactic::init_ports();
        super::add_inequalities(p, &ineqs)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.addEqualities")]
    pub fn add_equalities(p: Problem, eqs: lean_types::List<Entry>) -> Problem {
        crate::tactic::init_ports();
        super::add_equalities(p, &eqs)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.FourierMotzkinData.isEmpty", boxed)]
    pub fn fm_is_empty(d: &FourierMotzkinData) -> bool {
        crate::tactic::init_ports();
        super::fm_is_empty(d)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.FourierMotzkinData.size", boxed)]
    pub fn fm_size(d: &FourierMotzkinData) -> Nat {
        crate::tactic::init_ports();
        super::fm_size(d)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.FourierMotzkinData.exact", boxed)]
    pub fn fm_exact(d: &FourierMotzkinData) -> bool {
        crate::tactic::init_ports();
        super::fm_exact(d)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.fourierMotzkinData")]
    pub fn fourier_motzkin_data(p: Problem) -> LArray<FourierMotzkinData> {
        crate::tactic::init_ports();
        LArray::from_vec(super::fourier_motzkin_data(&p))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.fourierMotzkin", boxed)]
    pub fn fourier_motzkin(m: &mut MetaM<'_>, p: Problem) -> MetaResult<Problem> {
        crate::tactic::init_ports();
        super::fourier_motzkin(m, &p)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.runOmega", boxed)]
    pub fn run_omega(m: &mut OmegaM<'_>, p: Problem) -> MetaResult<Problem> {
        crate::tactic::init_ports();
        super::run_omega(m, p)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.elimination", boxed)]
    pub fn elimination(m: &mut OmegaM<'_>, p: Problem) -> MetaResult<Problem> {
        crate::tactic::init_ports();
        super::elimination(m, p)
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "core/derived.rs"]
pub mod derived;
