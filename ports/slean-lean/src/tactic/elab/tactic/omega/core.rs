//! `src/Lean/Elab/Tactic/Omega/Core.lean` (Lean v4.37.0; Copyright (c) 2023 Lean FRO, LLC, Apache 2.0), for code that calls it by name:
//! its values as terms and as texts, and the proof of `False` from a justification.

use super::min_nat_abs::integers;
use super::omega_m::{self, atoms_coeffs, constant, meta};
use crate::data::vocab::expr::mk_nat_lit;
use crate::data::vocab::to_expr::insts::int_to_expr;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, LString, Obj, Value};
use lean_types::init::omega::constraint::{Constraint, ConstraintApi as _};
use lean_types::init::omega::linear_combo::{LinearCombo, LinearComboApi as _};
use lean_types::init::prelude::{SourceInfo, SourceInfoApi as _, Syntax, SyntaxApi as _};
use lean_types::lean::elab::tactic::omega::core::{
    Fact, FactApi as _, FourierMotzkinData, FourierMotzkinDataApi as _, Justification,
    JustificationView as J, Problem, ProblemApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::to_expr::{ToExpr, ToExprApi as _};
use lean_types::monad::OmegaM;
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_base::name;
use slean_base::names::NameLit;
use slean_base::number::Integer;
use slean_leanobj::form::{Kept, Objects, Term};
use slean_meta_arena::omega::{self as engine, Question, Why, terms};
use slean_rt::containers::hash_map::raw;
use std::rc::Rc;

type Coeffs = List<Int>;

// Lean's values as terms and as the engine has them.

/// What `f` makes of terms, on Lean's objects.
fn made(f: impl for<'a> FnOnce(&mut Objects<'a>) -> Term<'a>) -> Expr {
    f(&mut Objects::new(&mut Kept::default())).0.clone()
}

/// `toExpr (xs : List Int)`
fn coeffs_to_expr(xs: &Coeffs) -> Expr {
    made(|t| {
        let xs = xs.iter().map(|x| t.term(int_to_expr(x.clone())));
        let xs: Vec<Term<'_>> = xs.collect();
        terms::coeffs(t, &xs)
    })
}

/// `instToExprLinearCombo`'s `toExpr`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.instToExprLinearCombo._lam_0")]
pub fn combination_to_expr(_: Obj, lc: LinearCombo) -> Expr {
    made(|t| {
        let (c, xs) = (
            int_to_expr(lc.r#const().clone()),
            coeffs_to_expr(lc.coeffs()),
        );
        let (c, xs) = (t.term(c), t.term(xs));
        terms::combination(t, c, xs)
    })
}

/// `instToExprConstraint`'s `toExpr`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.instToExprConstraint._lam_0", boxed)]
pub fn constraint_to_expr(s: &Constraint) -> Expr {
    made(|t| {
        let bounds = [s.lower_bound(), s.upper_bound()];
        let bounds = bounds.map(|x| x.get().map(|x| t.term(int_to_expr(x.clone()))));
        terms::constraint(t, bounds)
    })
}

lean_obj::import! {
    pap fn combination_to_expr_pap(inst: ToExpr<Int>) -> Closure = "l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0" / 2;
    pap fn constraint_to_expr_pap() -> Closure = "l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___boxed" / 1;
}

/// `instToExprLinearCombo`
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.instToExprLinearCombo",
    module = "Lean.Elab.Tactic.Omega.Core"
)]
pub fn inst_to_expr_linear_combo() -> ToExpr<LinearCombo> {
    let int = crate::lean_globals::lean::to_expr::INST_TO_EXPR_INT.get();
    let f = combination_to_expr_pap(int.clone()).into_obj();
    ToExpr::mk(f, constant(name!("Lean.Omega.LinearCombo")))
}

/// `instToExprConstraint`
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.instToExprConstraint",
    module = "Lean.Elab.Tactic.Omega.Core"
)]
pub fn inst_to_expr_constraint() -> ToExpr<Constraint> {
    let f = constraint_to_expr_pap().into_obj();
    ToExpr::mk(f, constant(name!("Lean.Omega.Constraint")))
}

/// The constraint as the engine has it.
fn engines(s: &Constraint) -> engine::Constraint {
    engine::Constraint {
        lower: s.lower_bound().get().map(Into::into),
        upper: s.upper_bound().get().map(Into::into),
    }
}

/// The justification `j` of `s` on `xs` as the engine has it, for its text.
fn justification(
    s: engine::Constraint,
    xs: &Coeffs,
    j: &Justification,
) -> Rc<engine::Justification> {
    let why = match j.view() {
        J::Assumption { i, .. } => Why::Assumption(i.into(), 0),
        J::Tidy { s, c, j } => Why::Tidy(justification(engines(s), c, j)),
        J::Combine { s, t, c, j, k } => {
            let j = justification(engines(s), c, j);
            Why::Combine(j, justification(engines(t), c, k))
        }
        #[rustfmt::skip]
        J::Combo { s, t, x, y, a, j, b, k } => {
            let j = justification(engines(s), x, j);
            Why::Combo(a.into(), j, b.into(), justification(engines(t), y, k))
        }
        J::Bmod { m, r, i, x, j } => {
            let r: Integer = r.into();
            let exact = engine::Constraint {
                lower: Some(r.clone()),
                upper: Some(r.clone()),
            };
            Why::Bmod(m.into(), r, i.into(), justification(exact, x, j))
        }
    };
    Rc::new(engine::Justification {
        constraint: s,
        coeffs: Rc::new(integers(xs)),
        why,
    })
}

/// `Justification.toString j`, of the constraint `s` on `xs`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Justification.toString")]
pub fn justification_to_string(s: Constraint, xs: Coeffs, j: Justification) -> LString {
    LString::new(&justification(engines(&s), &xs, &j).text())
}

/// `s!"{xs} ∈ {s}"`
fn is_in(xs: &Coeffs, s: &Constraint) -> String {
    let xs = engine::list(&integers(xs));
    format!("{xs} ∈ {}", engines(s))
}

/// `s!"{f.coeffs} ∈ {f.constraint}"`
fn said(f: &Fact) -> String {
    is_in(f.coeffs(), f.constraint())
}

/// `Fact.instToString`'s function.
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Fact.instToString._lam_0")]
pub fn fact_to_string(f: Fact) -> LString {
    let (s, xs, j) = (f.constraint(), f.coeffs(), f.justification());
    justification_to_string(s.clone(), xs.clone(), j.clone())
}

/// `Problem.instToString`'s function.
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.instToString._lam_3")]
pub fn problem_to_string(_: Obj, _: Obj, p: Problem) -> LString {
    if !p.possible() {
        return LString::new("impossible");
    }
    // (each constraint by the coefficients that it's found by: a program can put a fact of others there)
    let add = |mut lines: Vec<String>, xs: &Obj, f: &Obj| {
        lines.push(is_in(Coeffs::cast_ref(xs), Fact::cast_ref(f).constraint()));
        lines
    };
    let lines = raw::fold(p.constraints().as_obj(), Vec::new(), add);
    match lines.is_empty() {
        true => LString::new("trivial"),
        false => LString::new(&lines.join("\n")),
    }
}

/// `Problem.instToStringFourierMotzkinData`'s function.
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.instToStringFourierMotzkinData._lam_2")]
pub fn elimination_to_string(_: Obj, _: Obj, _: Obj, d: FourierMotzkinData) -> LString {
    let list = |items: Vec<String>| format!("[{}]", items.join(", "));
    let bounds = |b: &List<Prod<Fact, Int>>| list(b.iter().map(|b| said(b.fst())).collect());
    LString::new(&format!(
        "Fourier-Motzkin elimination data for variable {}\n• irrelevant: {}\n• lowerBounds: {}\n• upperBounds: {}",
        d.var(),
        list(d.irrelevant().iter().map(said).collect()),
        bounds(d.lower_bounds()),
        bounds(d.upper_bounds())
    ))
}

lean_obj::import! {
    // (Rust's functions make no use of the helpers that Lean's hold.)
    pap fn fact_to_string_pap() -> Closure = "l_Lean_Elab_Tactic_Omega_Fact_instToString___lam__0" / 1;
    pap fn problem_to_string_pap(f1: Obj, f2: Obj) -> Closure = "l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3" / 3;
    pap fn elimination_to_string_pap(f1: Obj, f2: Obj, f3: Obj) -> Closure = "l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2" / 4;
}

/// `Fact.instToString`
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.Fact.instToString",
    module = "Lean.Elab.Tactic.Omega.Core"
)]
pub fn inst_to_string_fact() -> Obj {
    fact_to_string_pap().into_obj()
}

/// `Problem.instToString`
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.Problem.instToString",
    module = "Lean.Elab.Tactic.Omega.Core"
)]
pub fn inst_to_string_problem() -> Obj {
    problem_to_string_pap(Obj::boxed(0), Obj::boxed(0)).into_obj()
}

/// `Problem.instToStringFourierMotzkinData`
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.Problem.instToStringFourierMotzkinData",
    module = "Lean.Elab.Tactic.Omega.Core"
)]
pub fn inst_to_string_fourier_motzkin_data() -> Obj {
    let unused = || Obj::boxed(0);
    elimination_to_string_pap(unused(), unused(), unused()).into_obj()
}

/// `j.proof v assumptions`
fn proof(
    m: &mut OmegaM<'_>,
    v: &Expr,
    assumptions: &LArray<Obj>,
    j: &Justification,
) -> MetaResult<Expr> {
    let step = |lemma: NameLit, args: &[&Expr]| {
        let lemma = constant(lemma);
        args.iter().fold(lemma, |f, &a| Expr::app(f, a.clone()))
    };
    match j.view() {
        J::Assumption { i, .. } => match i.cut().nth(assumptions.iter()) {
            Some(p) => {
                let p = Closure::from_obj(p.clone()).into_call(m, vec![]);
                p.map(Expr::from_obj).map_err(Exception::from_obj)
            }
            None => {
                calls::lean_panic("Error: index out of bounds");
                Ok(crate::data::vocab::expr_consts::inst_inhabited_expr())
            }
        },
        J::Tidy { s, c, j } => {
            let p = proof(m, v, assumptions, j)?;
            let (s, c) = (constraint_to_expr(s), coeffs_to_expr(c));
            Ok(step(name!("Lean.Omega.tidy_sat"), &[&s, &c, v, &p]))
        }
        J::Combine { s, t, c, j, k } => {
            let p = proof(m, v, assumptions, j)?;
            let q = proof(m, v, assumptions, k)?;
            let (s, t, c) = (
                constraint_to_expr(s),
                constraint_to_expr(t),
                coeffs_to_expr(c),
            );
            let lemma = name!("Lean.Omega.Constraint.combine_sat'");
            Ok(step(lemma, &[&s, &t, &c, v, &p, &q]))
        }
        #[rustfmt::skip]
        J::Combo { s, t, x, y, a, j, b, k } => {
            let p = proof(m, v, assumptions, j)?;
            let q = proof(m, v, assumptions, k)?;
            let (s, t) = (constraint_to_expr(s), constraint_to_expr(t));
            let (a, b) = (int_to_expr(a.clone()), int_to_expr(b.clone()));
            let args = [&s, &t, &a, &coeffs_to_expr(x), &b, &coeffs_to_expr(y), v, &p, &q];
            Ok(step(name!("Lean.Omega.combo_sat'"), &args))
        }
        #[rustfmt::skip]
        J::Bmod { m: n, r, i, x, j } => {
            let p = proof(m, v, assumptions, j)?;
            let (n, i) = (mk_nat_lit(n.clone()), mk_nat_lit(i.clone()));
            let args = [&n, &int_to_expr(r.clone()), &i, &coeffs_to_expr(x), v, &p];
            omega_m::proof(meta(m), Question::Bmod, &args)
        }
    }
}

/// `Problem.proveFalse j assumptions`, `j` being the justification of `s` on `xs`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.Problem.proveFalse", boxed)]
pub fn prove_false(
    m: &mut OmegaM<'_>,
    s: &Constraint,
    xs: &Coeffs,
    j: Justification,
    assumptions: &LArray<Obj>,
) -> MetaResult<Expr> {
    let v = atoms_coeffs(m)?;
    let p = proof(m, &v, assumptions, &j)?;
    let args = [&constraint_to_expr(s), &coeffs_to_expr(xs), &v, &p];
    omega_m::proof(meta(m), Question::Impossible, &args)
}

/// `Problem.proveFalse?_spec._autoParam`: the syntax of the field's `by rfl`, without source infos, as `quoteAutoTactic` keeps it.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.Problem.proveFalse?_spec._autoParam",
    module = "Lean.Elab.Tactic.Omega.Core"
)]
pub fn prove_false_spec_auto_param() -> Syntax {
    let rfl = Syntax::atom(SourceInfo::none(), LString::new("rfl"));
    // (Names made here: this runs at initialization, before a static of this crate may be there.)
    let kinds = [
        name!("Lean.Parser.Tactic.tacticRfl"),
        name!("null"),
        name!("Lean.Parser.Tactic.tacticSeq1Indented"),
        name!("Lean.Parser.Tactic.tacticSeq"),
    ];
    kinds.into_iter().fold(rfl, |inner, k| {
        let k = lean_types::names::of(k);
        Syntax::node(SourceInfo::none(), k, LArray::from_vec(vec![inner]))
    })
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "core/derived.rs"]
pub mod derived;
