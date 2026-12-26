//! `formatErrorMessage` (Lean v4.37.0's `src/Lean/Elab/Tactic/Omega/Frontend.lean`): what `omega` says where it finds no proof.

use crate::m;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::message::MessageData;
use lean_types::monad::{MetaFamily, MetaM};
use lean_types::prelude::*;
use slean_base::number::{Integer, Natural};
use slean_meta_arena::omega::{Constraint, Constraints};

/// `m!"omega could not prove the goal:\n{← formatErrorMessage p}"`, of the list of the atoms and of `p`'s constraints.
pub(crate) fn failed(atoms: &Expr, mut left: Constraints) -> MessageData {
    let why = if left.is_empty() {
        calls::string_to_message_data(
            "No usable constraints found. You may need to unfold definitions so `omega` can see linear arithmetic facts about \
             `Nat` and `Int`, which may also involve multiplication, division, and modular remainder by constants.",
        )
    } else {
        // (Lean's `qsort` by the coefficients; no two constraints have the same ones.)
        left.sort_by(|a, b| a.0.cmp(&b.0));
        let atoms = LArray::from_vec(items(atoms));
        let says = move |m: &mut MetaM<'_>, atoms: LArray<Expr>, _| {
            counterexample(m, &atoms, &left)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        };
        let says = Closure::monadic_over::<MetaFamily, _>(atoms.clone(), 0, says);
        crate::meta::basic_misc::exports::message_data_of_lazy_m(says.into_obj(), atoms)
    };
    m!("omega could not prove the goal:\n", why)
}

/// The elements of a list literal.
fn items(mut l: &Expr) -> Vec<Expr> {
    let mut items = Vec::new();
    // `List.cons Int x l`
    while let ExprView::App { r#fn, arg } = l.view()
        && let ExprView::App { arg: x, .. } = r#fn.view()
    {
        items.push(x.clone());
        l = arg;
    }
    items
}

/// What the message says once it's shown: in the context it's shown in, whose names aren't used for atoms.
fn counterexample(
    m: &mut MetaM<'_>,
    atoms: &LArray<Expr>,
    left: &Constraints,
) -> MetaResult<MessageData> {
    // `mentioned`
    let mut mask = vec![false; atoms.len()];
    for (xs, _) in left {
        for (seen, x) in mask.iter_mut().zip(xs) {
            *seen |= !x.is_zero();
        }
    }
    let names = names(m, &mask)?;
    let lines: Vec<String> = left
        .iter()
        .map(|(xs, s)| format!("  {}", constraint(&sum(&names, xs), s)))
        .collect();
    let atoms = names.iter().zip(atoms.iter()).zip(mask);
    let atoms = atoms.filter(|(_, seen)| *seen);
    let atoms =
        atoms.map(|((n, a), _)| m!(" ", calls::string_to_message_data(n), " := ", a.clone()));
    let atoms = crate::data::vocab::message::message_join_sep(
        List::from_vec(atoms.collect()),
        calls::string_to_message_data("\n"),
    );
    Ok(m!(
        calls::string_to_message_data("a possible counterexample may satisfy the constraints\n"),
        calls::string_to_message_data(&lines.join("\n")),
        "\nwhere\n",
        atoms
    ))
}

/// `varNameOf i`: `a` to `z`, then `a_1`, …
fn name(i: usize) -> String {
    let c = char::from(b'a' + (i % 26) as u8);
    match i / 26 {
        0 => c.to_string(),
        n => format!("{c}_{n}"),
    }
}

/// `varNames mask`: a name for each atom that a constraint has, but none that's in scope.
fn names(m: &mut MetaM<'_>, mask: &[bool]) -> MetaResult<Vec<String>> {
    let mut names = Vec::with_capacity(mask.len());
    let mut next = 0;
    for seen in mask {
        if !seen {
            names.push("(masked)".to_string());
            continue;
        }
        while in_scope(m, &name(next))? {
            next += 1;
        }
        names.push(name(next));
        next += 1;
    }
    Ok(names)
}

/// `inScope s`
fn in_scope(m: &mut MetaM<'_>, s: &str) -> MetaResult<bool> {
    use crate::meta::basic::MetaOps as _;
    let n = Name::str(Name::anonymous(), lean_obj::LString::new(s));
    let global = crate::env::resolve_name::direct::resolve_global_name(m, &n, true)?;
    let local = || crate::data::vocab::local_context::find_from_user_name_q(m.lctx(), &n);
    Ok(!global.is_nil() || local().get().is_some())
}

/// `prettyConstraint e s`
fn constraint(e: &str, s: &Constraint) -> String {
    match (&s.lower, &s.upper) {
        (None, None) => format!("{e} is unconstrained"),
        (None, Some(y)) => format!("{e} ≤ {y}"),
        (Some(x), None) => format!("{e} ≥ {x}"),
        (Some(x), Some(y)) if y < x => "∅".to_string(),
        (Some(x), Some(y)) => format!("{x} ≤ {e} ≤ {y}"),
    }
}

/// `prettyCoeffs names xs`: `2*a - b + c`
fn sum(names: &[String], xs: &[Integer]) -> String {
    let mut text = String::new();
    for (x, n) in xs.iter().zip(names).filter(|(x, _)| !x.is_zero()) {
        text += match (text.is_empty(), x.is_below_zero()) {
            (true, false) => "",
            (true, true) => "- ",
            (false, false) => " + ",
            (false, true) => " - ",
        };
        if *x.magnitude() != Natural::ONE {
            text += &format!("{}*", x.magnitude());
        }
        text += n;
    }
    text
}
