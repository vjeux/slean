//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Diseq.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): disequality proofs from a congruent `c = d` known to be `False`.
//! `getDiseqFor?`, which looks the equality up in the goal's congruence table (hashed through
//! the E-graph), stays Lean's and is called through lean-calls.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from export!.

use crate::grind::handles::{Res, panic_m, throw_error};

use crate::core::rt::message::indent_expr;
use crate::grind::goal_types::is_eqv;
use crate::m;
use crate::name;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::GoalM;
use lean_types::prelude::*;

name! {
    EQ = "Eq",
    NE_SYMM = "Ne.symm",
    NE_OF_NE_OF_EQ_LEFT = "Lean.Grind.ne_of_ne_of_eq_left",
    NE_OF_NE_OF_EQ_RIGHT = "Lean.Grind.ne_of_ne_of_eq_right",
}

/// `isDiseq a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.isDiseq", boxed, red_arg(x0, x1, x2 borrowed, x6 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn is_diseq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<bool> {
    Ok(get_diseq_for_q(g, a, b)?.get().is_some())
}

fn apps(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `mkDiseqProofUsing a b eq`: `a ≠ b` from `eq : c = d` being `False`, `a = b` congruent to
/// `c = d`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkDiseqProofUsing", boxed)]
pub fn mk_diseq_proof_using(g: &mut GoalM<'_>, a: Expr, b: Expr, eq: Expr) -> Res<Expr> {
    // `let_expr f@Eq α c d := eq | unreachable!`
    let (f, args) = crate::sym::expr_match::safe::spine(&eq);
    let (us, alpha, c, d) = match (f.view(), args.as_slice()) {
        (ExprView::Const { decl_name, us }, [alpha, c, d]) if decl_name == EQ.get() => {
            (us.clone(), alpha.clone(), c.clone(), d.clone())
        }
        _ => {
            return panic_m(
                "PANIC at Lean.Meta.Grind.mkDiseqProofUsing Lean.Meta.Tactic.Grind.Diseq:44:30: unreachable code has been reached",
            );
        }
    };
    let konst = |n: &Name| Expr::r#const(n.clone(), us.clone());
    let hf = crate::grind::goal_types::mk_eq_false_proof(g, eq.clone())?;
    let h = crate::meta::app_builder::exports::mk_of_eq_false_core_e(eq, hf);
    let (c, d, h) = if crate::grind::goal_types::is_eqv(g, &a, &c)? && is_eqv(g, &b, &d)? {
        (c, d, h)
    } else {
        let h = apps(
            konst(NE_SYMM.get()),
            [alpha.clone(), c.clone(), d.clone(), h],
        );
        (d, c, h)
    };
    let h = if a.ptr_eq(&c) {
        h
    } else {
        let hac = crate::grind::proof::mk_eq_proof(g, a.clone(), c.clone())?;
        apps(
            konst(NE_OF_NE_OF_EQ_LEFT.get()),
            [alpha.clone(), a.clone(), c.clone(), d.clone(), hac, h],
        )
    };
    if b.ptr_eq(&d) {
        Ok(h)
    } else {
        let hbd = crate::grind::proof::mk_eq_proof(g, b.clone(), d.clone())?;
        Ok(apps(
            konst(NE_OF_NE_OF_EQ_RIGHT.get()),
            [alpha, b, a, d, hbd, h],
        ))
    }
}

/// `mkDiseqProof? a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkDiseqProof?", boxed)]
pub fn mk_diseq_proof_q(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<lean_types::Option<Expr>> {
    let Some(eq) = get_diseq_for_q(g, a.clone(), b.clone())?.get().cloned() else {
        return Ok(lean_types::Option::none());
    };
    Ok(lean_types::Option::some(mk_diseq_proof_using(g, a, b, eq)?))
}

/// `mkDiseqProof a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkDiseqProof", boxed)]
pub fn mk_diseq_proof(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<Expr> {
    match mk_diseq_proof_q(g, a.clone(), b.clone())?.get().cloned() {
        Some(h) => Ok(h),
        None => throw_error(
            g,
            m!(
                "internal `grind` error, failed to build disequality proof for",
                indent_expr(&a),
                "\nand",
                indent_expr(&b)
            ),
        ),
    }
}

crate::name! {
    DUMMY_EQ_HEAD = "Eq",
}

/// `getDiseqFor? a b`: the equality congruent to `a = b` (the congruence table's lookup through
/// `dummyEq`, `Eq.{1} default`, whose arguments only matter) when it is known false.
pub fn get_diseq_for_q(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<lean_types::Option<Expr>> {
    let key = Expr::app(Expr::app(dummy_eq(), a), b);
    let Some(e2) = crate::grind::core::congr_table_find(g, &key) else {
        return Ok(lean_types::Option::none());
    };
    if crate::grind::goal_types::is_eq_false(g, &e2)? {
        Ok(lean_types::Option::some(e2))
    } else {
        Ok(lean_types::Option::none())
    }
}

/// `getDiseqFor?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.getDiseqFor?", boxed, red_arg(x0, x1, x2 borrowed, x6 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_get_diseq_for_q(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<lean_types::Option<Expr>> {
    get_diseq_for_q(g, a, b)
}

static DUMMY_EQ: lean_obj::LeanLazy<Expr> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::prelude::InhabitedApi;
    use lean_types::lean::level::Level;
    let default = crate::lean_globals::lean::expr::INST_INHABITED_EXPR
        .get()
        .default()
        .clone();
    Expr::app(
        Expr::r#const(
            DUMMY_EQ_HEAD.get().clone(),
            lean_types::List::from_vec(vec![Level::succ(Level::zero())]),
        ),
        default,
    )
});

/// `dummyEq` (private): `mkApp (mkConst ``Eq [1]) default`, built once.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Diseq.0.Lean.Meta.Grind.dummyEq",
    module = "Lean.Meta.Tactic.Grind.Diseq"
)]
pub fn dummy_eq() -> Expr {
    DUMMY_EQ.get().clone()
}
