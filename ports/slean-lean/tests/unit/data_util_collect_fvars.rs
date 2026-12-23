//! Unit tests of `slean_lean::data::util::collect_fvars`.

use lean_obj::{LString, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, FVarId};
use lean_types::prelude::*;
use slean_lean::data::util::collect_fvars::fvar_ids;

fn id(i: usize) -> FVarId {
    FVarId::mk(Name::num(Name::anonymous(), Nat::small(i)))
}

/// spec 023 FR53: each variable once, in the order they are first met (the type before the value before the body, the
/// function before the argument), equal ones in other objects too, and a shared subterm is entered once: the last term
/// has 2^200 ways to its two variables.
#[test]
fn free_variables_are_met_once_and_in_order() {
    let x = |i| Expr::fvar(id(i));
    let a = Name::str(Name::anonymous(), LString::new("a"));
    let e = Expr::let_e(
        a.clone(),
        x(5),
        Expr::app(Expr::app(x(2), x(5)), x(3)),
        Expr::lam(a.clone(), x(1), Expr::app(x(2), x(4)), BinderInfo::Default),
        false,
    );
    assert_eq!(fvar_ids(&e), [id(5), id(2), id(3), id(1), id(4)]);
    assert_eq!(fvar_ids(&Expr::bvar(Nat::small(0))), []);

    let two = Expr::app(x(8), x(7));
    let shared = (0..200).fold(two, |e, _| Expr::app(e.clone(), e));
    assert_eq!(fvar_ids(&shared), [id(8), id(7)]);
}
