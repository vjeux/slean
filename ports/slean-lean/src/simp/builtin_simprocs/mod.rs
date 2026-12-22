//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/*.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API, one Rust file per Lean file. This file holds
//! what the `let_expr`/`match_expr` and literal helpers the simprocs share expand to.

pub mod array;
pub mod bitvec;
pub mod char;
pub mod core;
pub mod ctor_idx;
pub mod fin;
pub mod int;
pub mod list;
pub mod method_specs;
pub mod nat;
pub mod sint;
pub mod string;
pub mod uint;
pub mod util;

use crate::core::rt::views::*;
use crate::simp::runtime::*;
use crate::simp::types::{R, mk_result};
use lean_obj::Nat;
use lean_types::lean::meta::tactic::simp::types::Step;
use lean_types::lean::meta::transform::TransformStep;

crate::static_name! {
    N_TRUE = "True";
    N_FALSE = "False";
    N_BOOL_TRUE = "Bool.true";
    N_BOOL_FALSE = "Bool.false";
    N_EQ_TRUE_OF_DECIDE = "eq_true_of_decide";
    N_EQ_FALSE_OF_DECIDE = "eq_false_of_decide";
    N_NAT_SUCC = "Nat.succ";
    N_HADD = "HAdd.hAdd";
    N_HMUL = "HMul.hMul";
    N_HSUB = "HSub.hSub";
    N_HDIV = "HDiv.hDiv";
    N_HMOD = "HMod.hMod";
    N_HPOW = "HPow.hPow";
    N_GCD = "Nat.gcd";
    N_LT = "LT.lt";
    N_GT = "GT.gt";
    N_BEQ = "BEq.beq";
    N_BNE = "bne";
    N_OF_NAT = "OfNat.ofNat";
}

fn mk_const(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn to_expr_bool(b: bool) -> Expr {
    mk_const(if b {
        N_BOOL_TRUE.get()
    } else {
        N_BOOL_FALSE.get()
    })
}

fn dcontinue() -> TransformStep {
    TransformStep::r#continue(lean_types::Option::from_option(None))
}

fn scontinue() -> Step {
    Step::r#continue(lean_types::Option::from_option(None))
}

/// `let_expr c a₁ … aₙ ← e | alt`: the discriminant goes through `instantiateMVarsIfMVarApp`,
/// then `cleanupAnnotations`; the arguments when it is a `c`-application of arity `n`.
/// `instantiateMVarsIfMVarApp e`: what a `match_expr e with` `do` element (`meta := true`, the
/// default) matches on.
fn inst_if_mvar_app(m: &mut SimpM<'_>, e: &Expr) -> Expr {
    crate::meta::offset::instantiate_mvars_if_mvar_app(m.meta_m(), e)
}

fn let_expr_m(m: &mut SimpM<'_>, e: &Expr, c: &Name, n: usize) -> Option<Vec<Expr>> {
    crate::meta::expr_match::safe::app_args_m(m.meta_m(), e, c, n)
}

/// `match_expr e with | c a₁ … aₙ => …`: `cleanupAnnotations` only.
fn match_expr(e: &Expr, c: &Name, n: usize) -> Option<Vec<Expr>> {
    crate::meta::expr_match::safe::app_args(e, c, n)
}

fn is_app_of_arity(e: &Expr, n: &Name, k: usize) -> bool {
    crate::data::vocab::expr::is_app_of_arity(e, n, Nat::small(k))
}

fn app_fn_arg(e: &Expr) -> Expr {
    crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(e))
}
<<<<<<< branch

/// `checkShiftLeft a i (warning := (← Simp.getConfig).warnExponents)`
/// (Lean/Util/SafeExponentiation.lean): whether `a <<< i` is safe to evaluate. It warns when it is
/// not and the configuration asks for exponent warnings.
fn check_shift_left(m: &mut SimpM<'_>, a: &Nat, i: &Nat) -> R<bool> {
    use lean_types::init::meta_types::SimpConfigApi as _;
    let warning = m.simp_ctx().config().warn_exponents();
    crate::env::safe_exponentiation::check_shift_left(m.meta_m().inner_mut(), a, i.clone(), warning)
}

/// The syntax of a `macro "<sym>" typeName:ident : command` declaring a family of simprocs
/// (spec 002 FR16: built here, not copied): `ParserDescr.node `Lean.<kind> 1022
/// (.binary `andthen (.symbol "<sym>") (.const `ident))`.
pub(crate) fn declare_simprocs_syntax(
    kind: &str,
    sym: &str,
) -> lean_types::init::prelude::ParserDescr {
    use lean_types::init::prelude::{Name, NameApi, ParserDescr, ParserDescrApi};
    let n = |s: &str| Name::str(Name::anonymous(), lean_obj::LString::new(s));
    let kind = Name::str(n("Lean"), lean_obj::LString::new(kind));
    let body = ParserDescr::binary(
        n("andthen"),
        ParserDescr::symbol(lean_obj::LString::new(sym)),
        ParserDescr::r#const(n("ident")),
    );
    ParserDescr::node(kind, Nat::small(1022), body)
}
||||||| base

/// The syntax of a `macro "<sym>" typeName:ident : command` declaring a family of simprocs
/// (spec 002 FR16: built here, not copied): `ParserDescr.node `Lean.<kind> 1022
/// (.binary `andthen (.symbol "<sym>") (.const `ident))`.
pub(crate) fn declare_simprocs_syntax(
    kind: &str,
    sym: &str,
) -> lean_types::init::prelude::ParserDescr {
    use lean_types::init::prelude::{Name, NameApi, ParserDescr, ParserDescrApi};
    let n = |s: &str| Name::str(Name::anonymous(), lean_obj::LString::new(s));
    let kind = Name::str(n("Lean"), lean_obj::LString::new(kind));
    let body = ParserDescr::binary(
        n("andthen"),
        ParserDescr::symbol(lean_obj::LString::new(sym)),
        ParserDescr::r#const(n("ident")),
    );
    ParserDescr::node(kind, Nat::small(1022), body)
}
=======
>>>>>>> main
