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
pub mod nat;
pub mod sint;
pub mod string;
pub mod uint;
pub mod util;

use crate::runtime::*;
use crate::types::{R, mk_result};
use lean_calls::lean as lc;
use lean_obj::Nat;
use lean_types::lean::meta::tactic::simp::types::{ContextApi as _, Step, StepApi as _};
use lean_types::lean::meta::transform::{TransformStep, TransformStepApi as _};
use slean_core::rt::views::*;

slean_core::static_name! {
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
    slean_meta::offset::instantiate_mvars_if_mvar_app(m.meta_m(), e)
}

fn let_expr_m(m: &mut SimpM<'_>, e: &Expr, c: &Name, n: usize) -> Option<Vec<Expr>> {
    use slean_meta::basic::MetaOps as _;
    let e = if e.get_app_fn().is_mvar() {
        m.meta_m().instantiate_mvars(e.clone())
    } else {
        e.clone()
    };
    let e = lc::expr::cleanup_annotations(e);
    if is_app_of_arity(&e, c, n) {
        Some(e.get_app_args().to_vec())
    } else {
        None
    }
}

/// `match_expr e with | c a₁ … aₙ => …`: `cleanupAnnotations` only.
fn match_expr(e: &Expr, c: &Name, n: usize) -> Option<Vec<Expr>> {
    let e = lc::expr::cleanup_annotations(e.clone());
    if is_app_of_arity(&e, c, n) {
        Some(e.get_app_args().to_vec())
    } else {
        None
    }
}

fn is_app_of_arity(e: &Expr, n: &Name, k: usize) -> bool {
    lc::expr::is_app_of_arity(e, n, Nat::small(k))
}

fn app_fn_arg(e: &Expr) -> Expr {
    lc::expr::app_arg_bang(&lc::expr::app_fn_bang(e))
}
