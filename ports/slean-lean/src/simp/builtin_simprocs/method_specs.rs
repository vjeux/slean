//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/MethodSpecs.lean`
//! (Copyright Lean FRO, Apache 2.0) on SAFETY.md's safe API: `reduceBEq` and `reduceOrd`, which
//! rewrite `==` and `compare` on constructor applications with the `@[method_specs]` theorems of
//! the instance. `getMethodSpecTheorems` stays compiled. v4.35.0 declares `reduceMethod` as a
//! `private def` (v4.36.0: a module-private `def`): the same name and code.

use super::*;
use lean_obj::LString;

crate::static_name! {
    N_BEQ_BEQ = "BEq.beq";
    N_ORD_COMPARE = "Ord.compare";
}

/// `reduceMethod opName e`.
fn reduce_method(m: &mut SimpM<'_>, op_name: &str, e: &Expr) -> R<Step> {
    let args = e.get_app_args();
    let n = args.len();
    // `e.getAppArgsN 3`: the last three arguments.
    let xs: Vec<Expr> = args.into_iter().skip(n.saturating_sub(3)).collect();
    let (inst, lhs, rhs) = (xs[0].clone(), xs[1].clone(), xs[2].clone());
    let ExprView::Const {
        decl_name: inst_name,
        ..
    } = inst.get_app_fn().view()
    else {
        return Ok(Step::r#continue(lean_types::Option::none()));
    };
    let inst_name = inst_name.clone();
    if crate::meta::dec_level::is_constructor_app_q(m.meta_m(), &lhs)?.is_none() {
        return Ok(Step::r#continue(lean_types::Option::none()));
    }
    if crate::meta::dec_level::is_constructor_app_q(m.meta_m(), &rhs)?.is_none() {
        return Ok(Step::r#continue(lean_types::Option::none()));
    }
    let thms = crate::meta::method_specs::exports::get_method_spec_theorems(
        m.meta_m(),
        inst_name,
        LString::new(op_name),
    )?;
    let Some(thms) = thms.get().cloned() else {
        return Ok(Step::r#continue(lean_types::Option::none()));
    };
    for thm in thms.iter() {
        let simp_thms = crate::simp::simp_theorems::mk_simp_theorem_from_const(
            m.meta_m(),
            thm,
            true,
            false,
            Nat::small(1000),
            false,
        )?;
        if simp_thms.len() != 1 {
            // `assert! simpThms.size = 1`.
            lean_types::externs::init::prelude::panic_core(
                &lean_types::init::prelude::Inhabited::mk(
                    lean_types::lean::meta::tactic::simp::types::Step::r#continue(
                        lean_types::Option::none(),
                    ),
                ),
                lean_obj::LString::new(
                    "PANIC at _private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.MethodSpecs.0.reduceMethod Lean.Meta.Tactic.Simp.BuiltinSimprocs.MethodSpecs:28:4: assertion violation: simpThms.size = 1\n    ",
                ),
            );
        }
        let Some(first) = simp_thms.first() else {
            continue;
        };
        if let Some(r) = crate::simp::rewrite::try_theorem_q(m, e, first)? {
            return Ok(Step::visit(r));
        }
    }
    Ok(Step::r#continue(lean_types::Option::none()))
}

fn app_of_arity(e: &Expr, n: &Name, arity: usize) -> bool {
    matches!(e.get_app_fn().view(), ExprView::Const { decl_name, .. } if decl_name == n)
        && e.get_app_num_args() == arity
}

/// `reduceBEq`.
pub fn reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
    if !app_of_arity(e, N_BEQ_BEQ.get(), 4) {
        return Ok(Step::r#continue(lean_types::Option::none()));
    }
    reduce_method(m, "beq", e)
}

/// `reduceOrd`.
pub fn reduce_ord(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
    if !app_of_arity(e, N_ORD_COMPARE.get(), 4) {
        return Ok(Step::r#continue(lean_types::Option::none()));
    }
    reduce_method(m, "compare", e)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.MethodSpecs.0.reduceMethod", monad = MetaSimpM, boxed)]
    pub fn reduce_method(m: &mut SimpM<'_>, op_name: LString, e: Expr) -> R<Step> {
        super::reduce_method(m, op_name.as_str(), &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "reduceBEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/MethodSpecs.lean:40",
        keys = "c:BEq.beq:4 * * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("reduceBEq", monad = MetaSimpM, boxed)]
    pub fn reduce_beq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_beq(m, &e)
    }
    #[lean_obj::builtin_simproc(
        decl = "reduceOrd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/MethodSpecs.lean:49",
        keys = "c:Ord.compare:4 * * * *",
        sets = ""
    )]
    #[lean_obj::lean_export("reduceOrd", monad = MetaSimpM, boxed)]
    pub fn reduce_ord(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::reduce_ord(m, &e)
    }
}
