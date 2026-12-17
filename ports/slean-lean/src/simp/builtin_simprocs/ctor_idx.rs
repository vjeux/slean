//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/CtorIdx.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): `reduceCtorIdx`.

use super::*;
use lean_types::lean::declaration::{ConstructorValApi as _, InductiveValApi as _};

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `reduceCtorIdx`.
    #[lean_obj::builtin_dsimproc(
        decl = "reduceCtorIdx",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/CtorIdx.lean:20",
        keys = "*",
        sets = ""
    )]
    #[lean_obj::lean_export("reduceCtorIdx", monad = MetaSimpM, boxed)]
    pub fn reduce_ctor_idx(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let f = e.get_app_fn().clone();
        let Some(fn_name) = f.const_name().cloned() else {
            return Ok(dcontinue());
        };
        let ind = crate::meta_match::constructions::ctor_idx::exports::is_ctor_idx_q(
            m.meta_m(),
            fn_name,
        )?;
        let Some(ind) = lean_types::OptionApi::get(&ind).cloned() else {
            return Ok(dcontinue());
        };
        let xs = e.get_app_args();
        let want = ind.num_params().add(ind.num_indices()).add(&Nat::small(1));
        if Nat::small(xs.len()) != want {
            return Ok(dcontinue());
        }
        let Some(last) = xs.last() else {
            return Ok(dcontinue());
        };
        let Some(con) = crate::meta::dec_level::is_constructor_app_q(m.meta_m(), last)? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(crate::data::vocab::expr::mk_nat_lit(
            con.cidx().clone(),
        )))
    }
}
