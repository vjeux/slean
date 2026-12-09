//! Port of `BuiltinSimprocs/CtorIdx.lean`: `reduceCtorIdx`.

use super::*;
use lean_types::lean::declaration::{ConstructorValApi as _, InductiveValApi as _};

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `reduceCtorIdx`.
    pub fn reduce_ctor_idx(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let f = e.get_app_fn().clone();
        let Some(fn_name) = f.const_name().cloned() else {
            return Ok(dcontinue());
        };
        let ind = lc::meta::constructions::ctor_idx::is_ctor_idx_q(m.meta_m(), fn_name)?;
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
        let Some(con) = slean_meta::dec_level::is_constructor_app_q(m.meta_m(), last)? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(lc::expr::mk_nat_lit(
            con.cidx().clone(),
        )))
    }
}
