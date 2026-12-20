//! Port of Lean v4.36.0's `src/Lean/Meta/KAbstract.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): `kabstract`, abstracting the instances of a pattern (up to `isDefEq`) by a bound
//! variable. The native engine answers it in one question (`slean_meta_arena::rewrite::kabstract`,
//! spec 027 FR21).

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::MetaM;
use crate::meta::imports::MetaResult;
use lean_types::init::meta_types::Occurrences;

/// `kabstract e p occs`. A question the native engine declines (none is known: spec 027 FR21,
/// DIFFERENCES.md) is an error naming why.
pub fn kabstract(m: &mut MetaM<'_>, e: &Expr, p: &Expr, occs: &Occurrences) -> MetaResult<Expr> {
    // Held on v4.37 (its Lean source changed there): Rust callers reach the compiled original.
    match crate::meta::whnf_shadow::kabstract(m, e, p, occs)? {
        Ok(r) => Ok(r),
        Err(why) => crate::meta::synth_instance::throw_error(
            m,
            crate::m!("the native kabstract declined: ", why),
        ),
    }
}

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `Lean.Meta.kabstract`.
    #[lean_obj::lean_export("Lean.Meta.kabstract", boxed)]
    pub fn kabstract(m: &mut MetaM<'_>, e: Expr, p: Expr, occs: Occurrences) -> MetaResult<Expr> {
        super::kabstract(m, &e, &p, &occs)
    }
}
