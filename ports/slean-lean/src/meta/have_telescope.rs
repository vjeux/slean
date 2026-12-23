//! Port of Lean v4.36.0's `src/Lean/Meta/HaveTelescope.lean` (Copyright Lean FRO, LLC, Apache 2.0) on SAFETY.md's
//! safe API, its `zetaUnused`. The rest of that file, `simpHaveTelescope` and what it collects about a chain of
//! `have`s, is the engine's alone (slean-meta-arena's `simp/have_telescope.rs`).

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::data::util::collect_fvars::collect_fvars;
use crate::meta::basic::{LocalDeclExt as _, MetaM};
use crate::meta::imports::{MetaResult, collect_fvars_state_default, lambda_telescope_imp};
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use slean_rt::containers::TreeSetExt as _;
use slean_rt::containers::name::quick_cmp;

/// `zetaUnused e`: `e` without the `let`s and `have`s at its head that nothing after them names.
pub fn zeta_unused(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    let source = e.clone();
    // `letTelescope e fun xs body => …`
    let k = |m: &mut MetaM<'_>, xs: &[Expr], body: Expr| {
        let by_name = |a: &FVarId, b: &FVarId| {
            quick_cmp(Name::cast_ref(a.as_obj()), Name::cast_ref(b.as_obj()))
        };
        let mut s = collect_fvars(collect_fvars_state_default(), body.clone());
        let mut ys = Vec::new();
        for x in xs.iter().rev() {
            if s.fvar_set().contains(by_name, x.fvar_id()) {
                let decl = crate::meta::meta_basic::fvar_id_get_decl(m, x.fvar_id())?;
                s = collect_fvars(s, decl.type_().clone());
                s = collect_fvars(s, crate::data::vocab::local_context::value(&decl, true));
                ys.push(x.clone());
            }
        }
        if ys.len() == xs.len() {
            return Ok(source);
        }
        ys.reverse();
        crate::meta::imports::mk_lambda_fvars(
            m,
            &LArray::from_vec(ys),
            body,
            false,
            true,
            false,
            false,
            lean_types::lean::expr::BinderInfo::Implicit,
        )
    };
    lambda_telescope_imp(m, e, false, true, true, false, None, false, k)
}
