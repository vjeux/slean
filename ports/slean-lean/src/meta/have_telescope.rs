//! Port of Lean v4.37.0's `src/Lean/Meta/HaveTelescope.lean` (Copyright Lean FRO, LLC, Apache 2.0) on SAFETY.md's
//! safe API: `zetaUnused`, and which `have`s of a chain are fixed and which are used, as the equations of a definition
//! ask since v4.37.0 (`getEqnTelescopeInfo`). The rest of that file, `simpHaveTelescope` and what it collects about a
//! chain of `have`s, is the engine's alone (slean-meta-arena's `simp/have_telescope.rs`).

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::data::util::collect_fvars::collect_fvars;
use crate::meta::basic::{LocalDeclExt as _, MetaM};
use crate::meta::imports::{MetaResult, collect_fvars_state_default, lambda_telescope_imp};
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::local_context::LocalDecl;
use slean_base::hash::table::FxHashSet;
use slean_rt::containers::TreeSetExt as _;
use slean_rt::containers::name::quick_cmp;

/// `HaveInfo`: one binding of a chain, with the earlier ones that its type and its value name.
pub struct HaveInfo {
    pub type_back_deps: FxHashSet<usize>,
    pub value_back_deps: FxHashSet<usize>,
    pub decl: LocalDecl,
    pub level: Level,
}

/// `HaveTelescopeInfo`: a chain of bindings, with those that its body and the body's type name.
pub struct HaveTelescopeInfo {
    pub have_info: Vec<HaveInfo>,
    pub body_deps: FxHashSet<usize>,
    pub body_type_deps: FxHashSet<usize>,
    pub body: Expr,
    pub body_type: Expr,
    pub level: Level,
}

impl HaveTelescopeInfo {
    /// `info.computeFixedUsed (keepUnused := false)`: the bindings that the body's type needs, and those that the
    /// body needs, itself or by another binding.
    pub fn compute_fixed_used(&self) -> (Vec<bool>, Vec<bool>) {
        (
            self.needed(&self.body_type_deps),
            self.needed(&self.body_deps),
        )
    }

    fn needed(&self, by: &FxHashSet<usize>) -> Vec<bool> {
        let mut needed: Vec<bool> = (0..self.have_info.len()).map(|i| by.contains(&i)).collect();
        for (i, have) in self.have_info.iter().enumerate().rev() {
            if needed[i] {
                for &j in have.type_back_deps.iter().chain(&have.value_back_deps) {
                    needed[j] = true;
                }
            }
        }
        needed
    }
}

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
