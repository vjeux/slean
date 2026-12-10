//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/DSimp.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0), the part over plain data: the `dsimp` arguments.
//!
//! Stay Lean's: the methods and variants built from `DSimproc` combinators, and `evalSymDSimp`
//! (its state cache is a `Std.HashMap` keyed by `DSimpCacheKey` through Lean's instances).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::runtime::{Res, core, meta, throw_error};
use lean_obj::LArray;
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::tactic::grind::basic::{DSimpArgs, DSimpArgsApi};
use lean_types::lean::expr::FVarId;
use lean_types::monad::GrindTacticM;
use lean_types::prelude::*;
use slean_core::m;
use slean_meta::basic::LocalDeclExt;
use slean_meta::basic::MetaOps;

slean_sym::name! {
    IDENT = "ident",
}

/// `elabDSimpArgs args?`: the local declarations to unfold, `*` (every local definition), and
/// the global declarations (definitions to unfold and `rfl`-theorems).
pub fn elab_d_simp_args(
    t: &mut GrindTacticM<'_>,
    args: &lean_types::Option<LArray<TSyntax>>,
) -> Res<DSimpArgs> {
    let Some(args) = args.get().cloned() else {
        return Ok(DSimpArgs::mk(LArray::new(), false, LArray::new()));
    };
    let mut fvar_ids: Vec<FVarId> = Vec::new();
    let mut zeta_delta_all = false;
    let mut decl_names: Vec<Name> = Vec::new();
    let lctx = meta(t).lctx().clone();
    for a in args.iter() {
        let raw = Syntax::from_obj(a.clone().into_obj());
        if &crate::runtime::stx_kind(&raw) == IDENT.get() {
            let id = slean_tactic::syntax::get_id(&raw);
            match lean_calls::lean::local_context::find_from_user_name_q(&lctx, &id).get() {
                Some(decl) => fvar_ids.push(decl.fvar_id().clone()),
                None => decl_names.push(
                    lean_calls::lean::reserved_name_action::realize_global_const_no_overload(
                        core(t),
                        raw,
                    )?,
                ),
            }
        } else {
            zeta_delta_all = true;
        }
    }
    if !fvar_ids.is_empty() && zeta_delta_all {
        return throw_error(
            t,
            m!("invalid `dsimp` arguments, local declarations and `*` have been provided"),
        );
    }
    Ok(DSimpArgs::mk(
        LArray::from_vec(fvar_ids),
        zeta_delta_all,
        LArray::from_vec(decl_names),
    ))
}
