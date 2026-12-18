//! `instantiateMVarDeclMVars` and `instantiateLCtxMVars` (Lean v4.36.0's
//! `src/Lean/MetavarContext.lean`; Copyright Microsoft Corporation, Apache 2.0) at `MetaM`: the
//! generic declarations run directly on the metavariable context through `MetaM`'s
//! `instantiateMVars`, instead of on `MetaM`'s instance dictionaries (PLAN Phase 1 #5).
#![forbid(unsafe_code)]

use crate::data::vocab::local_context as lc;
use crate::meta::basic::MetaOps as _;
use lean_obj::Value;
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::MVarId;
use lean_types::lean::local_context::{
    LocalContext, LocalContextApi as _, LocalDecl, LocalDeclKind, LocalDeclView,
};
use lean_types::lean::metavar_context::{MetavarDecl, MetavarDeclApi as _};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

/// `instantiateLCtxMVars lctx`: the local context rebuilt from the empty one, each declaration
/// with its type (and value) instantiated; an auxiliary declaration keeps its full name from
/// `auxDeclToFullName` (Lean's panic, then the default local context, when it has none).
pub fn instantiate_lctx_mvars(m: &mut MetaM<'_>, lctx: &LocalContext) -> LocalContext {
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let aux = lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Name>::cast_ref(
        lctx.aux_decl_to_full_name(),
    )
    .clone();
    let mut decls: Vec<LocalDecl> = Vec::new();
    crate::data::data::persistent_array::find_map_ref::<lean_types::Option<LocalDecl>, ()>(
        lctx.decls(),
        &mut |o| {
            if let Some(d) = o.get() {
                decls.push(d.clone());
            }
            None
        },
    );
    let mut acc = lc::mk_empty(lean_obj::Obj::boxed(0));
    for d in decls {
        acc = match d.view() {
            LocalDeclView::Cdecl {
                fvar_id,
                user_name,
                r#type,
                bi,
                kind,
                ..
            } => {
                let ty = m.instantiate_mvars(r#type.clone());
                if matches!(kind, LocalDeclKind::AuxDecl) {
                    let fvar = Name::from_obj(fvar_id.clone().into_obj());
                    match aux.get(slean_rt::containers::name::quick_cmp, &fvar).cloned() {
                        Some(full) => {
                            lc::mk_aux_decl(acc, fvar_id.clone(), user_name.clone(), ty, full)
                        }
                        None => crate::data::panic::panic_with_pos(
                            crate::lean_globals::lean::local_context::INST_INHABITED_LOCAL_CONTEXT_DEFAULT
                                .get()
                                .clone(),
                            "Lean.MetavarContext",
                            "Lean.instantiateLCtxMVars",
                            635,
                            12,
                            &format!(
                                "Invalid auxiliary declaration found in local context: {} does \
                                 not have an associated full name.",
                                crate::data::panic::name_str(user_name)
                            ),
                        ),
                    }
                } else {
                    lc::mk_local_decl(acc, fvar_id.clone(), user_name.clone(), ty, bi, kind)
                }
            }
            LocalDeclView::Ldecl {
                fvar_id,
                user_name,
                r#type,
                value,
                nondep,
                kind,
                ..
            } => {
                let ty = m.instantiate_mvars(r#type.clone());
                let v = m.instantiate_mvars(value.clone());
                lc::mk_let_decl(acc, fvar_id.clone(), user_name.clone(), ty, v, nondep, kind)
            }
            _ => acc,
        };
    }
    acc
}

/// `instantiateMVarDeclMVars mvarId`: the declaration's local context (`instantiateLCtxMVars`)
/// and type instantiated, maximally shared together (`ShareCommon.shareCommon'`), and written back.
pub fn instantiate_mvar_decl_mvars(m: &mut MetaM<'_>, mvar_id: &MVarId) {
    let decl: MetavarDecl =
        crate::data::vocab::metavar_context::mctx_get_decl(&m.mctx(), mvar_id.clone());
    let lctx = instantiate_lctx_mvars(m, decl.lctx());
    let ty = m.instantiate_mvars(decl.r#type().clone());
    let p = Prod::<LocalContext, lean_types::lean::expr::Expr>::new(lctx, ty);
    let p = lean_types::externs::init::share_common::share_common_prime(&p);
    let decl = decl.with_lctx(p.fst().clone()).with_type(p.snd().clone());
    let mvar_id = mvar_id.clone();
    m.modify_mctx(|mctx| crate::data::vocab::metavar_context::insert_decl(mctx, mvar_id, decl));
}
