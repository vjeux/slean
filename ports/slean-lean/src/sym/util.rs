//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Util.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): preprocessing goals into `SymM`'s invariants (`preprocessExpr`,
//! `preprocessLCtx`, `preprocessMVar`), the maximal-sharing debug checks, and
//! `levelsAlreadyNormalized`.
//!
//! Still compiled: the monad-generic `withLocalDeclS` and `withLetDeclS` (with a continuation).
//! `normalizeLevels` runs the Rust `Core.transform`. Safe code over
//! lean-types handles and lean-containers; its C
//! entries are generated (by its `#[lean_export]` attributes).

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::trace::TraceM;
use crate::meta::basic::MetaOps;
use crate::sym::sym_m::{panic_default, share_common};
use lean_obj::{LString, Nat};
use lean_types::Option as LOption;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::{LocalContext, LocalDecl, LocalDeclView};
use lean_types::monad::SymM;
use lean_types::prelude::*;
use slean_base::names::NameLit;
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};

type Res<T> = Result<T, Exception>;

/// `preprocessExpr e`: `e`'s metavariables instantiated, then `shareCommon` (which keeps the
/// configuration's invariants).
#[lean_obj::lean_export("Lean.Meta.Sym.preprocessExpr", boxed)]
pub fn preprocess_expr(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    if !s.ctx().config().enforce_unfold_reducible() {
        return panic_default(
            s,
            "PANIC at Lean.Meta.Sym.preprocessExpr Lean.Meta.Sym.Util:36:2: assertion violation: ( __do_lift._@.Lean.Meta.Sym.Util.949373316._hygCtx._hyg.9.0 ).enforceUnfoldReducible\n  ",
        );
    }
    let e = s.inner_mut().instantiate_mvars(e);
    share_common(s, e)
}

/// `preprocessLCtx lctx` (private): the declarations preprocessed, reindexed without gaps.
pub fn preprocess_lctx(s: &mut SymM<'_>, lctx: &LocalContext) -> Res<LocalContext> {
    type Decls = PersistentArray<LOption<LocalDecl>>;
    type ByFVar = PersistentHashMap<FVarId, LocalDecl>;
    let aux_decl_to_full_name = lctx.aux_decl_to_full_name().clone();
    let mut fvar_id_to_decl = ByFVar::empty();
    let mut decls = Decls::empty();
    let mut index = 0usize;
    let old: Vec<LocalDecl> = lctx
        .decls()
        .foldl(Vec::new(), |mut v, d: &LOption<LocalDecl>| {
            if let Some(d) = d.get() {
                v.push(d.clone());
            }
            v
        });
    for decl in old {
        let decl = match decl.view() {
            LocalDeclView::Cdecl {
                fvar_id,
                user_name,
                r#type,
                bi,
                kind,
                ..
            } => {
                let (fvar_id, user_name, r#type) =
                    (fvar_id.clone(), user_name.clone(), r#type.clone());
                let ty = preprocess_expr(s, r#type)?;
                LocalDecl::cdecl(Nat::small(index), fvar_id, user_name, ty, bi, kind)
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
                let (fvar_id, user_name, r#type, value) = (
                    fvar_id.clone(),
                    user_name.clone(),
                    r#type.clone(),
                    value.clone(),
                );
                let ty = preprocess_expr(s, r#type)?;
                let value = preprocess_expr(s, value)?;
                LocalDecl::ldecl(
                    Nat::small(index),
                    fvar_id,
                    user_name,
                    ty,
                    value,
                    nondep,
                    kind,
                )
            }
            LocalDeclView::_Phantom(..) => unreachable!(),
        };
        index += 1;
        decls = decls.push(LOption::some(decl.clone()));
        let fvar_id = crate::meta::basic::LocalDeclExt::fvar_id(&decl).clone();
        fvar_id_to_decl = fvar_id_to_decl.insert(fvar_id, decl);
    }
    Ok(LocalContext::mk(
        fvar_id_to_decl,
        decls,
        aux_decl_to_full_name,
    ))
}

/// `preprocessMVar mvarId`: a new synthetic opaque goal, assigned to `mvarId`, whose local
/// context and type are preprocessed.
#[lean_obj::lean_export("Lean.Meta.Sym.preprocessMVar", boxed)]
pub fn preprocess_mvar(s: &mut SymM<'_>, mvar_id: MVarId) -> Res<MVarId> {
    let decl = crate::meta::meta_basic::exports::mvar_id_get_decl(s.inner_mut(), mvar_id.clone())?;
    let lctx = preprocess_lctx(s, decl.lctx())?;
    let ty = preprocess_expr(s, decl.r#type().clone())?;
    // `MetavarKind.syntheticOpaque` is constructor 2.
    let mvar_new = crate::meta::meta_basic::exports::mk_fresh_expr_mvar_at(
        s.inner_mut(),
        lctx,
        decl.local_instances().clone(),
        ty,
        lean_types::lean::metavar_context::MetavarKind::from_repr(2),
        decl.user_name().clone(),
        Nat::small(0),
    )?;
    let v = mvar_new.clone();
    s.inner_mut()
        .modify_mctx(|mctx| crate::data::vocab::metavar_context::assign_exp(mctx, mvar_id, v));
    match mvar_new.view() {
        ExprView::Mvar { mvar_id } => Ok(mvar_id.clone()),
        _ => unreachable!("mkFreshExprMVarAt returns a metavariable"),
    }
}

/// `checkMaxShared.throwNotMaxShared e` (private): the error for a term outside the table.
fn throw_not_max_shared<T>(s: &mut SymM<'_>, e: &Expr, msg: &str) -> Res<T> {
    let prefix = if msg.is_empty() {
        String::new()
    } else {
        format!("[{msg}] ")
    };
    let m = crate::m!(
        crate::core::rt::message::of_str(&prefix),
        "term is not in the maximally shared table",
        crate::core::rt::message::indent_expr(e)
    );
    let r = s.inner().inner().ref_();
    let m = s.inner_mut().add_message_context(m)?;
    Err(Exception::error(r, m))
}

/// `e.checkMaxShared msg`: an error at the first subterm (in `Expr.forEach`'s order) that is
/// not its own representative in the table of maximally shared terms.
pub fn expr_check_max_shared(s: &mut SymM<'_>, e: &Expr, msg: &str) -> Res<()> {
    let mut seen = slean_base::hash::table::FxHashSet::default();
    let mut todo = vec![e.clone()];
    while let Some(e) = todo.pop() {
        if !seen.insert(e.obj().addr()) {
            continue;
        }
        let ok = s
            .with_state(|st| crate::sym::sym_store::alpha_contains_exact_obj(st.share().set(), &e));
        if !ok {
            return throw_not_max_shared(s, &e, msg);
        }
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                todo.push(body.clone());
                todo.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                todo.push(body.clone());
                todo.push(value.clone());
                todo.push(r#type.clone());
            }
            ExprView::App { r#fn, arg } => {
                todo.push(arg.clone());
                todo.push(r#fn.clone());
            }
            ExprView::Mdata { expr, .. } => todo.push(expr.clone()),
            ExprView::Proj { r#struct, .. } => todo.push(r#struct.clone()),
            _ => {}
        }
    }
    Ok(())
}

/// `mvarId.checkMaxShared msg`: [`expr_check_max_shared`] on the goal's type.
pub fn mvar_id_check_max_shared(s: &mut SymM<'_>, mvar_id: MVarId, msg: &str) -> Res<()> {
    let decl = crate::meta::meta_basic::exports::mvar_id_get_decl(s.inner_mut(), mvar_id)?;
    expr_check_max_shared(s, decl.r#type(), msg)
}

/// `levelsAlreadyNormalized e` (private): no constant's or sort's level needs normalizing.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Util.0.Lean.Meta.Sym.levelsAlreadyNormalized",
    boxed
)]
pub fn levels_already_normalized(e: &Expr) -> bool {
    // A borrowed walk that records by address only the subterms that may be shared
    // (`is_likely_unshared`: a node with one reference has one parent here, so the walk reaches it
    // once); a clone on the stack would make each node look shared.
    let mut seen = slean_base::hash::table::FxHashSet::default();
    let mut todo: Vec<&Expr> = vec![e];
    while let Some(e) = todo.pop() {
        if !e.obj().is_likely_unshared() && !seen.insert(e.obj().addr()) {
            continue;
        }
        match e.view() {
            ExprView::Const { us, .. } => {
                if us
                    .iter()
                    .any(|u| !crate::data::vocab::level::is_already_normalized_cheap(u))
                {
                    return false;
                }
            }
            ExprView::Sort { u } => {
                if !crate::data::vocab::level::is_already_normalized_cheap(u) {
                    return false;
                }
            }
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                todo.push(body);
                todo.push(binder_type);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                todo.push(body);
                todo.push(value);
                todo.push(r#type);
            }
            ExprView::App { r#fn, arg } => {
                todo.push(arg);
                todo.push(r#fn);
            }
            ExprView::Mdata { expr, .. } => todo.push(expr),
            ExprView::Proj { r#struct, .. } => todo.push(r#struct),
            _ => {}
        }
    }
    true
}

// ----- C entries (the compiled signatures' argument forms)

/// `e.checkMaxShared msg`.
#[lean_obj::lean_export("Lean.Expr.checkMaxShared", boxed)]
pub fn entry_expr_check_max_shared(s: &mut SymM<'_>, e: Expr, msg: LString) -> Res<()> {
    expr_check_max_shared(s, &e, msg.as_str())
}

/// `mvarId.checkMaxShared msg`.
#[lean_obj::lean_export("Lean.MVarId.checkMaxShared", boxed)]
pub fn entry_mvar_id_check_max_shared(s: &mut SymM<'_>, mvar_id: MVarId, msg: LString) -> Res<()> {
    mvar_id_check_max_shared(s, mvar_id, msg.as_str())
}

/// `preprocessLCtx lctx`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Util.0.Lean.Meta.Sym.preprocessLCtx", boxed)]
pub fn entry_preprocess_lctx(s: &mut SymM<'_>, lctx: LocalContext) -> Res<LocalContext> {
    preprocess_lctx(s, &lctx)
}

/// `normalizeLevels e`: the levels of `e`'s constants and sorts normalized (`Core.transform`
/// rewriting each one in place and not visiting inside it).
pub fn normalize_levels(c: &mut lean_types::monad::CoreM<'_>, e: Expr) -> Res<Expr> {
    use crate::meta::transform::Step;
    if levels_already_normalized(&e) {
        return Ok(e);
    }
    let mut pre = |_c: &mut lean_types::monad::CoreM<'_>, e: &Expr| -> Res<Step> {
        Ok(match e.view() {
            ExprView::Sort { u } => Step::Done(
                crate::data::vocab::expr_odb::more_entries::update_sort_bang_impl(
                    e,
                    crate::data::vocab::level::normalize(u),
                ),
            ),
            ExprView::Const { us, .. } => {
                let us: Vec<_> = us
                    .iter()
                    .map(crate::data::vocab::level::normalize)
                    .collect();
                let us = us
                    .into_iter()
                    .rev()
                    .fold(lean_types::List::nil(), |l, u| lean_types::List::cons(u, l));
                Step::Done(
                    crate::data::vocab::expr_odb::more_entries::update_const_bang_impl(
                        e.clone(),
                        us,
                    ),
                )
            }
            _ => Step::Continue(None),
        })
    };
    crate::meta::transform::core_transform(c, &e, &mut pre, &mut crate::meta::transform::core_done)
}

/// `normalizeLevels e`.
#[lean_obj::lean_export("Lean.Meta.Sym.normalizeLevels", boxed)]
pub fn entry_normalize_levels(c: &mut lean_types::monad::CoreM<'_>, e: Expr) -> Res<Expr> {
    normalize_levels(c, e)
}

// ----- v4.37's propositional builders (`mkNotS`, `mkAndS`, `mkOrS`, `mkExistsS`), maximally shared.

fn sym_const(s: &mut SymM<'_>, n: NameLit, us: Vec<lean_types::lean::level::Level>) -> Res<Expr> {
    crate::sym::alpha_share_builder::mk_const_s(
        s,
        crate::data::names::of(n),
        lean_types::List::from_vec(us),
    )
}

/// `mkNotS p`: `¬p`.
pub fn mk_not_s(s: &mut SymM<'_>, p: Expr) -> Res<Expr> {
    let c = sym_const(s, name!("Not"), vec![])?;
    crate::sym::alpha_share_builder::mk_app_s(s, c, p)
}

/// `mkAndS p q`: `p ∧ q`.
pub fn mk_and_s(s: &mut SymM<'_>, p: Expr, q: Expr) -> Res<Expr> {
    let c = sym_const(s, name!("And"), vec![])?;
    crate::sym::alpha_share_builder::mk_apps_s(s, c, &[p, q])
}

/// `mkOrS p q`: `p ∨ q`.
pub fn mk_or_s(s: &mut SymM<'_>, p: Expr, q: Expr) -> Res<Expr> {
    let c = sym_const(s, name!("Or"), vec![])?;
    crate::sym::alpha_share_builder::mk_apps_s(s, c, &[p, q])
}

/// `mkExistsS u α p`: `∃ x : α, p x`.
pub fn mk_exists_s(
    s: &mut SymM<'_>,
    u: lean_types::lean::level::Level,
    alpha: Expr,
    p: Expr,
) -> Res<Expr> {
    let c = sym_const(s, name!("Exists"), vec![u])?;
    crate::sym::alpha_share_builder::mk_apps_s(s, c, &[alpha, p])
}

/// `mkNotS p`.
#[lean_obj::lean_export("Lean.Meta.Sym.mkNotS", boxed)]
pub fn entry_mk_not_s(s: &mut SymM<'_>, p: Expr) -> Res<Expr> {
    mk_not_s(s, p)
}

/// `mkAndS p q`.
#[lean_obj::lean_export("Lean.Meta.Sym.mkAndS", boxed)]
pub fn entry_mk_and_s(s: &mut SymM<'_>, p: Expr, q: Expr) -> Res<Expr> {
    mk_and_s(s, p, q)
}

/// `mkOrS p q`.
#[lean_obj::lean_export("Lean.Meta.Sym.mkOrS", boxed)]
pub fn entry_mk_or_s(s: &mut SymM<'_>, p: Expr, q: Expr) -> Res<Expr> {
    mk_or_s(s, p, q)
}

/// `mkExistsS u α p`.
#[lean_obj::lean_export("Lean.Meta.Sym.mkExistsS", boxed)]
pub fn entry_mk_exists_s(
    s: &mut SymM<'_>,
    u: lean_types::lean::level::Level,
    alpha: Expr,
    p: Expr,
) -> Res<Expr> {
    mk_exists_s(s, u, alpha, p)
}
