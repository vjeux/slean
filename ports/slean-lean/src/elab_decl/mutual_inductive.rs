//! Port of Lean v4.37.0's `src/Lean/Elab/MutualInductive.lean` (Copyright Lean FRO, LLC, Apache
//! 2.0): the framework that elaborates (mutually recursive) inductive types: headers, their local
//! declarations, index promotion, universe inference, and the declaration's finalization.
//! The monad-generic helpers (`isInductiveCommand`, `checkValidInductiveModifier`,
//! `checkValidCtorModifier`, `withCtorRef`, `InductiveView.withTypeRef`, `withViewTypeRef`,
//! `isMutualInductive`) are ported on their callers' `Monad m` dictionaries
//! (`crate::data::monad::Dict`), checked against the compiled originals by
//! `cargo xtask elab-decl-selftest`; Rust callers use versions in their own monad
//! (`elabParamInfoUpdates` is `elab_param_info_updates` in `TermElabM`). Stay compiled:
//! `throwLevelNameMismatch`, the `@[builtin_inductive_elab]` attribute and the options.
//! `collectUsed` (`StateRefT`) and `accLevelAtCtor` stay switched off until the generated glue
//! passes their state.

use crate::core::rt::CoreOps;
use crate::elab_decl::term::{self, with_meta_ctx};
use crate::elab_decl::util::*;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::declaration::{ConstructorApi, InductiveType, InductiveTypeApi};
use lean_types::lean::elab::decl_modifiers::{Modifiers, ModifiersApi};
use lean_types::lean::elab::mutual_inductive::{
    InductiveElabDescrApi, InductiveElabStep1, InductiveView, InductiveViewApi,
    PreElabHeaderResult, PreElabHeaderResultApi,
};
use lean_types::lean::exception::{Exception, ExceptionApi, ExceptionView};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::basic::ContextApi as _;
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{List as LList, ListApi, Option as LOption, Prod, ProdApi};

static_names! {
    ELAB_INDUCTIVE = "Elab.inductive";
    A_NAME = "a";
}

/// `rs[0]!`: the first header (Lean's out-of-bounds panic and default on an empty array).
fn first_header(rs: &LArray<PreElabHeaderResult>) -> PreElabHeaderResult {
    get_bang(rs, 0, || {
        crate::lean_globals::lean::elab::mutual_inductive::INST_INHABITED_PRE_ELAB_HEADER_RESULT_DEFAULT
            .get()
            .clone()
    })
}

fn modifiers_of(view: &InductiveView) -> &Modifiers {
    view.modifiers()
}

use crate::elab_decl::term::with_ref;
use lean_obj::monad::MonadHandle as _;

/// `throwErrorAt ref msg` in `TermElabM`.
fn throw_error_at_t<T>(m: &mut TermM<'_>, r: &Syntax, msg: MessageData) -> R<T> {
    with_ref(m, r, |m| throw_error(m, msg))
}

use lean_types::lean::message::MessageData;

fn note(msg: MessageData) -> MessageData {
    crate::data::vocab::message::message_note(msg)
}

/// `mkInductiveView modifiers stx`: the first `@[inductive_elab]` handler of the syntax kind.
#[lean_obj::lean_export("Lean.Elab.Command.mkInductiveView", boxed)]
pub fn mk_inductive_view(
    m: &mut TermM<'_>,
    modifiers: Modifiers,
    stx: Syntax,
) -> R<InductiveElabStep1> {
    let env = m.inner().inner().env();
    let k = kind(&stx);
    let handlers = lean_obj::retype::<
        _,
        lean_types::List<lean_types::lean::elab::mutual_inductive::InductiveElabDescr>,
    >(crate::env::keyed_decls_attribute::get_values(
        lean_obj::retype_ref(
            crate::lean_globals::lean::elab::mutual_inductive::INDUCTIVE_ELAB_ATTR.get(),
        ),
        env.clone(),
        &k,
    ));
    let Some(handler) = handlers.iter().next().cloned() else {
        let msg = cat(
            cat(
                text(
                    "Failed to elaborate inductive type declaration: There is no `@[inductive_elab]` handler for `",
                ),
                crate::data::vocab::message_format::of_const_name_port(k, false),
            ),
            text("` syntax"),
        );
        return throw_error_at_t(m, &stx, msg);
    };
    let r = Closure::from_obj(handler.mk_inductive_view().clone())
        .call(m, vec![modifiers.into_obj(), stx.into_obj()])
        .map_err(Exception::from_obj)?;
    Ok(InductiveElabStep1::from_obj(r))
}

/// `checkUnsafe rs`: the types of a block are all unsafe or all safe.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.checkUnsafe",
    boxed
)]
pub fn check_unsafe(m: &mut TermM<'_>, rs: &LArray<PreElabHeaderResult>) -> R<()> {
    let r0 = first_header(rs);
    let is_unsafe = modifiers_of(r0.view_()).is_unsafe();
    let unsafe_str = |b: bool| if b { "unsafe" } else { "safe" };
    for r in rs.iter() {
        if modifiers_of(r.view_()).is_unsafe() != is_unsafe {
            let msg = cat(
                crate::m!(
                    "Invalid mutually inductive types: `",
                    r.view_().decl_name().clone(),
                    "` is ",
                    text(unsafe_str(!is_unsafe)),
                    ", but `",
                    r0.view_().decl_name().clone(),
                    "` is ",
                    text(unsafe_str(is_unsafe))
                ),
                note(crate::m!(
                    "Safe and unsafe inductive declarations cannot both occur in the same `mutual` block"
                )),
            );
            return throw_error_at_t(m, r.view_().r#ref(), msg);
        }
    }
    Ok(())
}

/// `checkClass rs`: no mutually inductive classes.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.checkClass",
    boxed
)]
pub fn check_class(m: &mut TermM<'_>, rs: &LArray<PreElabHeaderResult>) -> R<()> {
    if rs.len() > 1 {
        for r in rs.iter() {
            if r.view_().is_class() {
                return throw_error_at_t(
                    m,
                    r.view_().r#ref(),
                    text(
                        "Invalid mutually inductive type: Mutually inductive classes are not supported",
                    ),
                );
            }
        }
    }
    Ok(())
}

/// `checkNumParams rs`: the types of a block have as many parameters.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.checkNumParams",
    boxed
)]
pub fn check_num_params(m: &mut TermM<'_>, rs: &LArray<PreElabHeaderResult>) -> R<Nat> {
    let r0 = first_header(rs);
    let num_params = r0.num_params().clone();
    for r in rs.iter() {
        if r.num_params() != &num_params {
            let msg = cat(
                crate::m!(
                    "Invalid mutually inductive types: `",
                    r.view_().short_decl_name().clone(),
                    "` has ",
                    nat_usize(r.num_params()),
                    " parameter(s), but the preceding type `",
                    r0.view_().short_decl_name().clone(),
                    "` has ",
                    nat_usize(&num_params)
                ),
                note(crate::m!(
                    "All inductive types declared in the same `mutual` block must have the same parameters"
                )),
            );
            return throw_error_at_t(m, r.view_().r#ref(), msg);
        }
    }
    Ok(num_params)
}

/// `withExplicitToImplicit xs k`: `k` with the explicit variables among `xs` made implicit.
#[lean_obj::lean_export("Lean.Elab.Command.withExplicitToImplicit", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn with_explicit_to_implicit(m: &mut TermM<'_>, xs: &LArray<Expr>, k: Obj) -> R<Obj> {
    with_explicit_to_implicit_core(m, xs, |m| {
        Closure::from_obj(k)
            .call(m, Vec::new())
            .map_err(Exception::from_obj)
    })
}

pub(crate) fn with_explicit_to_implicit_core<T>(
    m: &mut TermM<'_>,
    xs: &LArray<Expr>,
    k: impl FnOnce(&mut TermM<'_>) -> R<T>,
) -> R<T> {
    let mut to_implicit = Vec::new();
    for x in xs.iter() {
        let decl = term::get_fvar_local_decl(m.inner_mut(), x)?;
        if (crate::data::vocab::local_context::binder_info(&decl) as u8)
            == lean_types::lean::expr::BinderInfo::Default as u8
        {
            to_implicit.push(crate::data::vocab::expr::fvar_id_bang(x));
        }
    }
    // `withNewBinderInfos`: the binder infos set in the local context.
    let ctx = m.inner().ctx().clone();
    let mut lctx = ctx.lctx().clone();
    for fvar_id in to_implicit {
        lctx = crate::data::vocab::local_context::lctx_set_binder_info(
            lctx,
            fvar_id,
            lean_types::lean::expr::BinderInfo::Implicit,
        );
    }
    let ctx = lean_types::lean::meta::basic::ContextApi::with_lctx(ctx, lctx);
    with_meta_ctx(m, &ctx, k)
}

/// `checkParamsAndResultType type firstType numParams`: the headers of a block agree on their
/// parameters and resulting universe.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.checkParamsAndResultType",
    boxed
)]
pub fn check_params_and_result_type(
    m: &mut TermM<'_>,
    ty: Expr,
    first_type: Expr,
    num_params: &Nat,
) -> R<()> {
    let r = (|| -> R<()> {
        let mm = m.inner_mut();
        let (ctx, _, ty, first_type) =
            term::forall_telescope_compatible_ctx(mm, ty, first_type, nat_usize(num_params))?;
        mm.with_ctx(&ctx, |mm| -> R<()> {
            let (ctx, _, ty) = term::forall_telescope_reducing_ctx(mm, ty, false, false)?;
            mm.with_ctx(&ctx, |mm| -> R<()> {
                let (ctx, _, first_type) =
                    term::forall_telescope_reducing_ctx(mm, first_type, false, false)?;
                mm.with_ctx(&ctx, |mm| -> R<()> {
                    let ty = crate::meta::meta_basic::exports::whnf_d(mm, ty)?;
                    match ty.view() {
                        ExprView::Sort { .. } => {
                            if !crate::meta::meta_basic::exports::is_expr_def_eq(
                                mm,
                                first_type.clone(),
                                ty.clone(),
                            )? {
                                let msg = cat(
                                    cat(
                                        cat(
                                            cat(
                                                text("The resulting type of this declaration"),
                                                crate::data::vocab::message_format::indent_expr_port(ty),
                                            ),
                                            text("\ndiffers from a preceding one"),
                                        ),
                                        crate::data::vocab::message_format::indent_expr_port(first_type),
                                    ),
                                    note(crate::data::vocab::message_format::string_to_message_data_port(
                                        LString::new(
                                            "All inductive types declared in the same `mutual` block must belong to the same type universe",
                                        ),
                                    )),
                                );
                                return throw_error(mm, msg);
                            }
                            Ok(())
                        }
                        _ => {
                            let msg = cat(
                                cat(
                                    text("The specified resulting type"),
                                    crate::data::vocab::message_inline::inline_expr(ty, nat(30)),
                                ),
                                text("is not a type"),
                            );
                            throw_error(mm, msg)
                        }
                    }
                })
            })
        })
    })();
    match r {
        Ok(()) => Ok(()),
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                return Err(ex);
            }
            match ex.view() {
                ExceptionView::Error { r#ref, msg } => Err(Exception::error(
                    r#ref.clone(),
                    cat(text("Invalid mutually inductive types: "), msg.clone()),
                )),
                _ => Err(ex),
            }
        }
    }
}

/// `checkHeaders rs numParams i firstType?`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.checkHeaders",
    boxed
)]
pub fn check_headers(
    m: &mut TermM<'_>,
    rs: &LArray<PreElabHeaderResult>,
    num_params: &Nat,
    i: Nat,
    first_type_q: LOption<Expr>,
) -> R<()> {
    let idx = nat_usize(&i);
    if let Some(r) = rs.get(idx).cloned() {
        let ty = check_header(m, r, num_params, first_type_q)?;
        check_headers(m, rs, num_params, nat(idx + 1), LOption::some(ty))
    } else {
        Ok(())
    }
}

/// `checkHeaders.checkHeader r numParams firstType?`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.checkHeaders.checkHeader",
    boxed
)]
pub fn check_header(
    m: &mut TermM<'_>,
    r: PreElabHeaderResult,
    num_params: &Nat,
    first_type_q: LOption<Expr>,
) -> R<Expr> {
    let ty = r.r#type().clone();
    match first_type_q.get().cloned() {
        None => Ok(ty),
        Some(first_type) => {
            let rf = r.view_().r#ref().clone();
            let ft = first_type.clone();
            with_ref(m, &rf, |m| {
                check_params_and_result_type(m, ty, ft, num_params)
            })?;
            Ok(first_type)
        }
    }
}

/// `elabHeaders views`: the headers elaborated and checked for compatibility.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.elabHeaders",
    boxed
)]
pub fn elab_headers(
    m: &mut TermM<'_>,
    views: LArray<InductiveView>,
) -> R<LArray<PreElabHeaderResult>> {
    let rs = crate::elab_decl::mutual_inductive::elab_headers_aux(m, views, nat(0), LArray::new())?;
    if rs.len() > 1 {
        check_unsafe(m, &rs)?;
        check_class(m, &rs)?;
        let num_params = check_num_params(m, &rs)?;
        check_headers(m, &rs, &num_params, nat(0), LOption::none())?;
    }
    Ok(rs)
}

/// `withInductiveLocalDecls rs x`: `x params indFVars` with an auxiliary declaration per type of
/// the block, over the parameters of the first.
#[lean_obj::lean_export("_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.withInductiveLocalDecls", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn with_inductive_local_decls(
    m: &mut TermM<'_>,
    rs: LArray<PreElabHeaderResult>,
    x: Obj,
) -> R<Obj> {
    let r0 = first_header(&rs);
    let (ctx, params, _) = term::forall_bounded_telescope_ctx(
        m.inner_mut(),
        r0.r#type().clone(),
        Some(nat_usize(r0.num_params())),
        false,
        false,
    )?;
    let rf = r0.view_().r#ref().clone();
    with_meta_ctx(m, &ctx, |m| {
        with_ref(m, &rf, |m| {
            with_inductive_local_decls_loop(m, rs, x, params, nat(0), LArray::new())
        })
    })
}

/// `withInductiveLocalDecls.loop i indFVars`.
#[lean_obj::lean_export("_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.withInductiveLocalDecls.loop", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn with_inductive_local_decls_loop(
    m: &mut TermM<'_>,
    rs: LArray<PreElabHeaderResult>,
    x: Obj,
    params: LArray<Expr>,
    i: Nat,
    ind_f_vars: LArray<Expr>,
) -> R<Obj> {
    use lean_types::lean::elab::info_tree::types::{
        FVarAliasInfo, FVarAliasInfoApi, Info, InfoApi,
    };
    let idx = nat_usize(&i);
    let Some(r) = rs.get(idx).cloned() else {
        return Closure::from_obj(x)
            .call(m, vec![params.into_obj(), ind_f_vars.into_obj()])
            .map_err(Exception::from_obj);
    };
    for (param, orig_param) in params.iter().zip(r.orig_params().iter()) {
        if let ExprView::Fvar { fvar_id: orig_fvar } = orig_param.view() {
            let id = crate::data::vocab::expr::fvar_id_bang(param);
            let user_name =
                crate::meta::meta_basic::exports::fvar_id_get_user_name(m.inner_mut(), id.clone())?;
            let info =
                Info::of_f_var_alias_info(FVarAliasInfo::mk(user_name, id, orig_fvar.clone()));
            crate::elab::info_tree::main::push_info_leaf(m, info);
        }
    }
    let (ctx, ind_f_var) = term::aux_decl_ctx(
        m.inner_mut(),
        r.view_().short_decl_name().clone(),
        r.r#type().clone(),
        r.view_().decl_name().clone(),
    )?;
    with_meta_ctx(m, &ctx, |m| {
        with_inductive_local_decls_loop(m, rs, x, params, nat(idx + 1), ind_f_vars.push(ind_f_var))
    })
}

/// `throwLevelNameMismatch curNames prevNames curDeclName prevDeclName` at `TermElabM` (the
/// monad-generic helper's instance, for this module's callers).
fn throw_level_name_mismatch<T>(
    m: &mut TermM<'_>,
    cur_names: &LList<Name>,
    prev_names: &LList<Name>,
    cur_decl_name: &Name,
    prev_decl_name: &Name,
) -> R<T> {
    let list_names = |names: &LList<Name>| {
        let ms: Vec<MessageData> = names
            .iter()
            .map(|n| crate::m!("`", n.clone(), "`"))
            .collect();
        crate::data::vocab::message::message_join_sep(LList::from_vec(ms), text(", "))
    };
    let msg = cat(
        cat(
            cat(
                cat(
                    crate::m!(
                        "Universe parameter mismatch in mutually inductive types: `",
                        cur_decl_name.clone(),
                        "` has universe parameters"
                    ),
                    crate::data::vocab::message::indent_d(list_names(cur_names)),
                ),
                crate::m!(
                    "\nbut the preceding declaration `",
                    prev_decl_name.clone(),
                    "` has"
                ),
            ),
            crate::data::vocab::message::indent_d(list_names(prev_names)),
        ),
        note(crate::m!(
            "All inductive declarations in the same `mutual` block must have the same universe level parameters"
        )),
    );
    throw_error(m, msg)
}

fn names_eq(a: &LList<Name>, b: &LList<Name>) -> bool {
    let (va, vb): (Vec<&Name>, Vec<&Name>) = (a.iter().collect(), b.iter().collect());
    va.len() == vb.len() && va.iter().zip(vb.iter()).all(|(x, y)| name_eq(x, y))
}

/// `InductiveElabStep1.checkLevelNames views`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.InductiveElabStep1.checkLevelNames",
    boxed
)]
pub fn inductive_elab_step1_check_level_names(
    m: &mut TermM<'_>,
    views: &LArray<InductiveView>,
) -> R<()> {
    if views.len() > 1 {
        let v0 = views.get(0).expect("checked size").clone();
        let level_names = v0.level_names().clone();
        for view in views.iter() {
            if !names_eq(view.level_names(), &level_names) {
                let rf = view.r#ref().clone();
                let view = view.clone();
                return with_ref(m, &rf, |m| {
                    throw_level_name_mismatch(
                        m,
                        view.level_names(),
                        &level_names,
                        view.short_decl_name(),
                        v0.short_decl_name(),
                    )
                });
            }
        }
    }
    Ok(())
}

/// `ElabHeaderResult.checkLevelNames rs`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.ElabHeaderResult.checkLevelNames",
    boxed
)]
pub fn elab_header_result_check_level_names(
    m: &mut TermM<'_>,
    rs: &LArray<PreElabHeaderResult>,
) -> R<()> {
    if rs.len() > 1 {
        let r0 = rs.get(0).expect("checked size").clone();
        let level_names = r0.level_names().clone();
        for r in rs.iter() {
            if !names_eq(r.level_names(), &level_names) {
                return throw_level_name_mismatch(
                    m,
                    r.level_names(),
                    &level_names,
                    r.view_().decl_name(),
                    r0.view_().short_decl_name(),
                );
            }
        }
    }
    Ok(())
}

/// `getResultingUniverse indTypes`: the resulting universe level of the first type.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.getResultingUniverse",
    boxed
)]
pub fn get_resulting_universe(m: &mut TermM<'_>, ind_types: LList<InductiveType>) -> R<Level> {
    let Some(ind_type) = ind_types.iter().next().cloned() else {
        return throw_error(m, text("Unexpected empty inductive declaration"));
    };
    let mm = m.inner_mut();
    let (ctx, _, r) =
        term::forall_telescope_reducing_ctx(mm, ind_type.r#type().clone(), false, false)?;
    mm.with_ctx(&ctx, |mm| {
        let r = crate::meta::meta_basic::exports::whnf_d(mm, r)?;
        match r.view() {
            ExprView::Sort { u } => Ok(u.clone()),
            _ => {
                let msg = cat(
                    text("Unexpected inductive type resulting type"),
                    crate::data::vocab::message_format::indent_expr_port(r),
                );
                throw_error(mm, msg)
            }
        }
    })
}

/// `instantiateMVarsAtInductive indType`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.instantiateMVarsAtInductive",
    boxed
)]
pub fn instantiate_m_vars_at_inductive(
    m: &mut TermM<'_>,
    ind_type: InductiveType,
) -> R<InductiveType> {
    let ty = term::instantiate_mvars(m.inner_mut(), ind_type.r#type().clone());
    let mut ctors = Vec::new();
    for ctor in ind_type.ctors().iter() {
        let t = term::instantiate_mvars(m.inner_mut(), ctor.r#type().clone());
        ctors.push(ctor.clone().with_type(t));
    }
    Ok(ind_type.with_type(ty).with_ctors(LList::from_vec(ctors)))
}

// ------------------------------------------------------------------------- index promotion

/// `getArity indType`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.getArity",
    boxed
)]
pub fn get_arity(m: &mut MetaM<'_>, ind_type: InductiveType) -> R<Nat> {
    let (_, xs, _) =
        term::forall_telescope_reducing_ctx(m, ind_type.r#type().clone(), false, false)?;
    Ok(nat(xs.len()))
}

/// `resetMaskAt mask i`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.resetMaskAt",
    boxed
)]
pub fn reset_mask_at(
    mask: LArray<lean_types::Boxed<bool>>,
    i: &Nat,
) -> LArray<lean_types::Boxed<bool>> {
    use lean_types::BoxedApi;
    let idx = nat_usize(i);
    if idx < mask.len() {
        mask.set(idx, lean_types::Boxed::new(false))
    } else {
        mask
    }
}

/// `isDomainDefEq arrowType type`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.isDomainDefEq",
    boxed
)]
pub fn is_domain_def_eq(m: &mut MetaM<'_>, arrow_type: &Expr, ty: Expr) -> R<bool> {
    match arrow_type.view() {
        ExprView::ForallE { binder_type, .. } => {
            crate::meta::meta_basic::exports::is_expr_def_eq(m, binder_type.clone(), ty)
        }
        _ => Ok(false),
    }
}

/// `fixedIndicesToParams numParams indTypes indFVars`: how many parameters the block has once its
/// fixed indices are promoted.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.fixedIndicesToParams",
    boxed
)]
pub fn fixed_indices_to_params(
    m: &mut MetaM<'_>,
    num_params: Nat,
    ind_types: LList<InductiveType>,
    ind_f_vars: LArray<Expr>,
) -> R<Nat> {
    use lean_types::BoxedApi;
    use lean_types::lean::data::options::OptionApi;
    let opt = crate::lean_globals::lean::elab::mutual_inductive::AUTO_PROMOTE_INDICES.get();
    if !crate::core::rt::options::get_bool(m.inner().options(), opt.name(), opt.def_value().get()) {
        return Ok(num_params);
    }
    let mut masks: Vec<LArray<lean_types::Boxed<bool>>> = Vec::new();
    for ind_type in ind_types.iter() {
        masks.push(
            crate::elab_decl::mutual_inductive::compute_fixed_index_bit_mask(
                m,
                num_params.clone(),
                ind_type.clone(),
                ind_f_vars.clone(),
            )?,
        );
    }
    let ms2 = masks.clone();
    trace(m, ELAB_INDUCTIVE.get(), move || {
        let inner: Vec<MessageData> = ms2
            .iter()
            .map(|mask| {
                let bs: Vec<MessageData> = mask
                    .iter()
                    .map(|b| text(if b.get() { "true" } else { "false" }))
                    .collect();
                crate::data::vocab::message::message_of_list(LList::from_vec(bs))
            })
            .collect();
        cat(
            text("masks: "),
            crate::data::vocab::message::message_of_list(LList::from_vec(inner)),
        )
    })?;
    if masks.iter().all(|mask| !mask.iter().any(|b| b.get())) {
        return Ok(num_params);
    }
    let mask = masks.first().cloned().unwrap_or_else(LArray::new);
    let ind_types_v: Vec<InductiveType> = ind_types.iter().cloned().collect();
    let head = get_list_head(&ind_types_v);
    let (ctx, params, ty) = term::forall_bounded_telescope_ctx(
        m,
        head.r#type().clone(),
        Some(nat_usize(&num_params)),
        false,
        false,
    )?;
    m.with_ctx(&ctx, |m| {
        let mut types_to_check: Vec<Expr> = Vec::new();
        for ind_type in ind_types_v.iter().skip(1) {
            let t = crate::meta::basic_misc::exports::instantiate_forall(
                m,
                ind_type.r#type().clone(),
                &params,
            )?;
            types_to_check.push(crate::meta::meta_basic::exports::whnf_d(m, t)?);
        }
        for ind_type in ind_types_v.iter() {
            for ctor in ind_type.ctors().iter() {
                let t = crate::meta::basic_misc::exports::instantiate_forall(
                    m,
                    ctor.r#type().clone(),
                    &params,
                )?;
                types_to_check.push(crate::meta::meta_basic::exports::whnf_d(m, t)?);
            }
        }
        fixed_indices_to_params_go(
            m,
            &masks,
            &mask,
            nat_usize(&num_params),
            ty,
            LList::from_vec(types_to_check),
        )
    })
}

/// `indTypes.head!` (Lean's panic and default on an empty list).
fn get_list_head(xs: &[InductiveType]) -> InductiveType {
    match xs.first() {
        Some(x) => x.clone(),
        None => panic_with(
            LString::new("List.head!: empty list"),
            crate::lean_globals::lean::declaration::INST_INHABITED_INDUCTIVE_TYPE_DEFAULT
                .get()
                .clone(),
        ),
    }
}

/// `fixedIndicesToParams.go i type typesToCheck`.
fn fixed_indices_to_params_go(
    m: &mut MetaM<'_>,
    masks: &[LArray<lean_types::Boxed<bool>>],
    mask: &LArray<lean_types::Boxed<bool>>,
    i: usize,
    ty: Expr,
    types_to_check: LList<Expr>,
) -> R<Nat> {
    use lean_types::BoxedApi;
    if i >= mask.len() {
        return Ok(nat(i));
    }
    if !masks
        .iter()
        .all(|mask| i < mask.len() && mask.get(i).map(|b| b.get()).unwrap_or(false))
    {
        return Ok(nat(i));
    }
    let ExprView::ForallE {
        binder_type, body, ..
    } = ty.view()
    else {
        return Ok(nat(i));
    };
    let (param_type, body) = (binder_type.clone(), body.clone());
    for t in types_to_check.iter() {
        if !is_domain_def_eq(m, t, param_type.clone())? {
            let (t2, pt2) = (ty.clone(), param_type.clone());
            trace(m, ELAB_INDUCTIVE.get(), move || {
                crate::m!("domain not def eq: ", i, ", ", t2, " =?= ", pt2)
            })?;
            return Ok(nat(i));
        }
    }
    let (ctx, param_new) = term::local_decl_ctx(
        m,
        A_NAME.get().clone(),
        lean_types::lean::expr::BinderInfo::Default as u8,
        param_type,
        lean_types::lean::local_context::LocalDeclKind::Default as u8,
    )?;
    m.with_ctx(&ctx, |m| {
        let mut next = Vec::new();
        for t in types_to_check.iter() {
            let b = match t.view() {
                ExprView::ForallE { body, .. } => body.clone(),
                _ => crate::data::vocab::expr::binding_body_bang(t),
            };
            next.push(crate::meta::meta_basic::exports::whnf_d(
                m,
                slean_leanobj::instantiate::instantiate1(&b, &param_new),
            )?);
        }
        let ty = slean_leanobj::instantiate::instantiate1(&body, &param_new);
        fixed_indices_to_params_go(m, masks, mask, i + 1, ty, LList::from_vec(next))
    })
}

// ------------------------------------------------------------------------- level inference

use lean_types::lean::elab::mutual_inductive::{
    AccLevelState, AccLevelStateApi, ResultingUniverseResult, ResultingUniverseResultApi,
};
use lean_types::lean::level::{LevelMVarId, LevelView};
use lean_types::lean_std::data::hash_map::basic::HashMap as LHashMap;

fn mk_sort(u: Level) -> Expr {
    crate::data::vocab::expr::mk_sort(u)
}

fn level_is_mvar(u: &Level) -> bool {
    matches!(u.view(), LevelView::Mvar { .. })
}

fn level_beq(a: &Level, b: &Level) -> bool {
    <lean_types::lean::level::kinds::Level as lean_obj::HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

/// `throwCannotInferResultingUniverse u reason`.
#[lean_obj::lean_export("_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.throwCannotInferResultingUniverse", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn throw_cannot_infer_resulting_universe(
    m: &mut TermM<'_>,
    u: Level,
    reason: MessageData,
) -> R<Obj> {
    let msg = cat(
        crate::m!(
            "Cannot infer resulting universe level of inductive datatype: ",
            reason,
            crate::data::vocab::message_format::indent_expr_port(mk_sort(u))
        ),
        crate::data::vocab::message::message_hint_prime(text(
            "Provide the uninferred universe explicitly",
        )),
    );
    throw_error(m, msg)
}

/// `processResultingUniverseForInference u`: the resulting universe simplified to the `?r + k`
/// form inference solves for (an error when it has several metavariables or another form).
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.processResultingUniverseForInference",
    boxed
)]
pub fn process_resulting_universe_for_inference(m: &mut TermM<'_>, u: Level) -> R<Level> {
    use slean_rt::containers::TreeSetExt;
    if !crate::data::vocab::level::has_mvar(&u) {
        return Ok(u);
    }
    let mvars = crate::data::vocab::level::collect_mvars(
        u.clone(),
        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
    );
    if mvars.size() != 1 {
        throw_cannot_infer_resulting_universe(
            m,
            u,
            text("The resulting universe contains more than one metavariable"),
        )?;
        unreachable!("throwCannotInferResultingUniverse throws");
    }
    let u2 = crate::elab_decl::mutual_inductive::simplify_resulting_universe(
        crate::data::vocab::level::normalize(&u),
        true,
    );
    if level_is_mvar(&crate::data::vocab::level::get_level_offset(&u2)) {
        let (a, b) = (u.clone(), u2.clone());
        trace(m, ELAB_INDUCTIVE.get(), move || {
            crate::m!("resulting universe: ", a, ", simplified universe: ", b)
        })?;
        Ok(u2)
    } else {
        throw_cannot_infer_resulting_universe(
            m,
            u,
            text(
                "The resulting universe contains a level metavariable but is not in a form suitable for inference",
            ),
        )?;
        unreachable!("throwCannotInferResultingUniverse throws");
    }
}

/// `AccLevelState.push acc u offset`: records `u ≤ ?r + offset`, keeping the least offset.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.AccLevelState.push"
)]
pub fn acc_level_state_push(acc: AccLevelState, u: Level, offset: lean_obj::Int) -> AccLevelState {
    use slean_rt::containers::hash_map::HashMapExt;
    let levels = LHashMap::<Level, lean_obj::Int>::from_obj(acc.levels().clone());
    let prev = levels.get(&u).cloned().unwrap_or_else(|| offset.clone());
    let offset = int_min(&prev, &offset);
    AccLevelState::mk(levels.insert(u, offset).into_obj())
}

/// An `Int` of a level offset as an `i64` (offsets are small; larger ones saturate).
fn int_i64(a: &lean_obj::Int) -> i64 {
    a.to_i64()
        .unwrap_or(if a.parts().map(|p| p.0).unwrap_or(false) {
            i64::MIN
        } else {
            i64::MAX
        })
}

fn int_min(a: &lean_obj::Int, b: &lean_obj::Int) -> lean_obj::Int {
    if int_i64(a) <= int_i64(b) {
        a.clone()
    } else {
        b.clone()
    }
}

fn int_sub(a: &lean_obj::Int, b: &lean_obj::Int) -> lean_obj::Int {
    lean_obj::Int::from_i64(int_i64(a).saturating_sub(int_i64(b)))
}

/// `isPropCandidate numParams indTypes indFVars`: whether the block is obviously meant to be an
/// inductive predicate (one constructor at most, whose fields are all proofs, some of them).
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.isPropCandidate",
    boxed
)]
pub fn is_prop_candidate(
    m: &mut MetaM<'_>,
    num_params: Nat,
    ind_types: LList<InductiveType>,
    ind_f_vars: LArray<Expr>,
) -> R<bool> {
    let max_ctors = ind_types
        .iter()
        .map(|t| t.ctors().iter().count())
        .fold(0usize, usize::max);
    if max_ctors != 1 {
        return Ok(false);
    }
    let np = nat_usize(&num_params);
    let mut has_ctor_field = false;
    for ind_type in ind_types.iter() {
        for ctor in ind_type.ctors().iter() {
            let (ctx, ctor_params, _) =
                term::forall_telescope_reducing_ctx(m, ctor.r#type().clone(), false, false)?;
            let fields = m.with_ctx(&ctx, |m| -> R<Vec<bool>> {
                let mut out = Vec::new();
                for field in ctor_params.iter().skip(np) {
                    let field_ty =
                        crate::meta::infer_type::exports::infer_type_imp(m, field.clone())?;
                    let field_ty = term::instantiate_mvars(m, field_ty);
                    let ok = if crate::meta::infer_type::exports::is_proof(m, field.clone())? {
                        let fvars = ind_f_vars.clone();
                        let (p, _scope_p) = crate::elab::scoped::scoped_fn(1, move |args| {
                            let id = lean_types::lean::expr::FVarId::from_obj(
                                args.into_iter().next().expect("a free variable"),
                            );
                            let x = crate::data::vocab::expr::mk_fvar(id);
                            let found = fvars
                                .iter()
                                .any(|f| slean_leanobj::expr_eq::expr_eqv(f, &x));
                            Obj::boxed(found as usize)
                        });
                        !crate::data::vocab::expr2::has_any_fvar(field_ty, p.into_obj())
                    } else {
                        false
                    };
                    out.push(ok);
                }
                Ok(out)
            })?;
            if !fields.iter().all(|b| *b) {
                return Ok(false);
            }
            has_ctor_field = has_ctor_field || !fields.is_empty();
        }
    }
    Ok(has_ctor_field)
}

/// `ResultingUniverseResult.assign res`: the recorded assignment, its level normalized.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.ResultingUniverseResult.assign",
    boxed
)]
pub fn resulting_universe_result_assign(m: &mut MetaM<'_>, res: ResultingUniverseResult) -> R<()> {
    if let Some(p) = res.assign_q().get() {
        let (mvar_id, level) = (p.fst().clone(), p.snd().clone());
        let l = term::instantiate_level_mvars(m, level);
        term::assign_level_mvar(m, mvar_id, crate::data::vocab::level::normalize(&l));
    }
    Ok(())
}

/// `withViewTypeRef views k` at `TermElabM` (the monad-generic helper's instance).
fn with_view_type_ref<T>(
    m: &mut TermM<'_>,
    views: &LArray<InductiveView>,
    k: impl FnOnce(&mut TermM<'_>) -> R<T>,
) -> R<T> {
    for view in views.iter() {
        if let Some(ty) = view.type_q().get() {
            let ty = ty.clone();
            return with_ref(m, &ty, k);
        }
    }
    let v0 = get_bang(views, 0, || {
        crate::lean_globals::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_VIEW_DEFAULT
            .get()
            .clone()
    });
    with_ref(m, v0.r#ref(), k)
}

fn int_of(n: i64) -> lean_obj::Int {
    lean_obj::Int::from_i64(n)
}

/// `inferResultingUniverse views numParams indTypes indFVars typeLMVarIds`: the least resulting
/// universe the constructors' fields allow, when the user left it to inference.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.inferResultingUniverse",
    boxed
)]
pub fn infer_resulting_universe(
    m: &mut TermM<'_>,
    views: &LArray<InductiveView>,
    num_params: Nat,
    ind_types: LList<InductiveType>,
    ind_f_vars: LArray<Expr>,
    type_lm_var_ids: LArray<LevelMVarId>,
) -> R<ResultingUniverseResult> {
    use slean_rt::containers::hash_map::HashMapExt;
    let u = get_resulting_universe(m, ind_types.clone())?;
    let u = term::instantiate_level_mvars(m.inner_mut(), u);
    if let LevelView::Mvar { a0: mvar_id } = crate::data::vocab::level::normalize(&u).view() {
        let mvar_id = mvar_id.clone();
        if is_prop_candidate(
            m.inner_mut(),
            num_params.clone(),
            ind_types.clone(),
            ind_f_vars.clone(),
        )? {
            term::assign_level_mvar(m.inner_mut(), mvar_id, Level::zero());
            return Ok(ResultingUniverseResult::mk(u, LOption::none()));
        }
    }
    let univ_for_infer = with_view_type_ref(m, views, |m| {
        process_resulting_universe_for_inference(m, u.clone())
    })?;
    let r = crate::data::vocab::level::get_level_offset(&univ_for_infer);
    let LevelView::Mvar { a0: mvar_id } = r.view() else {
        return Ok(ResultingUniverseResult::mk(u, LOption::none()));
    };
    let mvar_id = mvar_id.clone();
    let r_offset = crate::data::vocab::level::get_offset(&univ_for_infer);
    let acc = crate::elab_decl::mutual_inductive::collect_universe_constraints(
        m,
        views,
        r.clone(),
        r_offset.clone(),
        num_params,
        ind_types.clone(),
        type_lm_var_ids,
    )?;
    let acc = if nat_usize(&r_offset) == 0 {
        acc_level_state_push(acc, Level::zero(), int_of(-1))
    } else {
        acc
    };
    let levels = LHashMap::<Level, lean_obj::Int>::from_obj(acc.levels().clone());
    let r_off_i = lean_obj::Int::of_nat(&r_offset);
    // `acc.levels.fold (init := []) fun parts l k => ...`: consed, so the list is in reverse fold
    // order.
    let r_constraints: Vec<(Level, lean_obj::Int)> = {
        let mut parts: Vec<(Level, lean_obj::Int)> = Vec::new();
        levels.fold((), |(), l, k| {
            let diff = int_sub(&r_off_i, k);
            let added = crate::data::vocab::level::add_offset(l.clone(), int_to_nat(&diff));
            if !crate::data::vocab::level::geq(&u, &added) {
                parts.push((l.clone(), k.clone()));
            }
        });
        parts.reverse();
        parts
    };
    let rc2 = r_constraints.clone();
    let (r2, ro2) = (r.clone(), r_offset.clone());
    trace(m, ELAB_INDUCTIVE.get(), move || {
        let items: Vec<MessageData> = rc2
            .iter()
            .map(|(l, k)| {
                crate::data::vocab::message::message_paren(cat(
                    cat(
                        cat(
                            crate::data::vocab::message_format::of_level(l.clone()),
                            text(","),
                        ),
                        of_format_line(),
                    ),
                    int_msg(k),
                ))
            })
            .collect();
        crate::m!(
            "inferResultingUniverse r: ",
            r2,
            ", rOffset: ",
            nat_usize(&ro2),
            ", rConstraints: ",
            crate::data::vocab::message::message_of_list(LList::from_vec(items))
        )
    })?;
    let r_inferred = crate::data::vocab::level::normalize(&r_constraints.iter().fold(
        Level::zero(),
        |acc_u, (level, k)| {
            crate::data::vocab::level::mk_level_max_prime(
                acc_u,
                crate::data::vocab::level::add_offset(level.clone(), int_to_nat(&k.neg())),
            )
        },
    ));
    let u_inferred = crate::data::vocab::level::normalize(&level_replace_eq(&u, &r, &r_inferred));
    let int_pos = |k: &lean_obj::Int| int_i64(k) > 0;
    if r_constraints.iter().any(|(_, k)| int_pos(k)) {
        let u_at_zero = level_replace_eq(&u, &r, &Level::zero());
        let u_ideal = crate::data::vocab::level::normalize(&r_constraints.iter().fold(
            u_at_zero,
            |acc_u, (level, k)| {
                let diff = int_sub(&r_off_i, k);
                crate::data::vocab::level::mk_level_max_prime(
                    acc_u,
                    crate::data::vocab::level::add_offset(level.clone(), int_to_nat(&diff)),
                )
            },
        ));
        if !crate::data::vocab::level::geq(&u_ideal, &u_inferred) {
            let (u_i, u_id, u0, r0) = (u_inferred.clone(), u_ideal.clone(), u.clone(), r.clone());
            let rcs = r_constraints.clone();
            with_view_type_ref(m, views, move |m| {
                // `rConstraints.foldl (init := []) fun msgs (level, k) => ... :: msgs`
                let mut bad: Vec<MessageData> = Vec::new();
                for (level, k) in rcs.iter() {
                    if int_pos(k) {
                        bad.push(crate::data::vocab::message::indent_d(crate::m!(
                            level.clone(),
                            " ≤ ",
                            crate::data::vocab::level::add_offset(r0.clone(), int_to_nat(k))
                        )));
                    }
                }
                bad.reverse();
                let msg = cat(
                    crate::m!(
                        "Inferred universe level for type may be unnecessarily high. The inferred resulting universe is",
                        crate::data::vocab::message::indent_d(
                            crate::data::vocab::message_format::of_expr_port(mk_sort(u_i))
                        ),
                        "\nbut it possibly could be",
                        crate::data::vocab::message::indent_d(
                            crate::data::vocab::message_format::of_expr_port(mk_sort(u_id))
                        ),
                        "\nExplicitly providing a resulting universe with no metavariables will silence this warning."
                    ),
                    note(crate::m!(
                        "The elaborated resulting universe after constructor elaboration is",
                        crate::data::vocab::message::indent_d(
                            crate::data::vocab::message_format::of_expr_port(mk_sort(u0))
                        ),
                        "\nThe inference algorithm attempts to compute the smallest level for `",
                        r0.clone(),
                        "` such that all universe constraints for all constructor fields are satisfied, with some approximations. The following derived constraint(s) are the cause of this possible unnecessarily high universe:",
                        crate::data::vocab::message::message_join_sep(
                            LList::from_vec(bad),
                            text("")
                        ),
                        "\nFor example, if the resulting universe is of the form `Sort (?r + 1)` and a constructor field is in universe `Sort u`, the constraint `u ≤ ?r + 1` leads to the unnecessarily high resulting universe `Sort (u + 1)`. Using `Sort (max 1 u)` avoids this universe bump, if using it is possible."
                    )),
                );
                crate::core::rt::log::log_warning(m, msg)?;
                Ok(())
            })?;
        }
    }
    let ri2 = r_inferred.clone();
    trace(m, ELAB_INDUCTIVE.get(), move || {
        crate::m!("inferred r: ", ri2)
    })?;
    Ok(ResultingUniverseResult::mk(
        u_inferred,
        LOption::some(Prod::new(mvar_id, r_inferred)),
    ))
}

/// `Int.toNat`: negative integers are `0`.
fn int_to_nat(i: &lean_obj::Int) -> Nat {
    let v = int_i64(i);
    if v <= 0 {
        Nat::from_u64(0)
    } else {
        Nat::from_u64(v as u64)
    }
}

/// `toMessageData (k : Int)` (`ofFormat (format k)`).
fn int_msg(k: &lean_obj::Int) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::text(LString::new(
        &int_i64(k).to_string(),
    )))
}

fn of_format_line() -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::line())
}

/// `u.replace fun v => if v == r then some s else none`.
fn level_replace_eq(u: &Level, r: &Level, s: &Level) -> Level {
    let (r, s) = (r.clone(), s.clone());
    let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, move |args| {
        let v = Level::from_obj(args.into_iter().next().expect("a level"));
        if level_beq(&v, &r) {
            LOption::some(s.clone()).into_obj()
        } else {
            LOption::<Level>::none().into_obj()
        }
    });
    crate::data::util::replace_level::level_replace(f.into_obj(), u.clone())
}

/// `propagateUniversesToConstructors numParams indTypes inferResult`: the level metavariables of
/// the constructors' fields that the resulting universe determines, assigned.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.propagateUniversesToConstructors",
    boxed
)]
pub fn propagate_universes_to_constructors(
    m: &mut TermM<'_>,
    num_params: Nat,
    ind_types: LList<InductiveType>,
    infer_result: ResultingUniverseResult,
) -> R<()> {
    use slean_rt::containers::TreeSetExt;
    use slean_rt::containers::hash_map::HashMapExt;
    let u = term::instantiate_level_mvars(m.inner_mut(), infer_result.u().clone());
    let u = crate::data::vocab::level::normalize(&u);
    if crate::data::vocab::level::is_zero(&u) {
        return Ok(());
    }
    let u2 = crate::elab_decl::mutual_inductive::simplify_resulting_universe(u, false);
    let r = crate::data::vocab::level::get_level_offset(&u2);
    let k = lean_obj::Int::of_nat(&crate::data::vocab::level::get_offset(&u2));
    if !matches!(
        r.view(),
        LevelView::Param { .. } | LevelView::Mvar { .. } | LevelView::Zero
    ) {
        let u3 = u2.clone();
        trace(m, ELAB_INDUCTIVE.get(), move || {
            crate::m!(
                "skipping propagating universe levels to constructors, simplified resulting type ",
                u3,
                " is not of form u+k or k"
            )
        })?;
        return Ok(());
    }
    let u3 = u2.clone();
    trace(m, ELAB_INDUCTIVE.get(), move || {
        crate::m!(
            "propagating universe levels to constructors using simplified resulting type ",
            u3
        )
    })?;
    let mut acc = AccLevelState::mk(LHashMap::<Level, lean_obj::Int>::empty().into_obj());
    let mut los = lean_types::lean_std::data::tree_set::basic::TreeSet::<LevelMVarId>::empty();
    let np = nat_usize(&num_params);
    for ind_type in ind_types.iter() {
        for ctor in ind_type.ctors().iter() {
            let mm = m.inner_mut();
            let (ctx, ctor_args, _) =
                term::forall_telescope_reducing_ctx(mm, ctor.r#type().clone(), false, false)?;
            mm.with_ctx(&ctx, |mm| -> R<()> {
                for ctor_arg in ctor_args.iter().skip(np) {
                    let ty =
                        crate::meta::infer_type::exports::infer_type_imp(mm, ctor_arg.clone())?;
                    let l = crate::meta::infer_type::exports::get_level(mm, ty)?;
                    let v = term::instantiate_level_mvars(mm, l);
                    let v = crate::data::vocab::level::normalize(&v);
                    extract_constraints(&mut acc, &mut los, &v, &r, k.clone(), 1);
                }
                Ok(())
            })?;
        }
    }
    let levels = LHashMap::<Level, lean_obj::Int>::from_obj(acc.levels().clone());
    if crate::core::rt::trace::is_tracing_enabled_for(
        crate::core::rt::trace::TraceM::trace_core(m),
        ELAB_INDUCTIVE.get(),
    ) {
        let mut items: Vec<MessageData> = Vec::new();
        levels.fold((), |(), l, k| {
            items.push(crate::data::vocab::message::message_paren(cat(
                cat(
                    cat(
                        crate::data::vocab::message_format::of_level(l.clone()),
                        text(","),
                    ),
                    of_format_line(),
                ),
                int_msg(k),
            )));
        });
        let mut lo_items: Vec<MessageData> = Vec::new();
        los.foldl((), |(), id| {
            lo_items.push(crate::data::vocab::message_format::of_level(Level::mvar(
                id.clone(),
            )));
        });
        let msg = crate::m!(
            "collected constraints: ",
            crate::data::vocab::message::message_of_list(LList::from_vec(items)),
            "; positive: ",
            crate::data::vocab::message::message_of_list(LList::from_vec(lo_items))
        );
        crate::core::rt::trace::add_trace(m, ELAB_INDUCTIVE.get(), msg)?;
    }
    let mut entries: Vec<(Level, lean_obj::Int)> = Vec::new();
    levels.fold((), |(), v, k2| entries.push((v.clone(), k2.clone())));
    for (v, k2) in entries {
        let LevelView::Mvar { a0: id } = v.view() else {
            // `v.mvarId!` on a non-metavariable: Lean's panic, then the default id.
            continue;
        };
        let id = id.clone();
        let has_lo = los.contains(level_mvar_id_cmp, &id);
        let target = if has_lo { 1 } else { 0 };
        if k2.to_i64() == Some(target) {
            term::assign_level_mvar(
                m.inner_mut(),
                id,
                crate::data::vocab::level::add_offset(r.clone(), int_to_nat(&k2)),
            );
        }
    }
    Ok(())
}

fn level_mvar_id_cmp(a: &LevelMVarId, b: &LevelMVarId) -> core::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

/// `propagateUniversesToConstructors.extractConstraints v r k lo`: the constraints of `v ≤ r + k`
/// on the metavariables of `v`.
fn extract_constraints(
    acc: &mut AccLevelState,
    los: &mut lean_types::lean_std::data::tree_set::basic::TreeSet<LevelMVarId>,
    v: &Level,
    r: &Level,
    k: lean_obj::Int,
    lo: usize,
) {
    use slean_rt::containers::TreeSetExt;
    if !crate::data::vocab::level::has_mvar(v) {
        return;
    }
    match v.view() {
        LevelView::Zero | LevelView::Param { .. } => {}
        LevelView::Succ { .. } => {
            let off = lean_obj::Int::of_nat(&crate::data::vocab::level::get_offset(v));
            let k2 = int_sub(&k, &off);
            extract_constraints(
                acc,
                los,
                &crate::data::vocab::level::get_level_offset(v),
                r,
                k2,
                0,
            );
        }
        LevelView::Max { a0, a1 } => {
            let (a, b) = (a0.clone(), a1.clone());
            extract_constraints(acc, los, &a, r, k.clone(), lo);
            extract_constraints(acc, los, &b, r, k, lo);
        }
        LevelView::Imax { a0, a1 } => {
            let (a, b) = (a0.clone(), a1.clone());
            if lo > 0 {
                extract_constraints(acc, los, &a, r, k.clone(), lo);
            }
            extract_constraints(acc, los, &b, r, k, lo);
        }
        LevelView::Mvar { a0: id } => {
            if !level_beq(v, r) {
                let id = id.clone();
                *acc = acc_level_state_push(acc.clone(), v.clone(), k);
                if lo > 0 {
                    let s = core::mem::replace(
                        los,
                        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
                    );
                    *los = s.insert(level_mvar_id_cmp, id);
                }
            }
        }
        _ => {}
    }
}

/// `levelMVarToParamAtInductives indTypes typeLMVarIds resultUniv`: the level metavariables of the
/// types (and, among the constructors', those of `typeLMVarIds`) turned into parameters.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.levelMVarToParamAtInductives",
    boxed
)]
pub fn level_m_var_to_param_at_inductives(
    m: &mut TermM<'_>,
    ind_types: LList<InductiveType>,
    type_lm_var_ids: LArray<LevelMVarId>,
    result_univ: ResultingUniverseResult,
) -> R<()> {
    let rmvar_id: Option<LevelMVarId> = result_univ.assign_q().get().map(|p| p.fst().clone());
    let mk_except = |also_type_ids: bool| {
        // the metavariables are the closure's captures (spec 003 FR13)
        let rm: lean_types::Option<LevelMVarId> = match &rmvar_id {
            Some(r) => lean_types::Option::some(r.clone()),
            None => lean_types::Option::none(),
        };
        let caps = vec![rm.into_obj(), type_lm_var_ids.clone().into_obj()];
        Closure::from_fn_with(caps, 1, move |caps, args| {
            let rm = lean_types::Option::<LevelMVarId>::cast_ref(&caps[0]).get();
            let ids = LArray::<LevelMVarId>::cast_ref(&caps[1]);
            let mvar =
                LevelMVarId::from_obj(args.into_iter().next().expect("a level metavariable"));
            let is_r = rm.map(|r| name_eq(r.name(), mvar.name())).unwrap_or(false);
            let r = if also_type_ids {
                is_r || !ids.iter().any(|x| name_eq(x.name(), mvar.name()))
            } else {
                is_r
            };
            Obj::boxed(r as usize)
        })
    };
    for ind_type in ind_types.iter() {
        crate::elab::term::term_elab_m::level_mvar_to_param(
            m,
            ind_type.r#type().clone(),
            mk_except(false).into_obj(),
        )?;
        if rmvar_id.is_some() {
            crate::elab::term::term_elab_m::level_mvar_to_param(
                m,
                mk_sort(result_univ.u().clone()),
                mk_except(false).into_obj(),
            )?;
        }
        for ctor in ind_type.ctors().iter() {
            crate::elab::term::term_elab_m::level_mvar_to_param(
                m,
                ctor.r#type().clone(),
                mk_except(true).into_obj(),
            )?;
        }
    }
    Ok(())
}

// --------------------------------------------------------------- universes, parameters, finalize

use lean_types::lean::elab::mutual_inductive::{
    AddAndFinalizeContext, AddAndFinalizeContextApi, ElabHeaderResult, ElabHeaderResultApi,
    FinalizeContext, FinalizeContextApi, InductiveElabStep2, InductiveElabStep2Api,
};

/// `view.withTypeRef k` at `TermElabM`: the resulting type as the reference, or the view's.
fn view_with_type_ref<T>(
    m: &mut TermM<'_>,
    view: &InductiveView,
    k: impl FnOnce(&mut TermM<'_>) -> R<T>,
) -> R<T> {
    let rf = view.r#ref().clone();
    let ty = view.type_q().get().cloned();
    with_ref(m, &rf, move |m| match ty {
        Some(ty) => with_ref(m, &ty, k),
        None => k(m),
    })
}

/// `withCtorRef views ctorName k` at `TermElabM`: the constructor's syntax as the reference.
fn with_ctor_ref<T>(
    m: &mut TermM<'_>,
    views: &LArray<InductiveView>,
    ctor_name: &Name,
    k: impl FnOnce(&mut TermM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::elab::mutual_inductive::CtorViewApi;
    for view in views.iter() {
        for ctor in view.ctors().iter() {
            if name_eq(ctor.decl_name(), ctor_name) {
                let rf = ctor.r#ref().clone();
                return with_ref(m, &rf, k);
            }
        }
    }
    k(m)
}

/// `checkResultingUniverses views elabs' numParams indTypes`: every constructor field fits in the
/// resulting universe.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.checkResultingUniverses",
    boxed
)]
pub fn check_resulting_universes(
    m: &mut TermM<'_>,
    views: LArray<InductiveView>,
    elabs2: &LArray<InductiveElabStep2>,
    num_params: Nat,
    ind_types: LList<InductiveType>,
) -> R<()> {
    let views = &views;
    let u = get_resulting_universe(m, ind_types.clone())?;
    let u = term::instantiate_level_mvars(m.inner_mut(), u);
    let u = crate::data::vocab::level::normalize(&u);
    if crate::data::vocab::level::is_zero(&u) {
        return Ok(());
    }
    let np = nat_usize(&num_params);
    for (i, ind_type) in ind_types.iter().enumerate() {
        let elab2 = get_bang(elabs2, i, || {
            crate::lean_globals::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_ELAB_STEP2_DEFAULT
                .get()
                .clone()
        });
        Closure::from_obj(elab2.check_universes().clone())
            .call(m, vec![num_params.clone().into_obj(), u.clone().into_obj()])
            .map_err(Exception::from_obj)?;
        for ctor in ind_type.ctors().iter() {
            let (ctx, ctor_args, _) = term::forall_telescope_reducing_ctx(
                m.inner_mut(),
                ctor.r#type().clone(),
                false,
                false,
            )?;
            with_meta_ctx(m, &ctx, |m| -> R<()> {
                for ctor_arg in ctor_args.iter().skip(np) {
                    let ty = crate::meta::infer_type::exports::infer_type_imp(
                        m.inner_mut(),
                        ctor_arg.clone(),
                    )?;
                    let l = crate::meta::infer_type::exports::get_level(m.inner_mut(), ty.clone())?;
                    let v = term::instantiate_level_mvars(m.inner_mut(), l);
                    let v = crate::data::vocab::level::normalize(&v);
                    if !crate::data::vocab::level::geq(&u, &v) {
                        let mut msg = crate::m!(
                            "Invalid universe level in constructor `",
                            ctor.name().clone(),
                            "`: Parameter"
                        );
                        let user_name = crate::meta::meta_basic::exports::fvar_id_get_user_name(
                            m.inner_mut(),
                            crate::data::vocab::expr::fvar_id_bang(ctor_arg),
                        )?;
                        if !slean_init::core_data::init::prelude::name_has_macro_scopes(&user_name)
                        {
                            msg = cat(msg, crate::m!(" `", ctor_arg.clone(), "`"));
                        }
                        msg = cat(
                            msg,
                            crate::m!(
                                " has type",
                                crate::data::vocab::message_format::indent_expr_port(ty),
                                "\nat universe level",
                                crate::data::vocab::message::indent_d(
                                    crate::data::vocab::message_format::of_level(v)
                                ),
                                "\nwhich is not less than or equal to the inductive type's resulting universe level",
                                crate::data::vocab::message::indent_d(
                                    crate::data::vocab::message_format::of_level(u.clone())
                                )
                            ),
                        );
                        let name = ctor.name().clone();
                        return with_ctor_ref(m, views, &name, |m| throw_error(m, msg));
                    }
                }
                Ok(())
            })?;
        }
    }
    Ok(())
}

/// `updateParams vars indTypes`: the types and constructors abstracted over the used section
/// variables (explicit ones made implicit in the constructors).
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.updateParams",
    boxed
)]
pub fn update_params(
    m: &mut TermM<'_>,
    vars: LArray<Expr>,
    ind_types: LList<InductiveType>,
) -> R<LList<InductiveType>> {
    let vars = &vars;
    let mut out = Vec::new();
    for ind_type in ind_types.iter() {
        let ty = mk_forall_fvars(m.inner_mut(), vars, ind_type.r#type().clone())?;
        let ctors_src: Vec<_> = ind_type.ctors().iter().cloned().collect();
        let ctors = with_explicit_to_implicit_core(m, vars, |m| -> R<Vec<_>> {
            let mut cs = Vec::new();
            for ctor in ctors_src {
                let ct = mk_forall_fvars(m.inner_mut(), vars, ctor.r#type().clone())?;
                cs.push(ctor.with_type(ct));
            }
            Ok(cs)
        })?;
        out.push(
            ind_type
                .clone()
                .with_type(ty)
                .with_ctors(LList::from_vec(ctors)),
        );
    }
    Ok(LList::from_vec(out))
}

/// `mkForallFVars xs e` with its defaults.
fn mk_forall_fvars(m: &mut MetaM<'_>, xs: &LArray<Expr>, e: Expr) -> R<Expr> {
    crate::meta::binding::exports::mk_forall_fvars(
        m,
        xs,
        e,
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

/// `collectLevelParamsInInductive indTypes`: the level parameters the types and constructors use,
/// in order of occurrence.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.collectLevelParamsInInductive",
    boxed
)]
pub fn collect_level_params_in_inductive(ind_types: &LList<InductiveType>) -> LArray<Name> {
    use lean_types::init::prelude::InhabitedApi;
    use lean_types::lean::util::collect_level_params::StateApi;
    let mut used = crate::lean_globals::lean::util::collect_level_params::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    for ind_type in ind_types.iter() {
        used = crate::data::util::collect_level_params::collect_level_params(
            used,
            ind_type.r#type().clone(),
        );
        for ctor in ind_type.ctors().iter() {
            used = crate::data::util::collect_level_params::collect_level_params(
                used,
                ctor.r#type().clone(),
            );
        }
    }
    used.params().clone()
}

/// `mkIndFVar2Const views indFVars levelNames`: each type's variable mapped to its constant.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.mkIndFVar2Const",
    boxed
)]
pub fn mk_ind_f_var2_const(
    views: &LArray<InductiveView>,
    ind_f_vars: &LArray<Expr>,
    level_names: LList<Name>,
) -> Obj {
    mk_ind_f_var2_const_map(views, ind_f_vars, &level_names).into_obj()
}

fn mk_ind_f_var2_const_map(
    views: &LArray<InductiveView>,
    ind_f_vars: &LArray<Expr>,
    level_names: &LList<Name>,
) -> LHashMap<Expr, Expr> {
    use slean_rt::containers::hash_map::HashMapExt;
    let level_params: Vec<Level> = level_names
        .iter()
        .map(|n| Level::param(n.clone()))
        .collect();
    let level_params = LList::from_vec(level_params);
    let mut map = LHashMap::<Expr, Expr>::empty();
    for (i, view) in views.iter().enumerate() {
        let ind_f_var = get_bang(ind_f_vars, i, || {
            use lean_types::init::prelude::InhabitedApi;
            crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                .get()
                .default()
                .clone()
        });
        map = map.insert(
            ind_f_var,
            crate::data::vocab::expr::mk_const(view.decl_name().clone(), level_params.clone()),
        );
    }
    map
}

/// `replaceIndFVarsWithConsts views indFVars levelNames numVars numParams indTypes applyVariables`:
/// the types' variables in the constructors replaced by their constants (applied to the section
/// variables).
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.replaceIndFVarsWithConsts",
    boxed
)]
pub fn replace_ind_f_vars_with_consts(
    m: &mut TermM<'_>,
    views: &LArray<InductiveView>,
    ind_f_vars: &LArray<Expr>,
    level_names: LList<Name>,
    num_vars: Nat,
    num_params: Nat,
    ind_types: LList<InductiveType>,
    apply_variables: bool,
) -> R<LList<InductiveType>> {
    use slean_rt::containers::hash_map::HashMapExt;
    let ind_f_var2_const = mk_ind_f_var2_const_map(views, ind_f_vars, &level_names);
    let nv = nat_usize(&num_vars);
    let mut out = Vec::new();
    for ind_type in ind_types.iter() {
        let mut ctors = Vec::new();
        for ctor in ind_type.ctors().iter() {
            let mm = m.inner_mut();
            let (ctx, params, ty) = term::forall_bounded_telescope_ctx(
                mm,
                ctor.r#type().clone(),
                Some(nat_usize(&num_params)),
                false,
                false,
            )?;
            let ty = mm.with_ctx(&ctx, |mm| -> R<Expr> {
                let map = ind_f_var2_const.clone();
                let prefix: Vec<Expr> = params.iter().take(nv).cloned().collect();
                let prefix = LArray::from_vec(prefix);
                let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, move |args| {
                    let e = Expr::from_obj(args.into_iter().next().expect("a subterm"));
                    if !matches!(e.view(), ExprView::Fvar { .. }) {
                        return LOption::<Expr>::none().into_obj();
                    }
                    match map.get(&e) {
                        None => LOption::<Expr>::none().into_obj(),
                        Some(c) => {
                            let r = if apply_variables {
                                crate::data::vocab::expr::mk_app_n(c.clone(), &prefix)
                            } else {
                                c.clone()
                            };
                            LOption::some(r).into_obj()
                        }
                    }
                });
                let ty = crate::data::util::replace_expr::expr_replace(&f.into_obj(), &ty);
                let ty = mk_forall_fvars(mm, &params, ty)?;
                Ok(term::instantiate_mvars(mm, ty))
            })?;
            ctors.push(ctor.clone().with_type(ty));
        }
        out.push(ind_type.clone().with_ctors(LList::from_vec(ctors)));
    }
    Ok(LList::from_vec(out))
}

/// `mkReplaceIndFVars views indFVars levelParams vars e`: `e` with the types' variables replaced by
/// their constants applied to `vars`.
#[lean_obj::lean_export("_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.mkReplaceIndFVars", boxed, red_arg(x0 borrowed, x1 borrowed, x2, x3, x4, x6 borrowed, void), red_arg_boxed)]
pub fn mk_replace_ind_f_vars(
    m: &mut MetaM<'_>,
    views: &LArray<InductiveView>,
    ind_f_vars: &LArray<Expr>,
    level_params: LList<Name>,
    vars: LArray<Expr>,
    e: Expr,
) -> R<Expr> {
    use slean_rt::containers::hash_map::HashMapExt;
    let map = mk_ind_f_var2_const_map(views, ind_f_vars, &level_params);
    let e = term::instantiate_mvars(m, e);
    let vars = vars.clone();
    let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, move |args| {
        let e2 = Expr::from_obj(args.into_iter().next().expect("a subterm"));
        if !matches!(e2.view(), ExprView::Fvar { .. }) {
            return LOption::<Expr>::none().into_obj();
        }
        match map.get(&e2) {
            None => LOption::<Expr>::none().into_obj(),
            Some(c) => {
                LOption::some(crate::data::vocab::expr::mk_app_n(c.clone(), &vars)).into_obj()
            }
        }
    });
    Ok(crate::data::util::replace_expr::expr_replace(
        &f.into_obj(),
        &e,
    ))
}

static_names! {
    IND_FVAR_PREFIX = "_indFVar";
}

/// `buildFinalizeContext elabs' levelParams vars params views newIndFVars rs`.
#[lean_obj::lean_export("_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.buildFinalizeContext", boxed, red_arg(x0, x1, x2, x3 borrowed, x4, x5, x6 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn build_finalize_context(
    m: &mut TermM<'_>,
    elabs2: LArray<InductiveElabStep2>,
    level_params: LList<Name>,
    vars: LArray<Expr>,
    params: &LArray<Expr>,
    views: LArray<InductiveView>,
    new_ind_f_vars: LArray<Expr>,
    rs: &LArray<ElabHeaderResult>,
) -> R<FinalizeContext> {
    use lean_types::lean::meta::basic::StateApi as _;
    let ctx = m.inner().ctx().clone();
    let mut lctx = ctx.lctx().clone();
    for r in rs.iter() {
        let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, |args| {
            let decl = lean_types::lean::local_context::LocalDecl::from_obj(
                args.into_iter().next().expect("a local declaration"),
            );
            let n = crate::data::vocab::local_context::user_name(&decl);
            let n =
                slean_init::core_data::init::prelude::name_append(IND_FVAR_PREFIX.get().clone(), n);
            crate::data::vocab::local_context::set_user_name(decl, n).into_obj()
        });
        lctx = crate::data::vocab::local_context::odb_entries::modify_local_decl(
            lctx,
            crate::data::vocab::expr::fvar_id_bang(r.ind_f_var()),
            f.into_obj(),
        );
    }
    let all_params: Vec<Expr> = vars.iter().chain(params.iter()).cloned().collect();
    // kept in the finalize context, run by the later steps: its Lean values are captures (spec 003
    // FR13)
    let caps = vec![
        views.into_obj(),
        new_ind_f_vars.into_obj(),
        level_params.clone().into_obj(),
        vars.clone().into_obj(),
    ];
    let replace = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        caps,
        1,
        |mm, caps, args| {
            let (v2, nf2) = (
                LArray::<InductiveView>::cast_ref(&caps[0]),
                LArray::<Expr>::cast_ref(&caps[1]),
            );
            let (lp2, vars2) = (
                LList::<Name>::cast_ref(&caps[2]).clone(),
                LArray::<Expr>::cast_ref(&caps[3]).clone(),
            );
            let e = Expr::from_obj(args.into_iter().next().expect("an expression"));
            mk_replace_ind_f_vars(mm, v2, nf2, lp2, vars2, e)
                .map(|r| r.into_obj())
                .map_err(|e| e.into_obj())
        },
    );
    let mctx = m.inner().with_state(|s| s.mctx().clone());
    Ok(FinalizeContext::mk(
        elabs2,
        mctx,
        level_params,
        LArray::from_vec(all_params),
        lctx,
        ctx.local_instances().clone(),
        replace.into_obj(),
    ))
}

/// `replaceIndFVars numParams oldFVars calls e`: applications of the old variables replaced by the
/// calls (applied to the arguments after the parameters).
#[lean_obj::lean_export("Lean.Elab.Command.replaceIndFVars", boxed)]
pub fn replace_ind_f_vars(
    num_params: Nat,
    old_f_vars: &LArray<Expr>,
    calls: &LArray<Expr>,
    e: &Expr,
) -> Expr {
    use slean_rt::containers::hash_map::HashMapExt;
    let mut map = LHashMap::<Expr, Expr>::empty();
    for (k, v) in old_f_vars.iter().zip(calls.iter()) {
        map = map.insert(k.clone(), v.clone());
    }
    let np = nat_usize(&num_params);
    let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, move |args| {
        let e = Expr::from_obj(args.into_iter().next().expect("a subterm"));
        if matches!(e.view(), ExprView::App { .. }) || np == 0 {
            let f = crate::data::vocab::expr::get_app_fn(&e);
            if let Some(replacement) = map.get(&f) {
                let args = crate::data::vocab::expr::get_app_args(e.clone());
                let rest: Vec<Expr> = args.iter().skip(np).cloned().collect();
                return LOption::some(crate::data::vocab::expr::mk_app_n(
                    replacement.clone(),
                    &LArray::from_vec(rest),
                ))
                .into_obj();
            }
        }
        LOption::<Expr>::none().into_obj()
    });
    crate::data::util::replace_expr::expr_replace(&f.into_obj(), e)
}

/// `addAndFinalizeInductiveDecl context`: the inductive declaration added, with its auxiliary
/// recursors, then the finalization context.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.addAndFinalizeInductiveDecl",
    boxed
)]
pub fn add_and_finalize_inductive_decl(
    m: &mut TermM<'_>,
    context: AddAndFinalizeContext,
) -> R<FinalizeContext> {
    let ind_types = replace_ind_f_vars_with_consts(
        m,
        context.views(),
        context.ind_f_vars(),
        context.level_params().clone(),
        context.num_vars().clone(),
        context.num_params().clone(),
        context.ind_types().clone(),
        true,
    )?;
    let decl = <lean_types::lean::declaration::Declaration as lean_types::lean::declaration::DeclarationApi>::induct_decl(
        context.level_params().clone(),
        context.num_params().clone(),
        ind_types.clone(),
        context.is_unsafe(),
    );
    crate::elab::term::term_elab_m::ensure_no_unassigned_mvars(m, decl.clone())?;
    crate::env::add_decl::add_decl(m.inner_mut().inner_mut(), decl, false)?;
    crate::elab_decl::mutual_inductive::add_aux_recs(m, &ind_types)?;
    build_finalize_context(
        m,
        context.elabs_prime().clone(),
        context.level_params().clone(),
        context.vars().clone(),
        context.params(),
        context.views().clone(),
        context.ind_f_vars().clone(),
        context.rs(),
    )
}

/// `updateViewWithFunctorName view`: the type and its constructors renamed after the functor of
/// the coinductive construction.
#[lean_obj::lean_export("Lean.Elab.Command.updateViewWithFunctorName")]
pub fn update_view_with_functor_name(view: InductiveView) -> InductiveView {
    use lean_types::lean::elab::mutual_inductive::CtorViewApi;
    let new_ctors: Vec<_> = view
        .ctors()
        .iter()
        .map(|ctor| {
            let n = ctor.decl_name().clone();
            let p = crate::elab_decl::coinductive::add_functor_postfix(
                crate::data::data::name::get_prefix(&n),
            );
            ctor.clone()
                .with_decl_name(crate::data::data::name::update_prefix(n, p))
        })
        .collect();
    let decl_name = crate::elab_decl::coinductive::add_functor_postfix(view.decl_name().clone());
    view.with_decl_name(decl_name)
        .with_ctors(LArray::from_vec(new_ctors))
}

/// `InductiveViewToCoinductiveElab e`.
#[lean_obj::lean_export("Lean.Elab.Command.InductiveViewToCoinductiveElab")]
pub fn inductive_view_to_coinductive_elab(
    e: InductiveElabStep1,
) -> lean_types::lean::elab::coinductive::CoinductiveElabData {
    use lean_types::lean::elab::coinductive::{CoinductiveElabData, CoinductiveElabDataApi};
    use lean_types::lean::elab::mutual_inductive::{CtorViewApi, InductiveElabStep1Api};
    let v = e.view_();
    CoinductiveElabData::mk(
        v.decl_id().clone(),
        v.decl_name().clone(),
        v.r#ref().clone(),
        v.modifiers().clone(),
        LArray::from_vec(v.ctors().iter().map(|c| c.r#ref().clone()).collect()),
        v.is_coinductive(),
        v.monotonicity_q().clone(),
    )
}

// ------------------------------------------------------------------------------- the core

static_names! {
    DEPRECATED_ATTR = "deprecated";
}

/// `Term.withDeprecationContextFromAttrs attrs x` in `TermElabM`: `x` without deprecation checks
/// when the declaration is itself `@[deprecated]`.
fn with_deprecation_context_from_attrs<T>(
    m: &mut TermM<'_>,
    attrs: &LArray<lean_types::lean::elab::attributes::Attribute>,
    x: impl FnOnce(&mut TermM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::elab::attributes::AttributeApi;
    if attrs
        .iter()
        .any(|a| name_eq(a.name(), DEPRECATED_ATTR.get()))
    {
        crate::elab::term::term_elab_m::without_check_deprecated(m, x)
    } else {
        x(m)
    }
}

fn is_prop(e: &Expr) -> bool {
    match e.view() {
        ExprView::Sort { u } => matches!(u.view(), LevelView::Zero),
        _ => false,
    }
}

/// Returns true if `e` contains any free variable in `ind_fvars`.
fn expr_has_any_ind_fvar(e: &Expr, ind_fvars: &[Expr]) -> bool {
    match e.view() {
        ExprView::Fvar { fvar_id } => ind_fvars.iter().any(|fv| match fv.view() {
            ExprView::Fvar { fvar_id: id2 } => name_eq(fvar_id.name(), id2.name()),
            _ => false,
        }),
        ExprView::App { r#fn, arg } => {
            expr_has_any_ind_fvar(r#fn, ind_fvars) || expr_has_any_ind_fvar(arg, ind_fvars)
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => {
            expr_has_any_ind_fvar(binder_type, ind_fvars) || expr_has_any_ind_fvar(body, ind_fvars)
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            expr_has_any_ind_fvar(r#type, ind_fvars)
                || expr_has_any_ind_fvar(value, ind_fvars)
                || expr_has_any_ind_fvar(body, ind_fvars)
        }
        ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
            expr_has_any_ind_fvar(expr, ind_fvars)
        }
        _ => false,
    }
}

/// Collects constants applied to arguments mentioning `ind_fvars` (Lean v4.38 `getNestedOccurences`).
fn collect_nested_occs(e: &Expr, ind_fvars: &[Expr], out: &mut Vec<Name>) {
    let head = crate::data::vocab::expr::get_app_fn(e);
    if let ExprView::Const { decl_name, .. } = head.view() {
        let args = crate::data::vocab::expr::get_app_args(e.clone());
        if args.iter().any(|a| expr_has_any_ind_fvar(a, ind_fvars))
            && !out.iter().any(|n| name_eq(n, decl_name))
        {
            out.push(decl_name.clone());
        }
    }
    match e.view() {
        ExprView::App { r#fn, arg } => {
            collect_nested_occs(r#fn, ind_fvars, out);
            collect_nested_occs(arg, ind_fvars, out);
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => {
            collect_nested_occs(binder_type, ind_fvars, out);
            collect_nested_occs(body, ind_fvars, out);
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            collect_nested_occs(r#type, ind_fvars, out);
            collect_nested_occs(value, ind_fvars, out);
            collect_nested_occs(body, ind_fvars, out);
        }
        ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
            collect_nested_occs(expr, ind_fvars, out);
        }
        _ => {}
    }
}

/// Returns the sort level of a type former (`∀ ..., Sort u`), reducing head redexes.
fn type_former_level(m: &mut MetaM<'_>, ty: Expr) -> R<Option<Level>> {
    let (_, _, body) = term::forall_telescope_reducing_ctx(m, ty, false, false)?;
    let body = crate::meta::meta_basic::exports::whnf_d(m, body)?;
    Ok(match body.view() {
        ExprView::Sort { u } => Some(u.clone()),
        _ => None,
    })
}

/// `inferInductiveFlags numParams indFVars indTypes` (Lean v4.38, Lean/Elab/MutualInductive.lean).
fn infer_inductive_flags(
    m: &mut TermM<'_>,
    num_params: usize,
    ind_f_vars: &LArray<Expr>,
    ind_types: LList<InductiveType>,
) -> R<LList<InductiveType>> {
    let fvs: Vec<Expr> = ind_f_vars.iter().cloned().collect();
    let its: Vec<InductiveType> = ind_types.iter().cloned().collect();
    if its.is_empty() {
        return Ok(ind_types);
    }
    term::without_exporting_when(m, true, move |m| {
        let mut its = its.clone();
        // 1. inferImpredicative
        let ind_sort = match type_former_level(m.inner_mut(), its[0].r#type().clone())? {
            Some(u) => u,
            None => {
                return throw_error(
                    m,
                    text("Internal error: inductive type is not a type family"),
                );
            }
        };
        let mut is_impred = false;
        if crate::data::vocab::level::is_always_zero(&ind_sort) {
            let mut nested = Vec::new();
            for it in &its {
                for ctor in it.ctors().iter() {
                    collect_nested_occs(ctor.r#type(), &fvs, &mut nested);
                }
            }
            let env = m.inner().inner().with_state(|s| s.env().clone());
            for n in &nested {
                if let Some(ci) =
                    crate::env::environment::find_q(env.clone(), n.clone(), false).get()
                    && let lean_types::lean::declaration::ConstantInfoView::InductInfo { val } =
                        ci.view()
                    && val.is_impredicative()
                {
                    is_impred = true;
                    break;
                }
            }
            if !is_impred {
                'outer: for it in &its {
                    for ctor in it.ctors().iter() {
                        let (ctx, xs, _) = term::forall_telescope_reducing_ctx(
                            m.inner_mut(),
                            ctor.r#type().clone(),
                            false,
                            false,
                        )?;
                        let fvars_tail: Vec<Expr> = xs.iter().skip(num_params).cloned().collect();
                        let ind_sort_c = ind_sort.clone();
                        let found = with_meta_ctx(m, &ctx, move |m| -> R<bool> {
                            for fv in fvars_tail {
                                let fv_ty = crate::meta::infer_type::exports::infer_type_imp(
                                    m.inner_mut(),
                                    fv,
                                )?;
                                let fv_sort = crate::meta::infer_type::exports::infer_type_imp(
                                    m.inner_mut(),
                                    fv_ty,
                                )?;
                                let fv_sort = crate::meta::meta_basic::exports::whnf_d(
                                    m.inner_mut(),
                                    fv_sort,
                                )?;
                                if let ExprView::Sort { u } = fv_sort.view()
                                    && !crate::data::vocab::level::geq(&ind_sort_c, u)
                                {
                                    return Ok(true);
                                }
                            }
                            Ok(false)
                        })?;
                        if found {
                            is_impred = true;
                            break 'outer;
                        }
                    }
                }
            }
        }
        if is_impred {
            its = its
                .into_iter()
                .map(|t| t.with_is_impredicative(true))
                .collect();
        }

        // 2. inferIsK
        let is_k = if its.len() == 1 && !its[0].is_impredicative() {
            let ctors: Vec<_> = its[0].ctors().iter().cloned().collect();
            if ctors.len() == 1 {
                let s = type_former_level(m.inner_mut(), its[0].r#type().clone())?;
                if s.as_ref()
                    .is_some_and(crate::data::vocab::level::is_always_zero)
                {
                    let (_, xs, _) = term::forall_telescope_reducing_ctx(
                        m.inner_mut(),
                        ctors[0].r#type().clone(),
                        false,
                        false,
                    )?;
                    xs.len() == num_params
                } else {
                    false
                }
            } else {
                false
            }
        } else {
            false
        };
        if is_k {
            its = its.into_iter().map(|t| t.with_is_k(true)).collect();
        }

        // 3. inferHasProjs
        let mut with_projs = Vec::with_capacity(its.len());
        for t in its {
            let hp = if !t.is_impredicative() && t.ctors().iter().count() == 1 {
                let (_, xs, _) = term::forall_telescope_reducing_ctx(
                    m.inner_mut(),
                    t.r#type().clone(),
                    false,
                    false,
                )?;
                xs.len() == num_params
            } else {
                false
            };
            with_projs.push(t.with_has_projections(hp));
        }
        its = with_projs;

        // 4. inferHasEta
        let has_eta = if its.len() == 1 && its[0].has_projections() {
            let mut ok = true;
            for ctor in its[0].ctors().iter() {
                let (ctx, xs, _) = term::forall_telescope_reducing_ctx(
                    m.inner_mut(),
                    ctor.r#type().clone(),
                    false,
                    false,
                )?;
                let fvars_tail: Vec<Expr> = xs.iter().skip(num_params).cloned().collect();
                let fvs_c = fvs.clone();
                let no_rec = with_meta_ctx(m, &ctx, move |m| -> R<bool> {
                    for fv in fvars_tail {
                        let ty =
                            crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), fv)?;
                        if expr_has_any_ind_fvar(&ty, &fvs_c) {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                })?;
                if !no_rec {
                    ok = false;
                    break;
                }
            }
            ok
        } else {
            false
        };
        if has_eta {
            its = its.into_iter().map(|t| t.with_has_eta(true)).collect();
        }

        // 5. inferLargeElim
        let has_large_elim = if crate::data::vocab::level::is_never_zero(&ind_sort) {
            true
        } else if its.len() == 1 && !its[0].is_impredicative() {
            its[0].ctors().iter().next().is_none() || its[0].has_eta() || its[0].is_k()
        } else {
            false
        };
        if has_large_elim {
            its = its
                .into_iter()
                .map(|t| t.with_has_large_elim(true))
                .collect();
        }

        Ok(LList::from_vec(its))
    })
}

/// `mkInductiveDeclCore callback vars elabs rs scopeLevelNames`: the constructors elaborated, the
/// parameters analyzed (section variables and promoted indices), the universes inferred and
/// checked, then `callback` with the resulting context.
#[lean_obj::lean_export("_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.mkInductiveDeclCore", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn mk_inductive_decl_core(
    m: &mut TermM<'_>,
    callback: Obj,
    vars: LArray<Expr>,
    elabs: LArray<InductiveElabStep1>,
    rs: LArray<PreElabHeaderResult>,
    scope_level_names: LList<Name>,
) -> R<Obj> {
    use lean_types::lean::elab::mutual_inductive::InductiveElabStep1Api;
    let views: LArray<InductiveView> =
        LArray::from_vec(elabs.iter().map(|e| e.view_().clone()).collect());
    let view0 = get_bang(&views, 0, || {
        crate::lean_globals::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_VIEW_DEFAULT
            .get()
            .clone()
    });
    let is_coinductive = views.iter().any(|v| v.is_coinductive());
    if is_coinductive {
        for (i, r) in rs.iter().enumerate() {
            let (_, _, body) = term::forall_telescope_reducing_ctx(
                m.inner_mut(),
                r.r#type().clone(),
                false,
                false,
            )?;
            if !is_prop(&body) {
                let v = get_bang(&views, i, || {
                    crate::lean_globals::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_VIEW_DEFAULT
                        .get()
                        .clone()
                });
                return throw_error_at_t(
                    m,
                    v.decl_id(),
                    text("`coinductive` keyword can only be used to define predicates"),
                );
            }
        }
    }
    let all_user_level_names = first_header(&rs).level_names().clone();
    let is_unsafe = view0.modifiers().is_unsafe();
    let rs2 = rs.clone();
    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
        2,
        move |m, args| {
            let mut it = args.into_iter();
            let params = LArray::<Expr>::from_obj(it.next().expect("the parameters"));
            let ind_f_vars = LArray::<Expr>::from_obj(it.next().expect("the type variables"));
            mk_inductive_decl_core_body(
                m,
                &callback,
                &vars,
                &elabs,
                &rs2,
                &scope_level_names,
                &views,
                &view0,
                is_coinductive,
                &all_user_level_names,
                is_unsafe,
                params,
                ind_f_vars,
            )
            .map_err(|e| e.into_obj())
        },
    );
    with_inductive_local_decls(m, rs, k.into_obj())
}

#[allow(clippy::too_many_arguments)]
fn mk_inductive_decl_core_body(
    m: &mut TermM<'_>,
    callback: &Obj,
    vars: &LArray<Expr>,
    elabs: &LArray<InductiveElabStep1>,
    rs: &LArray<PreElabHeaderResult>,
    scope_level_names: &LList<Name>,
    views: &LArray<InductiveView>,
    view0: &InductiveView,
    is_coinductive: bool,
    all_user_level_names: &LList<Name>,
    is_unsafe: bool,
    params: LArray<Expr>,
    ind_f_vars: LArray<Expr>,
) -> R<Obj> {
    use lean_types::lean::elab::mutual_inductive::InductiveElabStep1Api;
    let f2 = ind_f_vars.clone();
    trace(m, ELAB_INDUCTIVE.get(), move || {
        let ms: Vec<MessageData> = f2
            .iter()
            .map(|x| crate::data::vocab::message_format::of_expr_port(x.clone()))
            .collect();
        cat(
            text("indFVars: "),
            crate::data::vocab::message::message_of_list(LList::from_vec(ms)),
        )
    })?;
    let rs2: LArray<ElabHeaderResult> = LArray::from_vec(
        rs.iter()
            .zip(ind_f_vars.iter())
            .map(|(r, f)| ElabHeaderResult::mk(r.clone(), f.clone()))
            .collect(),
    );
    let default_expr = || {
        use lean_types::init::prelude::InhabitedApi;
        crate::lean_globals::lean::expr::INST_INHABITED_EXPR
            .get()
            .default()
            .clone()
    };
    let mut ind_types: Vec<InductiveType> = Vec::new();
    let mut elabs2: Vec<InductiveElabStep2> = Vec::new();
    for (i, view) in views.iter().enumerate() {
        crate::elab::binders::add_local_var_info(
            m,
            view.decl_id().clone(),
            get_bang(&ind_f_vars, i, default_expr),
        )?;
        let r = get_bang(&rs2, i, || {
            crate::lean_globals::lean::elab::mutual_inductive::INST_INHABITED_ELAB_HEADER_RESULT_DEFAULT
                .get()
                .clone()
        });
        let e = get_bang(elabs, i, || {
            crate::lean_globals::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_ELAB_STEP1_DEFAULT
                .get()
                .clone()
        });
        let elab2 = with_deprecation_context_from_attrs(m, view.modifiers().attrs(), |m| {
            Closure::from_obj(e.elab_ctors().clone())
                .call(
                    m,
                    vec![
                        rs2.clone().into_obj(),
                        r.clone().into_obj(),
                        params.clone().into_obj(),
                    ],
                )
                .map_err(Exception::from_obj)
        })?;
        let elab2 = InductiveElabStep2::from_obj(elab2);
        let pre = r.to_pre_elab_header_result();
        ind_types.push(InductiveType::mk(
            pre.view_().decl_name().clone(),
            pre.r#type().clone(),
            elab2.ctors().clone(),
            false,
            false,
            false,
            false,
            false,
        ));
        elabs2.push(elab2);
    }
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
    let mut its = Vec::with_capacity(ind_types.len());
    for t in ind_types {
        its.push(instantiate_m_vars_at_inductive(m, t)?);
    }
    let ind_types = LList::from_vec(its);
    let num_explicit_params = fixed_indices_to_params(
        m.inner_mut(),
        nat(params.len()),
        ind_types.clone(),
        ind_f_vars.clone(),
    )?;
    let nep = nat_usize(&num_explicit_params);
    trace(m, ELAB_INDUCTIVE.get(), move || {
        crate::m!("numExplicitParams: ", nep)
    })?;
    let elabs2 = LArray::from_vec(elabs2);
    let (cb, es2, its2, sln, auln, vs, v0, fvs, ps, rs3) = (
        callback.clone(),
        elabs2.clone(),
        ind_types.clone(),
        scope_level_names.clone(),
        all_user_level_names.clone(),
        views.clone(),
        view0.clone(),
        ind_f_vars.clone(),
        params.clone(),
        rs2.clone(),
    );
    with_used_t(
        m,
        elabs2.clone(),
        vars.clone(),
        ind_types,
        move |m, vars| {
            with_used_body(
                m,
                &cb,
                &es2,
                its2.clone(),
                &sln,
                &auln,
                &vs,
                &v0,
                &fvs,
                &ps,
                &rs3,
                is_coinductive,
                is_unsafe,
                nep,
                vars,
            )
        },
    )
}

#[allow(clippy::too_many_arguments)]
fn with_used_body(
    m: &mut TermM<'_>,
    callback: &Obj,
    elabs2: &LArray<InductiveElabStep2>,
    ind_types: LList<InductiveType>,
    scope_level_names: &LList<Name>,
    all_user_level_names: &LList<Name>,
    views: &LArray<InductiveView>,
    view0: &InductiveView,
    ind_f_vars: &LArray<Expr>,
    params: &LArray<Expr>,
    rs: &LArray<ElabHeaderResult>,
    is_coinductive: bool,
    is_unsafe: bool,
    num_explicit_params: usize,
    vars: LArray<Expr>,
) -> R<Obj> {
    use lean_types::lean::util::collect_level_m_vars::{State as LMVarsState, StateApi as _};
    let num_vars = vars.len();
    let num_params = num_vars + num_explicit_params;
    let ind_types = update_params(m, vars.clone(), ind_types)?;
    let mut its = Vec::new();
    for t in ind_types.iter() {
        its.push(instantiate_m_vars_at_inductive(m, t.clone())?);
    }
    let ind_types = LList::from_vec(its);
    crate::elab_decl::mutual_inductive::ensure_no_unassigned_m_vars_at_inductives(m, &ind_types)?;
    let (its2, es2, vs2, fvs2) = (
        ind_types.clone(),
        elabs2.clone(),
        views.clone(),
        ind_f_vars.clone(),
    );
    let ind_types: LList<InductiveType> = term::without_exporting_when(m, true, move |m| {
        use lean_types::init::prelude::InhabitedApi;
        let mut lmvars: LMVarsState =
            crate::lean_globals::lean::util::collect_level_m_vars::INST_INHABITED_STATE
                .get()
                .default()
                .clone();
        for ind_type in its2.iter() {
            lmvars = crate::data::util::collect_level_mvars::collect_level_mvars(
                lmvars,
                ind_type.r#type().clone(),
            );
        }
        let es3 = es2.clone();
        let (r, lmvars) =
            lean_obj::monad::StateLayer::run(lmvars, m.inner_mut().reborrow(), |sm| {
                for e in es3.iter() {
                    Closure::from_obj(e.collect_extra_header_lm_vars().clone())
                        .call(sm, Vec::new())
                        .map_err(Exception::from_obj)?;
                }
                Ok::<(), Exception>(())
            });
        r?;
        let type_lm_var_ids = lmvars.result().clone();
        let infer_result = infer_resulting_universe(
            m,
            &vs2,
            nat(num_params),
            its2.clone(),
            fvs2.clone(),
            type_lm_var_ids.clone(),
        )?;
        propagate_universes_to_constructors(
            m,
            nat(num_params),
            its2.clone(),
            infer_result.clone(),
        )?;
        level_m_var_to_param_at_inductives(m, its2.clone(), type_lm_var_ids, infer_result.clone())?;
        resulting_universe_result_assign(m.inner_mut(), infer_result)?;
        let mut out = Vec::new();
        for t in its2.iter() {
            out.push(instantiate_m_vars_at_inductive(m, t.clone())?);
        }
        Ok(LList::from_vec(out))
    })?;
    let (its3, es3, vs3) = (ind_types.clone(), elabs2.clone(), views.clone());
    term::without_exporting_when(m, true, move |m| {
        for e in es3.iter() {
            Closure::from_obj(e.finalize_term_elab().clone())
                .call(m, Vec::new())
                .map_err(Exception::from_obj)?;
        }
        crate::elab_decl::mutual_inductive::ensure_no_unassigned_level_m_vars_at_inductives(
            m,
            &vs3,
            its3.clone(),
        )?;
        check_resulting_universes(m, vs3.clone(), &es3, nat(num_params), its3.clone())?;
        Ok(unit())
    })?;
    let used_level_names = collect_level_params_in_inductive(&ind_types);
    let ind_types = infer_inductive_flags(m, num_params, &ind_f_vars, ind_types)?;
    let r = crate::elab::decl_util::sort_decl_level_params(
        scope_level_names,
        all_user_level_names.clone(),
        &used_level_names,
    );
    use lean_types::init::prelude::ExceptView;
    match r.view() {
        ExceptView::Error { a0 } => {
            use lean_types::init::data::format::basic::{Format, FormatApi};
            let msg = crate::data::vocab::message::message_of_format(Format::text(a0.clone()));
            throw_error_at_t(m, view0.decl_id(), msg)
        }
        ExceptView::Ok { a0 } => {
            let ctx = AddAndFinalizeContext::mk(
                views.clone(),
                elabs2.clone(),
                ind_f_vars.clone(),
                vars,
                a0.clone(),
                nat(num_vars),
                nat(num_params),
                ind_types,
                is_unsafe,
                rs.clone(),
                params.clone(),
                is_coinductive,
            );
            Closure::from_obj(callback.clone())
                .call(m, vec![ctx.into_obj()])
                .map_err(Exception::from_obj)
        }
        _ => unreachable!(),
    }
}

/// `withElaboratedHeaders vars elabs k`: the headers elaborated under the declaration's universe
/// names, then `k vars elabs rs scopeLevelNames`.
#[lean_obj::lean_export("_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.withElaboratedHeaders", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn with_elaborated_headers(
    m: &mut TermM<'_>,
    vars: LArray<Expr>,
    elabs: LArray<InductiveElabStep1>,
    k: Obj,
) -> R<Obj> {
    use lean_types::lean::elab::mutual_inductive::InductiveElabStep1Api;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
    let ctx = TermContextApi::with_save_rec_app_syntax(m.ctx().clone(), false);
    m.with_ctx(&ctx, move |m| {
        let views: LArray<InductiveView> =
            LArray::from_vec(elabs.iter().map(|e| e.view_().clone()).collect());
        let view0 = get_bang(&views, 0, || {
            crate::lean_globals::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_VIEW_DEFAULT
                .get()
                .clone()
        });
        let scope_level_names = crate::elab::term::term_elab_m::get_level_names(m)?;
        inductive_elab_step1_check_level_names(m, &views)?;
        let all_user_level_names = view0.level_names().clone();
        let rf = view0.r#ref().clone();
        with_ref(m, &rf, move |m| {
            let (aul, vs) = (all_user_level_names.clone(), views.clone());
            let (x, _scope_x) = crate::elab::scoped::scoped_monadic_fn::<
                lean_types::monad::TermFamily,
            >(0, move |m, _| {
                let rs = elab_headers(m, vs.clone()).map_err(|e| e.into_obj())?;
                crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)
                    .map_err(|e| e.into_obj())?;
                elab_header_result_check_level_names(m, &rs).map_err(|e| e.into_obj())?;
                let aul2 = aul.clone();
                trace(m, ELAB_INDUCTIVE.get(), move || {
                    let ms: Vec<MessageData> = aul2
                        .iter()
                        .map(|n| crate::data::vocab::message::message_of_name(n.clone()))
                        .collect();
                    cat(
                        text("level names: "),
                        crate::data::vocab::message::message_of_list(LList::from_vec(ms)),
                    )
                })
                .map_err(|e| e.into_obj())?;
                Closure::from_obj(k.clone()).call(
                    m,
                    vec![
                        vars.clone().into_obj(),
                        elabs.clone().into_obj(),
                        rs.into_obj(),
                        scope_level_names.clone().into_obj(),
                    ],
                )
            });
            crate::elab::term::term_elab_m::with_level_names(m, all_user_level_names, x.into_obj())
        })
    })
}

/// `mkInductiveDecl vars elabs`: the headers, then the core with `addAndFinalizeInductiveDecl`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.mkInductiveDecl",
    boxed
)]
pub fn mk_inductive_decl(
    m: &mut TermM<'_>,
    vars: LArray<Expr>,
    elabs: LArray<InductiveElabStep1>,
) -> R<FinalizeContext> {
    let (k, _scope_k) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(4, |m, args| {
            let mut it = args.into_iter();
            let vars = LArray::<Expr>::from_obj(it.next().expect("vars"));
            let elabs = LArray::<InductiveElabStep1>::from_obj(it.next().expect("elabs"));
            let rs = LArray::<PreElabHeaderResult>::from_obj(it.next().expect("rs"));
            let scope_level_names = LList::<Name>::from_obj(it.next().expect("scope level names"));
            let (callback, _scope_callback) = crate::elab::scoped::scoped_monadic_fn::<
                lean_types::monad::TermFamily,
            >(1, |m, args| {
                let ctx =
                    AddAndFinalizeContext::from_obj(args.into_iter().next().expect("context"));
                add_and_finalize_inductive_decl(m, ctx)
                    .map(|r| r.into_obj())
                    .map_err(|e| e.into_obj())
            });
            mk_inductive_decl_core(m, callback.into_obj(), vars, elabs, rs, scope_level_names)
                .map_err(|e| e.into_obj())
        });
    let r = with_elaborated_headers(m, vars, elabs, k.into_obj())?;
    Ok(FinalizeContext::from_obj(r))
}

static_names! {
    EQ_NAME = "Eq";
    HEQ_NAME = "HEq";
    PUNIT_NAME = "PUnit";
    PROD_NAME = "Prod";
    NAT_NAME = "Nat";
}

/// `mkAuxConstructions declNames`: `casesOn`, `recOn`, `ctorIdx`, the constructor eliminators,
/// `noConfusion`, `below` and `brecOn`, as far as the environment has their prerequisites.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.mkAuxConstructions",
    boxed
)]
pub fn mk_aux_constructions(m: &mut TermM<'_>, decl_names: &LArray<Name>) -> R<()> {
    use crate::core::rt::CoreOps;
    let env = m.inner().inner().env();
    let has = |n: &Name| crate::env::environment::contains(env.clone(), n.clone(), true);
    let has_eq = has(EQ_NAME.get());
    let has_heq = has(HEQ_NAME.get());
    let has_unit = has(PUNIT_NAME.get());
    let has_prod = has(PROD_NAME.get());
    let has_nat = has(NAT_NAME.get());
    for n in decl_names.iter() {
        let mm = m.inner_mut();
        // `casesOn` first, so that `mkRecOn` can reuse it (Lean/Elab/MutualInductive.lean).
        if has_unit {
            crate::meta_match::constructions::cases_on::exports::mk_cases_on(mm, n.clone())?;
        }

        crate::meta_match::constructions::rec_on::exports::mk_rec_on(mm, n.clone())?;

        if has_nat {
            crate::meta_match::constructions::ctor_idx::exports::mk_ctor_idx(mm, n.clone())?;
        }
        if has_nat {
            crate::meta_match::constructions::ctor_elim::exports::mk_ctor_elim(mm, n.clone())?;
        }
        if has_unit && has_eq && has_heq {
            crate::meta_match::constructions::no_confusion::exports::mk_no_confusion(
                mm,
                n.clone(),
            )?;
        }
        if has_unit && has_prod {
            crate::meta_match::constructions::b_rec_on::exports::mk_below(mm, n.clone())?;
        }
    }
    for n in decl_names.iter() {
        if has_unit && has_prod {
            crate::meta_match::constructions::b_rec_on::exports::mk_b_rec_on(
                m.inner_mut(),
                n.clone(),
            )?;
        }
    }
    Ok(())
}

/// `elabInductiveViews vars elabs`: the inductive declaration added and compiled, then its
/// auxiliary constructions, `sizeOf` instances, `below` and injectivity theorems.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.elabInductiveViews",
    boxed
)]
pub fn elab_inductive_views(
    m: &mut TermM<'_>,
    vars: LArray<Expr>,
    elabs: LArray<InductiveElabStep1>,
) -> R<FinalizeContext> {
    use lean_types::lean::elab::mutual_inductive::{CtorViewApi, InductiveElabStep1Api};
    let e0 = get_bang(&elabs, 0, || {
        crate::lean_globals::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_ELAB_STEP1_DEFAULT
            .get()
            .clone()
    });
    let view0 = e0.view_().clone();
    let rf = view0.r#ref().clone();
    let decl_name0 = view0.decl_name().clone();
    with_decl_name_t(m, decl_name0, move |m| {
        let (rf, view0, vars, elabs) = (rf.clone(), view0.clone(), vars.clone(), elabs.clone());
        with_ref(m, &rf, move |m| {
            let is_exporting = !crate::core::private_name::is_private_name(view0.decl_name());
            term::with_exporting(m, is_exporting, move |m| {
                let res = mk_inductive_decl(m, vars.clone(), elabs.clone())?;
                let names: LArray<Name> = LArray::from_vec(
                    elabs
                        .iter()
                        .map(|e| e.view_().decl_name().clone())
                        .collect(),
                );
                crate::env::core_m_ops::compile_decls(
                    m.inner_mut().inner_mut(),
                    names.clone(),
                    true,
                )?;
                let private_ctor = view0
                    .ctors()
                    .iter()
                    .any(|c| crate::core::private_name::is_private_name(c.decl_name()));
                let (names2, v0, es) = (names.clone(), view0.clone(), elabs.clone());
                term::without_exporting_when(m, private_ctor, move |m| {
                    mk_aux_constructions(m, &names2)?;
                    if !v0.is_class() {
                        crate::meta_match::size_of::exports::mk_size_of_instances(
                            m.inner_mut(),
                            v0.decl_name().clone(),
                        )?;
                        crate::meta_match::ind_pred_below::exports::mk_below(
                            m.inner_mut(),
                            v0.decl_name().clone(),
                        )?;
                        for e in es.iter() {
                            crate::meta::injective::exports::mk_injective_theorems(
                                m.inner_mut(),
                                e.view_().decl_name().clone(),
                            )?;
                        }
                    }
                    Ok(unit())
                })?;
                for e in elabs.iter() {
                    let core = m.inner_mut().inner_mut();
                    crate::env::core_m_ops::core_enable_realizations_for_const(
                        core,
                        e.view_().decl_name().clone(),
                    )?;
                    for ctor in e.view_().ctors().iter() {
                        crate::env::core_m_ops::core_enable_realizations_for_const(
                            m.inner_mut().inner_mut(),
                            ctor.decl_name().clone(),
                        )?;
                    }
                }
                Ok(res)
            })
        })
    })
}

/// `Term.forEachExprWithExposedLevelMVars e fun e' => throwError (msg e' (← exposeLevelMVars t))`:
/// the first subterm with an exposed universe metavariable reported.
fn throw_at_exposed_level_mvars(
    m: &mut TermM<'_>,
    e: Expr,
    t: Expr,
    head: MessageData,
    tail: &'static str,
) -> R<()> {
    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, args| {
            let e2 = Expr::from_obj(args.into_iter().next().expect("an expression"));
            let exposed =
                crate::elab::term::term_elab_m::expose_level_mvars(m.inner_mut(), t.clone())
                    .map_err(|e| e.into_obj())?;
            let msg = cat(
                cat(
                    cat(
                        head.clone(),
                        crate::data::vocab::message_format::indent_expr_port(e2),
                    ),
                    text(tail),
                ),
                crate::data::vocab::message_format::indent_expr_port(exposed),
            );
            throw_error::<_, Obj>(m, msg).map_err(|e| e.into_obj())
        },
    );
    crate::elab::term::term_elab_m::for_each_expr_with_exposed_level_mvars(m, e, k.into_obj())?;
    Ok(())
}

/// `ensureNoUnassignedLevelMVarsAtInductives views indTypes`: no universe metavariable left in the
/// types and constructors (logged through their error infos, else reported at an expression).
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.ensureNoUnassignedLevelMVarsAtInductives",
    boxed
)]
pub fn ensure_no_unassigned_level_m_vars_at_inductives(
    m: &mut TermM<'_>,
    views: &LArray<InductiveView>,
    ind_types: LList<InductiveType>,
) -> R<()> {
    use lean_types::init::prelude::InhabitedApi;
    use lean_types::lean::elab::mutual_inductive::CtorViewApi;
    use lean_types::lean::util::collect_level_m_vars::StateApi as _;
    let mut lmvars = crate::lean_globals::lean::util::collect_level_m_vars::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    for ind_type in ind_types.iter() {
        lmvars = crate::data::util::collect_level_mvars::collect_level_mvars(
            lmvars,
            ind_type.r#type().clone(),
        );
        for ctor in ind_type.ctors().iter() {
            lmvars = crate::data::util::collect_level_mvars::collect_level_mvars(
                lmvars,
                ctor.r#type().clone(),
            );
        }
    }
    let pending = lmvars.result().clone();
    if pending.is_empty() {
        return Ok(());
    }
    if crate::elab::term::term_elab_m::log_unassigned_level_mvars_using_error_infos(m, &pending)? {
        return Err(crate::elab::exception::abort_command_exception());
    }
    let has_errors = m
        .inner()
        .inner()
        .with_state(|s| crate::data::vocab::message::has_errors(s.messages()));
    if has_errors {
        return Err(crate::elab::exception::abort_command_exception());
    }
    for (view, ind_type) in views.iter().zip(ind_types.iter()) {
        let rf = view.r#ref().clone();
        let (view, ind_type) = (view.clone(), ind_type.clone());
        with_ref(m, &rf, move |m| {
            throw_at_exposed_level_mvars(
                m,
                ind_type.r#type().clone(),
                ind_type.r#type().clone(),
                crate::m!(
                    "Inductive type declaration `",
                    view.decl_name().clone(),
                    "` contains universe level metavariables at the expression"
                ),
                "\nin the type",
            )?;
            for (ctor_view, ctor) in view.ctors().iter().zip(ind_type.ctors().iter()) {
                let crf = ctor_view.r#ref().clone();
                let (cv, ct) = (ctor_view.clone(), ctor.r#type().clone());
                with_ref(m, &crf, move |m| {
                    let (ctx, args, ctype) = term::forall_telescope_ctx(m.inner_mut(), ct, false)?;
                    term::with_meta_ctx(m, &ctx, |m| {
                        for arg in args.iter() {
                            let arg_ty = crate::meta::infer_type::exports::infer_type_imp(
                                m.inner_mut(),
                                arg.clone(),
                            )?;
                            throw_at_exposed_level_mvars(
                                m,
                                arg_ty.clone(),
                                arg_ty,
                                crate::m!(
                                    "Constructor field `",
                                    arg.clone(),
                                    "` of `",
                                    cv.decl_name().clone(),
                                    "` contains universe level metavariables at the expression"
                                ),
                                "\nin its type",
                            )?;
                        }
                        throw_at_exposed_level_mvars(
                            m,
                            ctype.clone(),
                            ctype,
                            crate::m!(
                                "Constructor `",
                                cv.decl_name().clone(),
                                "` contains universe level metavariables at the expression"
                            ),
                            "\nin the type",
                        )
                    })
                })?;
            }
            Ok(())
        })?;
    }
    Ok(())
}

/// `elabFlatInductiveViews vars elabs`: the coinductive block's flat inductive (recursive
/// occurrences as parameters) added and compiled, then its auxiliary constructions.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.elabFlatInductiveViews",
    boxed
)]
pub fn elab_flat_inductive_views(
    m: &mut TermM<'_>,
    vars: LArray<Expr>,
    elabs: LArray<InductiveElabStep1>,
) -> R<()> {
    use lean_types::lean::elab::mutual_inductive::{CtorViewApi, InductiveElabStep1Api};
    let e0 = get_bang(&elabs, 0, || {
        crate::lean_globals::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_ELAB_STEP1_DEFAULT
            .get()
            .clone()
    });
    let view0 = e0.view_().clone();
    let rf = view0.r#ref().clone();
    let decl_name0 = view0.decl_name().clone();
    with_decl_name_t(m, decl_name0, move |m| {
        let (rf, view0, vars, elabs) = (rf.clone(), view0.clone(), vars.clone(), elabs.clone());
        with_ref(m, &rf, move |m| {
            let is_exporting = !crate::core::private_name::is_private_name(view0.decl_name());
            term::with_exporting(m, is_exporting, move |m| {
                let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<
                    lean_types::monad::TermFamily,
                >(4, |m, args| {
                    let mut it = args.into_iter();
                    let vars = LArray::<Expr>::from_obj(it.next().expect("vars"));
                    let elabs = LArray::<InductiveElabStep1>::from_obj(it.next().expect("elabs"));
                    let rs = LArray::<PreElabHeaderResult>::from_obj(it.next().expect("rs"));
                    let sln = LList::<Name>::from_obj(it.next().expect("scope level names"));
                    let (callback, _scope_callback) = crate::elab::scoped::scoped_monadic_fn::<
                        lean_types::monad::TermFamily,
                    >(1, |m, args| {
                        use lean_types::lean::elab::mutual_inductive::AddAndFinalizeContextApi;
                        let c = AddAndFinalizeContext::from_obj(
                            args.into_iter().next().expect("context"),
                        );
                        crate::elab_decl::mutual_inductive::mk_flat_inductive(
                            m,
                            c.views().clone(),
                            c.ind_f_vars().clone(),
                            c.level_params().clone(),
                            c.num_vars().clone(),
                            c.num_params().clone(),
                            c.ind_types().clone(),
                        )
                        .map(|()| lean_obj::Obj::boxed(0))
                        .map_err(|e| e.into_obj())
                    });
                    mk_inductive_decl_core(m, callback.into_obj(), vars, elabs, rs, sln)
                        .map_err(|e| e.into_obj())
                });
                with_elaborated_headers(m, vars.clone(), elabs.clone(), k.into_obj())?;
                let names: LArray<Name> = LArray::from_vec(
                    elabs
                        .iter()
                        .map(|e| e.view_().decl_name().clone())
                        .collect(),
                );
                crate::env::core_m_ops::compile_decls(
                    m.inner_mut().inner_mut(),
                    names.clone(),
                    true,
                )?;
                let private_ctor = view0
                    .ctors()
                    .iter()
                    .any(|c| crate::core::private_name::is_private_name(c.decl_name()));
                let names2 = names.clone();
                term::without_exporting_when(m, private_ctor, move |m| {
                    mk_aux_constructions(m, &names2)?;
                    Ok(unit())
                })?;
                for e in elabs.iter() {
                    crate::env::core_m_ops::core_enable_realizations_for_const(
                        m.inner_mut().inner_mut(),
                        e.view_().decl_name().clone(),
                    )?;
                }
                Ok(unit())
            })
        })
    })?;
    Ok(())
}

/// `addTermInfoViews views`: the term info of the types and their constructors (after the
/// docstrings, so hovers show them).
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.addTermInfoViews",
    boxed
)]
pub fn add_term_info_views(m: &mut TermM<'_>, views: LArray<InductiveView>) -> R<()> {
    let (x, _scope_x) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            (|| -> R<()> {
                use lean_types::lean::elab::mutual_inductive::CtorViewApi;
                for view in views.iter() {
                    let c = mk_const_with_level_params(m.inner_mut(), view.decl_name().clone())?;
                    crate::elab::term::term_elab_m::add_term_info_prime(
                        m,
                        view.decl_id().clone(),
                        c,
                        lean_types::Option::none(),
                        lean_types::Option::none(),
                        Name::anonymous(),
                        true,
                        false,
                    )?;
                    for ctor in view.ctors().iter() {
                        if slean_init::core_data::init::prelude::syntax_get_pos_q(
                            ctor.decl_id(),
                            true,
                        )
                        .get()
                        .is_some()
                        {
                            let c = mk_const_with_level_params(
                                m.inner_mut(),
                                ctor.decl_name().clone(),
                            )?;
                            crate::elab::term::term_elab_m::add_term_info_prime(
                                m,
                                ctor.decl_id().clone(),
                                c,
                                lean_types::Option::none(),
                                lean_types::Option::none(),
                                Name::anonymous(),
                                true,
                                false,
                            )?;
                            crate::env::core_m_ops::core_enable_realizations_for_const(
                                m.inner_mut().inner_mut(),
                                ctor.decl_name().clone(),
                            )?;
                        }
                    }
                }
                Ok(())
            })()
            .map(|()| unit())
            .map_err(|e| e.into_obj())
        });
    crate::elab::info_tree::main::with_save_info_context_term(m, |m| {
        lean_obj::closure::Closure::from_obj(x.into_obj())
            .call(m, vec![])
            .map_err(Exception::from_obj)
    })?;
    Ok(())
}

/// `Term.withDeclName name x` (the compiled original: the reader update, the parent declaration's
/// info context and the auxiliary-name generator).
fn with_decl_name_t<T: Value>(
    m: &mut TermM<'_>,
    name: Name,
    x: impl Fn(&mut TermM<'_>) -> R<T> + 'static,
) -> R<T> {
    let (k, _scope_k) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            x(m).map(|v| v.into_obj()).map_err(|e| e.into_obj())
        });
    let r = crate::elab::term::term_elab_m::with_decl_name(m, name, k.into_obj())?;
    Ok(T::from_obj(r))
}

/// `liftTermElabM x` in `CommandElabM` (the compiled original, with a Rust continuation).
fn lift_term_elab_m<T: Value>(
    m: &mut lean_types::monad::CommandM<'_>,
    x: impl Fn(&mut TermM<'_>) -> R<T> + 'static,
) -> R<T> {
    let (k, _scope_k) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            x(m).map(|v| v.into_obj()).map_err(|e| e.into_obj())
        });
    let r = crate::elab::command::lift_term_elab_m(m, k.into_obj())?;
    Ok(T::from_obj(r))
}

/// `applyDerivingHandlers views`: each `deriving` class's handlers, once per class, over the
/// types of the block that derive it.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.applyDerivingHandlers",
    boxed
)]
pub fn apply_deriving_handlers(
    m: &mut lean_types::monad::CommandM<'_>,
    views: &LArray<InductiveView>,
) -> R<()> {
    use lean_types::lean::elab::deriving::basic::DerivingClassViewApi;
    // `processed : NameSet`, only tested for membership.
    let mut processed: Vec<Name> = Vec::new();
    for view in views.iter() {
        for class_view in view.deriving_classes().iter() {
            let cv = class_view.clone();
            let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<
                lean_types::monad::CoreFamily,
            >(0, move |m, _| {
                crate::tactic::elab::deriving::basic::exports::get_class_name(m, cv.clone())
                    .map(|n| n.into_obj())
                    .map_err(|e| e.into_obj())
            });
            let class_name: Name =
                ::lean_obj::retype(crate::elab::command::lift_core_m(m, k.into_obj())?);
            if !processed
                .iter()
                .any(|n| lean_types::externs::init::prelude::name_beq(n, &class_name))
            {
                processed.push(class_name);
                let mut decl_names = Vec::new();
                for view2 in views.iter() {
                    if view2.deriving_classes().iter().any(|cv2| {
                        slean_init::core_data::init::meta::defs::syntax_struct_eq(
                            cv2.cls().raw(),
                            class_view.cls().raw(),
                        )
                    }) {
                        decl_names.push(view2.decl_name().clone());
                    }
                }
                crate::tactic::elab::deriving::basic::exports::apply_handlers(
                    m,
                    class_view.clone(),
                    LArray::from_vec(decl_names),
                )?;
            }
        }
    }
    Ok(())
}

/// `elabInductiveViewsPostprocessing views`: deriving handlers, docstrings, the
/// `afterCompilation` attributes and the term info of the block.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.elabInductiveViewsPostprocessing",
    boxed
)]
pub fn elab_inductive_views_postprocessing(
    m: &mut lean_types::monad::CommandM<'_>,
    views: LArray<InductiveView>,
) -> R<()> {
    use lean_types::lean::elab::mutual_inductive::CtorViewApi;
    let view0 = get_bang(&views, 0, || {
        crate::lean_globals::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_VIEW_DEFAULT
            .get()
            .clone()
    });
    let rf = view0.r#ref().clone();
    apply_deriving_handlers(m, &views)?;
    let decl_name0 = view0.decl_name().clone();
    lift_term_elab_m(m, move |m| -> R<Obj> {
        let (rf, views) = (rf.clone(), views.clone());
        with_decl_name_t(m, decl_name0.clone(), move |m| -> R<Obj> {
            let views = views.clone();
            with_ref(m, &rf, move |m| {
                for view in views.iter() {
                    let v = view.clone();
                    with_ref(m, view.decl_id(), move |m| {
                        if let Some(doc) = v.doc_string_q().get() {
                            crate::doc::doc_string::add::add_doc_string(
                                m,
                                v.decl_name().clone(),
                                v.binders().clone(),
                                doc.clone(),
                            )?;
                        }
                        Ok(())
                    })?;
                    for ctor in view.ctors().iter() {
                        let c = ctor.clone();
                        with_ref(m, ctor.decl_id(), move |m| {
                            if let Some(doc) = c.modifiers().doc_string_q().get() {
                                crate::doc::doc_string::add::add_doc_string(
                                    m,
                                    c.decl_name().clone(),
                                    c.binders().clone(),
                                    doc.clone(),
                                )?;
                            }
                            Ok(())
                        })?;
                    }
                }
                for view in views.iter() {
                    let v = view.clone();
                    with_ref(m, view.decl_id(), move |m| {
                        crate::elab::term::term_elab_m::apply_attributes_at(
                            m,
                            v.decl_name().clone(),
                            v.modifiers().attrs().clone(),
                            lean_types::lean::attributes::AttributeApplicationTime::from_repr(lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation
                                as u8),
                        )?;
                        Ok(())
                    })?;
                }
                add_term_info_views(m, views.clone())?;
                Ok(unit())
            })
        })
    })?;
    Ok(())
}

/// `withMCtx mctx x` in `TermElabM`: `x` under `mctx`, the previous metavariable context restored
/// afterwards (also on error).
fn with_mctx<T>(
    m: &mut TermM<'_>,
    mctx: lean_types::lean::metavar_context::MetavarContext,
    x: impl FnOnce(&mut TermM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::meta::basic::StateApi as MetaStateApi;
    let saved = m.inner().with_state(|s| s.mctx().clone());
    m.inner_mut().state().update(|s| s.with_mctx(mctx));
    let r = x(m);
    m.inner_mut().state().update(|s| s.with_mctx(saved));
    r
}

/// `elabInductiveViewsFinalize views res`: computed fields, then the elaborators' `prefinalize`
/// steps, the `afterTypeChecking` attributes and the `finalize` steps, in the final local context.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.elabInductiveViewsFinalize",
    boxed
)]
pub fn elab_inductive_views_finalize(
    m: &mut lean_types::monad::CommandM<'_>,
    views: LArray<InductiveView>,
    res: FinalizeContext,
) -> R<()> {
    use lean_types::lean::elab::mutual_inductive::{
        FinalizeContextApi, InductiveElabStep2Api, InductiveElabStep3, InductiveElabStep3Api,
    };
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    apply_computed_fields(m, &views)?;
    lift_term_elab_m(m, move |m| -> R<Obj> {
        let (views, res) = (views.clone(), res.clone());
        with_mctx(m, res.mctx().clone(), move |m| {
            let ctx = MetaContextApi::with_local_instances(
                MetaContextApi::with_lctx(m.inner().ctx().clone(), res.lctx().clone()),
                res.local_insts().clone(),
            );
            with_meta_ctx(m, &ctx, move |m| {
                let mut finalizers = Vec::new();
                for e in res.elabs().iter() {
                    let r = Closure::from_obj(e.prefinalize().clone())
                        .call(
                            m,
                            vec![
                                res.level_params().clone().into_obj(),
                                res.params().clone().into_obj(),
                                res.replace_ind_f_vars().clone(),
                            ],
                        )
                        .map_err(Exception::from_obj)?;
                    finalizers.push(InductiveElabStep3::from_obj(r));
                }
                for view in views.iter() {
                    let v = view.clone();
                    with_ref(m, view.decl_id(), move |m| {
                        crate::elab::term::term_elab_m::apply_attributes_at(
                            m,
                            v.decl_name().clone(),
                            v.modifiers().attrs().clone(),
                            lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
                        )?;
                        Ok(())
                    })?;
                }
                for f in finalizers.iter() {
                    Closure::from_obj(f.finalize().clone())
                        .call(m, Vec::new())
                        .map_err(Exception::from_obj)?;
                }
                Ok(unit())
            })
        })
    })?;
    Ok(())
}

static_names! {
    PARSER_TERM_SORT = "Lean.Parser.Term.sort";
    PARSER_LEVEL_HOLE = "Lean.Parser.Level.hole";
}

/// `elabHeadersAux views i acc`: the headers of `views[i:]` (parameters and resulting type),
/// with the types' own names forbidden as auto-bound implicits.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.elabHeadersAux",
    boxed
)]
pub fn elab_headers_aux(
    m: &mut TermM<'_>,
    views: LArray<InductiveView>,
    i: Nat,
    acc: LArray<PreElabHeaderResult>,
) -> R<LArray<PreElabHeaderResult>> {
    let vs = views.clone();
    let (pred, _scope_pred) = crate::elab::scoped::scoped_fn(1, move |args| {
        let n = Name::from_obj(args.into_iter().next().expect("a name"));
        let r = vs
            .iter()
            .any(|v| lean_types::externs::init::prelude::name_beq(v.short_decl_name(), &n));
        Obj::boxed(r as usize)
    });
    let (k, _scope_k) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            elab_headers_aux_body(m, views.clone(), i.clone(), acc.clone())
                .map(|v| v.into_obj())
                .map_err(|e| e.into_obj())
        });
    let r = crate::elab::term::term_elab_m::with_auto_bound_implicit_forbidden_pred_as::<Obj>(
        m,
        pred.into_obj(),
        k.into_obj(),
    )?;
    Ok(LArray::from_obj(r))
}

fn elab_headers_aux_body(
    m: &mut TermM<'_>,
    views: LArray<InductiveView>,
    i: Nat,
    acc: LArray<PreElabHeaderResult>,
) -> R<LArray<PreElabHeaderResult>> {
    let idx = i.to_u64().map_or(usize::MAX, |n| n as usize);
    let Some(view) = views.get(idx).cloned() else {
        return Ok(acc);
    };
    let rf = view.r#ref().clone();
    let attrs = view.modifiers().attrs().clone();
    let (v2, acc2) = (view.clone(), acc.clone());
    let acc = with_ref(m, &rf, move |m| {
        with_deprecation_context_from_attrs(m, &attrs, move |m| {
            let (view, acc) = (v2.clone(), acc2.clone());
            let (cont, _scope_cont) = crate::elab::scoped::scoped_monadic_fn::<
                lean_types::monad::TermFamily,
            >(1, move |m, args| {
                let params =
                    LArray::<Expr>::from_obj(args.into_iter().next().expect("the parameters"));
                elab_header_params(m, &view, &acc, params)
                    .map(|v| v.into_obj())
                    .map_err(|e| e.into_obj())
            });
            let binders = args(v2.binders());
            let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<
                lean_types::monad::TermFamily,
            >(0, move |m, _| {
                crate::elab::binders::elab_binders(m, binders.clone(), cont.clone().into_obj())
                    .map_err(|e| e.into_obj())
            });
            let r = crate::elab::term::term_elab_m::with_auto_bound_implicit(m, k.into_obj())?;
            Ok(LArray::<PreElabHeaderResult>::from_obj(r))
        })
    })?;
    elab_headers_aux(m, views, Nat::from_u64(idx as u64 + 1), acc)
}

/// The `elabBinders` continuation of `elabHeadersAux`: the resulting type, then the header.
fn elab_header_params(
    m: &mut TermM<'_>,
    view: &InductiveView,
    acc: &LArray<PreElabHeaderResult>,
    params: LArray<Expr>,
) -> R<LArray<PreElabHeaderResult>> {
    use lean_types::lean::elab::mutual_inductive::PreElabHeaderResultApi;
    let v2 = view.clone();
    let (k, _scope_k) =
        crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
            elab_header_type(m, &v2)
                .map(|(t, n)| Prod::new(t, Nat::from_u64(n as u64)).into_obj())
                .map_err(|e| e.into_obj())
        });
    let p: Prod<Expr, Nat> = ::lean_obj::retype(
        crate::elab::term::term_elab_m::with_auto_bound_implicit(m, k.into_obj())?,
    );
    let ty = p.fst().clone();
    let pos = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(view.decl_id(), true);
    let params = crate::elab::term::term_elab_m::add_auto_bound_implicits(m, &params, pos)?;
    let (ps, t2) = (params.clone(), ty.clone());
    trace(m, ELAB_INDUCTIVE.get(), move || {
        let items: Vec<MessageData> = ps
            .iter()
            .map(|p| crate::data::vocab::message_format::of_expr_port(p.clone()))
            .collect();
        crate::m!(
            "header params: ",
            crate::data::vocab::message::message_of_list(lean_types::ListApi::from_vec(items)),
            ", type: ",
            crate::data::vocab::message_format::of_expr_port(t2)
        )
    })?;
    let level_names = crate::elab::term::term_elab_m::get_level_names(m)?;
    let ty = crate::meta::binding::exports::mk_forall_fvars(
        m.inner_mut(),
        &params,
        ty,
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )?;
    let r = PreElabHeaderResult::mk(
        view.clone(),
        level_names,
        Nat::from_u64(params.len() as u64),
        ty,
        params,
    );
    Ok(acc.clone().push(r))
}

/// The resulting type of a header (`Sort _` when omitted), with its auto-bound indices.
fn elab_header_type(m: &mut TermM<'_>, view: &InductiveView) -> R<(Expr, usize)> {
    let type_stx = match view.type_q().get() {
        Some(t) => t.clone(),
        None => {
            let rf = m.inner().inner().ctx().r#ref().clone();
            let info = slean_init::core_data::init::prelude::source_info_from_ref(&rf, false);
            let hole = slean_init::core_data::init::prelude::syntax_node1(
                info.clone(),
                PARSER_LEVEL_HOLE.get().clone(),
                Syntax::atom(info.clone(), LString::new("_")),
            );
            let null = slean_init::core_data::init::prelude::syntax_node1(
                info.clone(),
                name_of("null"),
                hole,
            );
            slean_init::core_data::init::prelude::syntax_node2(
                info.clone(),
                PARSER_TERM_SORT.get().clone(),
                Syntax::atom(info, LString::new("Sort")),
                null,
            )
        }
    };
    let ty = crate::elab::term::term_elab_m::elab_type(m, type_stx.clone())?;
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
    let ty = term::instantiate_mvars(m.inner_mut(), ty);
    let pos =
        match slean_init::core_data::init::prelude::syntax_get_tail_pos_q(view.binders(), true)
            .get()
        {
            Some(p) => lean_types::Option::some(p.clone()),
            None => {
                slean_init::core_data::init::prelude::syntax_get_tail_pos_q(view.decl_id(), true)
            }
        };
    let indices = crate::elab::term::term_elab_m::add_auto_bound_implicits(m, &LArray::new(), pos)?;
    let ty = crate::meta::binding::exports::mk_forall_fvars(
        m.inner_mut(),
        &indices,
        ty,
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )?;
    let hint = || {
        crate::data::vocab::message::message_hint_prime(text(
            "Examples of valid sorts include `Type _`, `Sort _`, and `Prop`",
        ))
    };
    if view.allow_indices() {
        if !crate::meta::infer_type::exports::is_type_former_type(m.inner_mut(), ty.clone())? {
            let msg = cat(
                text("Invalid resulting type: Expected a sort or an indexed family of sorts"),
                hint(),
            );
            return throw_error_at(m, &type_stx, msg);
        }
    } else {
        let w = crate::meta::meta_basic::exports::whnf_d(m.inner_mut(), ty.clone())?;
        if !matches!(w.view(), ExprView::Sort { .. }) {
            let msg = cat(text("Invalid resulting type: Expected a sort"), hint());
            return throw_error_at(m, &type_stx, msg);
        }
    }
    Ok((ty, indices.len()))
}

/// `Expr.forEachWhere p f e stopWhenVisited` in `MetaM` (`Lean.Util.ForEachExprWhere.visit`):
/// `f` on each subterm satisfying `p`, once per structurally distinct term, with the original's
/// pointer cache of 8191 slots deciding which shared subterms are skipped.
fn for_each_where(
    m: &mut MetaM<'_>,
    e: &Expr,
    p: &dyn Fn(&Expr) -> bool,
    f: &mut dyn FnMut(&mut MetaM<'_>, &Expr) -> R<()>,
    stop_when_visited: bool,
) -> R<()> {
    const CACHE_SIZE: usize = 8192 - 1;
    struct State {
        visited: Vec<Option<Expr>>,
        checked: std::collections::HashMap<u64, Vec<Expr>>,
    }
    fn go(
        m: &mut MetaM<'_>,
        st: &mut State,
        e: &Expr,
        p: &dyn Fn(&Expr) -> bool,
        f: &mut dyn FnMut(&mut MetaM<'_>, &Expr) -> R<()>,
        stop: bool,
    ) -> R<()> {
        let h = e.as_obj().addr();
        let i = h % CACHE_SIZE;
        if st.visited[i]
            .as_ref()
            .is_some_and(|k| k.as_obj().addr() == h)
        {
            return Ok(());
        }
        st.visited[i] = Some(e.clone());
        if p(e) {
            let bucket = st
                .checked
                .entry(crate::data::vocab::expr::hash(e))
                .or_default();
            if !bucket
                .iter()
                .any(|x| slean_leanobj::expr_eq::expr_eqv(x, e))
            {
                bucket.push(e.clone());
                f(m, e)?;
                if stop {
                    return Ok(());
                }
            }
        }
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                let (d, b) = (binder_type.clone(), body.clone());
                go(m, st, &d, p, f, stop)?;
                go(m, st, &b, p, f, stop)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let (t, v, b) = (r#type.clone(), value.clone(), body.clone());
                go(m, st, &t, p, f, stop)?;
                go(m, st, &v, p, f, stop)?;
                go(m, st, &b, p, f, stop)
            }
            ExprView::App { r#fn, arg } => {
                let (g, a) = (r#fn.clone(), arg.clone());
                go(m, st, &g, p, f, stop)?;
                go(m, st, &a, p, f, stop)
            }
            ExprView::Mdata { expr, .. } => {
                let b = expr.clone();
                go(m, st, &b, p, f, stop)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = r#struct.clone();
                go(m, st, &b, p, f, stop)
            }
            _ => Ok(()),
        }
    }
    let mut st = State {
        visited: vec![None; CACHE_SIZE],
        checked: std::collections::HashMap::new(),
    };
    go(m, &mut st, e, p, f, stop_when_visited)
}

/// `computeFixedIndexBitMask numParams indType indFVars`: which positions of the inductive's arity
/// are fixed indices (the same variable in every constructor's result and recursive occurrence).
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.computeFixedIndexBitMask",
    boxed
)]
pub fn compute_fixed_index_bit_mask(
    m: &mut MetaM<'_>,
    num_params: Nat,
    ind_type: InductiveType,
    ind_fvars: LArray<Expr>,
) -> R<LArray<lean_types::Boxed<bool>>> {
    let arity = get_arity(m, ind_type.clone())?;
    let np = num_params.to_u64().map_or(usize::MAX, |n| n as usize);
    let ar = arity.to_u64().map_or(usize::MAX, |n| n as usize);
    if ar <= np {
        return Ok(LArray::from_vec(vec![lean_types::Boxed::new(false); ar]));
    }
    let mut mask: Vec<bool> = vec![false; np];
    mask.extend(std::iter::repeat_n(true, ar - np));
    let mask = std::rc::Rc::new(std::cell::RefCell::new(mask));
    for ctor in ind_type.ctors().iter() {
        let (ctx, xs, ty) =
            term::forall_telescope_reducing_ctx(m, ctor.r#type().clone(), false, false)?;
        let (mask, ind_fvars) = (mask.clone(), ind_fvars.clone());
        m.with_ctx(&ctx, move |m| -> R<()> {
            let type_args = crate::data::vocab::expr::get_app_args(ty);
            let default_expr = || {
                use lean_types::init::prelude::InhabitedApi;
                crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                    .get()
                    .default()
                    .clone()
            };
            for i in np..ar {
                let fixed = i < xs.len()
                    && slean_leanobj::expr_eq::expr_eqv(
                        &get_bang(&xs, i, default_expr),
                        &get_bang(&type_args, i, default_expr),
                    );
                if !fixed {
                    let mut mk = mask.borrow_mut();
                    if i < mk.len() {
                        mk[i] = false;
                    }
                }
            }
            for x in xs.iter().skip(np) {
                let x_type = crate::meta::infer_type::exports::infer_type_imp(m, x.clone())?;
                let ifv = ind_fvars.clone();
                let cond = move |e: &Expr| {
                    let head = crate::data::vocab::expr::get_app_fn(e);
                    ifv.iter()
                        .any(|f| slean_leanobj::expr_eq::expr_eqv(&head, f))
                };
                let (mask, type_args) = (mask.clone(), type_args.clone());
                let mut visit = move |_m: &mut MetaM<'_>, e: &Expr| -> R<()> {
                    let e_args = crate::data::vocab::expr::get_app_args(e.clone());
                    let mut mk = mask.borrow_mut();
                    let mut reset = |i: usize| {
                        if i < mk.len() {
                            mk[i] = false;
                        }
                    };
                    for i in np..e_args.len() {
                        if i >= type_args.len() {
                            reset(i);
                        } else if !slean_leanobj::expr_eq::expr_eqv(
                            &get_bang(&e_args, i, default_expr),
                            &get_bang(&type_args, i, default_expr),
                        ) {
                            reset(i);
                        }
                    }
                    for i in e_args.len()..ar {
                        reset(i);
                    }
                    Ok(())
                };
                for_each_where(m, &x_type, &cond, &mut visit, true)?;
            }
            Ok(())
        })?;
    }
    let out = mask
        .borrow()
        .iter()
        .map(|b| lean_types::Boxed::new(*b))
        .collect();
    Ok(LArray::from_vec(out))
}

static_names! {
    PARSER_TERM_EXPLICIT_BINDER = "Lean.Parser.Term.explicitBinder";
    PARSER_TERM_IMPLICIT_BINDER = "Lean.Parser.Term.implicitBinder";
    PARSER_TERM_STRICT_IMPLICIT_BINDER = "Lean.Parser.Term.strictImplicitBinder";
    PARSER_TERM_INST_BINDER = "Lean.Parser.Term.instBinder";
    IDENT_KIND = "ident";
}

/// `typelessBinder? stx`: the identifiers and binder kind of a binder without a type (`(x y)`,
/// `{x}`, `⦃x⦄`, `[x]`), as the quotation patterns check them.
#[lean_obj::lean_export("_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.typelessBinder?")]
pub fn typeless_binder_q(
    stx: Syntax,
) -> LOption<
    Prod<
        LArray<lean_types::init::prelude::TSyntax>,
        lean_types::Boxed<lean_types::lean::expr::BinderInfo>,
    >,
> {
    match typeless_binder(&stx) {
        Some((ids, bi)) => LOption::some(Prod::new(
            LArray::from_vec(
                ids.iter()
                    .map(|i| lean_types::init::prelude::TSyntax::from_obj(i.clone().into_obj()))
                    .collect(),
            ),
            lean_types::Boxed::new(bi),
        )),
        None => LOption::none(),
    }
}

fn typeless_binder(stx: &Syntax) -> Option<(LArray<Syntax>, lean_types::lean::expr::BinderInfo)> {
    use lean_types::lean::expr::BinderInfo;
    let of_kind = |s: &Syntax, k: &Name| is_of_kind(s, k);
    let arg = |i: usize| arg(stx, i);
    if of_kind(stx, PARSER_TERM_EXPLICIT_BINDER.get()) {
        if is_node_of_null(&arg(2), 0) && is_node_of_null(&arg(3), 0) {
            return Some((args(&arg(1)), BinderInfo::Default));
        }
        return None;
    }
    if of_kind(stx, PARSER_TERM_IMPLICIT_BINDER.get()) {
        if is_node_of_null(&arg(2), 0) {
            return Some((args(&arg(1)), BinderInfo::Implicit));
        }
        return None;
    }
    if of_kind(stx, PARSER_TERM_STRICT_IMPLICIT_BINDER.get()) {
        if is_node_of_null(&arg(2), 0) {
            return Some((args(&arg(1)), BinderInfo::StrictImplicit));
        }
        return None;
    }
    if of_kind(stx, PARSER_TERM_INST_BINDER.get()) {
        let id = arg(2);
        if is_node_of_null(&arg(1), 0) && of_kind(&id, IDENT_KIND.get()) {
            return Some((LArray::from_vec(vec![id]), BinderInfo::InstImplicit));
        }
        return None;
    }
    None
}

/// `elabParamInfoUpdates params binders maybeParam` in `TermElabM`: the leading typeless binders
/// that only name header parameters become binder-kind overrides; the rest of the binders are
/// returned.
pub(crate) fn elab_param_info_updates(
    m: &mut TermM<'_>,
    params: &LArray<Expr>,
    binders: &LArray<Syntax>,
    maybe_param: &dyn Fn(&mut TermM<'_>, lean_types::lean::expr::FVarId) -> R<bool>,
) -> R<(
    LArray<Syntax>,
    lean_types::lean_std::data::hash_map::basic::HashMap<
        Expr,
        Prod<Syntax, lean_types::Boxed<lean_types::lean::expr::BinderInfo>>,
    >,
)> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use slean_rt::containers::hash_map::HashMapExt;
    type Overrides = lean_types::lean_std::data::hash_map::basic::HashMap<
        Expr,
        Prod<Syntax, lean_types::Boxed<lean_types::lean::expr::BinderInfo>>,
    >;
    let mut overrides = Overrides::empty();
    let rest = |i: usize| LArray::from_vec(binders.iter().skip(i).cloned().collect());
    for i in 0..binders.len() {
        let Some((ids, bi)) = typeless_binder(&binders.get(i).cloned().expect("in bounds")) else {
            return Ok((rest(i), overrides));
        };
        let lctx = m.inner().ctx().lctx().clone();
        let decls: Vec<lean_types::lean::local_context::LocalDecl> = ids
            .iter()
            .filter_map(|id| {
                crate::data::vocab::local_context::find_from_user_name_q(&lctx, &get_id(id))
                    .get()
                    .cloned()
            })
            .collect();
        let mut kept = Vec::new();
        for d in decls {
            if maybe_param(m, crate::data::vocab::local_context::fvar_id(&d))? {
                kept.push(d);
            }
        }
        if kept.len() != ids.len() {
            return Ok((rest(i), overrides));
        }
        for (decl, id) in kept.iter().zip(ids.iter()) {
            let e = crate::data::vocab::local_context::to_expr(decl.clone());
            crate::elab::term::term_elab_m::add_term_info_prime(
                m,
                id.clone(),
                e.clone(),
                lean_types::Option::none(),
                lean_types::Option::none(),
                Name::anonymous(),
                false,
                false,
            )?;
            if !params
                .iter()
                .any(|p| slean_leanobj::expr_eq::expr_eqv(p, &e))
            {
                use lean_types::init::data::format::basic::{Format, FormatApi};
                let msg = cat(
                    text(
                        "Only parameters appearing in the declaration header may have their binders kinds be overridden",
                    ),
                    crate::data::vocab::message::message_hint_prime(
                        crate::data::vocab::message::message_of_format(Format::text(LString::new(
                            "If this is not intended to be an override, use a binder with a type: for example, `(x : _)`",
                        ))),
                    ),
                );
                return throw_error_at(m, id, msg);
            }
            overrides = overrides.insert(e, Prod::new(id.clone(), lean_types::Boxed::new(bi)));
        }
    }
    Ok((LArray::new(), overrides))
}

/// `elabParamInfoUpdates` with the overrides map as an object (`(binders, overrides)`), the shape
/// the callers pass on.
pub(crate) fn elab_param_info_updates_obj(
    m: &mut TermM<'_>,
    params: LArray<Expr>,
    binders: LArray<Syntax>,
    maybe_param: &dyn Fn(&mut TermM<'_>, lean_types::lean::expr::FVarId) -> R<bool>,
) -> R<Prod<LArray<Syntax>, Obj>> {
    let (b, o) = elab_param_info_updates(m, &params, &binders, maybe_param)?;
    Ok(Prod::new(b, o.into_obj()))
}

/// The overrides map of `elabParamInfoUpdates`.
type ParamOverrides = lean_types::lean_std::data::hash_map::basic::HashMap<
    Expr,
    Prod<Syntax, lean_types::Boxed<lean_types::lean::expr::BinderInfo>>,
>;

/// The dictionaries and arguments of a generic `elabParamInfoUpdates` call, the closures' first
/// capture: `[Monad m, MonadError m, MonadLCtx m, MonadLiftT TermElabM m, params, binders,
/// maybeParam]`.
type EpiuCtx = LArray<Obj>;

fn epiu_monad(ctx: &EpiuCtx) -> lean_types::init::prelude::Monad<Obj> {
    lean_types::init::prelude::Monad::from_obj(ctx.get(0).cloned().expect("context"))
}

fn epiu_binders(ctx: &EpiuCtx) -> LArray<Syntax> {
    LArray::from_obj(ctx.get(5).cloned().expect("context"))
}

/// `(binders.extract i, overrides)`, returned.
fn epiu_return(ctx: &EpiuCtx, i: usize, overrides: ParamOverrides) -> Obj {
    let rest = LArray::from_vec(epiu_binders(ctx).iter().skip(i).cloned().collect());
    crate::meta::generic::monad_pure(&epiu_monad(ctx), Prod::new(rest, overrides).into_obj())
}

/// The loop of the generic `elabParamInfoUpdates` from binder `i` on, as an action of the monad.
fn epiu_go(ctx: EpiuCtx, i: usize, overrides: ParamOverrides) -> Obj {
    use lean_types::lean::local_context::MonadLCtxApi as _;
    let binders = epiu_binders(&ctx);
    if i >= binders.len() {
        return crate::meta::generic::monad_pure(
            &epiu_monad(&ctx),
            Prod::new(LArray::<Syntax>::new(), overrides).into_obj(),
        );
    }
    let Some((ids, bi)) = typeless_binder(&binders.get(i).cloned().expect("in bounds")) else {
        return epiu_return(&ctx, i, overrides);
    };
    let monad_lctx = lean_types::lean::local_context::MonadLCtx::<Obj>::from_obj(
        ctx.get(2).cloned().expect("context"),
    );
    let get_lctx = monad_lctx.get_l_ctx().clone();
    let k = Closure::from_fn_with(
        vec![
            ctx.clone().into_obj(),
            Nat::from_u64(i as u64).into_obj(),
            overrides.into_obj(),
            ids.into_obj(),
            lean_types::Boxed::new(bi).into_obj(),
        ],
        1,
        |caps, mut args| {
            let ctx = EpiuCtx::from_obj(caps[0].clone());
            let ids = LArray::<Syntax>::from_obj(caps[3].clone());
            let lctx =
                lean_types::lean::local_context::LocalContext::from_obj(args.pop().expect("lctx"));
            let decls: Vec<lean_types::lean::local_context::LocalDecl> = ids
                .iter()
                .filter_map(|id| {
                    crate::data::vocab::local_context::find_from_user_name_q(&lctx, &get_id(id))
                        .get()
                        .cloned()
                })
                .collect();
            let decls = LArray::from_vec(decls);
            let n = Nat::from_u64(decls.len() as u64);
            let p = Closure::from_fn_with(
                vec![ctx.get(6).cloned().expect("context")],
                1,
                |caps, mut args| {
                    let decl = lean_types::lean::local_context::LocalDecl::from_obj(
                        args.pop().expect("decl"),
                    );
                    Closure::cast_ref(&caps[0])
                        .apply1(crate::data::vocab::local_context::fvar_id(&decl).into_obj())
                },
            );
            let filtered = slean_init::core_data::init::data::array::basic::array_filter_m(
                epiu_monad(&ctx),
                p.into_obj(),
                ::lean_obj::retype(decls),
                &Nat::from_u64(0),
                &n,
            );
            let then = Closure::from_fn_with(caps.to_vec(), 1, |caps, mut args| {
                let ctx = EpiuCtx::from_obj(caps[0].clone());
                let i = Nat::cast_ref(&caps[1]).to_small().expect("small index");
                let overrides = ParamOverrides::from_obj(caps[2].clone());
                let ids = LArray::<Syntax>::from_obj(caps[3].clone());
                let decls = LArray::<lean_types::lean::local_context::LocalDecl>::from_obj(
                    args.pop().expect("decls"),
                );
                if decls.len() != ids.len() {
                    return epiu_return(&ctx, i, overrides);
                }
                epiu_inner(ctx, i, 0, decls, ids, caps[4].clone(), overrides)
            });
            crate::meta::generic::monad_bind(&epiu_monad(&ctx), filtered, then)
        },
    );
    crate::meta::generic::monad_bind(&epiu_monad(&ctx), get_lctx, k)
}

/// `for decl in decls, id in ids do ...` of the generic `elabParamInfoUpdates`, from pair `j` on,
/// then the rest of the binders.
fn epiu_inner(
    ctx: EpiuCtx,
    i: usize,
    j: usize,
    decls: LArray<lean_types::lean::local_context::LocalDecl>,
    ids: LArray<Syntax>,
    bi: Obj,
    overrides: ParamOverrides,
) -> Obj {
    use lean_types::init::prelude::MonadLiftTApi as _;
    if j >= decls.len().min(ids.len()) {
        return epiu_go(ctx, i + 1, overrides);
    }
    let decl = decls.get(j).cloned().expect("in bounds");
    let id = ids.get(j).cloned().expect("in bounds");
    let e = crate::data::vocab::local_context::to_expr(decl);
    // `Term.addTermInfo' id decl.toExpr`, lifted to the monad
    let info = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![id.clone().into_obj(), e.clone().into_obj()],
        0,
        |m, caps, _| {
            crate::elab::term::term_elab_m::add_term_info_prime(
                m,
                Syntax::from_obj(caps[0].clone()),
                Expr::from_obj(caps[1].clone()),
                LOption::none(),
                LOption::none(),
                Name::anonymous(),
                false,
                false,
            )
            .map(|_| Obj::boxed(0))
            .map_err(|e| e.into_obj())
        },
    );
    let lift = lean_types::init::prelude::MonadLiftT::<Obj, Obj>::from_obj(
        ctx.get(3).cloned().expect("context"),
    );
    let lifted = Closure::cast_ref(lift.monad_lift()).apply2(Obj::boxed(0), info.into_obj());
    let k = Closure::from_fn_with(
        vec![
            ctx.clone().into_obj(),
            Nat::from_u64(i as u64).into_obj(),
            Nat::from_u64(j as u64).into_obj(),
            decls.into_obj(),
            ids.into_obj(),
            bi,
            overrides.into_obj(),
            id.into_obj(),
            e.into_obj(),
        ],
        1,
        |caps, _| {
            use slean_rt::containers::hash_map::HashMapExt;
            let ctx = EpiuCtx::from_obj(caps[0].clone());
            let i = Nat::cast_ref(&caps[1]).to_small().expect("small index");
            let j = Nat::cast_ref(&caps[2]).to_small().expect("small index");
            let id = Syntax::from_obj(caps[7].clone());
            let e = Expr::from_obj(caps[8].clone());
            let params = LArray::<Expr>::from_obj(ctx.get(4).cloned().expect("context"));
            if !params
                .iter()
                .any(|p| slean_leanobj::expr_eq::expr_eqv(p, &e))
            {
                use lean_types::init::data::format::basic::{Format, FormatApi};
                let msg = cat(
                    text(
                        "Only parameters appearing in the declaration header may have their binders kinds be overridden",
                    ),
                    crate::data::vocab::message::message_hint_prime(
                        crate::data::vocab::message::message_of_format(Format::text(LString::new(
                            "If this is not intended to be an override, use a binder with a type: for example, `(x : _)`",
                        ))),
                    ),
                );
                return crate::env::exception::throw_error_at(
                    epiu_monad(&ctx),
                    lean_types::lean::exception::MonadError::from_obj(
                        ctx.get(1).cloned().expect("context"),
                    ),
                    id,
                    msg,
                );
            }
            let bi = caps[5].clone();
            let overrides = ParamOverrides::from_obj(caps[6].clone()).insert(
                e,
                Prod::new(
                    id,
                    lean_types::Boxed::<lean_types::lean::expr::BinderInfo>::from_obj(bi.clone()),
                ),
            );
            epiu_inner(
                ctx,
                i,
                j + 1,
                LArray::from_obj(caps[3].clone()),
                LArray::from_obj(caps[4].clone()),
                bi,
                overrides,
            )
        },
    );
    crate::meta::generic::monad_bind(&epiu_monad(&ctx), lifted, k)
}

/// `elabParamInfoUpdates params binders maybeParam` as an entry, generic in the monad (its
/// `Monad`, `MonadError`, `MonadLCtx` and `MonadLiftT TermElabM` dictionaries): the action that
/// runs the loop through the dictionaries.
#[lean_obj::lean_export("Lean.Elab.Command.elabParamInfoUpdates", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7))]
pub fn elab_param_info_updates_entry(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_monad_error: lean_types::lean::exception::MonadError<Obj>,
    inst_monad_lctx: lean_types::lean::local_context::MonadLCtx<Obj>,
    inst_lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    params: LArray<Expr>,
    binders: LArray<Syntax>,
    maybe_param: Obj,
) -> Obj {
    let ctx = LArray::from_vec(vec![
        inst_monad.into_obj(),
        inst_monad_error.into_obj(),
        inst_monad_lctx.into_obj(),
        inst_lift.into_obj(),
        params.into_obj(),
        binders.into_obj(),
        maybe_param,
    ]);
    use slean_rt::containers::hash_map::HashMapExt;
    epiu_go(ctx, 0, ParamOverrides::empty())
}

/// `accLevel u r rOffset typeLMVarIds`: the constraints of `u ≤ ?r + rOffset` on the state, or the
/// message of an inconsistent one (offsets are small: they fit an `i64`).
fn acc_level(
    u: &Level,
    r: &Level,
    r_offset: &Nat,
    type_lmvar_ids: &LArray<lean_types::lean::level::LevelMVarId>,
    acc: &mut AccLevelState,
) -> Result<(), MessageData> {
    use lean_types::lean::level::LevelView;
    fn go(
        u: &Level,
        r_offset: i64,
        r: &Level,
        ids: &LArray<lean_types::lean::level::LevelMVarId>,
        acc: &mut AccLevelState,
    ) -> Result<(), MessageData> {
        let push = |acc: &mut AccLevelState, l: Level| {
            *acc = acc_level_state_push(acc.clone(), l, lean_obj::Int::from_i64(r_offset));
        };
        match u.view() {
            LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
                let (a, b) = (a0.clone(), a1.clone());
                go(&a, r_offset, r, ids, acc)?;
                go(&b, r_offset, r, ids, acc)
            }
            LevelView::Param { .. } => {
                push(acc, u.clone());
                Ok(())
            }
            LevelView::Succ { a0 } => {
                let a = a0.clone();
                go(&a, r_offset - 1, r, ids, acc)
            }
            LevelView::Zero => {
                if r_offset < 0 {
                    push(acc, u.clone());
                }
                Ok(())
            }
            LevelView::Mvar { a0 } => {
                if slean_leanobj::level::level_eq(u, r) {
                    if r_offset < 0 {
                        let n = Nat::from_u64(r_offset.unsigned_abs());
                        return Err(crate::m!(
                            "Level inequality `",
                            crate::data::vocab::message_format::of_level(
                                crate::data::vocab::level::add_offset(r.clone(), n)
                            ),
                            " ≤ ",
                            crate::data::vocab::message_format::of_level(r.clone()),
                            "` is inconsistent."
                        ));
                    }
                } else if ids.iter().any(|id| level_mvar_id_eq(id, a0)) {
                    push(acc, u.clone());
                } else if r_offset < 0 {
                    push(
                        acc,
                        crate::lean_globals::lean::level::LEVEL_ZERO.get().clone(),
                    );
                }
                Ok(())
            }
            _ => unreachable!(),
        }
    }
    let n = crate::data::vocab::level::normalize(u);
    go(
        &n,
        r_offset.to_u64().map_or(i64::MAX, |v| v as i64),
        r,
        type_lmvar_ids,
        acc,
    )
}

fn level_mvar_id_eq(
    a: &lean_types::lean::level::LevelMVarId,
    b: &lean_types::lean::level::LevelMVarId,
) -> bool {
    use lean_types::lean::level::LevelMVarIdApi;
    lean_types::externs::init::prelude::name_beq(a.name(), b.name())
}

/// `accLevelAtCtor ctorParam r rOffset typeLMVarIds` (`StateT AccLevelState TermElabM`): the
/// constraints from the universe of a constructor argument.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.accLevelAtCtor",
    boxed
)]
pub fn acc_level_at_ctor(
    m: &mut TermM<'_>,
    ctor_param: Expr,
    r: Level,
    r_offset: Nat,
    type_lmvar_ids: &LArray<lean_types::lean::level::LevelMVarId>,
    s: AccLevelState,
) -> R<Prod<Obj, AccLevelState>> {
    let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), ctor_param.clone())?;
    let l = crate::meta::infer_type::exports::get_level(m.inner_mut(), ty)?;
    let u = term::instantiate_level_mvars(m.inner_mut(), l);
    let mut acc = s;
    match acc_level(&u, &r, &r_offset, &type_lmvar_ids, &mut acc) {
        Ok(()) => Ok(Prod::new(unit(), acc)),
        Err(msg) => {
            let msg = crate::m!(
                "Failed to infer universe level for resulting type due to the constructor argument `",
                crate::data::vocab::message_format::of_expr_port(ctor_param),
                "`: ",
                msg
            );
            throw_error(m, msg)
        }
    }
}

/// `collectUniverseConstraints views r rOffset numParams indTypes typeLMVarIds`: the level
/// constraints of every constructor argument after the parameters.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.collectUniverseConstraints",
    boxed
)]
pub fn collect_universe_constraints(
    m: &mut TermM<'_>,
    views: &LArray<InductiveView>,
    r: Level,
    r_offset: Nat,
    num_params: Nat,
    ind_types: LList<InductiveType>,
    type_lmvar_ids: LArray<lean_types::lean::level::LevelMVarId>,
) -> R<AccLevelState> {
    use slean_rt::containers::hash_map::HashMapExt;
    let mut acc = AccLevelState::mk(LHashMap::<Level, lean_obj::Int>::empty().into_obj());
    let np = num_params.to_u64().map_or(usize::MAX, |n| n as usize);
    for ind_type in ind_types.iter() {
        for ctor in ind_type.ctors().iter() {
            let (ctor_name, ctor_type) = (ctor.name().clone(), ctor.r#type().clone());
            let (r2, ro, ids, acc0) = (
                r.clone(),
                r_offset.clone(),
                type_lmvar_ids.clone(),
                acc.clone(),
            );
            acc = with_ctor_ref(m, &views, &ctor_name, move |m| {
                let (ctx, ctor_params, _) =
                    term::forall_telescope_reducing_ctx(m.inner_mut(), ctor_type, false, false)?;
                with_meta_ctx(m, &ctx, move |m| {
                    let mut acc = acc0;
                    for p in ctor_params.iter().skip(np) {
                        let res =
                            acc_level_at_ctor(m, p.clone(), r2.clone(), ro.clone(), &ids, acc)?;
                        acc = res.snd().clone();
                    }
                    Ok(acc)
                })
            })?;
        }
    }
    Ok(acc)
}

/// `ensureNoUnassignedMVarsAtInductives indTypes`: the unassigned metavariables of the types and
/// constructors are reported (aborting the command when any is).
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.ensureNoUnassignedMVarsAtInductives",
    boxed
)]
pub fn ensure_no_unassigned_m_vars_at_inductives(
    m: &mut TermM<'_>,
    ind_types: &LList<InductiveType>,
) -> R<()> {
    use lean_types::init::prelude::InhabitedApi;
    use lean_types::lean::util::collect_m_vars::StateApi as CollectMVarsStateApi;
    let mut mvars = crate::lean_globals::lean::util::collect_m_vars::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    for ind_type in ind_types.iter() {
        mvars = crate::data::util::collect_mvars::collect_mvars(mvars, ind_type.r#type().clone());
        for ctor in ind_type.ctors().iter() {
            mvars = crate::data::util::collect_mvars::collect_mvars(mvars, ctor.r#type().clone());
        }
    }
    let pending = mvars.result().clone();
    if crate::elab::term::term_elab_m::log_unassigned_using_error_infos(
        m,
        &pending,
        lean_types::Option::none(),
    )? {
        return Err(crate::elab::exception::abort_command_exception());
    }
    Ok(())
}

static_names! {
    CALL_SUFFIX = "call";
}

/// `withLocalDeclsDND decls k` in `MetaM`: one default-binder local per (name, type), each in the
/// context of the previous ones.
fn with_local_decls_dnd<T>(
    m: &mut MetaM<'_>,
    decls: &[(Name, Expr)],
    acc: Vec<Expr>,
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    let Some(((n, ty), rest)) = decls.split_first() else {
        return k(m, acc);
    };
    let (ctx, x) = term::local_decl_ctx(
        m,
        n.clone(),
        lean_types::lean::expr::BinderInfo::Default as u8,
        ty.clone(),
        0,
    )?;
    let mut acc = acc;
    acc.push(x);
    m.with_ctx(&ctx, move |m| with_local_decls_dnd(m, rest, acc, k))
}

/// `mkFlatInductive views indFVars levelParams numVars numParams indTypes`: the flat inductive of
/// a coinductive block, whose types take the recursive calls as extra parameters, added to the
/// environment.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.mkFlatInductive",
    boxed
)]
pub fn mk_flat_inductive(
    m: &mut TermM<'_>,
    views: LArray<InductiveView>,
    ind_fvars: LArray<Expr>,
    level_params: LList<Name>,
    num_vars: Nat,
    num_params: Nat,
    ind_types: LList<InductiveType>,
) -> R<()> {
    use lean_types::lean::elab::mutual_inductive::PreElabHeaderResultApi;
    let np = num_params.to_u64().map_or(usize::MAX, |n| n as usize);
    let names_and_types: Vec<(Name, Expr)> = ind_types
        .iter()
        .map(|t| {
            (
                slean_init::core_data::init::prelude::name_append(
                    t.name().clone(),
                    CALL_SUFFIX.get().clone(),
                ),
                t.r#type().clone(),
            )
        })
        .collect();
    let mut new_types: Vec<Expr> = Vec::new();
    for (_, ind_type) in names_and_types.iter() {
        let mm = m.inner_mut();
        let (ctx, ind_type_params, ind_type_body) =
            term::forall_bounded_telescope_ctx(mm, ind_type.clone(), Some(np), false, false)?;
        let nat2 = names_and_types.clone();
        let t = mm.with_ctx(&ctx, move |mm| -> R<Expr> {
            let mut applied: Vec<(Name, Expr)> = Vec::new();
            for (new_name, cur) in nat2.iter() {
                let (cctx, cur_params, cur_body) =
                    term::forall_bounded_telescope_ctx(mm, cur.clone(), Some(np), false, false)?;
                let ip = ind_type_params.clone();
                let replaced = mm.with_ctx(&cctx, move |_| -> R<Expr> {
                    Ok(crate::data::vocab::expr2::replace_fvars(
                        &cur_body,
                        &cur_params,
                        &ip,
                    ))
                })?;
                applied.push((new_name.clone(), replaced));
            }
            let (ip, body) = (ind_type_params.clone(), ind_type_body.clone());
            with_local_decls_dnd(mm, &applied, Vec::new(), &mut |mm, new_params| {
                let xs: Vec<Expr> = ip.iter().cloned().chain(new_params).collect();
                crate::meta::binding::exports::mk_forall_fvars(
                    mm,
                    &LArray::from_vec(xs),
                    body.clone(),
                    false,
                    true,
                    true,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )
            })
        })?;
        new_types.push(t);
    }
    let total = Nat::from_u64(np as u64 + views.len() as u64);
    let default_view = || {
        crate::lean_globals::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_VIEW_DEFAULT
            .get()
            .clone()
    };
    let rs: Vec<PreElabHeaderResult> = new_types
        .iter()
        .enumerate()
        .map(|(idx, t)| {
            PreElabHeaderResult::mk(
                get_bang(&views, idx, default_view),
                level_params.clone(),
                total.clone(),
                t.clone(),
                LArray::new(),
            )
        })
        .collect();
    let (views2, ind_fvars2, lps, ind_types2, new_types2, total2) = (
        views.clone(),
        ind_fvars.clone(),
        level_params.clone(),
        ind_types.clone(),
        LArray::from_vec(new_types),
        total.clone(),
    );
    let (x, _scope_x) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
        2,
        move |m, args| {
            let mut it = args.into_iter();
            let new_params = LArray::<Expr>::from_obj(it.next().expect("the parameters"));
            let new_ind_fvars = LArray::<Expr>::from_obj(it.next().expect("the new type fvars"));
            mk_flat_inductive_body(
                m,
                &views2,
                &ind_fvars2,
                &lps,
                num_vars.clone(),
                np,
                &ind_types2,
                &new_types2,
                total2.clone(),
                new_params,
                new_ind_fvars,
            )
            .map(|()| unit())
            .map_err(|e| e.into_obj())
        },
    );
    crate::elab_decl::mutual_inductive::with_inductive_local_decls(
        m,
        LArray::from_vec(rs),
        x.into_obj(),
    )?;
    Ok(())
}

/// The `withInductiveLocalDecls` continuation of `mkFlatInductive`.
#[allow(clippy::too_many_arguments)]
fn mk_flat_inductive_body(
    m: &mut TermM<'_>,
    views: &LArray<InductiveView>,
    ind_fvars: &LArray<Expr>,
    level_params: &LList<Name>,
    num_vars: Nat,
    np: usize,
    ind_types: &LList<InductiveType>,
    new_types: &LArray<Expr>,
    total: Nat,
    new_params: LArray<Expr>,
    new_ind_fvars: LArray<Expr>,
) -> R<()> {
    use lean_types::lean::declaration::{Constructor, Declaration, DeclarationApi};
    let nv = num_vars.to_u64().map_or(usize::MAX, |n| n as usize);
    let default_expr = || {
        use lean_types::init::prelude::InhabitedApi;
        crate::lean_globals::lean::expr::INST_INHABITED_EXPR
            .get()
            .default()
            .clone()
    };
    let first: LArray<Expr> = LArray::from_vec(new_params.iter().take(np).cloned().collect());
    let calls: LArray<Expr> = LArray::from_vec(new_params.iter().skip(np).cloned().collect());
    let mut out_types = Vec::new();
    for (idx, ind_type) in ind_types.iter().enumerate() {
        let mut ctors = Vec::new();
        for ctor in ind_type.ctors().iter() {
            let updated = crate::meta::basic_misc::exports::instantiate_forall(
                m.inner_mut(),
                ctor.r#type().clone(),
                &first,
            )?;
            let (ctx, ctor_args, ctor_body) =
                term::forall_telescope_ctx(m.inner_mut(), updated, false)?;
            let (nps, nifv) = (new_params.clone(), new_ind_fvars.clone());
            let updated = with_meta_ctx(m, &ctx, move |m| -> R<Expr> {
                if !(matches!(ctor_body.view(), ExprView::App { .. }) || np == 0) {
                    return throw_error(m, text("failed"));
                }
                let body_args: Vec<Expr> = crate::data::vocab::expr::get_app_args(ctor_body)
                    .iter()
                    .skip(np.saturating_sub(nv))
                    .cloned()
                    .collect();
                let head = get_bang(&nifv, idx, default_expr);
                let args: Vec<Expr> = nps.iter().cloned().chain(body_args).collect();
                let body = crate::data::vocab::expr::mk_app_n(head, &LArray::from_vec(args));
                crate::meta::binding::exports::mk_forall_fvars(
                    m.inner_mut(),
                    &ctor_args,
                    body,
                    false,
                    true,
                    true,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )
            })?;
            let updated = crate::elab_decl::mutual_inductive::replace_ind_f_vars(
                Nat::from_u64(np.saturating_sub(nv) as u64),
                ind_fvars,
                &calls,
                &updated,
            );
            let updated = crate::meta::binding::exports::mk_forall_fvars(
                m.inner_mut(),
                &new_params,
                updated,
                false,
                true,
                true,
                lean_types::lean::expr::BinderInfo::Implicit,
            )?;
            ctors.push(Constructor::mk(ctor.name().clone(), updated));
        }
        out_types.push(InductiveType::mk(
            ind_type.name().clone(),
            get_bang(new_types, idx, default_expr),
            ListApi::from_vec(ctors),
            ind_type.is_impredicative(),
            ind_type.is_k(),
            ind_type.has_projections(),
            ind_type.has_eta(),
            ind_type.has_large_elim(),
        ));
    }
    let ind_types = crate::elab_decl::mutual_inductive::replace_ind_f_vars_with_consts(
        m,
        views,
        &new_ind_fvars,
        level_params.clone(),
        num_vars,
        total.clone(),
        ListApi::from_vec(out_types),
        false,
    )?;
    let decl = Declaration::induct_decl(level_params.clone(), total, ind_types, false);
    crate::elab::term::term_elab_m::ensure_no_unassigned_mvars(m, decl.clone())?;
    crate::env::add_decl::add_decl(m.inner_mut().inner_mut(), decl, false)?;
    Ok(())
}

/// `trace[cls] msg` in `CommandElabM`: the class checked against the current scope's options
/// and the inherited trace options.
fn command_trace(
    m: &mut lean_types::monad::CommandM<'_>,
    cls: &Name,
    msg: impl FnOnce() -> MessageData,
) -> R<()> {
    use lean_types::lean::data::options::OptionsApi;
    use lean_types::lean::elab::command::scope::ScopeApi;
    let scope = crate::elab::command::get_scope(m)?;
    let opts = scope.opts().clone();
    if !opts.has_trace() {
        return Ok(());
    }
    let inherited = lean_obj::monad::LeanRef::<
        lean_types::lean_std::data::hash_set::basic::HashSet<Name>,
    >::new(
        crate::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS
            .get()
            .clone(),
    )
    .expect("inheritedTraceOptions is an IO.Ref")
    .get();
    if crate::data::util::trace::check_trace_option(&inherited, &opts, cls.clone()) {
        crate::elab::syntax::add_trace_cmd(m, &cls, msg())?;
    }
    Ok(())
}

/// `checkNoInductiveNameConflicts elabs isCoinductive`: no two types or constructors of the block
/// share a (user-facing) name.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.checkNoInductiveNameConflicts",
    boxed
)]
pub fn check_no_inductive_name_conflicts(
    m: &mut lean_types::monad::CommandM<'_>,
    elabs: &LArray<InductiveElabStep1>,
    is_coinductive: bool,
) -> R<()> {
    use lean_types::lean::elab::mutual_inductive::{CtorViewApi, InductiveElabStep1Api};
    let throw_errors_at = |m: &mut lean_types::monad::CommandM<'_>,
                           init: &Syntax,
                           cur: &Syntax,
                           msg: MessageData|
     -> R<()> {
        crate::core::rt::log::log_at(
            m,
            init,
            msg.clone(),
            lean_types::lean::message::MessageSeverity::Error,
            false,
        )?;
        crate::elab::syntax::throw_error_at_cmd::<()>(m, cur, msg)?;
        Ok(())
    };
    // `uniqueNames : Std.HashMap Name (Bool × Syntax)`, only looked up and inserted into.
    let mut unique: Vec<(Name, bool, Syntax)> = Vec::new();
    let find = |unique: &Vec<(Name, bool, Syntax)>, n: &Name| -> Option<(bool, Syntax)> {
        unique
            .iter()
            .find(|(k, _, _)| lean_types::externs::init::prelude::name_beq(k, n))
            .map(|(_, b, s)| (*b, s.clone()))
    };
    let insert = |unique: &mut Vec<(Name, bool, Syntax)>, n: Name, b: bool, s: Syntax| {
        if let Some(e) = unique
            .iter_mut()
            .find(|(k, _, _)| lean_types::externs::init::prelude::name_beq(k, &n))
        {
            *e = (n, b, s);
        } else {
            unique.push((n, b, s));
        }
    };
    let decl_string = if is_coinductive {
        "coinductive predicate"
    } else {
        "inductive type"
    };
    command_trace(m, ELAB_INDUCTIVE.get(), || {
        cat(
            text("declString: "),
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                decl_string,
            )),
        )
    })?;
    for e in elabs.iter() {
        let view = e.view_().clone();
        let type_decl_name =
            crate::core::private_name::private_to_user_name(view.decl_name().clone());
        if let Some((prev_is_type, prev_ref)) = find(&unique, &type_decl_name) {
            let kinds = if prev_is_type {
                format!("multiple {decl_string}s")
            } else {
                format!("an {decl_string} and a constructor")
            };
            let msg = crate::m!(
                "Cannot define ",
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    &kinds
                )),
                " with the same name `",
                type_decl_name.clone(),
                "`"
            );
            throw_errors_at(m, &prev_ref, view.decl_id(), msg)?;
        }
        insert(&mut unique, type_decl_name, true, view.decl_id().clone());
        for ctor in view.ctors().iter() {
            let ctor_name =
                crate::core::private_name::private_to_user_name(ctor.decl_name().clone());
            if let Some((prev_is_type, prev_ref)) = find(&unique, &ctor_name) {
                // The original's first message is a plain string literal, braces included.
                let kinds = if prev_is_type {
                    "an {declString} and a constructor"
                } else {
                    "multiple constructors"
                };
                let msg = crate::m!(
                    "Cannot define ",
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        kinds
                    )),
                    " with the same name `",
                    ctor_name.clone(),
                    "`"
                );
                throw_errors_at(m, &prev_ref, ctor.decl_id(), msg)?;
            }
            insert(&mut unique, ctor_name, false, ctor.decl_id().clone());
        }
    }
    Ok(())
}

/// `runTermElabM elabFn` in `CommandElabM`, with a Rust continuation over the section variables.
fn run_term_elab_m<T: Value>(
    m: &mut lean_types::monad::CommandM<'_>,
    x: impl Fn(&mut TermM<'_>, LArray<Expr>) -> R<T> + 'static,
) -> R<T> {
    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, args| {
            let vars = LArray::<Expr>::from_obj(args.into_iter().next().expect("the variables"));
            x(m, vars).map(|v| v.into_obj()).map_err(|e| e.into_obj())
        },
    );
    let r = crate::elab::command::run_term_elab_m(m, k.into_obj())?;
    Ok(T::from_obj(r))
}

/// `elabInductives inductives`: the elaboration of a block of inductive types (coinductive
/// predicates through their flat inductive).
#[lean_obj::lean_export("Lean.Elab.Command.elabInductives", boxed)]
pub fn elab_inductives(
    m: &mut lean_types::monad::CommandM<'_>,
    inductives: LArray<Prod<Modifiers, Syntax>>,
) -> R<()> {
    use lean_types::lean::elab::mutual_inductive::InductiveElabStep1Api;
    let ind2 = inductives.clone();
    let elabs: LArray<InductiveElabStep1> = run_term_elab_m(m, move |m, _| {
        let mut out = Vec::new();
        for p in ind2.iter() {
            out.push(crate::elab_decl::mutual_inductive::mk_inductive_view(
                m,
                p.fst().clone(),
                p.snd().clone(),
            )?);
        }
        Ok(LArray::from_vec(out))
    })?;
    let is_coinductive = elabs.iter().any(|e| e.view_().is_coinductive());
    crate::elab_decl::mutual_inductive::check_no_inductive_name_conflicts(
        m,
        &elabs,
        is_coinductive,
    )?;
    for e in elabs.iter() {
        check_valid_inductive_modifier(m, e.view_().modifiers())?;
    }
    let e2 = elabs.clone();
    lift_term_elab_m(m, move |m| -> R<Obj> {
        for e in e2.iter() {
            let view = e.view_().clone();
            let rf = view.r#ref().clone();
            term::with_ref(m, &rf, move |m| {
                crate::elab::term::term_elab_m::apply_attributes_at(
                    m,
                    view.decl_name().clone(),
                    view.modifiers().attrs().clone(),
                    lean_types::lean::attributes::AttributeApplicationTime::BeforeElaboration,
                )?;
                Ok(())
            })?;
        }
        Ok(unit())
    })?;
    if is_coinductive {
        let e2 = elabs.clone();
        run_term_elab_m(m, move |m, vars| -> R<Obj> {
            let flat: Vec<InductiveElabStep1> = e2
                .iter()
                .map(|e| {
                    let v = crate::elab_decl::mutual_inductive::update_view_with_functor_name(
                        e.view_().clone(),
                    );
                    e.clone().with_view_(v)
                })
                .collect();
            let flat = LArray::from_vec(flat);
            crate::elab_decl::mutual_inductive::elab_flat_inductive_views(m, vars, flat.clone())?;
            // `discard <| flatElabs.mapM fun e => MetaM.run' do mkSumOfProducts e.view.declName`
            for e in flat.iter() {
                use lean_types::lean::elab::mutual_inductive::InductiveViewApi as _;
                let n = e.view_().decl_name().clone();
                run_meta_default(m.inner_mut().inner_mut(), |mm| {
                    crate::meta::mk_iff::exports::mk_sum_of_products(mm, n).map(drop)
                })?;
            }
            let data: Vec<lean_types::lean::elab::coinductive::CoinductiveElabData> = flat
                .iter()
                .map(|e| {
                    crate::elab_decl::mutual_inductive::inductive_view_to_coinductive_elab(
                        e.clone(),
                    )
                })
                .collect();
            crate::elab_decl::coinductive::elab_coinductive(m, LArray::from_vec(data))?;
            Ok(unit())
        })?;
    } else {
        for e in elabs.iter() {
            if let Some(proof) = e.view_().monotonicity_q().get() {
                let msg = text(
                    "`monotonicity_by` is only allowed on `coinductive` predicates, or on `inductive` predicates in a `mutual` block together with a `coinductive` predicate",
                );
                crate::elab::syntax::throw_error_at_cmd::<()>(m, proof.raw(), msg)?;
            }
        }

        let e2 = elabs.clone();
        let res: FinalizeContext = run_term_elab_m(m, move |m, vars| {
            crate::elab_decl::mutual_inductive::elab_inductive_views(m, vars, e2.clone())
        })?;
        let views: Vec<InductiveView> = elabs.iter().map(|e| e.view_().clone()).collect();
        crate::elab_decl::mutual_inductive::elab_inductive_views_finalize(
            m,
            LArray::from_vec(views),
            res,
        )?;
    }
    let views: Vec<InductiveView> = elabs.iter().map(|e| e.view_().clone()).collect();
    crate::elab_decl::mutual_inductive::elab_inductive_views_postprocessing(
        m,
        LArray::from_vec(views),
    )?;
    Ok(())
}

/// `elabInductive modifiers stx`.
#[lean_obj::lean_export("Lean.Elab.Command.elabInductive", boxed)]
pub fn elab_inductive(
    m: &mut lean_types::monad::CommandM<'_>,
    modifiers: Modifiers,
    stx: Syntax,
) -> R<()> {
    crate::elab_decl::mutual_inductive::elab_inductives(
        m,
        LArray::from_vec(vec![Prod::new(modifiers, stx)]),
    )?;
    Ok(())
}

/// `elabMutualInductive elems`: a `mutual` block of inductive declarations (all `meta` or none).
#[lean_obj::lean_export("Lean.Elab.Command.elabMutualInductive", boxed)]
pub fn elab_mutual_inductive(
    m: &mut lean_types::monad::CommandM<'_>,
    elems: LArray<Syntax>,
) -> R<()> {
    let mut inductives = Vec::new();
    for stx in elems.iter() {
        let modifiers = crate::elab::decl_modifiers::elab_modifiers_cmd(
            m,
            lean_types::init::prelude::TSyntax::mk(arg(stx, 0)),
            false,
        )?;
        inductives.push(Prod::new(modifiers, arg(stx, 1)));
    }
    let any_meta = inductives
        .iter()
        .any(|p| crate::elab::decl_modifiers::modifiers_is_meta(p.fst()));
    let any_non_meta = inductives
        .iter()
        .any(|p| !crate::elab::decl_modifiers::modifiers_is_meta(p.fst()));
    if any_meta && any_non_meta {
        let msg = text(
            "A mix of `meta` and non-`meta` declarations in the same `mutual` block is not supported",
        );
        crate::elab::syntax::throw_error_cmd::<()>(m, msg)?;
    }
    crate::elab_decl::mutual_inductive::elab_inductives(m, LArray::from_vec(inductives))?;
    Ok(())
}

static_names! {
    REC_NAME = "rec";
}

/// An `IO` error lifted into `CoreM` (`liftIOCore`): an error at the current ref with the error's
/// text.
fn lift_io_error(m: &mut TermM<'_>, err: lean_types::init::system::io_error::Error) -> Exception {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    let rf = m.inner().inner().ctx().r#ref().clone();
    let msg = crate::data::vocab::message::message_of_format(Format::text(
        slean_init::system::init::system::io_error::to_string(err),
    ));
    Exception::error(rf, msg)
}

/// `addAuxRecs indTypes`: the auxiliary recursors the kernel added for nested inductives
/// (`I.rec_1`, ...) registered in the elaborator's environment.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.addAuxRecs",
    boxed
)]
pub fn add_aux_recs(m: &mut TermM<'_>, ind_types: &LList<InductiveType>) -> R<()> {
    use lean_types::lean::environment::AddConstAsyncResultApi;
    for ind_type in ind_types.iter() {
        let mut i: u64 = 1;
        loop {
            let aux_rec_name = slean_init::core_data::init::meta::defs::name_append_index_after(
                slean_init::core_data::init::prelude::name_append(
                    ind_type.name().clone(),
                    REC_NAME.get().clone(),
                ),
                Nat::from_u64(i),
            );
            let env = m.inner().inner().env();
            let kenv = crate::env::environment::to_kernel_env(env.clone());
            let Some(c) = crate::env::environment::kernel_find_q(kenv, aux_rec_name.clone())
                .get()
                .cloned()
            else {
                break;
            };
            let kind = lean_types::lean::environment::ConstantKind::Recursor;
            let res = match crate::env::environment::add_const_async(
                env,
                aux_rec_name,
                lean_types::lean::environment::ConstantKind::from_repr(kind as u8),
                LOption::some(lean_types::Boxed::new(kind)),
                true,
                true,
            ) {
                Ok(r) => r,
                Err(e) => return Err(lift_io_error(m, e)),
            };
            if let Err(e) = crate::env::environment::commit_const(
                res.clone(),
                res.async_env().clone(),
                LOption::some(c),
                LOption::none(),
            ) {
                return Err(lift_io_error(m, e));
            }
            if let Err(e) =
                crate::env::environment::commit_check_env(res.clone(), res.async_env().clone())
            {
                return Err(lift_io_error(m, e));
            }
            let main = res.main_env().clone();
            term::meta_modify_env(m.inner_mut(), move |_| main);
            i += 1;
        }
    }
    Ok(())
}

type LevelNatMap = lean_types::lean_std::data::hash_map::basic::HashMap<Level, Nat>;

/// `simplifyResultingUniverse u paramConst`: a level equivalent to `u` at infinity (constant
/// parts dominated by varying ones dropped), the form universe inference solves against.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.simplifyResultingUniverse",
    boxed
)]
pub fn simplify_resulting_universe(u: Level, param_const: bool) -> Level {
    use lean_types::lean::level::LevelView;
    use slean_rt::containers::hash_map::HashMapExt;
    let varies = move |l: &Level| {
        crate::data::vocab::level::has_mvar_ex(l.clone())
            || (!param_const && crate::data::vocab::level::has_param_ex(l.clone()))
    };
    let simp_acc = move |acc: LevelNatMap| -> LevelNatMap {
        if acc.fold(false, |b, l, _| b || varies(l)) {
            let (f, _scope_f) = crate::elab::scoped::scoped_fn(2, move |args| {
                let l = Level::from_obj(args.into_iter().next().expect("a level"));
                let keep = crate::data::vocab::level::has_mvar_ex(l.clone())
                    || (!param_const && crate::data::vocab::level::has_param_ex(l));
                Obj::boxed(keep as usize)
            });
            ::lean_obj::retype(
                slean_init::core_data::lean_std::data::hash_map::basic::hash_map_filter(
                    ::lean_obj::retype_ref(crate::lean_globals::lean::level::INST_B_EQ.get()),
                    ::lean_obj::retype_ref(crate::lean_globals::lean::level::INST_HASHABLE.get()),
                    f.into_obj(),
                    ::lean_obj::retype(acc),
                ),
            )
        } else {
            acc
        }
    };
    let germ_max = move |acc: LevelNatMap| -> Level {
        simp_acc(acc).fold(
            crate::lean_globals::lean::level::LEVEL_ZERO.get().clone(),
            |u, l, offset| {
                crate::data::vocab::level::mk_level_max_prime(
                    u,
                    crate::data::vocab::level::add_offset(l.clone(), offset.clone()),
                )
            },
        )
    };
    fn acc_insert(acc: LevelNatMap, u: Level, offset: Nat) -> LevelNatMap {
        let prev = acc.get(&u).cloned().unwrap_or_else(|| Nat::from_u64(0));
        let v = if prev >= offset { prev } else { offset };
        acc.insert(u, v)
    }
    fn simp(
        u: &Level,
        offset: Nat,
        acc: LevelNatMap,
        simp_acc: &dyn Fn(LevelNatMap) -> LevelNatMap,
        germ_max: &dyn Fn(LevelNatMap) -> Level,
    ) -> LevelNatMap {
        match u.view() {
            LevelView::Zero | LevelView::Mvar { .. } | LevelView::Param { .. } => {
                acc_insert(acc, u.clone(), offset)
            }
            LevelView::Succ { .. } => {
                let base = crate::data::vocab::level::get_level_offset(u);
                let off = nat_add(&offset, &crate::data::vocab::level::get_offset(u));
                simp(&base, off, acc, simp_acc, germ_max)
            }
            LevelView::Max { a0, a1 } => {
                let (a, b) = (a0.clone(), a1.clone());
                let acc = simp(&a, offset.clone(), acc, simp_acc, germ_max);
                simp(&b, offset, acc, simp_acc, germ_max)
            }
            LevelView::Imax { a0, a1 } => {
                let (a, b) = (a0.clone(), a1.clone());
                if crate::data::vocab::level::is_always_zero(&b) {
                    acc_insert(
                        acc,
                        crate::lean_globals::lean::level::LEVEL_ZERO.get().clone(),
                        offset,
                    )
                } else if crate::data::vocab::level::is_always_zero(&a)
                    || crate::data::vocab::level::is_never_zero(&b)
                {
                    let acc = simp(&a, offset.clone(), acc, simp_acc, germ_max);
                    simp(&b, offset, acc, simp_acc, germ_max)
                } else {
                    let zero = || Nat::from_u64(0);
                    let acca = simp(&a, zero(), LevelNatMap::empty(), simp_acc, germ_max);
                    let accb = simp(&b, zero(), LevelNatMap::empty(), simp_acc, germ_max);
                    let merged =
                        acca.fold(accb.clone(), |m, l, n| acc_insert(m, l.clone(), n.clone()));
                    let accab = simp_acc(merged);
                    let all = accab.fold(true, |ok, l, n| {
                        ok && match accb.get(l) {
                            Some(mm) => n <= mm,
                            None => false,
                        }
                    });
                    if all {
                        accb.fold(acc, |acc, l, n| {
                            acc_insert(acc, l.clone(), nat_add(n, &offset))
                        })
                    } else {
                        let imax = crate::data::vocab::level::mk_level_imax(
                            germ_max(acca),
                            germ_max(accb),
                        );
                        acc_insert(acc, imax, offset)
                    }
                }
            }
            _ => unreachable!(),
        }
    }
    let acc = simp(
        &u,
        Nat::from_u64(0),
        LevelNatMap::empty(),
        &simp_acc,
        &germ_max,
    );
    germ_max(acc)
}

/// `a + b` on level offsets (small: they fit a `u64`).
fn nat_add(a: &Nat, b: &Nat) -> Nat {
    let x = a.to_u64().unwrap_or(u64::MAX);
    let y = b.to_u64().unwrap_or(u64::MAX);
    Nat::from_u64(x.saturating_add(y))
}

/// `collectUsed indTypes` (`StateRefT CollectFVars.State MetaM`, state `r`): the free variables of
/// the inductive types and their constructors' types.
pub fn collect_used(
    m: &mut MetaM<'_>,
    ind_types: LList<InductiveType>,
    st: &lean_types::init::system::st::Ref<Obj, lean_types::lean::util::collect_f_vars::State>,
) -> R<()> {
    let r = st.as_obj().clone();
    use lean_types::lean::declaration::ConstructorApi;
    let collect = |m: &mut MetaM<'_>, e: Expr| {
        let e = term::instantiate_mvars(m, e);
        let cell = lean_obj::monad::LeanRef::<lean_types::lean::util::collect_f_vars::State>::new(
            r.clone(),
        )
        .expect("a StateRefT state");
        cell.modify(|used| crate::data::util::collect_fvars::collect_fvars(used, e));
    };
    for ind_type in ind_types.iter() {
        collect(m, ind_type.r#type().clone());
        for ctor in ind_type.ctors().iter() {
            collect(m, ctor.r#type().clone());
        }
    }
    Ok(())
}

/// `removeUnused elabs vars indTypes`: the local context without the variables of `vars` that
/// neither the inductive types nor the elaborators' `collectUsedFVars` use.
#[lean_obj::lean_export("_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.removeUnused", boxed, red_arg(x0 borrowed, x1 borrowed, x2, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn remove_unused(
    m: &mut TermM<'_>,
    elabs: &LArray<InductiveElabStep2>,
    vars: &LArray<Expr>,
    ind_types: LList<InductiveType>,
) -> R<
    Prod<
        lean_types::lean::local_context::LocalContext,
        Prod<LArray<lean_types::lean::metavar_context::LocalInstance>, LArray<Expr>>,
    >,
> {
    use lean_types::lean::elab::mutual_inductive::InductiveElabStep2Api;
    let r = lean_obj::monad::LeanRef::<lean_types::lean::util::collect_f_vars::State>::alloc(
        crate::meta::imports::collect_fvars_state_default(),
    );
    let r_obj = r.as_obj().clone();
    collect_used(
        m.inner_mut(),
        ind_types,
        &lean_types::init::system::st::Ref::from_obj(r_obj.clone()),
    )?;
    for e in elabs.iter() {
        Closure::from_obj(e.collect_used_f_vars().clone())
            .call(m.inner_mut(), vec![r_obj.clone()])
            .map_err(Exception::from_obj)?;
    }
    let used = r.get();
    crate::meta::collect_fvars::exports::remove_unused(m.inner_mut(), &vars, used)
}

/// `withUsed elabs vars indTypes k`: `k` with the used variables of `vars`, in the local context
/// without the unused ones.
#[lean_obj::lean_export("_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.withUsed", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn with_used(
    m: &mut TermM<'_>,
    elabs: &LArray<InductiveElabStep2>,
    vars: &LArray<Expr>,
    ind_types: LList<InductiveType>,
    k: Obj,
) -> R<Obj> {
    with_used_t(m, elabs.clone(), vars.clone(), ind_types, move |m, vars| {
        Closure::from_obj(k.clone())
            .call(m, vec![vars.into_obj()])
            .map_err(Exception::from_obj)
    })
}

fn with_used_t<T>(
    m: &mut TermM<'_>,
    elabs: LArray<InductiveElabStep2>,
    vars: LArray<Expr>,
    ind_types: LList<InductiveType>,
    k: impl FnOnce(&mut TermM<'_>, LArray<Expr>) -> R<T>,
) -> R<T> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let r = remove_unused(m, &elabs, &vars, ind_types)?;
    let (lctx, insts, vars) = (
        r.fst().clone(),
        r.snd().fst().clone(),
        r.snd().snd().clone(),
    );
    let ctx = MetaContextApi::with_local_instances(
        MetaContextApi::with_lctx(m.inner().ctx().clone(), lctx),
        insts,
    );
    term::with_meta_ctx(m, &ctx, move |m| k(m, vars))
}

static_names! {
    PARSER_CMD_DECL_MODIFIERS = "Lean.Parser.Command.declModifiers";
    PARSER_CMD_NONCOMPUTABLE = "Lean.Parser.Command.noncomputable";
    PARSER_CMD_PROTECTED = "Lean.Parser.Command.protected";
    PARSER_CMD_DECLARATION = "Lean.Parser.Command.declaration";
    PARSER_CMD_DEFINITION = "Lean.Parser.Command.definition";
    PARSER_CMD_DECL_ID = "Lean.Parser.Command.declId";
    PARSER_CMD_OPT_DECL_SIG = "Lean.Parser.Command.optDeclSig";
    PARSER_TERM_TYPE_SPEC = "Lean.Parser.Term.typeSpec";
    PARSER_CMD_DECL_VAL_EQNS = "Lean.Parser.Command.declValEqns";
    PARSER_TERM_MATCH_ALTS_WHERE_DECLS = "Lean.Parser.Term.matchAltsWhereDecls";
    PARSER_TERMINATION_SUFFIX = "Lean.Parser.Termination.suffix";
    PARSER_CMD_MUTUAL = "Lean.Parser.Command.mutual";
    ROOT_NAME = "_root_";
    OPT_GEN_MATCHER_CODE = "bootstrap.genMatcherCode";
    OPT_ELABORATING_COMPUTED_FIELDS = "elaboratingComputedFields";
}

/// The `declModifiers` pattern of `applyComputedFields`: `$[$doc]? $[$attrs]? $[$vis]?
/// $[protected%$tk]? $[noncomputable]?` (no `unsafe`, `partial` or `nonrec`), its optional parts.
fn match_computed_field_modifiers(
    stx: &Syntax,
) -> Option<(
    Option<Syntax>,
    Option<Syntax>,
    Option<Syntax>,
    Option<Syntax>,
)> {
    if !is_of_kind(stx, PARSER_CMD_DECL_MODIFIERS.get()) {
        return None;
    }
    let opt = |i: usize| -> Option<Option<Syntax>> {
        let a = arg(stx, i);
        if is_none(&a) {
            Some(None)
        } else if is_node_of_null(&a, 1) {
            Some(Some(arg(&a, 0)))
        } else {
            None
        }
    };
    let doc = opt(0)?;
    let attrs = opt(1)?;
    let vis = opt(2)?;
    let protected_tk = match opt(3)? {
        None => None,
        Some(p) => {
            if !is_of_kind(&p, PARSER_CMD_PROTECTED.get()) {
                return None;
            }
            Some(arg(&p, 0))
        }
    };
    if let Some(n) = opt(4)? {
        if !is_of_kind(&n, PARSER_CMD_NONCOMPUTABLE.get()) {
            return None;
        }
    }
    if !is_node_of_null(&arg(stx, 5), 0) || !is_node_of_null(&arg(stx, 6), 0) {
        return None;
    }
    Some((doc, attrs, vis, protected_tk))
}

/// `applyComputedFields indViews`: the computed fields' implementations (`noncomputable` `def`s
/// by pattern matching, elaborated together in a `mutual` block), then their overrides.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.applyComputedFields",
    boxed
)]
pub fn apply_computed_fields(
    m: &mut lean_types::monad::CommandM<'_>,
    ind_views: &LArray<InductiveView>,
) -> R<()> {
    use lean_types::init::prelude::SyntaxApi;
    use lean_types::lean::elab::command::scope::{Scope, ScopeApi};
    use lean_types::lean::elab::mutual_inductive::ComputedFieldViewApi;
    if ind_views.iter().all(|v| v.computed_fields().is_empty()) {
        return Ok(());
    }
    let null_kind = name_of("null");
    let mut computed_fields: Vec<Prod<Name, LArray<Name>>> = Vec::new();
    let mut computed_field_defs: Vec<Syntax> = Vec::new();
    for ind_view in ind_views.iter() {
        let decl_name = ind_view.decl_name().clone();
        for cf in ind_view.computed_fields().iter() {
            let modifiers = cf.modifiers().clone();
            let rf = m.ctx().r#ref().clone();
            let modifiers = match match_computed_field_modifiers(&modifiers) {
                Some((doc, attrs, vis, protected_tk)) => {
                    let info =
                        slean_init::core_data::init::prelude::source_info_from_ref(&rf, false);
                    let null = |xs: Vec<Syntax>| {
                        <Syntax as SyntaxApi>::node(
                            info.clone(),
                            null_kind.clone(),
                            LArray::from_vec(xs),
                        )
                    };
                    let protected = protected_tk.map(|tk| {
                        slean_init::core_data::init::prelude::syntax_node1(
                            info.clone(),
                            PARSER_CMD_PROTECTED.get().clone(),
                            Syntax::atom(
                                slean_init::core_data::init::prelude::source_info_from_ref(
                                    &tk, true,
                                ),
                                LString::new("protected"),
                            ),
                        )
                    });
                    let noncomputable = slean_init::core_data::init::prelude::syntax_node1(
                        info.clone(),
                        null_kind.clone(),
                        slean_init::core_data::init::prelude::syntax_node1(
                            info.clone(),
                            PARSER_CMD_NONCOMPUTABLE.get().clone(),
                            Syntax::atom(info.clone(), LString::new("noncomputable")),
                        ),
                    );
                    let empty = null(Vec::new());
                    <Syntax as SyntaxApi>::node(
                        info.clone(),
                        PARSER_CMD_DECL_MODIFIERS.get().clone(),
                        LArray::from_vec(vec![
                            null(doc.into_iter().collect()),
                            null(attrs.into_iter().collect()),
                            null(vis.into_iter().collect()),
                            null(protected.into_iter().collect()),
                            noncomputable,
                            empty.clone(),
                            empty,
                        ]),
                    )
                }
                None => {
                    use lean_types::init::data::format::basic::{Format, FormatApi};
                    let msg = crate::data::vocab::message::message_of_format(Format::text(
                        LString::new("Unsupported modifiers for computed field"),
                    ));
                    crate::core::rt::log::log_at(
                        m,
                        &modifiers,
                        msg,
                        lean_types::lean::message::MessageSeverity::Error,
                        false,
                    )?;
                    let rf = m.ctx().r#ref().clone();
                    let info =
                        slean_init::core_data::init::prelude::source_info_from_ref(&rf, false);
                    let empty =
                        <Syntax as SyntaxApi>::node(info.clone(), null_kind.clone(), LArray::new());
                    let noncomputable = slean_init::core_data::init::prelude::syntax_node1(
                        info.clone(),
                        null_kind.clone(),
                        slean_init::core_data::init::prelude::syntax_node1(
                            info.clone(),
                            PARSER_CMD_NONCOMPUTABLE.get().clone(),
                            Syntax::atom(info.clone(), LString::new("noncomputable")),
                        ),
                    );
                    <Syntax as SyntaxApi>::node(
                        info,
                        PARSER_CMD_DECL_MODIFIERS.get().clone(),
                        LArray::from_vec(vec![
                            empty.clone(),
                            empty.clone(),
                            empty.clone(),
                            empty.clone(),
                            noncomputable,
                            empty.clone(),
                            empty,
                        ]),
                    )
                }
            };
            // `$(⟨modifiers⟩):declModifiers def%$ref $(mkIdent <| `_root_ ++ declName ++ fieldId):ident
            //   : $type $matchAlts:matchAlts`
            let rf = m.ctx().r#ref().clone();
            let info = slean_init::core_data::init::prelude::source_info_from_ref(&rf, false);
            let empty = <Syntax as SyntaxApi>::node(info.clone(), null_kind.clone(), LArray::new());
            let def_tk = Syntax::atom(
                slean_init::core_data::init::prelude::source_info_from_ref(cf.r#ref(), true),
                LString::new("def"),
            );
            let id = slean_init::core_data::init::meta::defs::mk_ident(
                slean_init::core_data::init::prelude::name_append(
                    slean_init::core_data::init::prelude::name_append(
                        ROOT_NAME.get().clone(),
                        decl_name.clone(),
                    ),
                    cf.field_id().clone(),
                ),
            );
            let decl_id = slean_init::core_data::init::prelude::syntax_node2(
                info.clone(),
                PARSER_CMD_DECL_ID.get().clone(),
                id.raw().clone(),
                empty.clone(),
            );
            let sig = slean_init::core_data::init::prelude::syntax_node2(
                info.clone(),
                PARSER_CMD_OPT_DECL_SIG.get().clone(),
                empty.clone(),
                slean_init::core_data::init::prelude::syntax_node1(
                    info.clone(),
                    null_kind.clone(),
                    slean_init::core_data::init::prelude::syntax_node2(
                        info.clone(),
                        PARSER_TERM_TYPE_SPEC.get().clone(),
                        Syntax::atom(info.clone(), LString::new(":")),
                        cf.r#type().raw().clone(),
                    ),
                ),
            );
            let val = slean_init::core_data::init::prelude::syntax_node1(
                info.clone(),
                PARSER_CMD_DECL_VAL_EQNS.get().clone(),
                slean_init::core_data::init::prelude::syntax_node3(
                    info.clone(),
                    PARSER_TERM_MATCH_ALTS_WHERE_DECLS.get().clone(),
                    cf.match_alts().raw().clone(),
                    slean_init::core_data::init::prelude::syntax_node2(
                        info.clone(),
                        PARSER_TERMINATION_SUFFIX.get().clone(),
                        empty.clone(),
                        empty.clone(),
                    ),
                    empty.clone(),
                ),
            );
            let def = slean_init::core_data::init::prelude::syntax_node5(
                info.clone(),
                PARSER_CMD_DEFINITION.get().clone(),
                def_tk,
                decl_id,
                sig,
                val,
                empty,
            );
            computed_field_defs.push(slean_init::core_data::init::prelude::syntax_node2(
                info,
                PARSER_CMD_DECLARATION.get().clone(),
                modifiers,
                def,
            ));
        }
        let names: Vec<Name> = ind_view
            .computed_fields()
            .iter()
            .map(|cf| {
                slean_init::core_data::init::prelude::name_append(
                    decl_name.clone(),
                    cf.field_id().clone(),
                )
            })
            .collect();
        computed_fields.push(Prod::new(decl_name, LArray::from_vec(names)));
    }
    let (set_opts, _scope_set_opts) = crate::elab::scoped::scoped_fn(1, |args| {
        let scope = Scope::from_obj(args.into_iter().next().expect("a scope"));
        let opts = scope.opts().clone();
        let opts =
            crate::data::data::options::set_bool(opts, OPT_GEN_MATCHER_CODE.get().clone(), false);
        let opts = crate::data::data::options::set_bool(
            opts,
            OPT_ELABORATING_COMPUTED_FIELDS.get().clone(),
            true,
        );
        scope.with_opts(opts).into_obj()
    });
    let rf = m.ctx().r#ref().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&rf, false);
    let mutual = slean_init::core_data::init::prelude::syntax_node3(
        info.clone(),
        PARSER_CMD_MUTUAL.get().clone(),
        Syntax::atom(info.clone(), LString::new("mutual")),
        <Syntax as SyntaxApi>::node(
            info.clone(),
            null_kind,
            LArray::from_vec(computed_field_defs),
        ),
        Syntax::atom(info, LString::new("end")),
    );
    let (elab, _scope_elab) = crate::elab::scoped::scoped_monadic_fn::<
        lean_types::monad::CommandFamily,
    >(0, move |m, _| {
        crate::elab::command::elab_command(m, mutual.clone())
            .map(|()| lean_obj::Obj::boxed(0))
            .map_err(|e| e.into_obj())
    });
    crate::elab::command::with_scope(m, set_opts.into_obj(), elab.into_obj())?;
    let first = get_bang(&ind_views, 0, || {
        use lean_types::init::prelude::InhabitedApi;
        crate::lean_globals::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_VIEW
            .get()
            .default()
            .clone()
    });
    let cfs = LArray::from_vec(computed_fields);
    let dn = first.decl_name().clone();
    lift_term_elab_m(m, move |m| {
        let cfs = cfs.clone();
        with_decl_name_t(m, dn.clone(), move |m| {
            crate::elab_decl::computed_fields::set_computed_fields(m.inner_mut(), cfs.clone())?;
            Ok(unit())
        })
    })?;
    Ok(())
}

/// `checkValidInductiveModifier modifiers` in `CommandElabM` (its caller's monad).
fn check_valid_inductive_modifier(
    m: &mut lean_types::monad::CommandM<'_>,
    modifiers: &lean_types::lean::elab::decl_modifiers::Modifiers,
) -> R<()> {
    if crate::elab::decl_modifiers::modifiers_is_noncomputable(modifiers) {
        return term::command_throw_error(
            m,
            text("Invalid modifier: Inductive declarations cannot be marked as `noncomputable`"),
        );
    }
    if crate::elab::decl_modifiers::modifiers_is_partial(modifiers) {
        return term::command_throw_error(
            m,
            text("Invalid modifier: Inductive declarations cannot be marked as `partial`"),
        );
    }
    Ok(())
}

// ------------------------------------------------------------------ the monad-generic helpers

/// The `if c then throwError msg` statements of a `do` block in a generic monad, in order, then
/// `pure ()`: a throw continues into the rest through `bind`, as the compiled code does.
fn throw_checks(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    checks: Vec<(bool, &'static str)>,
    i: usize,
) -> Obj {
    let d = crate::data::monad::Dict::new(&inst_monad);
    let mut i = i;
    while i < checks.len() && !checks[i].0 {
        i += 1;
    }
    if i >= checks.len() {
        return d.pure(Obj::boxed(0));
    }
    let msg =
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(checks[i].1));
    let thrown = crate::env::exception::throw_error(inst_monad.clone(), inst_error.clone(), msg);
    // the continuation's Lean values are its captures (spec 003 FR13)
    let caps = vec![inst_monad.into_obj(), inst_error.into_obj()];
    d.bind_with(thrown, caps, move |c, _| {
        throw_checks(
            lean_types::init::prelude::Monad::<Obj>::cast_ref(&c[0]).clone(),
            lean_types::lean::exception::MonadError::<Obj>::cast_ref(&c[1]).clone(),
            checks.clone(),
            i + 1,
        )
    })
}

/// `checkValidInductiveModifier modifiers` (`[Monad m] [MonadError m]`): inductive types are
/// neither `noncomputable` nor `partial`.
#[lean_obj::lean_export("Lean.Elab.Command.checkValidInductiveModifier", erased = [0], red_arg(x1, x2, x3))]
pub fn check_valid_inductive_modifier_generic(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    modifiers: Modifiers,
) -> Obj {
    throw_checks(
        inst_monad,
        inst_error,
        vec![
            (
                crate::elab::decl_modifiers::modifiers_is_noncomputable(&modifiers),
                "Invalid modifier: Inductive declarations cannot be marked as `noncomputable`",
            ),
            (
                crate::elab::decl_modifiers::modifiers_is_partial(&modifiers),
                "Invalid modifier: Inductive declarations cannot be marked as `partial`",
            ),
        ],
        0,
    )
}

/// `checkValidCtorModifier modifiers` (`[Monad m] [MonadError m]`): constructors are neither
/// `noncomputable`, `partial` nor `unsafe`, and have no attributes.
#[lean_obj::lean_export("Lean.Elab.Command.checkValidCtorModifier", erased = [0], red_arg(x1, x2, x3))]
pub fn check_valid_ctor_modifier(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    modifiers: Modifiers,
) -> Obj {
    throw_checks(
        inst_monad,
        inst_error,
        vec![
            (
                crate::elab::decl_modifiers::modifiers_is_noncomputable(&modifiers),
                "Invalid modifier: Constructors cannot be marked as `noncomputable`",
            ),
            (
                crate::elab::decl_modifiers::modifiers_is_partial(&modifiers),
                "Invalid modifier: Constructors cannot be marked as `partial`",
            ),
            (
                modifiers.is_unsafe(),
                "Invalid modifier: Constructors cannot be marked as `unsafe`",
            ),
            (
                modifiers.attrs().len() != 0,
                "Invalid attribute: Attributes cannot be added to constructors",
            ),
        ],
        0,
    )
}

/// `isInductiveCommand stx` (`[Monad m] [MonadEnv m]`): whether an `@[inductive_elab]`
/// elaborator handles the command's kind.
#[lean_obj::lean_export("Lean.Elab.Command.isInductiveCommand", erased = [0], red_arg(x1, x2, x3))]
pub fn is_inductive_command(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<Obj>,
    stx: Syntax,
) -> Obj {
    use lean_types::lean::environment::MonadEnvApi;
    let d = crate::data::monad::Dict::new(&inst_monad);
    let get_env = inst_env.get_env().clone();
    d.bind_with(get_env, vec![d.inst(), stx.into_obj()], |c, env| {
        let d = crate::data::monad::Dict::of(&c[0]);
        let kind =
            slean_init::core_data::init::prelude::syntax_get_kind(Syntax::cast_ref(&c[1]).clone());
        let entries = crate::env::keyed_decls_attribute::get_entries(
            ::lean_obj::Value::cast_ref(::lean_obj::Value::as_obj(
                crate::lean_globals::lean::elab::mutual_inductive::INDUCTIVE_ELAB_ATTR.get(),
            )),
            lean_types::lean::environment::LeanEnvironment::from_obj(env),
            &kind,
        );
        d.pure(Obj::boxed(entries.iter().next().is_none() as usize ^ 1))
    })
}

/// `isMutualInductive stx` (`[Monad m] [MonadEnv m]`): whether every command of the `mutual`
/// block is an inductive one (`allM`, stopping at the first that is not).
#[lean_obj::lean_export("Lean.Elab.Command.isMutualInductive", erased = [0], boxed, red_arg(x1, x2, x3 borrowed), red_arg_boxed)]
pub fn is_mutual_inductive(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<Obj>,
    stx: &Syntax,
) -> Obj {
    let elems = slean_init::core_data::init::prelude::syntax_get_args(
        &slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(1)),
    );
    all_inductive(inst_monad, inst_env, elems, 0)
}

fn all_inductive(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<Obj>,
    elems: LArray<Syntax>,
    i: usize,
) -> Obj {
    let d = crate::data::monad::Dict::new(&inst_monad);
    let Some(elem) = elems.get(i).cloned() else {
        return d.pure(Obj::boxed(1));
    };
    let x = is_inductive_command(
        inst_monad.clone(),
        inst_env.clone(),
        slean_init::core_data::init::prelude::syntax_get_arg(&elem, &Nat::small(1)),
    );
    let caps = vec![inst_monad.into_obj(), inst_env.into_obj(), elems.into_obj()];
    d.bind_with(x, caps, move |c, b| {
        let inst_monad = lean_types::init::prelude::Monad::<Obj>::cast_ref(&c[0]).clone();
        if b.unbox() == Some(0) {
            return crate::data::monad::Dict::new(&inst_monad).pure(Obj::boxed(0));
        }
        all_inductive(
            inst_monad,
            lean_types::lean::environment::MonadEnv::<Obj>::cast_ref(&c[1]).clone(),
            LArray::<Syntax>::cast_ref(&c[2]).clone(),
            i + 1,
        )
    })
}

/// `withCtorRef views ctorName k` (`[Monad m] [MonadRef m]`): `k` with the constructor's syntax
/// as the reference, when one of the views declares it.
#[lean_obj::lean_export("Lean.Elab.Command.withCtorRef", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn with_ctor_ref_generic(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_ref: lean_types::init::prelude::MonadRef<Obj>,
    views: LArray<InductiveView>,
    ctor_name: Name,
    k: Obj,
) -> Obj {
    use lean_types::lean::elab::mutual_inductive::CtorViewApi;
    for view in views.iter() {
        for ctor in view.ctors().iter() {
            if ctor.decl_name() == &ctor_name {
                return slean_init::core_data::init::prelude::with_ref(
                    inst_monad,
                    inst_ref,
                    ctor.r#ref().clone(),
                    k,
                );
            }
        }
    }
    k
}

/// `InductiveView.withTypeRef view k` (`[Monad m] [MonadRef m]`): `k` with the type as the
/// reference, else the view.
#[lean_obj::lean_export("Lean.Elab.Command.InductiveView.withTypeRef", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn inductive_view_with_type_ref(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_ref: lean_types::init::prelude::MonadRef<Obj>,
    view: InductiveView,
    k: Obj,
) -> Obj {
    let inner = slean_init::core_data::init::prelude::with_ref_q(
        inst_monad.clone(),
        inst_ref.clone(),
        view.type_q().clone(),
        k,
    );
    slean_init::core_data::init::prelude::with_ref(
        inst_monad,
        inst_ref,
        view.r#ref().clone(),
        inner,
    )
}

/// `withViewTypeRef views k` (`[Monad m] [MonadRef m]`): `k` with the first view's type as the
/// reference, else the first view.
#[lean_obj::lean_export("Lean.Elab.Command.withViewTypeRef", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn with_view_type_ref_generic(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_ref: lean_types::init::prelude::MonadRef<Obj>,
    views: LArray<InductiveView>,
    k: Obj,
) -> Obj {
    for view in views.iter() {
        if let Some(ty) = view.type_q().get() {
            return slean_init::core_data::init::prelude::with_ref(
                inst_monad,
                inst_ref,
                ty.clone(),
                k,
            );
        }
    }
    let first = match views.get(0) {
        Some(v) => v.r#ref().clone(),
        None => {
            let d = crate::lean_globals::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_VIEW_DEFAULT
                .get()
                .clone();
            let none = lean_types::init::prelude::Inhabited::mk(d);
            ::lean_obj::retype::<_, InductiveView>(slean_init::core_data::init::prelude::panic(
                ::lean_obj::retype_ref(&none),
                LString::new("Error: index out of bounds"),
            ))
            .r#ref()
            .clone()
        }
    };
    slean_init::core_data::init::prelude::with_ref(inst_monad, inst_ref, first, k)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::import! {
        pap fn p_l_lean_elab_command_instinhabitedinductiveelabdescr_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instInhabitedInductiveElabDescr_default___lam__0___boxed" / 9;
        pap fn p_l_lean_elab_command_instinhabitedinductiveelabstep1_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instInhabitedInductiveElabStep1_default___lam__0___boxed" / 10;
        pap fn p_l_lean_elab_command_instinhabitedinductiveelabstep2_default_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instInhabitedInductiveElabStep2_default___lam__0___boxed" / 8;
        pap fn p_l_lean_elab_command_instinhabitedinductiveelabstep2_default_lam_1_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instInhabitedInductiveElabStep2_default___lam__1___boxed" / 11;
        pap fn p_l_lean_elab_command_instinhabitedinductiveelabstep2_default_lam_2_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instInhabitedInductiveElabStep2_default___lam__2___boxed" / 7;
        pap fn p_l_lean_elab_command_instinhabitedinductiveelabstep2_default_lam_4_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instInhabitedInductiveElabStep2_default___lam__4___boxed" / 10;
    }
    lean_obj::global! {
        pub static G_L_LEAN_ELAB_INSTINHABITEDMODIFIERS_DEFAULT: lean_obj::Obj = "l_Lean_Elab_instInhabitedModifiers_default";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Command.instInhabitedInductiveElabDescr", module = "Lean.Elab.MutualInductive")] pub c_l_lean_elab_command_instinhabitedinductiveelabdescr "Lean.Elab.Command.instInhabitedInductiveElabDescr" = {
        c_l_lean_elab_command_instinhabitedinductiveelabdescr_default_closed_0()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Command.instInhabitedInductiveElabDescr.default", module = "Lean.Elab.MutualInductive")] pub c_l_lean_elab_command_instinhabitedinductiveelabdescr_default "Lean.Elab.Command.instInhabitedInductiveElabDescr.default" = {
        c_l_lean_elab_command_instinhabitedinductiveelabdescr_default_closed_0()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_instinhabitedinductiveelabdescr_default_closed_0 "Lean.Elab.Command.instInhabitedInductiveElabDescr.default._closed_0" = {
        obj(p_l_lean_elab_command_instinhabitedinductiveelabdescr_default_lam_0_boxed_0())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Command.instInhabitedInductiveElabStep1", module = "Lean.Elab.MutualInductive")] pub c_l_lean_elab_command_instinhabitedinductiveelabstep1 "Lean.Elab.Command.instInhabitedInductiveElabStep1" = {
        c_l_lean_elab_command_instinhabitedinductiveelabstep1_default()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Command.instInhabitedInductiveElabStep1.default", module = "Lean.Elab.MutualInductive")] pub c_l_lean_elab_command_instinhabitedinductiveelabstep1_default "Lean.Elab.Command.instInhabitedInductiveElabStep1.default" = {
        let v229_x_1 = obj(p_l_lean_elab_command_instinhabitedinductiveelabstep1_default_lam_0_boxed_0());
        let _x_1 = nat(0);
        let v236_x_1 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v236_x_2 = boxed(0);
        let v236_x_3 = boxed(0);
        let v236_x_4 = boxed(0);
        let v236_x_5 = 0u8;
        let v236_x_6 = G_L_LEAN_ELAB_INSTINHABITEDMODIFIERS_DEFAULT.get().clone();
        let v236_x_7 = boxed(0);
        let v229_x_2 = ctor(0, [v236_x_7.clone(), v236_x_7.clone(), v236_x_6.clone(), v236_x_4.clone(), v236_x_4.clone(), v236_x_3.clone(), v236_x_7.clone(), v236_x_2.clone(), v236_x_1.clone(), v236_x_1.clone(), v236_x_1.clone(), v236_x_2.clone(), v236_x_2.clone()], 4).u8(0, v236_x_5).u8(1, v236_x_5).u8(2, v236_x_5).u8(3, v236_x_5).finish();
        ctor(0, [v229_x_2.clone(), v229_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Command.instInhabitedInductiveElabStep2", module = "Lean.Elab.MutualInductive")] pub c_l_lean_elab_command_instinhabitedinductiveelabstep2 "Lean.Elab.Command.instInhabitedInductiveElabStep2" = {
        c_l_lean_elab_command_instinhabitedinductiveelabstep2_default()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Command.instInhabitedInductiveElabStep2.default", module = "Lean.Elab.MutualInductive")] pub c_l_lean_elab_command_instinhabitedinductiveelabstep2_default "Lean.Elab.Command.instInhabitedInductiveElabStep2.default" = {
        let v230_x_1 = c_l_lean_elab_command_instinhabitedinductiveelabstep2_default_closed_0();
        let v233_x_1 = obj(p_l_lean_elab_command_instinhabitedinductiveelabstep2_default_lam_1_boxed_1(v230_x_1.clone()));
        let v233_x_2 = c_l_lean_elab_command_instinhabitedinductiveelabstep2_default_closed_0();
        let v232_x_1 = boxed(0);
        let v233_x_3 = obj(p_l_lean_elab_command_instinhabitedinductiveelabstep2_default_lam_4_boxed_1(v232_x_1.clone()));
        let v231_x_1 = boxed(0);
        let v233_x_4 = obj(p_l_lean_elab_command_instinhabitedinductiveelabstep2_default_lam_2_boxed_1(v231_x_1.clone()));
        let v233_x_5 = boxed(0);
        ctor(0, [v233_x_5.clone(), v233_x_4.clone(), v233_x_4.clone(), v233_x_3.clone(), v233_x_2.clone(), v233_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_instinhabitedinductiveelabstep2_default_closed_0 "Lean.Elab.Command.instInhabitedInductiveElabStep2.default._closed_0" = {
        let x_1 = boxed(0);
        obj(p_l_lean_elab_command_instinhabitedinductiveelabstep2_default_lam_0_boxed_1(x_1.clone()))
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "mutual_inductive/derived.rs"]
pub mod derived;
