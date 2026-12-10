//! Port of Lean v4.36.0's `src/Lean/Elab/MutualInductive.lean` (Copyright Lean FRO, LLC, Apache
//! 2.0): the framework that elaborates (mutually recursive) inductive types: headers, their local
//! declarations, index promotion, universe inference, and the declaration's finalization.
//! Stay compiled: the monad-generic helpers (`isInductiveCommand`, `checkValidInductiveModifier`,
//! `checkValidCtorModifier`, `withCtorRef`, `InductiveView.withTypeRef`, `withViewTypeRef`,
//! `throwLevelNameMismatch`, `elabParamInfoUpdates`, `isMutualInductive`), the definitions that
//! build syntax with quotations (`elabHeadersAux`) or match it with them (`typelessBinder?`), and
//! `computeFixedIndexBitMask` (an `Expr.forEachWhere` traversal whose visit order its pointer
//! cache decides).

use crate::term::{self, with_meta_ctx};
use crate::util::*;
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
use slean_core::rt::CoreOps;

static_names! {
    ELAB_INDUCTIVE = "Elab.inductive";
    A_NAME = "a";
}

/// `rs[0]!`: the first header (Lean's out-of-bounds panic and default on an empty array).
fn first_header(rs: &LArray<PreElabHeaderResult>) -> PreElabHeaderResult {
    get_bang(rs, 0, || {
        lean_calls::lean::elab::mutual_inductive::INST_INHABITED_PRE_ELAB_HEADER_RESULT_DEFAULT
            .get()
            .clone()
    })
}

fn modifiers_of(view: &InductiveView) -> &Modifiers {
    view.modifiers()
}

use crate::term::with_ref;
use lean_obj::monad::MonadHandle as _;

/// `throwErrorAt ref msg` in `TermElabM`.
fn throw_error_at_t<T>(m: &mut TermM<'_>, r: &Syntax, msg: MessageData) -> R<T> {
    with_ref(m, r, |m| throw_error(m, msg))
}

use lean_types::lean::message::MessageData;

fn note(msg: MessageData) -> MessageData {
    lean_calls::lean::message::note(msg)
}

/// `mkInductiveView modifiers stx`: the first `@[inductive_elab]` handler of the syntax kind.
pub fn mk_inductive_view(
    m: &mut TermM<'_>,
    modifiers: Modifiers,
    stx: Syntax,
) -> R<InductiveElabStep1> {
    let env = m.inner().inner().env();
    let k = kind(&stx);
    let handlers = lean_calls::lean::keyed_decls_attribute::get_values(
        lean_calls::lean::elab::mutual_inductive::INDUCTIVE_ELAB_ATTR.get(),
        env,
        &k,
    );
    let Some(handler) = handlers.iter().next().cloned() else {
        let msg = cat(
            cat(
                text(
                    "Failed to elaborate inductive type declaration: There is no `@[inductive_elab]` handler for `",
                ),
                lean_calls::lean::message::of_const_name(k, false),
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
pub fn check_unsafe(m: &mut TermM<'_>, rs: &LArray<PreElabHeaderResult>) -> R<()> {
    let r0 = first_header(rs);
    let is_unsafe = modifiers_of(r0.view_()).is_unsafe();
    let unsafe_str = |b: bool| if b { "unsafe" } else { "safe" };
    for r in rs.iter() {
        if modifiers_of(r.view_()).is_unsafe() != is_unsafe {
            let msg = cat(
                slean_core::m!(
                    "Invalid mutually inductive types: `",
                    r.view_().decl_name().clone(),
                    "` is ",
                    text(unsafe_str(!is_unsafe)),
                    ", but `",
                    r0.view_().decl_name().clone(),
                    "` is ",
                    text(unsafe_str(is_unsafe))
                ),
                note(slean_core::m!(
                    "Safe and unsafe inductive declarations cannot both occur in the same `mutual` block"
                )),
            );
            return throw_error_at_t(m, r.view_().r#ref(), msg);
        }
    }
    Ok(())
}

/// `checkClass rs`: no mutually inductive classes.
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
pub fn check_num_params(m: &mut TermM<'_>, rs: &LArray<PreElabHeaderResult>) -> R<Nat> {
    let r0 = first_header(rs);
    let num_params = r0.num_params().clone();
    for r in rs.iter() {
        if r.num_params() != &num_params {
            let msg = cat(
                slean_core::m!(
                    "Invalid mutually inductive types: `",
                    r.view_().short_decl_name().clone(),
                    "` has ",
                    nat_usize(r.num_params()),
                    " parameter(s), but the preceding type `",
                    r0.view_().short_decl_name().clone(),
                    "` has ",
                    nat_usize(&num_params)
                ),
                note(slean_core::m!(
                    "All inductive types declared in the same `mutual` block must have the same parameters"
                )),
            );
            return throw_error_at_t(m, r.view_().r#ref(), msg);
        }
    }
    Ok(num_params)
}

/// `withExplicitToImplicit xs k`: `k` with the explicit variables among `xs` made implicit.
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
        if lean_calls::lean::local_context::binder_info(&decl)
            == lean_types::lean::expr::BinderInfo::Default as u8
        {
            to_implicit.push(lean_calls::lean::expr::fvar_id_bang(x));
        }
    }
    // `withNewBinderInfos`: the binder infos set in the local context.
    let ctx = m.inner().ctx().clone();
    let mut lctx = ctx.lctx().clone();
    for fvar_id in to_implicit {
        lctx = lean_calls::lean::local_context::local_context_set_binder_info(
            lctx,
            fvar_id,
            lean_types::lean::expr::BinderInfo::Implicit as u8,
        );
    }
    let ctx = lean_types::lean::meta::basic::ContextApi::with_lctx(ctx, lctx);
    with_meta_ctx(m, &ctx, k)
}

/// `checkParamsAndResultType type firstType numParams`: the headers of a block agree on their
/// parameters and resulting universe.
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
                    let ty = lean_calls::lean::meta::basic::whnf_d(mm, ty)?;
                    match ty.view() {
                        ExprView::Sort { .. } => {
                            if !lean_calls::lean::meta::basic::is_expr_def_eq(
                                mm,
                                first_type.clone(),
                                ty.clone(),
                            )? {
                                let msg = cat(
                                    cat(
                                        cat(
                                            cat(
                                                text("The resulting type of this declaration"),
                                                lean_calls::lean::message::indent_expr(ty),
                                            ),
                                            text("\ndiffers from a preceding one"),
                                        ),
                                        lean_calls::lean::message::indent_expr(first_type),
                                    ),
                                    note(lean_calls::lean::message::string_to_message_data(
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
                                    lean_calls::lean::message::inline_expr(ty, nat(30)),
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
            if lean_calls::lean::exception::is_interrupt(&ex)
                || lean_calls::lean::core_m::is_runtime(ex.clone())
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
pub fn elab_headers(
    m: &mut TermM<'_>,
    views: LArray<InductiveView>,
) -> R<LArray<PreElabHeaderResult>> {
    let rs = lean_calls::lean::elab::mutual_inductive::elab_headers_aux(
        m,
        views,
        nat(0),
        LArray::new(),
    )?;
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
            let id = lean_calls::lean::expr::fvar_id_bang(param);
            let user_name =
                lean_calls::lean::meta::basic::get_user_name(m.inner_mut(), id.clone())?;
            let info =
                Info::of_f_var_alias_info(FVarAliasInfo::mk(user_name, id, orig_fvar.clone()));
            slean_elab::info_tree::main::push_info_leaf(m, info);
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
            .map(|n| slean_core::m!("`", n.clone(), "`"))
            .collect();
        lean_calls::lean::message::join_sep(LList::from_vec(ms), text(", "))
    };
    let msg = cat(
        cat(
            cat(
                cat(
                    slean_core::m!(
                        "Universe parameter mismatch in mutually inductive types: `",
                        cur_decl_name.clone(),
                        "` has universe parameters"
                    ),
                    lean_calls::lean::message::indent_d(list_names(cur_names)),
                ),
                slean_core::m!(
                    "\nbut the preceding declaration `",
                    prev_decl_name.clone(),
                    "` has"
                ),
            ),
            lean_calls::lean::message::indent_d(list_names(prev_names)),
        ),
        note(slean_core::m!(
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
pub fn get_resulting_universe(m: &mut TermM<'_>, ind_types: LList<InductiveType>) -> R<Level> {
    let Some(ind_type) = ind_types.iter().next().cloned() else {
        return throw_error(m, text("Unexpected empty inductive declaration"));
    };
    let mm = m.inner_mut();
    let (ctx, _, r) =
        term::forall_telescope_reducing_ctx(mm, ind_type.r#type().clone(), false, false)?;
    mm.with_ctx(&ctx, |mm| {
        let r = lean_calls::lean::meta::basic::whnf_d(mm, r)?;
        match r.view() {
            ExprView::Sort { u } => Ok(u.clone()),
            _ => {
                let msg = cat(
                    text("Unexpected inductive type resulting type"),
                    lean_calls::lean::message::indent_expr(r),
                );
                throw_error(mm, msg)
            }
        }
    })
}

/// `instantiateMVarsAtInductive indType`.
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
pub fn get_arity(m: &mut MetaM<'_>, ind_type: InductiveType) -> R<Nat> {
    let (_, xs, _) =
        term::forall_telescope_reducing_ctx(m, ind_type.r#type().clone(), false, false)?;
    Ok(nat(xs.len()))
}

/// `resetMaskAt mask i`.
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
pub fn is_domain_def_eq(m: &mut MetaM<'_>, arrow_type: &Expr, ty: Expr) -> R<bool> {
    match arrow_type.view() {
        ExprView::ForallE { binder_type, .. } => {
            lean_calls::lean::meta::basic::is_expr_def_eq(m, binder_type.clone(), ty)
        }
        _ => Ok(false),
    }
}

/// `fixedIndicesToParams numParams indTypes indFVars`: how many parameters the block has once its
/// fixed indices are promoted.
pub fn fixed_indices_to_params(
    m: &mut MetaM<'_>,
    num_params: Nat,
    ind_types: LList<InductiveType>,
    ind_f_vars: LArray<Expr>,
) -> R<Nat> {
    use lean_types::BoxedApi;
    use lean_types::lean::data::options::OptionApi;
    let opt = lean_calls::lean::elab::mutual_inductive::AUTO_PROMOTE_INDICES.get();
    if !slean_core::rt::options::get_bool(m.inner().options(), opt.name(), opt.def_value().get()) {
        return Ok(num_params);
    }
    let mut masks: Vec<LArray<lean_types::Boxed<bool>>> = Vec::new();
    for ind_type in ind_types.iter() {
        masks.push(
            lean_calls::lean::elab::mutual_inductive::compute_fixed_index_bit_mask(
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
                lean_calls::lean::message::of_list(LList::from_vec(bs))
            })
            .collect();
        cat(
            text("masks: "),
            lean_calls::lean::message::of_list(LList::from_vec(inner)),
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
            let t = lean_calls::lean::meta::basic::instantiate_forall(
                m,
                ind_type.r#type().clone(),
                &params,
            )?;
            types_to_check.push(lean_calls::lean::meta::basic::whnf_d(m, t)?);
        }
        for ind_type in ind_types_v.iter() {
            for ctor in ind_type.ctors().iter() {
                let t = lean_calls::lean::meta::basic::instantiate_forall(
                    m,
                    ctor.r#type().clone(),
                    &params,
                )?;
                types_to_check.push(lean_calls::lean::meta::basic::whnf_d(m, t)?);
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
            lean_calls::lean::declaration::INST_INHABITED_INDUCTIVE_TYPE_DEFAULT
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
                slean_core::m!("domain not def eq: ", i, ", ", t2, " =?= ", pt2)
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
                _ => lean_calls::lean::expr::binding_body_bang(t),
            };
            next.push(lean_calls::lean::meta::basic::whnf_d(
                m,
                lean_calls::lean::expr::instantiate1(&b, &param_new),
            )?);
        }
        let ty = lean_calls::lean::expr::instantiate1(&body, &param_new);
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
    lean_calls::lean::expr::mk_sort(u)
}

fn level_is_mvar(u: &Level) -> bool {
    matches!(u.view(), LevelView::Mvar { .. })
}

fn level_beq(a: &Level, b: &Level) -> bool {
    <lean_types::lean::level::kinds::Level as lean_obj::HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

/// `throwCannotInferResultingUniverse u reason`.
pub fn throw_cannot_infer_resulting_universe(
    m: &mut TermM<'_>,
    u: Level,
    reason: MessageData,
) -> R<Obj> {
    let msg = cat(
        slean_core::m!(
            "Cannot infer resulting universe level of inductive datatype: ",
            reason,
            lean_calls::lean::message::indent_expr(mk_sort(u))
        ),
        lean_calls::lean::message::hint_prime(text("Provide the uninferred universe explicitly")),
    );
    throw_error(m, msg)
}

/// `processResultingUniverseForInference u`: the resulting universe simplified to the `?r + k`
/// form inference solves for (an error when it has several metavariables or another form).
pub fn process_resulting_universe_for_inference(m: &mut TermM<'_>, u: Level) -> R<Level> {
    use lean_containers::TreeSetExt;
    if !lean_calls::lean::level::level_has_m_var(&u) {
        return Ok(u);
    }
    let mvars = lean_calls::lean::level::collect_m_vars(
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
    let u2 = lean_calls::lean::elab::mutual_inductive::simplify_resulting_universe(
        lean_calls::lean::level::normalize(&u),
        true,
    );
    if level_is_mvar(&lean_calls::lean::level::get_level_offset(&u2)) {
        let (a, b) = (u.clone(), u2.clone());
        trace(m, ELAB_INDUCTIVE.get(), move || {
            slean_core::m!("resulting universe: ", a, ", simplified universe: ", b)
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
pub fn acc_level_state_push(acc: AccLevelState, u: Level, offset: lean_obj::Int) -> AccLevelState {
    use lean_containers::hash_map::HashMapExt;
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
                    let field_ty = lean_calls::lean::meta::basic::infer_type(m, field.clone())?;
                    let field_ty = term::instantiate_mvars(m, field_ty);
                    let ok = if lean_calls::lean::meta::infer_type::is_proof(m, field.clone())? {
                        let fvars = ind_f_vars.clone();
                        let p = Closure::from_fn(1, move |args| {
                            let id = lean_types::lean::expr::FVarId::from_obj(
                                args.into_iter().next().expect("a free variable"),
                            );
                            let x = lean_calls::lean::expr::mk_f_var(id);
                            let found = fvars.iter().any(|f| lean_calls::lean::expr::eqv(f, &x));
                            Obj::boxed(found as usize)
                        });
                        !lean_calls::lean::expr::has_any_f_var(field_ty, p.into_obj())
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
pub fn resulting_universe_result_assign(m: &mut MetaM<'_>, res: ResultingUniverseResult) -> R<()> {
    if let Some(p) = res.assign_q().get() {
        let (mvar_id, level) = (p.fst().clone(), p.snd().clone());
        let l = term::instantiate_level_mvars(m, level);
        term::assign_level_mvar(m, mvar_id, lean_calls::lean::level::normalize(&l));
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
        lean_calls::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_VIEW_DEFAULT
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
pub fn infer_resulting_universe(
    m: &mut TermM<'_>,
    views: &LArray<InductiveView>,
    num_params: Nat,
    ind_types: LList<InductiveType>,
    ind_f_vars: LArray<Expr>,
    type_lm_var_ids: LArray<LevelMVarId>,
) -> R<ResultingUniverseResult> {
    use lean_containers::hash_map::HashMapExt;
    let u = get_resulting_universe(m, ind_types.clone())?;
    let u = term::instantiate_level_mvars(m.inner_mut(), u);
    if let LevelView::Mvar { a0: mvar_id } = lean_calls::lean::level::normalize(&u).view() {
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
    let r = lean_calls::lean::level::get_level_offset(&univ_for_infer);
    let LevelView::Mvar { a0: mvar_id } = r.view() else {
        return Ok(ResultingUniverseResult::mk(u, LOption::none()));
    };
    let mvar_id = mvar_id.clone();
    let r_offset = lean_calls::lean::level::get_offset(&univ_for_infer);
    let acc = lean_calls::lean::elab::mutual_inductive::collect_universe_constraints(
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
            let added = lean_calls::lean::level::add_offset(l.clone(), int_to_nat(&diff));
            if !lean_calls::lean::level::geq(&u, &added) {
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
                lean_calls::lean::message::paren(cat(
                    cat(
                        cat(lean_calls::lean::message::of_level(l.clone()), text(",")),
                        of_format_line(),
                    ),
                    int_msg(k),
                ))
            })
            .collect();
        slean_core::m!(
            "inferResultingUniverse r: ",
            r2,
            ", rOffset: ",
            nat_usize(&ro2),
            ", rConstraints: ",
            lean_calls::lean::message::of_list(LList::from_vec(items))
        )
    })?;
    let r_inferred = lean_calls::lean::level::normalize(&r_constraints.iter().fold(
        Level::zero(),
        |acc_u, (level, k)| {
            lean_calls::lean::level::mk_level_max_prime(
                acc_u,
                lean_calls::lean::level::add_offset(level.clone(), int_to_nat(&k.neg())),
            )
        },
    ));
    let u_inferred = lean_calls::lean::level::normalize(&level_replace_eq(&u, &r, &r_inferred));
    let int_pos = |k: &lean_obj::Int| int_i64(k) > 0;
    if r_constraints.iter().any(|(_, k)| int_pos(k)) {
        let u_at_zero = level_replace_eq(&u, &r, &Level::zero());
        let u_ideal = lean_calls::lean::level::normalize(&r_constraints.iter().fold(
            u_at_zero,
            |acc_u, (level, k)| {
                let diff = int_sub(&r_off_i, k);
                lean_calls::lean::level::mk_level_max_prime(
                    acc_u,
                    lean_calls::lean::level::add_offset(level.clone(), int_to_nat(&diff)),
                )
            },
        ));
        if !lean_calls::lean::level::geq(&u_ideal, &u_inferred) {
            let (u_i, u_id, u0, r0) = (u_inferred.clone(), u_ideal.clone(), u.clone(), r.clone());
            let rcs = r_constraints.clone();
            with_view_type_ref(m, views, move |m| {
                // `rConstraints.foldl (init := []) fun msgs (level, k) => ... :: msgs`
                let mut bad: Vec<MessageData> = Vec::new();
                for (level, k) in rcs.iter() {
                    if int_pos(k) {
                        bad.push(lean_calls::lean::message::indent_d(slean_core::m!(
                            level.clone(),
                            " ≤ ",
                            lean_calls::lean::level::add_offset(r0.clone(), int_to_nat(k))
                        )));
                    }
                }
                bad.reverse();
                let msg = cat(
                    slean_core::m!(
                        "Inferred universe level for type may be unnecessarily high. The inferred resulting universe is",
                        lean_calls::lean::message::indent_d(lean_calls::lean::message::of_expr(
                            mk_sort(u_i)
                        )),
                        "\nbut it possibly could be",
                        lean_calls::lean::message::indent_d(lean_calls::lean::message::of_expr(
                            mk_sort(u_id)
                        )),
                        "\nExplicitly providing a resulting universe with no metavariables will silence this warning."
                    ),
                    note(slean_core::m!(
                        "The elaborated resulting universe after constructor elaboration is",
                        lean_calls::lean::message::indent_d(lean_calls::lean::message::of_expr(
                            mk_sort(u0)
                        )),
                        "\nThe inference algorithm attempts to compute the smallest level for `",
                        r0.clone(),
                        "` such that all universe constraints for all constructor fields are satisfied, with some approximations. The following derived constraint(s) are the cause of this possible unnecessarily high universe:",
                        lean_calls::lean::message::join_sep(LList::from_vec(bad), text("")),
                        "\nFor example, if the resulting universe is of the form `Sort (?r + 1)` and a constructor field is in universe `Sort u`, the constraint `u ≤ ?r + 1` leads to the unnecessarily high resulting universe `Sort (u + 1)`. Using `Sort (max 1 u)` avoids this universe bump, if using it is possible."
                    )),
                );
                lean_calls::lean::elab::builtin_term::log_warning_at_elab_omission(m, msg)?;
                Ok(())
            })?;
        }
    }
    let ri2 = r_inferred.clone();
    trace(m, ELAB_INDUCTIVE.get(), move || {
        slean_core::m!("inferred r: ", ri2)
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
    lean_calls::lean::message::of_format(Format::text(LString::new(&int_i64(k).to_string())))
}

fn of_format_line() -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    lean_calls::lean::message::of_format(Format::line())
}

/// `u.replace fun v => if v == r then some s else none`.
fn level_replace_eq(u: &Level, r: &Level, s: &Level) -> Level {
    let (r, s) = (r.clone(), s.clone());
    let f = Closure::from_fn(1, move |args| {
        let v = Level::from_obj(args.into_iter().next().expect("a level"));
        if level_beq(&v, &r) {
            LOption::some(s.clone()).into_obj()
        } else {
            LOption::<Level>::none().into_obj()
        }
    });
    lean_calls::lean::util::replace_level::replace(f.into_obj(), u.clone())
}

/// `propagateUniversesToConstructors numParams indTypes inferResult`: the level metavariables of
/// the constructors' fields that the resulting universe determines, assigned.
pub fn propagate_universes_to_constructors(
    m: &mut TermM<'_>,
    num_params: Nat,
    ind_types: LList<InductiveType>,
    infer_result: ResultingUniverseResult,
) -> R<()> {
    use lean_containers::TreeSetExt;
    use lean_containers::hash_map::HashMapExt;
    let u = term::instantiate_level_mvars(m.inner_mut(), infer_result.u().clone());
    let u = lean_calls::lean::level::normalize(&u);
    if lean_calls::lean::level::is_zero(&u) {
        return Ok(());
    }
    let u2 = lean_calls::lean::elab::mutual_inductive::simplify_resulting_universe(u, false);
    let r = lean_calls::lean::level::get_level_offset(&u2);
    let k = lean_obj::Int::of_nat(&lean_calls::lean::level::get_offset(&u2));
    if !matches!(
        r.view(),
        LevelView::Param { .. } | LevelView::Mvar { .. } | LevelView::Zero
    ) {
        let u3 = u2.clone();
        trace(m, ELAB_INDUCTIVE.get(), move || {
            slean_core::m!(
                "skipping propagating universe levels to constructors, simplified resulting type ",
                u3,
                " is not of form u+k or k"
            )
        })?;
        return Ok(());
    }
    let u3 = u2.clone();
    trace(m, ELAB_INDUCTIVE.get(), move || {
        slean_core::m!(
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
                    let ty = lean_calls::lean::meta::basic::infer_type(mm, ctor_arg.clone())?;
                    let l = lean_calls::lean::meta::infer_type::get_level(mm, ty)?;
                    let v = term::instantiate_level_mvars(mm, l);
                    let v = lean_calls::lean::level::normalize(&v);
                    extract_constraints(&mut acc, &mut los, &v, &r, k.clone(), 1);
                }
                Ok(())
            })?;
        }
    }
    let levels = LHashMap::<Level, lean_obj::Int>::from_obj(acc.levels().clone());
    if slean_core::rt::trace::is_tracing_enabled_for(
        slean_core::rt::trace::TraceM::trace_core(m),
        ELAB_INDUCTIVE.get(),
    ) {
        let mut items: Vec<MessageData> = Vec::new();
        levels.fold((), |(), l, k| {
            items.push(lean_calls::lean::message::paren(cat(
                cat(
                    cat(lean_calls::lean::message::of_level(l.clone()), text(",")),
                    of_format_line(),
                ),
                int_msg(k),
            )));
        });
        let mut lo_items: Vec<MessageData> = Vec::new();
        los.foldl((), |(), id| {
            lo_items.push(lean_calls::lean::message::of_level(Level::mvar(id.clone())));
        });
        let msg = slean_core::m!(
            "collected constraints: ",
            lean_calls::lean::message::of_list(LList::from_vec(items)),
            "; positive: ",
            lean_calls::lean::message::of_list(LList::from_vec(lo_items))
        );
        slean_core::rt::trace::add_trace(m, ELAB_INDUCTIVE.get(), msg)?;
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
                lean_calls::lean::level::add_offset(r.clone(), int_to_nat(&k2)),
            );
        }
    }
    Ok(())
}

fn level_mvar_id_cmp(a: &LevelMVarId, b: &LevelMVarId) -> core::cmp::Ordering {
    lean_containers::name::quick_cmp(a.name(), b.name())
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
    use lean_containers::TreeSetExt;
    if !lean_calls::lean::level::level_has_m_var(v) {
        return;
    }
    match v.view() {
        LevelView::Zero | LevelView::Param { .. } => {}
        LevelView::Succ { .. } => {
            let off = lean_obj::Int::of_nat(&lean_calls::lean::level::get_offset(v));
            let k2 = int_sub(&k, &off);
            extract_constraints(
                acc,
                los,
                &lean_calls::lean::level::get_level_offset(v),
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
pub fn level_m_var_to_param_at_inductives(
    m: &mut TermM<'_>,
    ind_types: LList<InductiveType>,
    type_lm_var_ids: LArray<LevelMVarId>,
    result_univ: ResultingUniverseResult,
) -> R<()> {
    let rmvar_id: Option<LevelMVarId> = result_univ.assign_q().get().map(|p| p.fst().clone());
    let mk_except = |also_type_ids: bool| {
        let (rm, ids) = (rmvar_id.clone(), type_lm_var_ids.clone());
        Closure::from_fn(1, move |args| {
            let mvar =
                LevelMVarId::from_obj(args.into_iter().next().expect("a level metavariable"));
            let is_r = rm
                .as_ref()
                .map(|r| name_eq(r.name(), mvar.name()))
                .unwrap_or(false);
            let r = if also_type_ids {
                is_r || !ids.iter().any(|x| name_eq(x.name(), mvar.name()))
            } else {
                is_r
            };
            Obj::boxed(r as usize)
        })
    };
    for ind_type in ind_types.iter() {
        lean_calls::lean::elab::term::term_elab_m::level_m_var_to_param(
            m,
            ind_type.r#type().clone(),
            mk_except(false).into_obj(),
        )?;
        if rmvar_id.is_some() {
            lean_calls::lean::elab::term::term_elab_m::level_m_var_to_param(
                m,
                mk_sort(result_univ.u().clone()),
                mk_except(false).into_obj(),
            )?;
        }
        for ctor in ind_type.ctors().iter() {
            lean_calls::lean::elab::term::term_elab_m::level_m_var_to_param(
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

/// `checkResultingUniversePolymorphism views u numParams indTypes`: no resulting universe that
/// may be `Prop` for some parameter values (unless every command allows it).
pub fn check_resulting_universe_polymorphism(
    m: &mut TermM<'_>,
    views: &LArray<InductiveView>,
    u: Level,
    _num_params: &Nat,
    _ind_types: &LList<InductiveType>,
) -> R<()> {
    use lean_types::BoxedApi;
    use lean_types::lean::data::options::OptionApi;
    let do_err_for = |m: &mut TermM<'_>, view: &InductiveView, u: &Level| -> R<()> {
        let u = u.clone();
        view_with_type_ref(m, view, move |m| {
            let msg = cat(
                slean_core::m!(
                    "Invalid universe polymorphic resulting type: The resulting universe is not `Prop`, but it may be `Prop` for some parameter values:",
                    lean_calls::lean::message::indent_d(lean_calls::lean::message::of_expr(
                        mk_sort(u)
                    ))
                ),
                lean_calls::lean::message::hint_prime(slean_core::m!(
                    "A possible solution is to use levels of the form `max 1 _` or `_ + 1` to ensure the universe is of the form `Type _`"
                )),
            );
            throw_error(m, msg)
        })
    };
    if !(lean_calls::lean::level::is_zero(&u) || lean_calls::lean::level::is_never_zero(&u)) {
        for view in views.iter() {
            if !view.allow_sort_polymorphism() {
                do_err_for(m, view, &u)?;
            }
        }
        let opt =
            lean_calls::lean::elab::mutual_inductive::INDUCTIVE_CHECK_RESULTING_UNIVERSE.get();
        if slean_core::rt::options::get_bool(
            m.inner().inner().options(),
            opt.name(),
            opt.def_value().get(),
        ) {
            let v0 = get_bang(views, 0, || {
                lean_calls::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_VIEW_DEFAULT
                    .get()
                    .clone()
            });
            do_err_for(m, &v0, &u)?;
        }
    }
    Ok(())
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
    let u = lean_calls::lean::level::normalize(&u);
    check_resulting_universe_polymorphism(m, views, u.clone(), &num_params, &ind_types)?;
    if lean_calls::lean::level::is_zero(&u) {
        return Ok(());
    }
    let np = nat_usize(&num_params);
    for (i, ind_type) in ind_types.iter().enumerate() {
        let elab2 = get_bang(elabs2, i, || {
            lean_calls::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_ELAB_STEP2_DEFAULT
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
                    let ty =
                        lean_calls::lean::meta::basic::infer_type(m.inner_mut(), ctor_arg.clone())?;
                    let l =
                        lean_calls::lean::meta::infer_type::get_level(m.inner_mut(), ty.clone())?;
                    let v = term::instantiate_level_mvars(m.inner_mut(), l);
                    let v = lean_calls::lean::level::normalize(&v);
                    if !lean_calls::lean::level::geq(&u, &v) {
                        let mut msg = slean_core::m!(
                            "Invalid universe level in constructor `",
                            ctor.name().clone(),
                            "`: Parameter"
                        );
                        let user_name = lean_calls::lean::meta::basic::get_user_name(
                            m.inner_mut(),
                            lean_calls::lean::expr::fvar_id_bang(ctor_arg),
                        )?;
                        if !lean_calls::init::prelude::has_macro_scopes(&user_name) {
                            msg = cat(msg, slean_core::m!(" `", ctor_arg.clone(), "`"));
                        }
                        msg = cat(
                            msg,
                            slean_core::m!(
                                " has type",
                                lean_calls::lean::message::indent_expr(ty),
                                "\nat universe level",
                                lean_calls::lean::message::indent_d(
                                    lean_calls::lean::message::of_level(v)
                                ),
                                "\nwhich is not less than or equal to the inductive type's resulting universe level",
                                lean_calls::lean::message::indent_d(
                                    lean_calls::lean::message::of_level(u.clone())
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
    lean_calls::lean::meta::basic::mk_forall_f_vars(
        m,
        xs,
        e,
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::Implicit as u8,
    )
}

/// `collectLevelParamsInInductive indTypes`: the level parameters the types and constructors use,
/// in order of occurrence.
pub fn collect_level_params_in_inductive(ind_types: &LList<InductiveType>) -> LArray<Name> {
    use lean_types::init::prelude::InhabitedApi;
    use lean_types::lean::util::collect_level_params::StateApi;
    let mut used = lean_calls::lean::util::collect_level_params::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    for ind_type in ind_types.iter() {
        used = lean_calls::lean::util::collect_level_params::collect_level_params(
            used,
            ind_type.r#type().clone(),
        );
        for ctor in ind_type.ctors().iter() {
            used = lean_calls::lean::util::collect_level_params::collect_level_params(
                used,
                ctor.r#type().clone(),
            );
        }
    }
    used.params().clone()
}

/// `mkIndFVar2Const views indFVars levelNames`: each type's variable mapped to its constant.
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
    use lean_containers::hash_map::HashMapExt;
    let level_params: Vec<Level> = level_names
        .iter()
        .map(|n| Level::param(n.clone()))
        .collect();
    let level_params = LList::from_vec(level_params);
    let mut map = LHashMap::<Expr, Expr>::empty();
    for (i, view) in views.iter().enumerate() {
        let ind_f_var = get_bang(ind_f_vars, i, || {
            use lean_types::init::prelude::InhabitedApi;
            lean_calls::lean::expr::INST_INHABITED_EXPR
                .get()
                .default()
                .clone()
        });
        map = map.insert(
            ind_f_var,
            lean_calls::lean::expr::mk_const(view.decl_name().clone(), level_params.clone()),
        );
    }
    map
}

/// `replaceIndFVarsWithConsts views indFVars levelNames numVars numParams indTypes applyVariables`:
/// the types' variables in the constructors replaced by their constants (applied to the section
/// variables).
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
    use lean_containers::hash_map::HashMapExt;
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
                let f = Closure::from_fn(1, move |args| {
                    let e = Expr::from_obj(args.into_iter().next().expect("a subterm"));
                    if !matches!(e.view(), ExprView::Fvar { .. }) {
                        return LOption::<Expr>::none().into_obj();
                    }
                    match map.get(&e) {
                        None => LOption::<Expr>::none().into_obj(),
                        Some(c) => {
                            let r = if apply_variables {
                                lean_calls::lean::expr::mk_app_n(c.clone(), &prefix)
                            } else {
                                c.clone()
                            };
                            LOption::some(r).into_obj()
                        }
                    }
                });
                let ty = lean_calls::lean::util::replace_expr::replace(&f.into_obj(), &ty);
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
pub fn mk_replace_ind_f_vars(
    m: &mut MetaM<'_>,
    views: &LArray<InductiveView>,
    ind_f_vars: &LArray<Expr>,
    level_params: LList<Name>,
    vars: LArray<Expr>,
    e: Expr,
) -> R<Expr> {
    use lean_containers::hash_map::HashMapExt;
    let map = mk_ind_f_var2_const_map(views, ind_f_vars, &level_params);
    let e = term::instantiate_mvars(m, e);
    let vars = vars.clone();
    let f = Closure::from_fn(1, move |args| {
        let e2 = Expr::from_obj(args.into_iter().next().expect("a subterm"));
        if !matches!(e2.view(), ExprView::Fvar { .. }) {
            return LOption::<Expr>::none().into_obj();
        }
        match map.get(&e2) {
            None => LOption::<Expr>::none().into_obj(),
            Some(c) => LOption::some(lean_calls::lean::expr::mk_app_n(c.clone(), &vars)).into_obj(),
        }
    });
    Ok(lean_calls::lean::util::replace_expr::replace(
        &f.into_obj(),
        &e,
    ))
}

static_names! {
    IND_FVAR_PREFIX = "_indFVar";
}

/// `buildFinalizeContext elabs' levelParams vars params views newIndFVars rs`.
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
        let f = Closure::from_fn(1, |args| {
            let decl = lean_types::lean::local_context::LocalDecl::from_obj(
                args.into_iter().next().expect("a local declaration"),
            );
            let n = lean_calls::lean::local_context::user_name(&decl);
            let n = lean_calls::init::prelude::name_append(IND_FVAR_PREFIX.get().clone(), n);
            lean_calls::lean::local_context::local_decl_set_user_name(decl, n).into_obj()
        });
        lctx = lean_calls::lean::local_context::modify_local_decl(
            lctx,
            lean_calls::lean::expr::fvar_id_bang(r.ind_f_var()),
            f.into_obj(),
        );
    }
    let all_params: Vec<Expr> = vars.iter().chain(params.iter()).cloned().collect();
    let (v2, nf2, lp2, vars2) = (views, new_ind_f_vars, level_params.clone(), vars.clone());
    let replace = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(1, move |mm, args| {
        let e = Expr::from_obj(args.into_iter().next().expect("an expression"));
        mk_replace_ind_f_vars(mm, &v2, &nf2, lp2.clone(), vars2.clone(), e)
            .map(|r| r.into_obj())
            .map_err(|e| e.into_obj())
    });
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
pub fn replace_ind_f_vars(
    num_params: Nat,
    old_f_vars: &LArray<Expr>,
    calls: &LArray<Expr>,
    e: &Expr,
) -> Expr {
    use lean_containers::hash_map::HashMapExt;
    let mut map = LHashMap::<Expr, Expr>::empty();
    for (k, v) in old_f_vars.iter().zip(calls.iter()) {
        map = map.insert(k.clone(), v.clone());
    }
    let np = nat_usize(&num_params);
    let f = Closure::from_fn(1, move |args| {
        let e = Expr::from_obj(args.into_iter().next().expect("a subterm"));
        if matches!(e.view(), ExprView::App { .. }) || np == 0 {
            let f = lean_calls::lean::expr::get_app_fn(&e);
            if let Some(replacement) = map.get(&f) {
                let args = lean_calls::lean::expr::get_app_args(e.clone());
                let rest: Vec<Expr> = args.iter().skip(np).cloned().collect();
                return LOption::some(lean_calls::lean::expr::mk_app_n(
                    replacement.clone(),
                    &LArray::from_vec(rest),
                ))
                .into_obj();
            }
        }
        LOption::<Expr>::none().into_obj()
    });
    lean_calls::lean::util::replace_expr::replace(&f.into_obj(), e)
}

/// `addAndFinalizeInductiveDecl context`: the inductive declaration added, with its auxiliary
/// recursors, then the finalization context.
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
    lean_calls::lean::elab::term::term_elab_m::ensure_no_unassigned_m_vars(m, decl.clone())?;
    lean_calls::lean::add_decl::lean_add_decl(m.inner_mut().inner_mut(), decl, false)?;
    lean_calls::lean::elab::mutual_inductive::add_aux_recs(m, &ind_types)?;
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
pub fn update_view_with_functor_name(view: InductiveView) -> InductiveView {
    use lean_types::lean::elab::mutual_inductive::CtorViewApi;
    let new_ctors: Vec<_> = view
        .ctors()
        .iter()
        .map(|ctor| {
            let n = ctor.decl_name().clone();
            let p = lean_calls::lean::elab::coinductive::add_functor_postfix(
                lean_calls::lean::data::name::get_prefix(&n),
            );
            ctor.clone()
                .with_decl_name(lean_calls::lean::data::name::update_prefix(n, p))
        })
        .collect();
    let decl_name =
        lean_calls::lean::elab::coinductive::add_functor_postfix(view.decl_name().clone());
    view.with_decl_name(decl_name)
        .with_ctors(LArray::from_vec(new_ctors))
}

/// `InductiveViewToCoinductiveElab e`.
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
    use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
    if attrs
        .iter()
        .any(|a| name_eq(a.name(), DEPRECATED_ATTR.get()))
    {
        let ctx = TermContextApi::with_check_deprecated(m.ctx().clone(), false);
        m.with_ctx(&ctx, |m| x(m))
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

/// `mkInductiveDeclCore callback vars elabs rs scopeLevelNames`: the constructors elaborated, the
/// parameters analyzed (section variables and promoted indices), the universes inferred and
/// checked, then `callback` with the resulting context.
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
        lean_calls::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_VIEW_DEFAULT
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
                    lean_calls::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_VIEW_DEFAULT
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
    let k = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(2, move |m, args| {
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
    });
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
            .map(|x| lean_calls::lean::message::of_expr(x.clone()))
            .collect();
        cat(
            text("indFVars: "),
            lean_calls::lean::message::of_list(LList::from_vec(ms)),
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
        lean_calls::lean::expr::INST_INHABITED_EXPR
            .get()
            .default()
            .clone()
    };
    let mut ind_types: Vec<InductiveType> = Vec::new();
    let mut elabs2: Vec<InductiveElabStep2> = Vec::new();
    for (i, view) in views.iter().enumerate() {
        lean_calls::lean::elab::binders::add_local_var_info(
            m,
            view.decl_id().clone(),
            get_bang(&ind_f_vars, i, default_expr),
        )?;
        let r = get_bang(&rs2, i, || {
            lean_calls::lean::elab::mutual_inductive::INST_INHABITED_ELAB_HEADER_RESULT_DEFAULT
                .get()
                .clone()
        });
        let e = get_bang(elabs, i, || {
            lean_calls::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_ELAB_STEP1_DEFAULT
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
        ));
        elabs2.push(elab2);
    }
    lean_calls::lean::elab::synthetic_m_vars::synthesize_synthetic_m_vars_no_postponing(m, false)?;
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
        slean_core::m!("numExplicitParams: ", nep)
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
    let k = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, move |m, args| {
        let vars = LArray::<Expr>::from_obj(args.into_iter().next().expect("the used variables"));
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
        .map_err(|e| e.into_obj())
    });
    lean_calls::lean::elab::mutual_inductive::with_used::<Obj>(
        m,
        &elabs2,
        vars,
        ind_types,
        k.into_obj(),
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
    lean_calls::lean::elab::mutual_inductive::ensure_no_unassigned_m_vars_at_inductives(
        m, &ind_types,
    )?;
    let (its2, es2, vs2, fvs2) = (
        ind_types.clone(),
        elabs2.clone(),
        views.clone(),
        ind_f_vars.clone(),
    );
    let ind_types: LList<InductiveType> = term::without_exporting_when(m, true, move |m| {
        use lean_types::init::prelude::InhabitedApi;
        let mut lmvars: LMVarsState =
            lean_calls::lean::util::collect_level_m_vars::INST_INHABITED_STATE
                .get()
                .default()
                .clone();
        for ind_type in its2.iter() {
            lmvars = lean_calls::lean::util::collect_level_m_vars::collect_level_m_vars(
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
        lean_calls::lean::elab::mutual_inductive::ensure_no_unassigned_level_m_vars_at_inductives(
            m,
            &vs3,
            its3.clone(),
        )?;
        check_resulting_universes(m, vs3.clone(), &es3, nat(num_params), its3.clone())?;
        Ok(unit())
    })?;
    let used_level_names = collect_level_params_in_inductive(&ind_types);
    let r = lean_calls::lean::elab::decl_util::sort_decl_level_params(
        scope_level_names,
        all_user_level_names.clone(),
        &used_level_names,
    );
    use lean_types::init::prelude::ExceptView;
    match r.view() {
        ExceptView::Error { a0 } => {
            use lean_types::init::data::format::basic::{Format, FormatApi};
            let msg = lean_calls::lean::message::of_format(Format::text(a0.clone()));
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
            lean_calls::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_VIEW_DEFAULT
                .get()
                .clone()
        });
        let scope_level_names = lean_calls::lean::elab::term::term_elab_m::get_level_names(m)?;
        inductive_elab_step1_check_level_names(m, &views)?;
        let all_user_level_names = view0.level_names().clone();
        let rf = view0.r#ref().clone();
        with_ref(m, &rf, move |m| {
            let (aul, vs) = (all_user_level_names.clone(), views.clone());
            let x = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
                let rs = elab_headers(m, vs.clone()).map_err(|e| e.into_obj())?;
                lean_calls::lean::elab::synthetic_m_vars::synthesize_synthetic_m_vars_no_postponing(
                    m, false,
                )
                .map_err(|e| e.into_obj())?;
                elab_header_result_check_level_names(m, &rs).map_err(|e| e.into_obj())?;
                let aul2 = aul.clone();
                trace(m, ELAB_INDUCTIVE.get(), move || {
                    let ms: Vec<MessageData> = aul2
                        .iter()
                        .map(|n| lean_calls::lean::message::of_name(n.clone()))
                        .collect();
                    cat(
                        text("level names: "),
                        lean_calls::lean::message::of_list(LList::from_vec(ms)),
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
            lean_calls::lean::elab::term::term_elab_m::with_level_names::<Obj>(
                m,
                all_user_level_names,
                x.into_obj(),
            )
        })
    })
}

/// `mkInductiveDecl vars elabs`: the headers, then the core with `addAndFinalizeInductiveDecl`.
pub fn mk_inductive_decl(
    m: &mut TermM<'_>,
    vars: LArray<Expr>,
    elabs: LArray<InductiveElabStep1>,
) -> R<FinalizeContext> {
    let k = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(4, |m, args| {
        let mut it = args.into_iter();
        let vars = LArray::<Expr>::from_obj(it.next().expect("vars"));
        let elabs = LArray::<InductiveElabStep1>::from_obj(it.next().expect("elabs"));
        let rs = LArray::<PreElabHeaderResult>::from_obj(it.next().expect("rs"));
        let scope_level_names = LList::<Name>::from_obj(it.next().expect("scope level names"));
        let callback = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, |m, args| {
            let ctx = AddAndFinalizeContext::from_obj(args.into_iter().next().expect("context"));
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
pub fn mk_aux_constructions(m: &mut TermM<'_>, decl_names: &LArray<Name>) -> R<()> {
    use slean_core::rt::CoreOps;
    let env = m.inner().inner().env();
    let has = |n: &Name| lean_calls::lean::environment::contains(env.clone(), n.clone(), true);
    let has_eq = has(EQ_NAME.get());
    let has_heq = has(HEQ_NAME.get());
    let has_unit = has(PUNIT_NAME.get());
    let has_prod = has(PROD_NAME.get());
    let has_nat = has(NAT_NAME.get());
    for n in decl_names.iter() {
        let mm = m.inner_mut();
        if has_unit {
            lean_calls::lean::meta::constructions::cases_on::mk_cases_on(mm, n.clone())?;
        }
        lean_calls::lean::meta::constructions::rec_on::mk_rec_on(mm, n.clone())?;
        if has_nat {
            lean_calls::lean::meta::constructions::ctor_idx::mk_ctor_idx(mm, n.clone())?;
        }
        if has_nat {
            lean_calls::lean::meta::constructions::ctor_elim::mk_ctor_elim(mm, n.clone())?;
        }
        if has_unit && has_eq && has_heq {
            lean_calls::lean::meta::constructions::no_confusion::lean_mk_no_confusion(
                mm,
                n.clone(),
            )?;
        }
        if has_unit && has_prod {
            lean_calls::lean::meta::constructions::b_rec_on::mk_below(mm, n.clone())?;
        }
    }
    for n in decl_names.iter() {
        if has_unit && has_prod {
            lean_calls::lean::meta::constructions::b_rec_on::mk_b_rec_on(m.inner_mut(), n.clone())?;
        }
    }
    Ok(())
}

/// `elabInductiveViews vars elabs`: the inductive declaration added and compiled, then its
/// auxiliary constructions, `sizeOf` instances, `below` and injectivity theorems.
pub fn elab_inductive_views(
    m: &mut TermM<'_>,
    vars: LArray<Expr>,
    elabs: LArray<InductiveElabStep1>,
) -> R<FinalizeContext> {
    use lean_types::lean::elab::mutual_inductive::{CtorViewApi, InductiveElabStep1Api};
    let e0 = get_bang(&elabs, 0, || {
        lean_calls::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_ELAB_STEP1_DEFAULT
            .get()
            .clone()
    });
    let view0 = e0.view_().clone();
    let rf = view0.r#ref().clone();
    let decl_name0 = view0.decl_name().clone();
    with_decl_name_t(m, decl_name0, move |m| {
        let (rf, view0, vars, elabs) = (rf.clone(), view0.clone(), vars.clone(), elabs.clone());
        with_ref(m, &rf, move |m| {
            let is_exporting = !lean_calls::lean::private_name::is_private_name(view0.decl_name());
            term::with_exporting(m, is_exporting, move |m| {
                let res = mk_inductive_decl(m, vars.clone(), elabs.clone())?;
                let names: LArray<Name> = LArray::from_vec(
                    elabs
                        .iter()
                        .map(|e| e.view_().decl_name().clone())
                        .collect(),
                );
                lean_calls::lean::core_m::compile_decls(
                    m.inner_mut().inner_mut(),
                    names.clone(),
                    true,
                )?;
                let private_ctor = view0
                    .ctors()
                    .iter()
                    .any(|c| lean_calls::lean::private_name::is_private_name(c.decl_name()));
                let (names2, v0, es) = (names.clone(), view0.clone(), elabs.clone());
                term::without_exporting_when(m, private_ctor, move |m| {
                    mk_aux_constructions(m, &names2)?;
                    if !v0.is_class() {
                        lean_calls::lean::meta::size_of::mk_size_of_instances(
                            m.inner_mut(),
                            v0.decl_name().clone(),
                        )?;
                        lean_calls::lean::meta::ind_pred_below::mk_below(
                            m.inner_mut(),
                            v0.decl_name().clone(),
                        )?;
                        for e in es.iter() {
                            lean_calls::lean::meta::injective::mk_injective_theorems(
                                m.inner_mut(),
                                e.view_().decl_name().clone(),
                            )?;
                        }
                    }
                    Ok(unit())
                })?;
                for e in elabs.iter() {
                    let core = m.inner_mut().inner_mut();
                    lean_calls::lean::core_m::enable_realizations_for_const(
                        core,
                        e.view_().decl_name().clone(),
                    )?;
                    for ctor in e.view_().ctors().iter() {
                        lean_calls::lean::core_m::enable_realizations_for_const(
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
    let k = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, move |m, args| {
        let e2 = Expr::from_obj(args.into_iter().next().expect("an expression"));
        let exposed = lean_calls::lean::elab::term::term_elab_m::expose_level_m_vars(
            m.inner_mut(),
            t.clone(),
        )
        .map_err(|e| e.into_obj())?;
        let msg = cat(
            cat(
                cat(head.clone(), lean_calls::lean::message::indent_expr(e2)),
                text(tail),
            ),
            lean_calls::lean::message::indent_expr(exposed),
        );
        throw_error::<_, Obj>(m, msg).map_err(|e| e.into_obj())
    });
    lean_calls::lean::elab::term::term_elab_m::for_each_expr_with_exposed_level_m_vars(
        m,
        e,
        k.into_obj(),
    )?;
    Ok(())
}

/// `ensureNoUnassignedLevelMVarsAtInductives views indTypes`: no universe metavariable left in the
/// types and constructors (logged through their error infos, else reported at an expression).
pub fn ensure_no_unassigned_level_m_vars_at_inductives(
    m: &mut TermM<'_>,
    views: &LArray<InductiveView>,
    ind_types: LList<InductiveType>,
) -> R<()> {
    use lean_types::init::prelude::InhabitedApi;
    use lean_types::lean::elab::mutual_inductive::CtorViewApi;
    use lean_types::lean::util::collect_level_m_vars::StateApi as _;
    let mut lmvars = lean_calls::lean::util::collect_level_m_vars::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    for ind_type in ind_types.iter() {
        lmvars = lean_calls::lean::util::collect_level_m_vars::collect_level_m_vars(
            lmvars,
            ind_type.r#type().clone(),
        );
        for ctor in ind_type.ctors().iter() {
            lmvars = lean_calls::lean::util::collect_level_m_vars::collect_level_m_vars(
                lmvars,
                ctor.r#type().clone(),
            );
        }
    }
    let pending = lmvars.result().clone();
    if pending.is_empty() {
        return Ok(());
    }
    if lean_calls::lean::elab::term::term_elab_m::log_unassigned_level_m_vars_using_error_infos(
        m, &pending,
    )? {
        return Err(slean_elab::exception::abort_command_exception());
    }
    let has_errors = m
        .inner()
        .inner()
        .with_state(|s| lean_calls::lean::message::has_errors(s.messages()));
    if has_errors {
        return Err(slean_elab::exception::abort_command_exception());
    }
    for (view, ind_type) in views.iter().zip(ind_types.iter()) {
        let rf = view.r#ref().clone();
        let (view, ind_type) = (view.clone(), ind_type.clone());
        with_ref(m, &rf, move |m| {
            throw_at_exposed_level_mvars(
                m,
                ind_type.r#type().clone(),
                ind_type.r#type().clone(),
                slean_core::m!(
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
                            let arg_ty = lean_calls::lean::meta::basic::infer_type(
                                m.inner_mut(),
                                arg.clone(),
                            )?;
                            throw_at_exposed_level_mvars(
                                m,
                                arg_ty.clone(),
                                arg_ty,
                                slean_core::m!(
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
                            slean_core::m!(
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
pub fn elab_flat_inductive_views(
    m: &mut TermM<'_>,
    vars: LArray<Expr>,
    elabs: LArray<InductiveElabStep1>,
) -> R<()> {
    use lean_types::lean::elab::mutual_inductive::{CtorViewApi, InductiveElabStep1Api};
    let e0 = get_bang(&elabs, 0, || {
        lean_calls::lean::elab::mutual_inductive::INST_INHABITED_INDUCTIVE_ELAB_STEP1_DEFAULT
            .get()
            .clone()
    });
    let view0 = e0.view_().clone();
    let rf = view0.r#ref().clone();
    let decl_name0 = view0.decl_name().clone();
    with_decl_name_t(m, decl_name0, move |m| {
        let (rf, view0, vars, elabs) = (rf.clone(), view0.clone(), vars.clone(), elabs.clone());
        with_ref(m, &rf, move |m| {
            let is_exporting = !lean_calls::lean::private_name::is_private_name(view0.decl_name());
            term::with_exporting(m, is_exporting, move |m| {
                let k = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(4, |m, args| {
                    let mut it = args.into_iter();
                    let vars = LArray::<Expr>::from_obj(it.next().expect("vars"));
                    let elabs = LArray::<InductiveElabStep1>::from_obj(it.next().expect("elabs"));
                    let rs = LArray::<PreElabHeaderResult>::from_obj(it.next().expect("rs"));
                    let sln = LList::<Name>::from_obj(it.next().expect("scope level names"));
                    let callback =
                        Closure::from_monadic_fn::<lean_types::monad::TermFamily>(1, |m, args| {
                            use lean_types::lean::elab::mutual_inductive::AddAndFinalizeContextApi;
                            let c = AddAndFinalizeContext::from_obj(
                                args.into_iter().next().expect("context"),
                            );
                            lean_calls::lean::elab::mutual_inductive::mk_flat_inductive(
                                m,
                                c.views().clone(),
                                c.ind_f_vars().clone(),
                                c.level_params().clone(),
                                c.num_vars().clone(),
                                c.num_params().clone(),
                                c.ind_types().clone(),
                            )
                            .map(|r| r.into_obj())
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
                lean_calls::lean::core_m::compile_decls(
                    m.inner_mut().inner_mut(),
                    names.clone(),
                    true,
                )?;
                let private_ctor = view0
                    .ctors()
                    .iter()
                    .any(|c| lean_calls::lean::private_name::is_private_name(c.decl_name()));
                let names2 = names.clone();
                term::without_exporting_when(m, private_ctor, move |m| {
                    mk_aux_constructions(m, &names2)?;
                    Ok(unit())
                })?;
                for e in elabs.iter() {
                    lean_calls::lean::core_m::enable_realizations_for_const(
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
pub fn add_term_info_views(m: &mut TermM<'_>, views: LArray<InductiveView>) -> R<()> {
    let x = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
        (|| -> R<()> {
            use lean_types::lean::elab::mutual_inductive::CtorViewApi;
            for view in views.iter() {
                let c = lean_calls::lean::elab::mutual_inductive::mk_const_with_level_params_at_add_term_info_views(
                    m,
                    view.decl_name().clone(),
                )?;
                lean_calls::lean::elab::term::term_elab_m::add_term_info_prime(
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
                    if lean_calls::init::prelude::syntax_get_pos_q(ctor.decl_id(), true)
                        .get()
                        .is_some()
                    {
                        let c = lean_calls::lean::elab::mutual_inductive::mk_const_with_level_params_at_add_term_info_views(
                            m,
                            ctor.decl_name().clone(),
                        )?;
                        lean_calls::lean::elab::term::term_elab_m::add_term_info_prime(
                            m,
                            ctor.decl_id().clone(),
                            c,
                            lean_types::Option::none(),
                            lean_types::Option::none(),
                            Name::anonymous(),
                            true,
                            false,
                        )?;
                        lean_calls::lean::core_m::enable_realizations_for_const(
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
    lean_calls::lean::elab::mutual_inductive::with_save_info_context_at_add_term_info_views(
        m,
        x.into_obj(),
    )?;
    Ok(())
}

/// `Term.withDeclName name x` (the compiled original: the reader update, the parent declaration's
/// info context and the auxiliary-name generator).
fn with_decl_name_t<T: Value>(
    m: &mut TermM<'_>,
    name: Name,
    x: impl Fn(&mut TermM<'_>) -> R<T> + 'static,
) -> R<T> {
    let k = Closure::from_monadic_fn::<lean_types::monad::TermFamily>(0, move |m, _| {
        x(m).map(|v| v.into_obj()).map_err(|e| e.into_obj())
    });
    let r =
        lean_calls::lean::elab::term::term_elab_m::with_decl_name::<Obj>(m, name, k.into_obj())?;
    Ok(T::from_obj(r))
}
