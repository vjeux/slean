//! Port of `Lean.Server.GoTo` (`src/Lean/Server/GoTo.lean`): the targets of go-to-definition,
//! go-to-declaration and go-to-type-definition for an info node. `locationLinksFromImport` (it
//! matches a syntax quotation) stays compiled; the derived `GoToKind`
//! instances are lean-derive's (spec 002 FR17).
//!
//! `GoToM := ReaderT GoToContext MetaM` is the handle `lean_types::monad::GoToM`.

use crate::core::ext_calls;
use crate::meta::basic::MetaOps;
use crate::server::server::utils::{document_uri_from_module_q, syntax_range_to_lsp_range};
use crate::server::support;
use lean_obj::closure::Closure;
use lean_obj::monad::{LeanRef, MonadHandle, ReaderLayer};
use lean_obj::{LArray, LString, Obj, Shared, Value};
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::declaration_range::DeclarationRanges;
use lean_types::lean::data::lsp::basic::LocationLink;
use lean_types::lean::data::lsp::basic_aux::{Position as LspPosition, Range};
use lean_types::lean::data::lsp::internal::{LeanDeclIdent, LeanLocationLink};
use lean_types::lean::elab::info_tree::types::{
    CommandInfo, ContextInfo, DelabTermInfo, ErrorNameInfo, FieldInfo, Info, InfoTree, InfoView,
    OptionInfo, TermInfo,
};
use lean_types::lean::elab::info_tree::util::InfoWithCtx;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::proj_fns::ProjectionFunctionInfo;
use lean_types::lean::server::go_to::{GoToContext, GoToKind};
use lean_types::lean::server::utils::DocumentMeta;
use lean_types::monad::{GoToM, MetaM};
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_rt::containers::tree_map::TreeMapExt;

type Links = LArray<LeanLocationLink>;
type MResult<T> = Result<T, Exception>;

/// `MonadLift IO CoreM` (`liftIOCore`): an IO error becomes `Exception.error ref (toString e)`.
fn lift_io<T>(m: &MetaM<'_>, r: Result<T, IoError>) -> MResult<T> {
    r.map_err(|e| {
        let msg = crate::data::vocab::message::message_of_format(Format::text(
            slean_init::system::init::system::io_error::to_string(e),
        ));
        Exception::error(m.inner().ctx().r#ref().clone(), msg)
    })
}

/// `Lean.Server.GoToKind.determineTargetExprs kind ti`: for `.type`, the constants and free
/// variables of the term's type (each structurally distinct one once, in `forEach` order); else
/// the term.
#[lean_obj::lean_export("Lean.Server.GoToKind.determineTargetExprs", boxed, repr(x0 = u8))]
pub fn go_to_kind_determine_target_exprs(
    m: &mut MetaM<'_>,
    kind: GoToKind,
    ti: TermInfo,
) -> MResult<LArray<Expr>> {
    match kind {
        GoToKind::Type => {
            let ty = m.infer_type(ti.expr().clone())?;
            let ty = m.instantiate_mvars(ty);
            let mut out = Vec::new();
            let mut cache: std::collections::HashMap<u64, Vec<Expr>> = Default::default();
            for_each_visit(&ty, &mut cache, &mut |e| {
                if matches!(e.view(), ExprView::Fvar { .. } | ExprView::Const { .. }) {
                    out.push(e.clone());
                }
            });
            Ok(LArray::from_vec(out))
        }
        _ => {
            let e = m.instantiate_mvars(ti.expr().clone());
            Ok(LArray::from_vec(vec![e]))
        }
    }
}

/// `ForEachExpr.visit` with a function that always continues: `g` on each subterm once
/// (`MonadCacheT Expr`, keyed by `Expr.hash` and `==`), pre-order.
fn for_each_visit(
    e: &Expr,
    cache: &mut std::collections::HashMap<u64, Vec<Expr>>,
    g: &mut dyn FnMut(&Expr),
) {
    let h = crate::data::vocab::expr::hash(e);
    let bucket = cache.entry(h).or_default();
    if bucket
        .iter()
        .any(|x| slean_leanobj::expr_eq::expr_eqv(x, e))
    {
        return;
    }
    bucket.push(e.clone());
    g(e);
    match e.view() {
        ExprView::ForallE {
            binder_type: d,
            body: b,
            ..
        }
        | ExprView::Lam {
            binder_type: d,
            body: b,
            ..
        } => {
            for_each_visit(d, cache, g);
            for_each_visit(b, cache, g);
        }
        ExprView::LetE {
            r#type: t,
            value: v,
            body: b,
            ..
        } => {
            for_each_visit(t, cache, g);
            for_each_visit(v, cache, g);
            for_each_visit(b, cache, g);
        }
        ExprView::App { r#fn: f, arg: a } => {
            for_each_visit(f, cache, g);
            for_each_visit(a, cache, g);
        }
        ExprView::Mdata { expr: b, .. } => for_each_visit(b, cache, g),
        ExprView::Proj { r#struct: b, .. } => for_each_visit(b, cache, g),
        _ => {}
    }
}

/// `Lean.Server.getInstanceProjectionArg? e`: the instance argument of the projection `e`
/// reduces to (reducible transparency).
#[lean_obj::lean_export("Lean.Server.getInstanceProjectionArg?", boxed)]
pub fn get_instance_projection_arg_q(m: &mut MetaM<'_>, e: Expr) -> MResult<LOption<Expr>> {
    let r = m.with_reducible(|m| get_instance_projection_arg_reduce_to_projection_q(m, e))?;
    let Some(pr) = r.get() else {
        return Ok(LOption::none());
    };
    let (e, proj_info) = pr.view();
    let inst_idx = proj_info
        .num_params()
        .to_u64()
        .map_or(usize::MAX, |n| n as usize);
    let app_args = crate::data::vocab::expr::get_app_args(e.clone());
    Ok(LOption::from_option(app_args.get(inst_idx).cloned()))
}

/// `Lean.Server.getInstanceProjectionArg?.reduceToProjection? e`: `e` unfolded until its head is
/// a projection function.
#[lean_obj::lean_export(
    "_private.Lean.Server.GoTo.0.Lean.Server.getInstanceProjectionArg?.reduceToProjection?",
    boxed
)]
pub fn get_instance_projection_arg_reduce_to_projection_q(
    m: &mut MetaM<'_>,
    e: Expr,
) -> MResult<LOption<Prod<Expr, ProjectionFunctionInfo>>> {
    let env = m.env();
    let head = crate::data::vocab::expr::get_app_fn_prime(&e);
    let ExprView::Const { decl_name: n, .. } = head.view() else {
        return Ok(LOption::none());
    };
    if let Some(proj_info) = crate::core::proj_fns::get_projection_fn_info_q(env, n.clone()).get() {
        return Ok(LOption::some(Prod::new(e.clone(), proj_info.clone())));
    }
    match crate::meta::whnf::exports::unfold_definition_q(m, e, false)?.get() {
        Some(e) => get_instance_projection_arg_reduce_to_projection_q(m, e.clone()),
        None => Ok(LOption::none()),
    }
}

/// `Lean.Server.isInstanceProjection e`.
#[lean_obj::lean_export("Lean.Server.isInstanceProjection", boxed)]
pub fn is_instance_projection(m: &mut MetaM<'_>, e: Expr) -> MResult<bool> {
    Ok(get_instance_projection_arg_q(m, e)?.get().is_some())
}

/// `Lean.Server.isInstanceProjectionInfoFor kind ti1 ti2`: whether `ti1` is an instance
/// projection info that subsumes `ti2`.
#[lean_obj::lean_export("Lean.Server.isInstanceProjectionInfoFor", boxed, repr(x0 = u8))]
pub fn is_instance_projection_info_for(
    m: &mut MetaM<'_>,
    kind: GoToKind,
    ti1: TermInfo,
    ti2: TermInfo,
) -> MResult<bool> {
    if kind == GoToKind::Type {
        return Ok(false);
    }
    let Some(start1) =
        slean_init::core_data::init::prelude::syntax_get_pos_q(ti1.to_elab_info().stx(), true)
            .get()
            .cloned()
    else {
        return Ok(false);
    };
    let Some(start2) =
        slean_init::core_data::init::prelude::syntax_get_pos_q(ti2.to_elab_info().stx(), true)
            .get()
            .cloned()
    else {
        return Ok(false);
    };
    if start1.byte_idx() != start2.byte_idx() {
        return Ok(false);
    }
    let e1 = m.instantiate_mvars(ti1.expr().clone());
    let e2 = m.instantiate_mvars(ti2.expr().clone());
    if !is_instance_projection(m, e1.clone())? || is_instance_projection(m, e2.clone())? {
        return Ok(false);
    }
    Ok(slean_leanobj::expr_eq::expr_eqv(
        &crate::data::vocab::expr::get_app_fn_prime(&e1),
        &crate::data::vocab::expr::get_app_fn_prime(&e2),
    ))
}

/// `Lean.Server.GoToM.run ctx ci lctx act` (IO): `act` in `ci`'s context with `lctx`.
#[lean_obj::lean_export("Lean.Server.GoToM.run", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, void), red_arg_boxed)]
pub fn go_to_m_run(
    ctx: GoToContext,
    ci: ContextInfo,
    lctx: LocalContext,
    act: Obj,
) -> Result<Obj, IoError> {
    let act = Closure::from_obj(act).apply1(ctx.into_obj());
    crate::elab::info_tree::main::context_info_run_meta_m(ci, lctx, act)
}

/// `findDeclarationRanges? declName` at `GoToM`: the ranges of the declaration (of the
/// declaration the auxiliary recursor, `noConfusion` or recursor belongs to), else the builtin
/// ranges.
fn find_declaration_ranges_q(m: &mut GoToM<'_>, decl_name: &Name) -> Option<DeclarationRanges> {
    let env = m.inner().env();
    let target = if crate::core::aux_recursor::is_aux_recursor(env.clone(), decl_name.clone())
        || crate::core::aux_recursor::is_no_confusion(env.clone(), decl_name.clone())
        || crate::env::monad_env::is_rec_core(env.clone(), decl_name.clone())
    {
        match decl_name.view() {
            lean_types::init::prelude::NameView::Str { pre, .. }
            | lean_types::init::prelude::NameView::Num { pre, .. } => pre.clone(),
            _ => Name::anonymous(),
        }
    } else {
        decl_name.clone()
    };
    // `findDeclarationRangesCore?`: `declRangeExt.find? (level := .server) env declName`.
    let ext = crate::lean_globals::lean::declaration_range::DECL_RANGE_EXT.get();
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    // The `Inhabited` default only pads the binary search's key.
    let inh = lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0));
    let ranges = ext_calls::find_q(inh, ext, env, target, &mode, 1);
    match ranges.get() {
        Some(r) => Some(r.clone()),
        None => {
            let builtin = LeanRef::<
                lean_types::lean_std::data::tree_map::basic::TreeMap<Name, DeclarationRanges>,
            >::new(
                crate::lean_globals::lean::declaration_range::BUILTIN_DECL_RANGES
                    .get()
                    .clone(),
            )
            .expect("builtinDeclRanges is an IO.Ref")
            .get();
            builtin
                .get(slean_rt::containers::name::quick_cmp, decl_name)
                .cloned()
        }
    }
}

fn origin_selection_range(ctx: &GoToContext) -> LOption<Range> {
    let Some(i) = ctx.origin_info_q().get() else {
        return LOption::none();
    };
    match crate::elab::info_tree::util::range_q(i).get() {
        Some(r) => LOption::some(syntax_range_to_lsp_range(
            ctx.doc().text().clone(),
            r.clone(),
        )),
        None => LOption::none(),
    }
}

fn link(
    origin: LOption<Range>,
    target_uri: LString,
    target_range: Range,
    target_selection_range: Range,
    ident: LOption<LeanDeclIdent>,
    is_default: bool,
) -> LeanLocationLink {
    LeanLocationLink::mk(
        LocationLink::mk(origin, target_uri, target_range, target_selection_range),
        ident,
        is_default,
    )
}

/// `Lean.Server.locationLinksFromDecl declName`: the declaration's location.
#[lean_obj::lean_export("Lean.Server.locationLinksFromDecl", boxed)]
pub fn location_links_from_decl(m: &mut GoToM<'_>, decl_name: Name) -> MResult<Links> {
    let env = m.inner().env();
    if !crate::env::environment::contains(env, decl_name.clone(), true) {
        return Ok(LArray::new());
    }
    let Some(pr) = location_links_from_decl_decl_mod_q(m, decl_name.clone())?
        .get()
        .cloned()
    else {
        return Ok(LArray::new());
    };
    let (decl_mod_name, decl_mod_uri) = pr.view();
    let Some(ranges) = find_declaration_ranges_q(m, &decl_name) else {
        return Ok(LArray::new());
    };
    let ctx = m.ctx();
    let ll = link(
        origin_selection_range(ctx),
        decl_mod_uri.clone(),
        crate::data::data::lsp_utf16::to_lsp_range(ranges.range().clone()),
        crate::data::data::lsp_utf16::to_lsp_range(ranges.selection_range().clone()),
        LOption::some(LeanDeclIdent::mk(
            decl_mod_name.clone(),
            slean_init::core_data::init::prelude::name_erase_macro_scopes(&decl_name),
        )),
        false,
    );
    Ok(LArray::from_vec(vec![ll]))
}

/// `Lean.Server.locationLinksFromDecl.declMod?`: the declaration's module and its URI (the
/// current document for a declaration of this file).
#[lean_obj::lean_export(
    "_private.Lean.Server.GoTo.0.Lean.Server.locationLinksFromDecl.declMod?",
    boxed
)]
pub fn location_links_from_decl_decl_mod_q(
    m: &mut GoToM<'_>,
    decl_name: Name,
) -> MResult<LOption<Prod<Name, LString>>> {
    let decl_mod = crate::elab::info_tree::util::find_module_of(m.inner_mut(), decl_name)?;
    match decl_mod.get() {
        Some(decl_mod_name) => {
            let uri = lift_io(m.inner(), document_uri_from_module_q(decl_mod_name.clone()))?;
            match uri.get() {
                Some(uri) => Ok(LOption::some(Prod::new(decl_mod_name.clone(), uri.clone()))),
                None => Ok(LOption::none()),
            }
        }
        None => {
            let doc = m.ctx().doc();
            Ok(LOption::some(Prod::new(
                doc.r#mod().clone(),
                doc.uri().clone(),
            )))
        }
    }
}

/// `Lean.Server.locationLinksFromBinder id`: the binder of the free variable.
#[lean_obj::lean_export("Lean.Server.locationLinksFromBinder", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn location_links_from_binder(m: &mut GoToM<'_>, id: FVarId) -> MResult<Links> {
    let ctx = m.ctx();
    let doc = ctx.doc();
    let Some(binder_info) = location_links_from_binder_binder_info_q(m, id)?
        .get()
        .cloned()
    else {
        return Ok(LArray::new());
    };
    let Some(range) = crate::elab::info_tree::util::range_q(&binder_info)
        .get()
        .cloned()
    else {
        return Ok(LArray::new());
    };
    let range = syntax_range_to_lsp_range(doc.text().clone(), range);
    let ll = link(
        origin_selection_range(ctx),
        doc.uri().clone(),
        range.clone(),
        range,
        LOption::none(),
        false,
    );
    Ok(LArray::from_vec(vec![ll]))
}

/// `Lean.Server.locationLinksFromBinder.binderInfo?`: the binder's term info in the info tree.
#[lean_obj::lean_export("_private.Lean.Server.GoTo.0.Lean.Server.locationLinksFromBinder.binderInfo?", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn location_links_from_binder_binder_info_q(
    m: &mut GoToM<'_>,
    id: FVarId,
) -> MResult<LOption<Info>> {
    let Some(info_tree) = m.ctx().info_tree_q().get().cloned() else {
        return Ok(LOption::none());
    };
    let id = Shared::new(id);
    let p = crate::server::support::closure_fn(1, move |a| {
        let i = Info::from_obj(support::arg1(a));
        let r = match i.view() {
            InfoView::OfTermInfo { i: ti } if ti.is_binder() => match ti.expr().view() {
                ExprView::Fvar { fvar_id } => fvar_id.name() == id.get().name(),
                _ => false,
            },
            _ => false,
        };
        support::of_bool(r)
    });
    Ok(crate::elab::info_tree::basic::find_info_q(
        p.into_obj(),
        info_tree,
    ))
}

/// `Lean.Server.locationLinksDefault`: the elaborator of the origin info (and its syntax kind's
/// declaration, for go-to-declaration), as default links.
#[lean_obj::lean_export("Lean.Server.locationLinksDefault", boxed)]
pub fn location_links_default(m: &mut GoToM<'_>) -> MResult<Links> {
    let names = location_links_default_default_decl_names(m)?;
    let mut ll: Vec<LeanLocationLink> = Vec::new();
    for name in names.iter() {
        ll.extend(location_links_from_decl(m, name.clone())?.iter().cloned());
    }
    Ok(LArray::from_vec(
        ll.into_iter().map(|l| l.with_is_default(true)).collect(),
    ))
}

/// `Lean.Server.locationLinksDefault.defaultDeclNames`.
#[lean_obj::lean_export("_private.Lean.Server.GoTo.0.Lean.Server.locationLinksDefault.defaultDeclNames", boxed, red_arg(x0 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn location_links_default_default_decl_names(m: &mut GoToM<'_>) -> MResult<LArray<Name>> {
    let ctx = m.ctx();
    let env = m.inner().env();
    let Some(origin_info) = ctx.origin_info_q().get() else {
        return Ok(LArray::new());
    };
    let Some(ei) = crate::elab::info_tree::basic::to_elab_info_q(origin_info.clone())
        .get()
        .cloned()
    else {
        return Ok(LArray::new());
    };
    let e = ei.elaborator();
    if *e == support::name(&["Delab"]) {
        return Ok(LArray::new());
    }
    if *e == support::name(&["Lean", "Elab", "Term", "elabApp"])
        || *e == support::name(&["Lean", "Elab", "Term", "elabIdent"])
    {
        return Ok(LArray::new());
    }
    let mut names = Vec::new();
    if crate::env::environment::contains(env.clone(), e.clone(), true) {
        names.push(e.clone());
    }
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(ei.stx().clone());
    if ctx.kind() == GoToKind::Declaration
        && crate::env::environment::contains(env, kind.clone(), true)
    {
        names.push(kind);
    }
    Ok(LArray::from_vec(names))
}

/// `Lean.Server.locationLinksFromErrorNameInfo eni`: the error explanation's declaration.
#[lean_obj::lean_export("Lean.Server.locationLinksFromErrorNameInfo", boxed)]
pub fn location_links_from_error_name_info(
    m: &mut GoToM<'_>,
    eni: &ErrorNameInfo,
) -> MResult<Links> {
    let Some(explan) =
        crate::elab::info_tree::util::get_error_explanation(m.inner(), eni.error_name())
            .get()
            .cloned()
    else {
        return Ok(LArray::new());
    };
    let Some(loc) = explan.decl_loc_q().get().cloned() else {
        return Ok(LArray::new());
    };
    let Some(mod_uri) = lift_io(m.inner(), document_uri_from_module_q(loc.module().clone()))?
        .get()
        .cloned()
    else {
        return Ok(LArray::new());
    };
    let range = crate::data::data::lsp_utf16::to_lsp_range(loc.range().clone());
    let ctx = m.ctx();
    let origin = match crate::data::vocab::syntax::get_range_q(eni.stx(), true).get() {
        Some(r) => LOption::some(syntax_range_to_lsp_range(
            ctx.doc().text().clone(),
            r.clone(),
        )),
        None => LOption::none(),
    };
    let l = link(
        origin,
        mod_uri,
        range.clone(),
        range,
        LOption::none(),
        false,
    );
    Ok(LArray::from_vec(vec![l]))
}

/// `Lean.Server.locationLinksFromInstanceProjection e`: the instances in the projection's
/// instance argument, then the projection.
#[lean_obj::lean_export("Lean.Server.locationLinksFromInstanceProjection", boxed)]
pub fn location_links_from_instance_projection(m: &mut GoToM<'_>, e: Expr) -> MResult<Links> {
    let head = crate::data::vocab::expr::consume_mdata(&crate::data::vocab::expr::get_app_fn(&e));
    let ExprView::Const { decl_name: n, .. } = head.view() else {
        return Ok(LArray::new());
    };
    let n = n.clone();
    let Some(inst_arg) = get_instance_projection_arg_q(m.inner_mut(), e)?
        .get()
        .cloned()
    else {
        return Ok(LArray::new());
    };
    let mut results: Vec<LeanLocationLink> = Vec::new();
    for inst in location_links_from_instance_projection_extract_instances(m, inst_arg)?.iter() {
        results.extend(location_links_from_decl(m, inst.clone())?.iter().cloned());
    }
    results.extend(location_links_from_decl(m, n)?.iter().cloned());
    Ok(LArray::from_vec(results))
}

/// `Lean.Server.locationLinksFromInstanceProjection.extractInstances e`: the instance constants
/// of `e`, arguments before functions.
#[lean_obj::lean_export("_private.Lean.Server.GoTo.0.Lean.Server.locationLinksFromInstanceProjection.extractInstances", boxed, red_arg(x0, x5 borrowed, void), red_arg_boxed)]
pub fn location_links_from_instance_projection_extract_instances(
    m: &mut GoToM<'_>,
    e: Expr,
) -> MResult<LArray<Name>> {
    match e.view() {
        ExprView::Const { decl_name, .. } => {
            if !crate::meta::instances::exports::is_instance(m.inner_mut().core_mut(), decl_name)? {
                return Ok(LArray::new());
            }
            Ok(LArray::from_vec(vec![decl_name.clone()]))
        }
        ExprView::App { r#fn: f, arg } => {
            let (f, arg) = (f.clone(), arg.clone());
            let fn_instances = location_links_from_instance_projection_extract_instances(m, f)?;
            let arg_instances = location_links_from_instance_projection_extract_instances(m, arg)?;
            let mut out: Vec<Name> = arg_instances.iter().cloned().collect();
            out.extend(fn_instances.iter().cloned());
            Ok(LArray::from_vec(out))
        }
        ExprView::Mdata { expr, .. } => {
            location_links_from_instance_projection_extract_instances(m, expr.clone())
        }
        _ => Ok(LArray::new()),
    }
}

/// `Lean.Server.locationLinksFromTermInfo ti`.
#[lean_obj::lean_export("Lean.Server.locationLinksFromTermInfo", boxed)]
pub fn location_links_from_term_info(m: &mut GoToM<'_>, ti: TermInfo) -> MResult<Links> {
    let kind = m.ctx().kind();
    let mut ll: Vec<LeanLocationLink> = Vec::new();
    let exprs = go_to_kind_determine_target_exprs(m.inner_mut(), kind, ti)?;
    for expr in exprs.iter() {
        let new_ll = match crate::data::vocab::expr::consume_mdata(expr).view() {
            ExprView::Const { decl_name: n, .. } => location_links_from_decl(m, n.clone())?,
            ExprView::Fvar { fvar_id } => location_links_from_binder(m, fvar_id.clone())?,
            _ => location_links_from_instance_projection(m, expr.clone())?,
        };
        ll.extend(new_ll.iter().cloned());
    }
    Ok(LArray::from_vec(ll))
}

/// `Lean.Server.locationLinksFromDelabTermInfo dti`: the delaborated term's recorded location,
/// else its term's links.
#[lean_obj::lean_export("Lean.Server.locationLinksFromDelabTermInfo", boxed)]
pub fn location_links_from_delab_term_info(
    m: &mut GoToM<'_>,
    dti: DelabTermInfo,
) -> MResult<Links> {
    let ti = dti.to_term_info().clone();
    let Some(location) = dti.location_q().get().cloned() else {
        return location_links_from_term_info(m, ti);
    };
    let Some(target_uri) = lift_io(
        m.inner(),
        document_uri_from_module_q(location.module().clone()),
    )?
    .get()
    .cloned() else {
        return location_links_from_term_info(m, ti);
    };
    let range = crate::data::data::lsp_utf16::to_lsp_range(location.range().clone());
    let ctx = m.ctx();
    let origin =
        match crate::elab::info_tree::util::range_q(&Info::of_delab_term_info(dti.clone())).get() {
            Some(r) => LOption::some(syntax_range_to_lsp_range(
                ctx.doc().text().clone(),
                r.clone(),
            )),
            None => LOption::none(),
        };
    let result = link(
        origin,
        target_uri,
        range.clone(),
        range,
        LOption::none(),
        false,
    );
    Ok(LArray::from_vec(vec![result]))
}

/// `Lean.Server.locationLinksFromFieldInfo fi`: the projection, or for go-to-type the head of
/// the field value's type.
#[lean_obj::lean_export("Lean.Server.locationLinksFromFieldInfo", boxed)]
pub fn location_links_from_field_info(m: &mut GoToM<'_>, fi: FieldInfo) -> MResult<Links> {
    if m.ctx().kind() != GoToKind::Type {
        return location_links_from_decl(m, fi.proj_name().clone());
    }
    let ty = m.inner_mut().infer_type(fi.val().clone())?;
    let expr = m.inner_mut().instantiate_mvars(ty);
    let Some(n) =
        crate::data::vocab::expr::const_name_q(&crate::data::vocab::expr::get_app_fn(&expr))
            .get()
            .cloned()
    else {
        return Ok(LArray::new());
    };
    location_links_from_decl(m, n)
}

/// `Lean.Server.locationLinksFromOptionInfo i`.
#[lean_obj::lean_export("Lean.Server.locationLinksFromOptionInfo", boxed)]
pub fn location_links_from_option_info(m: &mut GoToM<'_>, i: OptionInfo) -> MResult<Links> {
    location_links_from_decl(m, i.decl_name().clone())
}

/// `Lean.Server.locationLinksFromCommandInfo i`: an `import`'s module.
#[lean_obj::lean_export("Lean.Server.locationLinksFromCommandInfo", boxed, red_arg(x0, x1 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn location_links_from_command_info(m: &mut GoToM<'_>, i: CommandInfo) -> MResult<Links> {
    let is_import = *i.to_elab_info().elaborator() == support::name(&["import"]);
    if !is_import || m.ctx().kind() == GoToKind::Type {
        return Ok(LArray::new());
    }
    location_links_from_import(m, i)
}

/// `stx[i]` for an optional `$[k]?`: absent, or one node of kind `k`.
fn optional_of_kind(stx: &lean_types::init::prelude::Syntax, i: usize, k: &Name) -> bool {
    let a = slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::small(i));
    if slean_init::core_data::init::meta::defs::syntax_is_none(&a) {
        return true;
    }
    slean_init::core_data::init::prelude::syntax_matches_null(a.clone(), &lean_obj::Nat::small(1))
        && slean_init::core_data::init::prelude::syntax_is_of_kind(
            slean_init::core_data::init::prelude::syntax_get_arg(&a, &lean_obj::Nat::small(0)),
            k,
        )
}

/// `Lean.Server.locationLinksFromImport i`: the imported module (the pattern
/// `(Parser.Module.import| $[public]? $[meta]? import $[all]? $mod)` matched on `i.stx`).
#[lean_obj::lean_export("Lean.Server.locationLinksFromImport", boxed, red_arg(x0, x1 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn location_links_from_import(m: &mut GoToM<'_>, i: CommandInfo) -> MResult<Links> {
    let stx = i.to_elab_info().stx().clone();
    let k = |s: &str| support::name(&["Lean", "Parser", "Module", s]);
    let matches =
        slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &k("import"))
            && optional_of_kind(&stx, 0, &k("public"))
            && optional_of_kind(&stx, 1, &k("meta"))
            && optional_of_kind(&stx, 3, &k("all"))
            && slean_init::core_data::init::prelude::syntax_matches_null(
                slean_init::core_data::init::prelude::syntax_get_arg(
                    &stx,
                    &lean_obj::Nat::small(5),
                ),
                &lean_obj::Nat::small(0),
            );
    if !matches {
        return Ok(LArray::new());
    }
    let r#mod =
        slean_init::core_data::init::prelude::syntax_get_arg(&stx, &lean_obj::Nat::small(4));
    let Some(mod_uri) = lift_io(
        m.inner(),
        document_uri_from_module_q(slean_init::core_data::init::prelude::syntax_get_id(&r#mod)),
    )?
    .get()
    .cloned() else {
        return Ok(LArray::new());
    };
    let zero = LspPosition::mk(lean_obj::Nat::small(0), lean_obj::Nat::small(0));
    let range = Range::mk(zero.clone(), zero);
    let origin_selection_range = match crate::data::vocab::syntax::get_range_q(&r#mod, true).get() {
        Some(r) => LOption::some(syntax_range_to_lsp_range(
            m.ctx().doc().text().clone(),
            r.clone(),
        )),
        None => LOption::none(),
    };
    let ll = LeanLocationLink::mk(
        LocationLink::mk(origin_selection_range, mod_uri, range.clone(), range),
        LOption::none(),
        false,
    );
    Ok(LArray::from_vec(vec![ll]))
}

/// `Lean.Server.locationLinksOfInfo doc kind ictx infoTree?` (IO): the links of the info node,
/// with the default ones for go-to-declaration or when there are none.
#[lean_obj::lean_export("Lean.Server.locationLinksOfInfo", io, boxed, repr(x1 = u8))]
pub fn location_links_of_info(
    doc: DocumentMeta,
    kind: GoToKind,
    ictx: InfoWithCtx,
    info_tree_q: LOption<InfoTree>,
) -> Result<Links, IoError> {
    let info = ictx.info().clone();
    let ctx = GoToContext::mk(
        doc,
        kind,
        info_tree_q,
        LOption::some(info.clone()),
        ictx.children().clone(),
    );
    let lctx = crate::elab::info_tree::util::lctx(&info);
    let (ctx_s, info_s) = (Shared::new(ctx.clone()), Shared::new(info));
    let act = crate::server::support::closure_monadic_fn::<lean_types::monad::MetaFamily>(
        0,
        move |m, _| {
            let ctx = ctx_s.get();
            let mut gm: GoToM<'_> = ReaderLayer::new(ctx, m.reborrow());
            let r = (|| {
                let ll = match info_s.get().view() {
                    InfoView::OfTermInfo { i } => {
                        location_links_from_term_info(&mut gm, i.clone())?
                    }
                    InfoView::OfDelabTermInfo { i } => {
                        location_links_from_delab_term_info(&mut gm, i.clone())?
                    }
                    InfoView::OfFieldInfo { i } => {
                        location_links_from_field_info(&mut gm, i.clone())?
                    }
                    InfoView::OfOptionInfo { i } => {
                        location_links_from_option_info(&mut gm, i.clone())?
                    }
                    InfoView::OfCommandInfo { i } => {
                        location_links_from_command_info(&mut gm, i.clone())?
                    }
                    InfoView::OfErrorNameInfo { i } => {
                        location_links_from_error_name_info(&mut gm, i)?
                    }
                    InfoView::OfDocElabInfo { i } => {
                        location_links_from_decl(&mut gm, i.name().clone())?
                    }
                    _ => LArray::new(),
                };
                if kind == GoToKind::Declaration || ll.is_empty() {
                    let d = location_links_default(&mut gm)?;
                    let mut out: Vec<LeanLocationLink> = ll.iter().cloned().collect();
                    out.extend(d.iter().cloned());
                    return Ok(LArray::from_vec(out));
                }
                Ok(ll)
            })();
            r.map(Value::into_obj).map_err(|e: Exception| e.into_obj())
        },
    );
    ::lean_obj::retype_result(crate::elab::info_tree::main::context_info_run_meta_m(
        ictx.ctx().clone(),
        lctx,
        act.into_obj(),
    ))
}

#[allow(dead_code)]
fn _unused(_: LspPosition) {}

// The module's constants and instances, built here (spec 002 FR16).

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "go_to/derived.rs"]
pub mod derived;
