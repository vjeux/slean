//! Port of `Lean.Server.GoTo` (`src/Lean/Server/GoTo.lean`): the targets of go-to-definition,
//! go-to-declaration and go-to-type-definition for an info node. `locationLinksFromImport` (it
//! matches a syntax quotation) stays compiled; the derived `GoToKind` functions are generated
//! (src/gen/derived.rs).
//!
//! `GoToM := ReaderT GoToContext MetaM` is the handle `lean_types::monad::GoToM`.

use crate::server::utils::{document_uri_from_module_q, syntax_range_to_lsp_range};
use crate::support;
use lean_calls::init::prelude as prelude_calls;
use lean_calls::lean::aux_recursor as aux_calls;
use lean_calls::lean::data::lsp::utf16;
use lean_calls::lean::declaration_range as range_calls;
use lean_calls::lean::elab::info_tree::basic as info_basic;
use lean_calls::lean::elab::info_tree::main as info_main;
use lean_calls::lean::elab::info_tree::util as info_util;
use lean_calls::lean::env_extension as ext_calls;
use lean_calls::lean::environment as env_calls;
use lean_calls::lean::expr as expr_calls;
use lean_calls::lean::monad_env as monad_env_calls;
use lean_calls::lean::proj_fns as proj_calls;
use lean_calls::lean::syntax as syntax_calls;
use lean_containers::tree_map::TreeMapExt;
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
use slean_meta::basic::MetaOps;

type Links = LArray<LeanLocationLink>;
type MResult<T> = Result<T, Exception>;

/// `MonadLift IO CoreM` (`liftIOCore`): an IO error becomes `Exception.error ref (toString e)`.
fn lift_io<T>(m: &MetaM<'_>, r: Result<T, IoError>) -> MResult<T> {
    r.map_err(|e| {
        let msg = lean_calls::lean::message::of_format(Format::text(
            lean_calls::init::system::io_error::to_string(e),
        ));
        Exception::error(m.inner().ctx().r#ref().clone(), msg)
    })
}

/// `Lean.Server.GoToKind.determineTargetExprs kind ti`: for `.type`, the constants and free
/// variables of the term's type (each structurally distinct one once, in `forEach` order); else
/// the term.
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
    let h = expr_calls::expr_hash(e);
    let bucket = cache.entry(h).or_default();
    if bucket.iter().any(|x| expr_calls::eqv(x, e)) {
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
    let app_args = expr_calls::get_app_args(e.clone());
    Ok(LOption::from_option(app_args.get(inst_idx).cloned()))
}

/// `Lean.Server.getInstanceProjectionArg?.reduceToProjection? e`: `e` unfolded until its head is
/// a projection function.
pub fn get_instance_projection_arg_reduce_to_projection_q(
    m: &mut MetaM<'_>,
    e: Expr,
) -> MResult<LOption<Prod<Expr, ProjectionFunctionInfo>>> {
    let env = m.env();
    let head = expr_calls::get_app_fn_prime(&e);
    let ExprView::Const { decl_name: n, .. } = head.view() else {
        return Ok(LOption::none());
    };
    if let Some(proj_info) = proj_calls::environment_get_projection_fn_info_q(env, n.clone()).get()
    {
        return Ok(LOption::some(Prod::new(e.clone(), proj_info.clone())));
    }
    match lean_calls::lean::meta::whnf::unfold_definition_q(m, e, false)?.get() {
        Some(e) => get_instance_projection_arg_reduce_to_projection_q(m, e.clone()),
        None => Ok(LOption::none()),
    }
}

/// `Lean.Server.isInstanceProjection e`.
pub fn is_instance_projection(m: &mut MetaM<'_>, e: Expr) -> MResult<bool> {
    Ok(get_instance_projection_arg_q(m, e)?.get().is_some())
}

/// `Lean.Server.isInstanceProjectionInfoFor kind ti1 ti2`: whether `ti1` is an instance
/// projection info that subsumes `ti2`.
pub fn is_instance_projection_info_for(
    m: &mut MetaM<'_>,
    kind: GoToKind,
    ti1: TermInfo,
    ti2: TermInfo,
) -> MResult<bool> {
    if kind == GoToKind::Type {
        return Ok(false);
    }
    let Some(start1) = prelude_calls::syntax_get_pos_q(ti1.to_elab_info().stx(), true)
        .get()
        .cloned()
    else {
        return Ok(false);
    };
    let Some(start2) = prelude_calls::syntax_get_pos_q(ti2.to_elab_info().stx(), true)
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
    Ok(expr_calls::eqv(
        &expr_calls::get_app_fn_prime(&e1),
        &expr_calls::get_app_fn_prime(&e2),
    ))
}

/// `Lean.Server.GoToM.run ctx ci lctx act` (IO): `act` in `ci`'s context with `lctx`.
pub fn go_to_m_run(
    ctx: GoToContext,
    ci: ContextInfo,
    lctx: LocalContext,
    act: Obj,
) -> Result<Obj, IoError> {
    let act = Closure::from_obj(act).apply1(ctx.into_obj());
    info_main::context_info_run_meta_m(ci, lctx, act)
}

/// `findDeclarationRanges? declName` at `GoToM`: the ranges of the declaration (of the
/// declaration the auxiliary recursor, `noConfusion` or recursor belongs to), else the builtin
/// ranges.
fn find_declaration_ranges_q(m: &mut GoToM<'_>, decl_name: &Name) -> Option<DeclarationRanges> {
    let env = m.inner().env();
    let target = if aux_calls::is_aux_recursor(env.clone(), decl_name.clone())
        || aux_calls::is_no_confusion(env.clone(), decl_name.clone())
        || monad_env_calls::is_rec_core(env.clone(), decl_name.clone())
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
    let ext = range_calls::DECL_RANGE_EXT.get();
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
            >::new(range_calls::BUILTIN_DECL_RANGES.get().clone())
            .expect("builtinDeclRanges is an IO.Ref")
            .get();
            builtin
                .get(lean_containers::name::quick_cmp, decl_name)
                .cloned()
        }
    }
}

fn origin_selection_range(ctx: &GoToContext) -> LOption<Range> {
    let Some(i) = ctx.origin_info_q().get() else {
        return LOption::none();
    };
    match info_util::range_q(i).get() {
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
pub fn location_links_from_decl(m: &mut GoToM<'_>, decl_name: Name) -> MResult<Links> {
    let env = m.inner().env();
    if !env_calls::contains(env, decl_name.clone(), true) {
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
        utf16::to_lsp_range(ranges.range().clone()),
        utf16::to_lsp_range(ranges.selection_range().clone()),
        LOption::some(LeanDeclIdent::mk(
            decl_mod_name.clone(),
            prelude_calls::erase_macro_scopes(&decl_name),
        )),
        false,
    );
    Ok(LArray::from_vec(vec![ll]))
}

/// `Lean.Server.locationLinksFromDecl.declMod?`: the declaration's module and its URI (the
/// current document for a declaration of this file).
pub fn location_links_from_decl_decl_mod_q(
    m: &mut GoToM<'_>,
    decl_name: Name,
) -> MResult<LOption<Prod<Name, LString>>> {
    let decl_mod = info_util::find_module_of_q_at_fmt_module_q(m.inner_mut(), decl_name)?;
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
pub fn location_links_from_binder(m: &mut GoToM<'_>, id: FVarId) -> MResult<Links> {
    let ctx = m.ctx();
    let doc = ctx.doc();
    let Some(binder_info) = location_links_from_binder_binder_info_q(m, id)?
        .get()
        .cloned()
    else {
        return Ok(LArray::new());
    };
    let Some(range) = info_util::range_q(&binder_info).get().cloned() else {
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
pub fn location_links_from_binder_binder_info_q(
    m: &mut GoToM<'_>,
    id: FVarId,
) -> MResult<LOption<Info>> {
    let Some(info_tree) = m.ctx().info_tree_q().get().cloned() else {
        return Ok(LOption::none());
    };
    let id = Shared::new(id);
    let p = Closure::from_fn(1, move |a| {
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
    Ok(info_basic::find_info_q(p.into_obj(), info_tree))
}

/// `Lean.Server.locationLinksDefault`: the elaborator of the origin info (and its syntax kind's
/// declaration, for go-to-declaration), as default links.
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
pub fn location_links_default_default_decl_names(m: &mut GoToM<'_>) -> MResult<LArray<Name>> {
    let ctx = m.ctx();
    let env = m.inner().env();
    let Some(origin_info) = ctx.origin_info_q().get() else {
        return Ok(LArray::new());
    };
    let Some(ei) = info_basic::to_elab_info_q(origin_info.clone())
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
    if env_calls::contains(env.clone(), e.clone(), true) {
        names.push(e.clone());
    }
    let kind = prelude_calls::get_kind(ei.stx().clone());
    if ctx.kind() == GoToKind::Declaration && env_calls::contains(env, kind.clone(), true) {
        names.push(kind);
    }
    Ok(LArray::from_vec(names))
}

/// `Lean.Server.locationLinksFromErrorNameInfo eni`: the error explanation's declaration.
pub fn location_links_from_error_name_info(
    m: &mut GoToM<'_>,
    eni: &ErrorNameInfo,
) -> MResult<Links> {
    let Some(explan) =
        info_util::get_error_explanation_q_at_doc_string_q(m.inner_mut(), eni.error_name())?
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
    let range = utf16::to_lsp_range(loc.range().clone());
    let ctx = m.ctx();
    let origin = match syntax_calls::syntax_get_range_q(eni.stx(), true).get() {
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
pub fn location_links_from_instance_projection(m: &mut GoToM<'_>, e: Expr) -> MResult<Links> {
    let head = expr_calls::consume_m_data(&expr_calls::get_app_fn(&e));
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
pub fn location_links_from_instance_projection_extract_instances(
    m: &mut GoToM<'_>,
    e: Expr,
) -> MResult<LArray<Name>> {
    match e.view() {
        ExprView::Const { decl_name, .. } => {
            if !lean_calls::lean::meta::instances::is_instance(m.inner_mut().core_mut(), decl_name)?
            {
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
pub fn location_links_from_term_info(m: &mut GoToM<'_>, ti: TermInfo) -> MResult<Links> {
    let kind = m.ctx().kind();
    let mut ll: Vec<LeanLocationLink> = Vec::new();
    let exprs = go_to_kind_determine_target_exprs(m.inner_mut(), kind, ti)?;
    for expr in exprs.iter() {
        let new_ll = match expr_calls::consume_m_data(expr).view() {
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
    let range = utf16::to_lsp_range(location.range().clone());
    let ctx = m.ctx();
    let origin = match info_util::range_q(&Info::of_delab_term_info(dti.clone())).get() {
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
pub fn location_links_from_field_info(m: &mut GoToM<'_>, fi: FieldInfo) -> MResult<Links> {
    if m.ctx().kind() != GoToKind::Type {
        return location_links_from_decl(m, fi.proj_name().clone());
    }
    let ty = m.inner_mut().infer_type(fi.val().clone())?;
    let expr = m.inner_mut().instantiate_mvars(ty);
    let Some(n) = expr_calls::const_name_q(&expr_calls::get_app_fn(&expr))
        .get()
        .cloned()
    else {
        return Ok(LArray::new());
    };
    location_links_from_decl(m, n)
}

/// `Lean.Server.locationLinksFromOptionInfo i`.
pub fn location_links_from_option_info(m: &mut GoToM<'_>, i: OptionInfo) -> MResult<Links> {
    location_links_from_decl(m, i.decl_name().clone())
}

/// `Lean.Server.locationLinksFromCommandInfo i`: an `import`'s module.
pub fn location_links_from_command_info(m: &mut GoToM<'_>, i: CommandInfo) -> MResult<Links> {
    let is_import = *i.to_elab_info().elaborator() == support::name(&["import"]);
    if !is_import || m.ctx().kind() == GoToKind::Type {
        return Ok(LArray::new());
    }
    location_links_from_import(m, i)
}

/// `stx[i]` for an optional `$[k]?`: absent, or one node of kind `k`.
fn optional_of_kind(stx: &lean_types::init::prelude::Syntax, i: usize, k: &Name) -> bool {
    let a = prelude_calls::get_arg(stx, &lean_obj::Nat::small(i));
    if lean_calls::init::meta::defs::is_none(&a) {
        return true;
    }
    prelude_calls::matches_null(a.clone(), &lean_obj::Nat::small(1))
        && prelude_calls::is_of_kind(prelude_calls::get_arg(&a, &lean_obj::Nat::small(0)), k)
}

/// `Lean.Server.locationLinksFromImport i`: the imported module (the pattern
/// `(Parser.Module.import| $[public]? $[meta]? import $[all]? $mod)` matched on `i.stx`).
pub fn location_links_from_import(m: &mut GoToM<'_>, i: CommandInfo) -> MResult<Links> {
    let stx = i.to_elab_info().stx().clone();
    let k = |s: &str| support::name(&["Lean", "Parser", "Module", s]);
    let matches = prelude_calls::is_of_kind(stx.clone(), &k("import"))
        && optional_of_kind(&stx, 0, &k("public"))
        && optional_of_kind(&stx, 1, &k("meta"))
        && optional_of_kind(&stx, 3, &k("all"))
        && prelude_calls::matches_null(
            prelude_calls::get_arg(&stx, &lean_obj::Nat::small(5)),
            &lean_obj::Nat::small(0),
        );
    if !matches {
        return Ok(LArray::new());
    }
    let r#mod = prelude_calls::get_arg(&stx, &lean_obj::Nat::small(4));
    let Some(mod_uri) = lift_io(
        m.inner(),
        document_uri_from_module_q(prelude_calls::get_id(&r#mod)),
    )?
    .get()
    .cloned() else {
        return Ok(LArray::new());
    };
    let zero = LspPosition::mk(lean_obj::Nat::small(0), lean_obj::Nat::small(0));
    let range = Range::mk(zero.clone(), zero);
    let origin_selection_range = match syntax_calls::syntax_get_range_q(&r#mod, true).get() {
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
    let lctx = info_util::lctx(&info);
    let (ctx_s, info_s) = (Shared::new(ctx.clone()), Shared::new(info));
    let act = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, move |m, _| {
        let ctx = ctx_s.get();
        let mut gm: GoToM<'_> = ReaderLayer::new(ctx, m.reborrow());
        let r = (|| {
            let ll = match info_s.get().view() {
                InfoView::OfTermInfo { i } => location_links_from_term_info(&mut gm, i.clone())?,
                InfoView::OfDelabTermInfo { i } => {
                    location_links_from_delab_term_info(&mut gm, i.clone())?
                }
                InfoView::OfFieldInfo { i } => location_links_from_field_info(&mut gm, i.clone())?,
                InfoView::OfOptionInfo { i } => {
                    location_links_from_option_info(&mut gm, i.clone())?
                }
                InfoView::OfCommandInfo { i } => {
                    location_links_from_command_info(&mut gm, i.clone())?
                }
                InfoView::OfErrorNameInfo { i } => location_links_from_error_name_info(&mut gm, i)?,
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
    });
    info_main::context_info_run_meta_m(ictx.ctx().clone(), lctx, act.into_obj())
}

#[allow(dead_code)]
fn _unused(_: LspPosition) {}

// The module's constants and instances, built here (spec 002 FR16).

lean_obj::import! {
    pap fn inst_beq_go_to_kind_beq_pap() -> lean_obj::closure::Closure = "l_Lean_Server_instBEqGoToKind_beq___boxed" / 2;
    pap fn inst_from_json_go_to_kind_from_json_pap() -> lean_obj::closure::Closure = "l_Lean_Server_instFromJsonGoToKind_fromJson" / 1;
    pap fn inst_to_json_go_to_kind_to_json_pap() -> lean_obj::closure::Closure = "l_Lean_Server_instToJsonGoToKind_toJson___boxed" / 1;
}

/// `Lean.Server.instBEqGoToKind` (`deriving BEq`).
pub fn inst_beq_go_to_kind()
-> lean_types::init::prelude::BEq<lean_types::Boxed<lean_types::lean::server::go_to::GoToKind>> {
    lean_types::init::prelude::BEq::from_obj(inst_beq_go_to_kind_beq_pap().into_obj())
}

/// `Lean.Server.instFromJsonGoToKind` (`deriving FromJson`).
pub fn inst_from_json_go_to_kind() -> lean_types::lean::data::json::from_to_json::basic::FromJson<
    lean_types::Boxed<lean_types::lean::server::go_to::GoToKind>,
> {
    lean_types::lean::data::json::from_to_json::basic::FromJson::from_obj(
        inst_from_json_go_to_kind_from_json_pap().into_obj(),
    )
}

/// `Lean.Server.instToJsonGoToKind` (`deriving ToJson`).
pub fn inst_to_json_go_to_kind() -> lean_types::lean::data::json::from_to_json::basic::ToJson<
    lean_types::Boxed<lean_types::lean::server::go_to::GoToKind>,
> {
    lean_types::lean::data::json::from_to_json::basic::ToJson::from_obj(
        inst_to_json_go_to_kind_to_json_pap().into_obj(),
    )
}
