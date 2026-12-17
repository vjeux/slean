//! Port of `Lean.Server.Completion.CompletionResolution`
//! (`src/Lean/Server/Completion/CompletionResolution.lean`): filling a completion item's type
//! and documentation when the client resolves it.

use crate::meta::basic::MetaOps;
use crate::server::support;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{PosRaw, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::lsp::basic::{MarkupContent, MarkupKind};
use lean_types::lean::data::lsp::language_features::{
    CompletionIdentifier, CompletionIdentifierView, CompletionItem,
};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

/// `consumeImplicitPrefix e k`: `k` on `e` after its leading implicit binders (as local
/// declarations); instance implicits stay.
fn consume_implicit_prefix_with<R>(
    m: &mut MetaM<'_>,
    e: Expr,
    k: &mut dyn FnMut(&mut MetaM<'_>, Expr) -> Result<R, Exception>,
) -> Result<R, Exception> {
    match e.view() {
        // We do not consume instance implicit arguments because the user probably wants to be
        // aware of this dependency.
        ExprView::ForallE {
            binder_name: n,
            binder_type: d,
            body: b,
            binder_info: c,
        } if c == BinderInfo::Implicit => {
            let (n, d, b) = (n.clone(), d.clone(), b.clone());
            m.with_local_decl(n, c, d, |m, arg| {
                consume_implicit_prefix_with(
                    m,
                    slean_leanobj::instantiate::instantiate1(&b, &arg),
                    k,
                )
            })
        }
        _ => k(m, e),
    }
}

/// `Lean.Lsp.consumeImplicitPrefix e k` (MetaM), `k` a compiled continuation.
#[lean_obj::lean_export("_private.Lean.Server.Completion.CompletionResolution.0.Lean.Lsp.consumeImplicitPrefix", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn consume_implicit_prefix(m: &mut MetaM<'_>, e: Expr, k: Obj) -> Result<Obj, Exception> {
    let k = Closure::from_obj(k);
    consume_implicit_prefix_with(m, e, &mut |m, e| {
        k.clone()
            .call(m, vec![e.into_obj()])
            .map_err(Exception::from_obj)
    })
}

/// `Lean.Lsp.CompletionItem.resolve item id` (MetaM): the item with its type (implicit binders
/// consumed) and its documentation (deprecation notice and docstring) filled in when missing.
#[lean_obj::lean_export("Lean.Lsp.CompletionItem.resolve", boxed)]
pub fn completion_item_resolve(
    m: &mut MetaM<'_>,
    item: CompletionItem,
    id: CompletionIdentifier,
) -> Result<CompletionItem, Exception> {
    let env = m.env();
    let lctx = m.lctx().clone();
    let mut item = item;
    if item.detail_q().get().is_none() {
        let type_q = match id.view() {
            CompletionIdentifierView::Const { decl_name } => {
                crate::env::environment::find_q(env.clone(), decl_name.clone(), false)
                    .get()
                    .map(crate::data::vocab::declaration::ci_type)
            }
            CompletionIdentifierView::Fvar { id } => {
                crate::data::vocab::local_context::find_q(lctx, id.clone())
                    .get()
                    .map(support::decl_type)
            }
            _ => unreachable!(),
        };
        let detail = match type_q {
            Some(ty) => {
                let s = consume_implicit_prefix_with(m, ty, &mut |m, t| {
                    let f = crate::meta::basic_misc::exports::pp_expr(m, t)?;
                    Ok(slean_init::core_data::init::data::format::basic::pretty(
                        f,
                        &Nat::small(120),
                        Nat::small(0),
                        Nat::small(0),
                    ))
                })?;
                LOption::some(s)
            }
            None => LOption::none(),
        };
        item = item.with_detail_q(detail);
    }
    if item.documentation_q().get().is_none() {
        let doc_string_prefix = match id.view() {
            CompletionIdentifierView::Const { decl_name } => {
                let attr = crate::lean_globals::lean::linter::deprecated::DEPRECATED_ATTR.get();
                let inh = lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0));
                let param =
                    crate::env::attributes::get_param_q(inh, attr, env.clone(), decl_name.clone());
                param.get().map(|param| {
                    if let Some(text) = param.text_q().get() {
                        text.as_str().to_string()
                    } else if let Some(new_name) = param.new_name_q().get() {
                        format!(
                            "`{}` has been deprecated, use `{}` instead.",
                            support::name_to_string(decl_name).as_str(),
                            support::name_to_string(new_name).as_str()
                        )
                    } else {
                        format!(
                            "`{}` has been deprecated.",
                            support::name_to_string(decl_name).as_str()
                        )
                    }
                })
            }
            _ => None,
        };
        let doc_string = match id.view() {
            CompletionIdentifierView::Const { decl_name } => {
                crate::elab::info_tree::util::find_markdown_doc_string_q(
                    m,
                    decl_name.clone(),
                    true,
                )?
                .get()
                .map(|s| s.as_str().to_string())
            }
            _ => None,
        };
        let doc_value = match (doc_string_prefix, doc_string) {
            (None, None) => None,
            (Some(p), None) => Some(p),
            (None, Some(d)) => Some(d),
            // `docStringPrefix?` elaborates to an `Option (Option String)` (always `some (some p)`), so
            // the interpolation prints the inner option: `toString (some p)`.
            (Some(p), Some(d)) => Some(format!("(some {})\n\n{d}", add_paren_heuristic(&p))),
        };
        let doc = doc_value.map(|v| MarkupContent::mk(MarkupKind::Markdown, LString::new(&v)));
        item = item.with_documentation_q(LOption::from_option(doc));
    }
    Ok(item)
}

/// `Lean.Server.Completion.resolveCompletionItem? fileMap hoverPos cmdStx infoTree item id
/// completionInfoPos` (IO): `item.resolve id` in the context of the completion info it came from.
#[lean_obj::lean_export("Lean.Server.Completion.resolveCompletionItem?", io, boxed)]
pub fn resolve_completion_item_q(
    file_map: FileMap,
    hover_pos: PosRaw,
    cmd_stx: Syntax,
    info_tree: InfoTree,
    item: CompletionItem,
    id: CompletionIdentifier,
    completion_info_pos: &Nat,
) -> Result<CompletionItem, IoError> {
    let r = crate::server::server::completion::completion_info_selection::find_completion_infos_at(
        file_map, hover_pos, cmd_stx, info_tree,
    );
    let (completion_infos, _) = r.view();
    let i = completion_info_pos
        .to_u64()
        .and_then(|n| completion_infos.get(n as usize))
        .cloned();
    let Some(i) = i else {
        return Ok(item);
    };
    let lctx = crate::elab::info_tree::basic::completion_info_lctx(i.info());
    let (item, id) = (Shared::new(item), Shared::new(id));
    let act = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, move |m, _| {
        completion_item_resolve(m, item.get().clone(), id.get().clone())
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    });
    ::lean_obj::retype_result(crate::elab::info_tree::main::context_info_run_meta_m(
        i.ctx().clone(),
        lctx,
        act.into_obj(),
    ))
}

/// `addParenHeuristic s` (Init/Data/ToString/Basic.lean): `s` in parentheses unless it starts with
/// a bracket or has no whitespace.
fn add_paren_heuristic(s: &str) -> String {
    if s.starts_with('(') || s.starts_with('[') || s.starts_with('{') || s.starts_with("#[") {
        return s.to_string();
    }
    // `Char.isWhitespace`: space, tab, carriage return, newline.
    if !s.chars().any(|c| matches!(c, ' ' | '\t' | '\r' | '\n')) {
        return s.to_string();
    }
    format!("({s})")
}
