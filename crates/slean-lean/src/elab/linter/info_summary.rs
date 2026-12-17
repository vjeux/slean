//! Single-pass context-free `InfoTree` summary shared across default-on command linters
//! (`checkUnivs`, `defProp`, `coe`, `unusedSimpArgs`, `constructorNameAsVariable`, spec 023 FR8).
//!
//! Instead of walking every command's `InfoTree` 5 separate times — each cloning `ContextInfo`
//! and `MetavarContext` via `merge_into_outer_q` / `update_context_q` — one lightweight pass
//! extracts all facts these linters read and caches the summary for the active `run_linters`
//! epoch (keyed on `(epoch, Obj::ptr_eq(&trees))`, zero ABA risk).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::rc::Rc;

use lean_containers::persistent_array::PersistentArrayExt as _;
use lean_obj::{LeanLazy, Obj, Value as _};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::elab::info_tree::types::{
    CustomInfoApi as _, InfoTree, InfoTreeView, InfoView, PartialContextInfoView, TermInfoApi as _,
};
use lean_types::lean::expr::ExprView;

use crate::core::rt::names::name;

static TY_BODY_INFO: LeanLazy<Name> = LeanLazy::new(|| name(&["Lean", "Elab", "Term", "BodyInfo"]));
static TY_COE_TRACE: LeanLazy<Name> =
    LeanLazy::new(|| name(&["Lean", "Elab", "Term", "CoeExpansionTrace"]));
static TY_UNUSED_SIMP: LeanLazy<Name> =
    LeanLazy::new(|| name(&["Lean", "Elab", "Tactic", "UnusedSimpArgsInfo"]));

/// Per-tree summary extracted in one context-free traversal.
pub struct TreeSummary {
    /// Exact equivalent of `crate::elab::linter::util::get_new_decls(tree)`.
    pub new_decls: Vec<Name>,
    /// Exact equivalent of `crate::elab::linter::util::get_decls_by_body(tree)`.
    pub decls_by_body: Vec<Name>,
}

/// Summary over all `InfoTree`s of one command.
pub struct CommandInfoSummary {
    /// Per-tree `get_new_decls` and `get_decls_by_body` results (one entry per tree in `trees`).
    pub per_tree: Vec<TreeSummary>,
    /// Every `CoeExpansionTrace` custom info across all trees in `visit_m` pre-order: `(stx, value)`.
    pub coe_traces: Vec<(Syntax, Obj)>,
    /// Every `UnusedSimpArgsInfo` custom info across all trees in `visit_m_post` post-order:
    /// `(stx, value)`.
    pub unused_simp_infos: Vec<(Syntax, Obj)>,
    /// Whether any contextualized `TermInfo` in any tree is a binder with `Expr::Fvar`
    /// (`constructorNameAsVariable` fast-path skip when `false`).
    pub has_binder_fvar: bool,
}

struct CachedSummary {
    epoch: u64,
    trees: Obj,
    summary: Rc<CommandInfoSummary>,
}

const CACHE: crate::session::Field<RefCell<Option<CachedSummary>>> =
    crate::session::Field(|s| &s.info_summary.cache);

/// The linters' summary cache, this thread's elaboration session's part
/// ([`crate::session::ElabSession`]).
#[derive(Default)]
pub(crate) struct Session {
    cache: RefCell<Option<CachedSummary>>,
}

impl Session {
    pub(crate) fn reset(&self) {
        crate::session::clear(&self.cache);
    }
}

/// Return the cached [`CommandInfoSummary`] for `trees` during the current `run_linters` epoch,
/// building it in one single pass on the first linter that asks.
pub fn get_or_build(trees: &PersistentArray<InfoTree>) -> Rc<CommandInfoSummary> {
    let epoch = crate::elab::info_tree::batch::current_linter_epoch();
    let trees_obj = trees.as_obj();
    if epoch != 0 {
        if let Some(hit) = CACHE.with(|c| {
            c.borrow().as_ref().and_then(|entry| {
                (entry.epoch == epoch && entry.trees.ptr_eq(trees_obj))
                    .then(|| Rc::clone(&entry.summary))
            })
        }) {
            return hit;
        }
    }
    let summary = Rc::new(build_summary(trees));
    if epoch != 0 {
        CACHE.with(|c| {
            *c.borrow_mut() = Some(CachedSummary {
                epoch,
                trees: trees_obj.clone(),
                summary: Rc::clone(&summary),
            });
        });
    }
    summary
}

/// Build a [`CommandInfoSummary`] directly from `trees` in a single traversal without cloning
/// `ContextInfo` or `MetavarContext`.
pub fn build_summary(trees: &PersistentArray<InfoTree>) -> CommandInfoSummary {
    let mut per_tree = Vec::new();
    let mut coe_traces = Vec::new();
    let mut unused_simp_infos = Vec::new();
    let mut has_binder_fvar = false;

    let body_ty = TY_BODY_INFO.get();
    let coe_ty = TY_COE_TRACE.get();
    let simp_ty = TY_UNUSED_SIMP.get();

    #[allow(clippy::too_many_arguments)]
    fn scan(
        t: &InfoTree,
        has_ctx: bool,
        parent_decl: Option<&Name>,
        body_ty: &Name,
        coe_ty: &Name,
        simp_ty: &Name,
        coe_traces: &mut Vec<(Syntax, Obj)>,
        unused_simp_infos: &mut Vec<(Syntax, Obj)>,
        has_binder_fvar: &mut bool,
    ) -> (Vec<Name>, Vec<Name>) {
        match t.view() {
            InfoTreeView::Context { i, t } => match i.view() {
                PartialContextInfoView::CommandCtx { .. } => scan(
                    t,
                    true,
                    parent_decl,
                    body_ty,
                    coe_ty,
                    simp_ty,
                    coe_traces,
                    unused_simp_infos,
                    has_binder_fvar,
                ),
                PartialContextInfoView::ParentDeclCtx { parent_decl: pd } => {
                    if has_ctx {
                        scan(
                            t,
                            true,
                            Some(pd),
                            body_ty,
                            coe_ty,
                            simp_ty,
                            coe_traces,
                            unused_simp_infos,
                            has_binder_fvar,
                        )
                    } else {
                        (Vec::new(), Vec::new())
                    }
                }
                PartialContextInfoView::AutoImplicitCtx { .. } => {
                    if has_ctx {
                        scan(
                            t,
                            true,
                            parent_decl,
                            body_ty,
                            coe_ty,
                            simp_ty,
                            coe_traces,
                            unused_simp_infos,
                            has_binder_fvar,
                        )
                    } else {
                        (Vec::new(), Vec::new())
                    }
                }
                _ => (Vec::new(), Vec::new()),
            },
            InfoTreeView::Node { i, children } => {
                if !has_ctx {
                    return (Vec::new(), Vec::new());
                }
                // Pre-order hook (`coeLinter` uses `visit_m`).
                if let InfoView::OfCustomInfo { i: ci } = i.view()
                    && let Some(v) = crate::elab::linter::info_util::dynamic_get(ci.value(), coe_ty)
                {
                    coe_traces.push((ci.stx().clone(), v));
                }

                // Children in left-to-right order (matching `collectNodesBottomUp` & `visit_m_post`).
                let mut child_new_decls: Vec<Name> = Vec::new();
                let mut child_body_decls: Vec<Name> = Vec::new();
                children.foldl((), |(), c| {
                    let (nd, bd) = scan(
                        c,
                        true,
                        parent_decl,
                        body_ty,
                        coe_ty,
                        simp_ty,
                        coe_traces,
                        unused_simp_infos,
                        has_binder_fvar,
                    );
                    child_new_decls.extend(nd);
                    child_body_decls.extend(bd);
                });

                // Post-order hooks (`getNewDecls`, `getDeclsByBody`, `unusedSimpArgs`,
                // `constructorNameAsVariable`).
                match i.view() {
                    InfoView::OfTermInfo { i: ti } if ti.is_binder() => match ti.expr().view() {
                        ExprView::Const { decl_name, .. } => {
                            child_new_decls.insert(0, decl_name.clone());
                        }
                        ExprView::Fvar { .. } => {
                            *has_binder_fvar = true;
                        }
                        _ => {}
                    },
                    InfoView::OfCustomInfo { i: ci } => {
                        if let Some(pd) = parent_decl
                            && crate::elab::linter::info_util::dynamic_type_name(ci.value())
                                .as_ref()
                                == Some(body_ty)
                        {
                            child_body_decls.insert(0, pd.clone());
                        }
                        if let Some(v) =
                            crate::elab::linter::info_util::dynamic_get(ci.value(), simp_ty)
                        {
                            unused_simp_infos.push((ci.stx().clone(), v));
                        }
                    }
                    _ => {}
                }

                (child_new_decls, child_body_decls)
            }
            _ => (Vec::new(), Vec::new()),
        }
    }

    trees.foldl((), |(), t| {
        let (new_decls, decls_by_body) = scan(
            t,
            false,
            None,
            body_ty,
            coe_ty,
            simp_ty,
            &mut coe_traces,
            &mut unused_simp_infos,
            &mut has_binder_fvar,
        );
        per_tree.push(TreeSummary {
            new_decls,
            decls_by_body,
        });
    });

    CommandInfoSummary {
        per_tree,
        coe_traces,
        unused_simp_infos,
        has_binder_fvar,
    }
}

#[cfg(test)]
mod tests {
    /// spec 023 FR8: `next_linter_epoch` advances monotonically on each `run_linters` entry so
    /// cached `CommandInfoSummary` entries from an earlier command can never collide with a new
    /// command even if the allocator reuses the `PersistentArray` address.
    #[test]
    fn linter_epoch_advances_monotonically() {
        let e0 = crate::elab::info_tree::batch::current_linter_epoch();
        let e1 = crate::elab::info_tree::batch::next_linter_epoch();
        let e2 = crate::elab::info_tree::batch::next_linter_epoch();
        assert_eq!(e1, e0.wrapping_add(1));
        assert_eq!(e2, e1.wrapping_add(1));
        assert_eq!(crate::elab::info_tree::batch::current_linter_epoch(), e2);
    }
}
