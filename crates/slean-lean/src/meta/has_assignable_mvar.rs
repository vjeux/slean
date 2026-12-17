//! Port of Lean v4.36.0's `src/Lean/Meta/HasAssignableMVar.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: whether an expression contains a
//! metavariable assignable at the current depth.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_types::lean::level::LevelView;
use lean_types::lean::metavar_context::{
    LevelMetavarDeclApi as _, MetavarContextApi as _, MetavarDeclApi as _,
};
use slean_leanobj::fx::FxHashSet;

type R<T> = MetaResult<T>;

fn level_has_mvar(l: &Level) -> bool {
    l.has_mvar()
}

/// `isLevelMVarAssignable mvarId`.
fn is_level_mvar_assignable(m: &mut MetaM<'_>, id: &lean_types::lean::level::LevelMVarId) -> bool {
    let mctx = m.mctx();
    let decl = crate::data::vocab::metavar_context::get_level_decl(&mctx, id.clone());
    decl.depth() >= mctx.level_assign_depth()
}

/// `mvarId.isAssignable`.
fn is_assignable(m: &mut MetaM<'_>, id: &MVarId) -> R<bool> {
    let decl = m.get_mvar_decl(id)?;
    Ok(decl.depth() == m.mctx().depth())
}

/// `hasAssignableLevelMVar l`.
pub fn has_assignable_level_mvar(m: &mut MetaM<'_>, l: &Level) -> R<bool> {
    let sub = |m: &mut MetaM<'_>, l: &Level| -> R<bool> {
        Ok(level_has_mvar(l) && has_assignable_level_mvar(m, l)?)
    };
    match l.view() {
        LevelView::Succ { a0 } => sub(m, a0),
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => Ok(sub(m, a0)? || sub(m, a1)?),
        LevelView::Mvar { a0 } => Ok(is_level_mvar_assignable(m, a0)),
        _ => Ok(false),
    }
}

struct Visitor {
    /// The `StateRefT ExprSet`: subterms already visited (by identity; a structurally equal
    /// subterm gives the same answer, so this only changes how often `checkSystem` runs).
    seen: FxHashSet<usize>,
}

impl Visitor {
    fn visit(&mut self, m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        if !e.has_mvar() {
            return Ok(false);
        }
        if !self.seen.insert(e.obj().addr()) {
            return Ok(false);
        }
        self.go(m, e)
    }

    fn go(&mut self, m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        match e.view() {
            ExprView::Const { us, .. } => {
                for u in us.iter() {
                    if has_assignable_level_mvar(m, u)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ExprView::Sort { u } => has_assignable_level_mvar(m, u),
            ExprView::App { r#fn, arg } => {
                m.check_system("hasAssignableMVar")?;
                Ok(self.visit(m, r#fn)? || self.visit(m, arg)?)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                m.check_system("hasAssignableMVar")?;
                Ok(self.visit(m, r#type)? || self.visit(m, value)? || self.visit(m, body)?)
            }
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                m.check_system("hasAssignableMVar")?;
                Ok(self.visit(m, binder_type)? || self.visit(m, body)?)
            }
            ExprView::Mdata { expr, .. } => self.visit(m, expr),
            ExprView::Proj { r#struct, .. } => self.visit(m, r#struct),
            ExprView::Mvar { mvar_id } => is_assignable(m, mvar_id),
            _ => Ok(false),
        }
    }
}

/// `hasAssignableMVar e`.
pub fn has_assignable_mvar(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    if !e.has_mvar() {
        return Ok(false);
    }
    Visitor {
        seen: FxHashSet::default(),
    }
    .go(m, e)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.hasAssignableLevelMVar", boxed)]
    pub fn has_assignable_level_mvar(m: &mut MetaM<'_>, l: Level) -> R<bool> {
        super::has_assignable_level_mvar(m, &l)
    }
    #[lean_obj::lean_export("Lean.Meta.hasAssignableMVar", boxed)]
    pub fn has_assignable_mvar(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::has_assignable_mvar(m, &e)
    }
}
