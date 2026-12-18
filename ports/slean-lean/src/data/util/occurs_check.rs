//! Port of Lean v4.37.0's `src/Lean/Util/OccursCheck.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on lean-obj's safe API: `occursCheck`, whether an expression mentions a metavariable
//! directly or through assignments and delayed assignments.
use lean_obj::{Obj, Value};
use lean_types::expr_data::ExprDataApi as _;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::metavar_context::MetavarContext;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt as _;
use slean_rt::containers::hash_set::HashSetExt as _;

/// `occursCheck.visit`/`visitMVar`'s walk: `Err(())` once `mvar_id` is found (`throw ()`), the
/// visited expressions an `ExprSet` (structural equality, as Lean's).
struct Walk<'a> {
    mctx: &'a MetavarContext,
    target: &'a MVarId,
    visited: HashSet<Expr>,
}

impl Walk<'_> {
    fn visit_mvar(&mut self, m: &MVarId) -> Result<(), ()> {
        if m == self.target {
            return Err(());
        }
        if let Some(v) = self.mctx.e_assignment().find(m).cloned() {
            return self.visit(&v);
        }
        match self.mctx.d_assignment().find(m).cloned() {
            Some(d) => self.visit_mvar(d.mvar_id_pending()),
            None => Ok(()),
        }
    }

    fn visit(&mut self, e: &Expr) -> Result<(), ()> {
        if !e.has_expr_mvar() || self.visited.contains(e) {
            return Ok(());
        }
        self.visited = std::mem::replace(&mut self.visited, HashSet::empty()).insert(e.clone());
        match e.view() {
            ExprView::Proj { r#struct, .. } => self.visit(r#struct),
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                self.visit(binder_type)?;
                self.visit(body)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                self.visit(r#type)?;
                self.visit(value)?;
                self.visit(body)
            }
            ExprView::Mdata { expr, .. } => self.visit(expr),
            ExprView::App { r#fn, arg } => {
                self.visit(r#fn)?;
                self.visit(arg)
            }
            ExprView::Mvar { mvar_id } => self.visit_mvar(mvar_id),
            _ => Ok(()),
        }
    }
}

/// `occursCheck` on the metavariable context it reads: `true` when `e` does not contain `mvarId`.
pub fn occurs_check_core(mctx: &MetavarContext, mvar_id: &MVarId, e: &Expr) -> bool {
    let mut w = Walk {
        mctx,
        target: mvar_id,
        visited: HashSet::empty(),
    };
    w.visit(e).is_ok()
}

/// `occursCheck mvarId e`: `true` without reading the context when `e` has no expression
/// metavariable; otherwise the walk over `getMCtx`'s context (the assignment reads only read it).
#[lean_obj::lean_export("Lean.occursCheck", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn occurs_check(
    inst: lean_types::init::prelude::Monad<Obj>,
    mctx_inst: lean_types::lean::metavar_context::MonadMCtx<Obj>,
    mvar_id: MVarId,
    e: Expr,
) -> Obj {
    if !e.has_expr_mvar() {
        return crate::data::monad::Dict::new(&inst).pure(Obj::boxed(1));
    }
    crate::data::vocab::metavar_context::with_mctx(
        &inst,
        &mctx_inst,
        vec![mvar_id.into_obj(), e.into_obj()],
        |mctx, c| {
            let ok = occurs_check_core(mctx, MVarId::cast_ref(&c[0]), Expr::cast_ref(&c[1]));
            Obj::boxed(ok as usize)
        },
    )
}
