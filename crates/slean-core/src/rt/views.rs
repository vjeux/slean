//! The Lean types the monad runtime and its ports use (lean-types' safe handles), under the
//! names ported code writes, and what Lean's own code computes from them without allocating:
//! `Expr.Data`'s flags (`Lean/Expr.lean`), application spines, and `Level`'s flags.

pub use lean_obj::monad::StateGuard;
pub use lean_obj::{LArray, LString, Lean, Nat, Obj, Value};
pub use lean_types::exception::ExceptionExt;
pub use lean_types::init::data::format::basic::Format;
pub use lean_types::init::prelude::{
    Name, NameView, SourceInfo, SourceInfoView, Syntax, SyntaxView,
};
pub use lean_types::lean::core_m::{
    Cache as CoreCache, Cold as CoreContextCold, Context as CoreContext, State as CoreState,
};
pub use lean_types::lean::data::kv_map::{DataValue, DataValueView, KVMap};
pub use lean_types::lean::data::options::Options;
pub use lean_types::lean::data::persistent_array::PersistentArray;
pub use lean_types::lean::environment::LeanEnvironment as Environment;
pub use lean_types::lean::exception::{Exception, ExceptionView};
pub use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId, Literal, MVarId};
pub use lean_types::lean::level::{Level, LevelMVarId, LevelView};
pub use lean_types::lean::local_context::{LocalContext, LocalDecl, LocalDeclView};
pub use lean_types::lean::message::{MessageData, MessageDataContext, MessageDataView, TraceData};
pub use lean_types::lean::metavar_context::{
    LocalInstance, MetavarContext, MetavarDecl, MetavarKind,
};
pub use lean_types::lean::util::trace::{TraceElem, TraceState};
pub use lean_types::prelude::*;
pub use lean_types::{Boxed, List, Prod};

/// `Expr.Data`'s fields (Lean/Expr.lean): the cached hash, depth and flags.
pub trait ExprExt {
    /// `e.hasMVar`: an expression or a level metavariable.
    fn has_mvar(&self) -> bool;
    /// `e.getAppFn`.
    fn get_app_fn(&self) -> &Expr;
    /// `e.getAppNumArgs`.
    fn get_app_num_args(&self) -> usize;
    /// `e.getAppArgs`.
    fn get_app_args(&self) -> Vec<Expr>;
    fn is_forall(&self) -> bool;
    fn is_mvar(&self) -> bool;
    fn is_fvar(&self) -> bool;
    fn is_const(&self) -> bool;
    /// `e.constName?`.
    fn const_name(&self) -> Option<&Name>;
    /// `e.mvarId!`.
    fn mvar_id(&self) -> &MVarId;
    /// `e.fvarId!`.
    fn fvar_id(&self) -> &FVarId;
}

impl ExprExt for Expr {
    fn has_mvar(&self) -> bool {
        (self.data() >> 41) & 3 != 0
    }
    fn get_app_fn(&self) -> &Expr {
        let mut e = self;
        while let ExprView::App { r#fn, .. } = e.view() {
            e = r#fn;
        }
        e
    }
    fn get_app_num_args(&self) -> usize {
        let mut e = self;
        let mut n = 0;
        while let ExprView::App { r#fn, .. } = e.view() {
            e = r#fn;
            n += 1;
        }
        n
    }
    fn get_app_args(&self) -> Vec<Expr> {
        let mut args = vec![];
        let mut e = self;
        while let ExprView::App { r#fn, arg } = e.view() {
            args.push(arg.clone());
            e = r#fn;
        }
        args.reverse();
        args
    }
    fn is_forall(&self) -> bool {
        matches!(self.view(), ExprView::ForallE { .. })
    }
    fn is_mvar(&self) -> bool {
        matches!(self.view(), ExprView::Mvar { .. })
    }
    fn is_fvar(&self) -> bool {
        matches!(self.view(), ExprView::Fvar { .. })
    }
    fn is_const(&self) -> bool {
        matches!(self.view(), ExprView::Const { .. })
    }
    fn const_name(&self) -> Option<&Name> {
        match self.view() {
            ExprView::Const { decl_name, .. } => Some(decl_name),
            _ => None,
        }
    }
    fn mvar_id(&self) -> &MVarId {
        match self.view() {
            ExprView::Mvar { mvar_id } => mvar_id,
            _ => panic!("mvarId!: metavariable expected"),
        }
    }
    fn fvar_id(&self) -> &FVarId {
        match self.view() {
            ExprView::Fvar { fvar_id } => fvar_id,
            _ => panic!("fvarId!: free variable expected"),
        }
    }
}

/// `Level.Data`'s flags (Lean/Level.lean).
pub trait LevelExt {
    fn has_mvar(&self) -> bool;
    fn has_param(&self) -> bool;
}

impl LevelExt for Level {
    // Through Lean's compiled accessors: `Level.zero` is `lean_box(0)`, which lean-types'
    // `data()` does not handle (reported to frontend).
    fn has_mvar(&self) -> bool {
        lean_calls::lean::level::level_has_m_var(self)
    }
    fn has_param(&self) -> bool {
        lean_calls::lean::level::level_has_param(self)
    }
}

/// Lean's pointer-preserving updates (`Expr.updateApp!` and friends, `Level.updateSucc!` and
/// friends): the same object when every component is pointer-equal to the old one.
pub trait ExprUpdate {
    fn update_app(&self, f: Expr, a: Expr) -> Expr;
    fn update_const(&self, us: List<Level>) -> Expr;
    fn update_sort(&self, u: Level) -> Expr;
    fn update_mdata(&self, b: Expr) -> Expr;
    fn update_proj(&self, b: Expr) -> Expr;
    fn update_forall(&self, d: Expr, b: Expr) -> Expr;
    fn update_lambda(&self, d: Expr, b: Expr) -> Expr;
    fn update_let(&self, t: Expr, v: Expr, b: Expr) -> Expr;
}

impl ExprUpdate for Expr {
    fn update_app(&self, f: Expr, a: Expr) -> Expr {
        lean_calls::lean::expr::update_app_bang_impl(self, f, a)
    }
    fn update_const(&self, us: List<Level>) -> Expr {
        lean_calls::lean::expr::update_const_bang_impl(self.clone(), us)
    }
    fn update_sort(&self, u: Level) -> Expr {
        lean_calls::lean::expr::update_sort_bang_impl(self, u)
    }
    fn update_mdata(&self, b: Expr) -> Expr {
        lean_calls::lean::expr::update_m_data_bang_impl(self.clone(), b)
    }
    fn update_proj(&self, b: Expr) -> Expr {
        lean_calls::lean::expr::update_proj_bang_impl(self.clone(), b)
    }
    fn update_forall(&self, d: Expr, b: Expr) -> Expr {
        lean_calls::lean::expr::update_forall_e_bang(self.clone(), d, b)
    }
    fn update_lambda(&self, d: Expr, b: Expr) -> Expr {
        lean_calls::lean::expr::update_lambda_e_bang(self.clone(), d, b)
    }
    fn update_let(&self, t: Expr, v: Expr, b: Expr) -> Expr {
        lean_calls::lean::expr::update_let_e_bang(self.clone(), t, v, b)
    }
}

/// `Level.updateSucc!`, `Level.updateMax!`, `Level.updateIMax!`.
pub trait LevelUpdate {
    fn update_succ(&self, v: Level) -> Level;
    fn update_max(&self, a: Level, b: Level) -> Level;
    fn update_imax(&self, a: Level, b: Level) -> Level;
}

impl LevelUpdate for Level {
    fn update_succ(&self, v: Level) -> Level {
        lean_calls::lean::level::update_succ_bang_impl(self, v)
    }
    fn update_max(&self, a: Level, b: Level) -> Level {
        lean_calls::lean::level::update_max_bang_impl(self, a, b)
    }
    fn update_imax(&self, a: Level, b: Level) -> Level {
        lean_calls::lean::level::update_i_max_bang_impl(self, a, b)
    }
}
