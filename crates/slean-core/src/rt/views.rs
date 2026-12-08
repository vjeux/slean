//! The Lean types the monad runtime and its ports use (lean-types' safe handles), under the
//! names ported code writes, and what Lean's own code computes from them without allocating:
//! `Expr.Data`'s flags (`Lean/Expr.lean`), application spines, and `Level`'s flags.

pub use lean_obj::monad::StateGuard;
pub use lean_obj::{LArray, LString, Lean, Nat, Obj, Value};
pub use lean_types::exception::ExceptionExt;
pub use lean_types::init::data::format::basic::Format;
pub use lean_types::init::prelude::{Name, NameView, Syntax, SyntaxView};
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
    /// `e.hash` (the low 32 bits of the cached data).
    fn hash32(&self) -> u64;
    fn has_fvar(&self) -> bool;
    fn has_expr_mvar(&self) -> bool;
    fn has_level_mvar(&self) -> bool;
    /// `e.hasMVar`: an expression or a level metavariable.
    fn has_mvar(&self) -> bool;
    fn has_level_param(&self) -> bool;
    fn loose_bvar_range(&self) -> u32;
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
    fn hash32(&self) -> u64 {
        self.data() & 0xffff_ffff
    }
    fn has_fvar(&self) -> bool {
        (self.data() >> 40) & 1 == 1
    }
    fn has_expr_mvar(&self) -> bool {
        (self.data() >> 41) & 1 == 1
    }
    fn has_level_mvar(&self) -> bool {
        (self.data() >> 42) & 1 == 1
    }
    fn has_mvar(&self) -> bool {
        (self.data() >> 41) & 3 != 0
    }
    fn has_level_param(&self) -> bool {
        (self.data() >> 43) & 1 == 1
    }
    fn loose_bvar_range(&self) -> u32 {
        (self.data() >> 44) as u32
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
    fn has_mvar(&self) -> bool {
        (self.data() >> 32) & 1 == 1
    }
    fn has_param(&self) -> bool {
        (self.data() >> 33) & 1 == 1
    }
}
