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
use slean_base::term_data;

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

/// `Expr`'s constructor tags (Lean/Expr.lean).
pub mod expr_tag {
    pub const FVAR: u8 = 1;
    pub const MVAR: u8 = 2;
    pub const CONST: u8 = 4;
    pub const APP: u8 = 5;
    pub const FORALL_E: u8 = 7;
    pub const MDATA: u8 = 10;
}

/// The constructor tag of `e`, without building a view.
#[inline]
pub fn expr_tag(e: &Expr) -> u8 {
    e.as_obj().ctor().map_or(u8::MAX, |c| c.tag())
}

/// `.app f a`'s function and argument, without building a view (spine walks are hot).
#[inline]
pub fn app_parts(e: &Expr) -> Option<(&Expr, &Expr)> {
    let c = e.as_obj().ctor()?;
    if c.tag() == expr_tag::APP {
        Some((
            <Expr as Value>::cast_ref(c.field(0)),
            <Expr as Value>::cast_ref(c.field(1)),
        ))
    } else {
        None
    }
}

/// Field 0 of `e` when its tag is `tag` (the single-field constructors' payload).
#[inline]
fn field0_if<T: Value>(e: &Expr, tag: u8) -> Option<&T> {
    let c = e.as_obj().ctor()?;
    if c.tag() == tag {
        Some(<T as Value>::cast_ref(c.field(0)))
    } else {
        None
    }
}

impl ExprExt for Expr {
    fn has_mvar(&self) -> bool {
        term_data::expr_has_mvar(self.data())
    }
    #[inline]
    fn get_app_fn(&self) -> &Expr {
        let mut e = self;
        while let Some((f, _)) = app_parts(e) {
            e = f;
        }
        e
    }
    #[inline]
    fn get_app_num_args(&self) -> usize {
        let mut e = self;
        let mut n = 0;
        while let Some((f, _)) = app_parts(e) {
            e = f;
            n += 1;
        }
        n
    }
    fn get_app_args(&self) -> Vec<Expr> {
        let mut args = Vec::with_capacity(self.get_app_num_args());
        let mut e = self;
        while let Some((f, a)) = app_parts(e) {
            args.push(a.clone());
            e = f;
        }
        args.reverse();
        args
    }
    #[inline]
    fn is_forall(&self) -> bool {
        expr_tag(self) == expr_tag::FORALL_E
    }
    #[inline]
    fn is_mvar(&self) -> bool {
        expr_tag(self) == expr_tag::MVAR
    }
    #[inline]
    fn is_fvar(&self) -> bool {
        expr_tag(self) == expr_tag::FVAR
    }
    #[inline]
    fn is_const(&self) -> bool {
        expr_tag(self) == expr_tag::CONST
    }
    #[inline]
    fn const_name(&self) -> Option<&Name> {
        field0_if::<Name>(self, expr_tag::CONST)
    }
    #[inline]
    fn mvar_id(&self) -> &MVarId {
        field0_if::<MVarId>(self, expr_tag::MVAR).unwrap_or_else(|| {
            let _ = crate::data::vocab::expr::mvar_id_bang(self);
            MVarId::cast_ref(NO_NAME.get().as_obj())
        })
    }
    #[inline]
    fn fvar_id(&self) -> &FVarId {
        field0_if::<FVarId>(self, expr_tag::FVAR).unwrap_or_else(|| {
            let _ = crate::data::vocab::expr::fvar_id_bang(self);
            FVarId::cast_ref(NO_NAME.get().as_obj())
        })
    }
}

/// The id that `fvarId!` and `mvarId!` give where Lean's panic (which they report).
static NO_NAME: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(Name::anonymous);

/// `Level.Data`'s flags (Lean/Level.lean).
pub trait LevelExt {
    fn has_mvar(&self) -> bool;
    fn has_param(&self) -> bool;
}

impl LevelExt for Level {
    // `Level.Data.hasMVar`/`hasParam` (Lean/Level.lean): flags of the cached data, read in
    // place (lean-types' `data()` handles `Level.zero`'s boxed scalar).
    fn has_mvar(&self) -> bool {
        use lean_types::lean::level::LevelApi as _;
        term_data::level_has_mvar(self.data())
    }
    fn has_param(&self) -> bool {
        use lean_types::lean::level::LevelApi as _;
        term_data::level_has_param(self.data())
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
    // Each follows its compiled `Expr.update…!` (`updateApp!Impl` and friends, Lean/Expr.lean),
    // read in place: the same object when the parts are pointer-equal, else the constructor's
    // `___override` (the computed `data`); another constructor keeps the compiled panic.
    fn update_app(&self, f: Expr, a: Expr) -> Expr {
        match self.view() {
            ExprView::App { r#fn, arg } if r#fn.ptr_eq(&f) && arg.ptr_eq(&a) => self.clone(),
            ExprView::App { .. } => Expr::app(f, a),
            _ => crate::data::vocab::expr_odb::app_spine_entries::update_app_bang_impl(self, f, a),
        }
    }
    fn update_const(&self, us: List<Level>) -> Expr {
        match self.view() {
            ExprView::Const { decl_name, us: old } => {
                // `ptrEqList`: the same length, each level pointer-equal.
                let (mut a, mut b) = (old.iter(), us.iter());
                let same = loop {
                    match (a.next(), b.next()) {
                        (None, None) => break true,
                        (Some(x), Some(y)) if x.ptr_eq(y) => {}
                        _ => break false,
                    }
                };
                if same {
                    self.clone()
                } else {
                    Expr::r#const(decl_name.clone(), us)
                }
            }
            _ => {
                crate::data::vocab::expr_odb::more_entries::update_const_bang_impl(self.clone(), us)
            }
        }
    }
    fn update_sort(&self, u: Level) -> Expr {
        match self.view() {
            ExprView::Sort { u: old } if old.ptr_eq(&u) => self.clone(),
            ExprView::Sort { .. } => Expr::sort(u),
            _ => crate::data::vocab::expr_odb::more_entries::update_sort_bang_impl(self, u),
        }
    }
    fn update_mdata(&self, b: Expr) -> Expr {
        match self.view() {
            ExprView::Mdata { expr, .. } if expr.ptr_eq(&b) => self.clone(),
            ExprView::Mdata { data_0, .. } => Expr::mdata(data_0.clone(), b),
            _ => {
                crate::data::vocab::expr_odb::more_entries::update_mdata_bang_impl(self.clone(), b)
            }
        }
    }
    fn update_proj(&self, b: Expr) -> Expr {
        match self.view() {
            ExprView::Proj { r#struct, .. } if r#struct.ptr_eq(&b) => self.clone(),
            ExprView::Proj { type_name, idx, .. } => Expr::proj(type_name.clone(), idx.clone(), b),
            _ => crate::data::vocab::expr_odb::more_entries::update_proj_bang_impl(self.clone(), b),
        }
    }
    fn update_forall(&self, d: Expr, b: Expr) -> Expr {
        match self.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } if binder_type.ptr_eq(&d) && body.ptr_eq(&b) => self.clone(),
            ExprView::ForallE {
                binder_name,
                binder_info,
                ..
            } => Expr::forall_e(binder_name.clone(), d, b, binder_info),
            _ => crate::data::vocab::expr3::update_forall_e_bang(self.clone(), d, b),
        }
    }
    fn update_lambda(&self, d: Expr, b: Expr) -> Expr {
        match self.view() {
            ExprView::Lam {
                binder_type, body, ..
            } if binder_type.ptr_eq(&d) && body.ptr_eq(&b) => self.clone(),
            ExprView::Lam {
                binder_name,
                binder_info,
                ..
            } => Expr::lam(binder_name.clone(), d, b, binder_info),
            _ => crate::data::vocab::expr3::update_lambda_e_bang(self.clone(), d, b),
        }
    }
    fn update_let(&self, t: Expr, v: Expr, b: Expr) -> Expr {
        match self.view() {
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } if r#type.ptr_eq(&t) && value.ptr_eq(&v) && body.ptr_eq(&b) => self.clone(),
            ExprView::LetE {
                decl_name, nondep, ..
            } => Expr::let_e(decl_name.clone(), t, v, b, nondep),
            _ => crate::data::vocab::expr3::update_let_e_bang(self.clone(), t, v, b),
        }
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
        crate::data::vocab::level::update_succ_bang_impl(self, v)
    }
    fn update_max(&self, a: Level, b: Level) -> Level {
        crate::data::vocab::level::update_max_bang_impl(self, a, b)
    }
    fn update_imax(&self, a: Level, b: Level) -> Level {
        crate::data::vocab::level::update_imax_bang_impl(self, a, b)
    }
}
