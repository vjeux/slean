//! Port of `Lean.Compiler.LCNF.DependsOn` (`src/Lean/Compiler/LCNF/DependsOn.lean`): whether code
//! uses a variable of a set. The answer is a `Bool`, so the set is a Rust set inside the compiler
//! and Lean's `FVarIdSet` at the exported entries ([`FVarMembership`] reads both).

use crate::compiler::lcnf::basic::{FKey, alt_code};
use lean_types::lean::compiler::lcnf::basic::{
    Arg, ArgView, Code, CodeDecl, CodeDeclView, CodeView, LetValue, LetValueView,
};
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::prelude::*;
use rustc_hash::FxHashSet;

pub(crate) type FVarSet = FxHashSet<FKey>;

/// The set the `M := ReaderT FVarIdSet Id` functions read: membership only.
pub(crate) trait FVarMembership {
    fn has(&self, f: &FVarId) -> bool;
}

impl FVarMembership for FVarSet {
    fn has(&self, f: &FVarId) -> bool {
        self.contains(&FKey(f.clone()))
    }
}

/// A set of one variable (`isFVarLiveIn`'s `{fvarId}`): an id comparison, no hashing.
pub(crate) struct OneVar<'a>(pub &'a FVarId);

impl FVarMembership for OneVar<'_> {
    fn has(&self, f: &FVarId) -> bool {
        use slean_rt::containers::key::Key as _;
        f.key_eq(self.0)
    }
}

/// Lean's `FVarIdSet` (`Std.TreeSet FVarId (Name.quickCmp ·.name ·.name)`).
pub(crate) struct LeanFVarIdSet<'a>(
    pub &'a lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
);

impl FVarMembership for LeanFVarIdSet<'_> {
    fn has(&self, f: &FVarId) -> bool {
        use lean_types::lean::expr::FVarIdApi;
        use slean_rt::containers::tree_set::TreeSetExt;
        self.0.contains(
            |a: &FVarId, b: &FVarId| slean_rt::containers::name::quick_cmp(a.name(), b.name()),
            f,
        )
    }
}

/// `fvarDepOn fvarId`.
fn fvar_dep_on<S: FVarMembership + ?Sized>(s: &S, f: &FVarId) -> bool {
    s.has(f)
}

/// `typeDepOn`: `e.hasAnyFVar (s.contains ·)`. An application's spine is a loop, its arguments
/// and the other subterms recursive (types are shallow).
fn type_dep_on<S: FVarMembership + ?Sized>(s: &S, mut e: &Expr) -> bool {
    loop {
        if !e.has_fvar() {
            return false;
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => return fvar_dep_on(s, fvar_id),
            ExprView::App { r#fn, arg } => {
                if type_dep_on(s, arg) {
                    return true;
                }
                e = r#fn;
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                if type_dep_on(s, binder_type) {
                    return true;
                }
                e = body;
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                if type_dep_on(s, r#type) || type_dep_on(s, value) {
                    return true;
                }
                e = body;
            }
            ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => e = expr,
            _ => return false,
        }
    }
}

/// `argDepOn a`.
pub(crate) fn arg_dep_on<S: FVarMembership + ?Sized>(s: &S, a: &Arg) -> bool {
    match a.view() {
        ArgView::Erased => false,
        ArgView::Fvar { fvar_id } => fvar_dep_on(s, fvar_id),
        ArgView::Type { expr } => type_dep_on(s, expr),
    }
}

/// `letValueDepOn e`.
fn let_value_dep_on<S: FVarMembership + ?Sized>(s: &S, e: &LetValue) -> bool {
    use LetValueView as V;
    match e.view() {
        V::Erased | V::Lit { .. } => false,
        V::Proj { r#struct: f, .. }
        | V::Oproj { var: f, .. }
        | V::Uproj { var: f, .. }
        | V::Sproj { var: f, .. }
        | V::Reset { var: f, .. }
        | V::Box { fvar_id: f, .. }
        | V::Unbox { fvar_id: f }
        | V::IsShared { fvar_id: f } => fvar_dep_on(s, f),
        V::Fvar { fvar_id: f, args } | V::Reuse { var: f, args, .. } => {
            fvar_dep_on(s, f) || args.iter().any(|a| arg_dep_on(s, a))
        }
        V::Const { args, .. }
        | V::Ctor { args, .. }
        | V::Fap { args, .. }
        | V::Pap { args, .. } => args.iter().any(|a| arg_dep_on(s, a)),
    }
}

/// `LetDecl.depOn decl` (also `LetDecl.dependsOn`).
pub(crate) fn let_decl_dep_on<S: FVarMembership + ?Sized>(
    s: &S,
    decl: &lean_types::lean::compiler::lcnf::basic::LetDecl,
) -> bool {
    type_dep_on(s, decl.r#type()) || let_value_dep_on(s, decl.value())
}

/// `FunDecl.dependsOn decl`.
fn fun_decl_depends_on<S: FVarMembership + ?Sized>(
    s: &S,
    decl: &lean_types::lean::compiler::lcnf::basic::FunDecl,
) -> bool {
    type_dep_on(s, decl.r#type()) || code_depends_on(s, decl.value())
}

/// `CodeDecl.dependsOn`.
pub(crate) fn code_decl_depends_on<S: FVarMembership + ?Sized>(s: &S, d: &CodeDecl) -> bool {
    match d.view() {
        CodeDeclView::Let { decl } => let_decl_dep_on(s, decl),
        CodeDeclView::Fun { decl } | CodeDeclView::Jp { decl } => fun_decl_depends_on(s, decl),
        CodeDeclView::Oset { fvar_id, y, .. } => fvar_dep_on(s, fvar_id) || arg_dep_on(s, y),
        CodeDeclView::Uset { fvar_id, y, .. } | CodeDeclView::Sset { fvar_id, y, .. } => {
            fvar_dep_on(s, fvar_id) || fvar_dep_on(s, y)
        }
        CodeDeclView::Inc { fvar_id, .. }
        | CodeDeclView::Dec { fvar_id, .. }
        | CodeDeclView::Del { fvar_id }
        | CodeDeclView::SetTag { fvar_id, .. } => fvar_dep_on(s, fvar_id),
    }
}

/// `Code.dependsOn` (`depOn`).
pub(crate) fn code_depends_on<S: FVarMembership + ?Sized>(s: &S, mut c: &Code) -> bool {
    loop {
        match c.view() {
            CodeView::Let { decl, k } => {
                if let_decl_dep_on(s, decl) {
                    return true;
                }
                c = k;
            }
            CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                if type_dep_on(s, decl.r#type()) || code_depends_on(s, decl.value()) {
                    return true;
                }
                c = k;
            }
            CodeView::Cases { cases } => {
                return type_dep_on(s, cases.result_type())
                    || fvar_dep_on(s, cases.discr())
                    || cases
                        .alts()
                        .iter()
                        .any(|alt| code_depends_on(s, alt_code(alt)));
            }
            CodeView::Jmp { fvar_id, args } => {
                return fvar_dep_on(s, fvar_id) || args.iter().any(|a| arg_dep_on(s, a));
            }
            CodeView::Return { fvar_id } => return fvar_dep_on(s, fvar_id),
            CodeView::Unreach { .. } => return false,
            CodeView::Oset { fvar_id, y, k, .. } => {
                if fvar_dep_on(s, fvar_id) || arg_dep_on(s, y) {
                    return true;
                }
                c = k;
            }
            CodeView::Sset { fvar_id, y, k, .. } | CodeView::Uset { fvar_id, y, k, .. } => {
                if fvar_dep_on(s, fvar_id) || fvar_dep_on(s, y) {
                    return true;
                }
                c = k;
            }
            CodeView::Inc { fvar_id, k, .. }
            | CodeView::Dec { fvar_id, k, .. }
            | CodeView::Del { fvar_id, k, .. }
            | CodeView::SetTag { fvar_id, k, .. } => {
                if fvar_dep_on(s, fvar_id) {
                    return true;
                }
                c = k;
            }
        }
    }
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above,
/// the set Lean's `FVarIdSet`.
pub mod entries {
    use super::*;
    use lean_types::lean::compiler::lcnf::basic::{FunDecl, LetDecl};
    use lean_types::lean_std::data::tree_set::basic::TreeSet;

    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.DependsOn.0.Lean.Compiler.LCNF.fvarDepOn",
        boxed
    )]
    pub fn fvar_dep_on(f: &FVarId, s: &TreeSet<FVarId>) -> u8 {
        super::fvar_dep_on(&LeanFVarIdSet(s), f) as u8
    }

    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.DependsOn.0.Lean.Compiler.LCNF.typeDepOn",
        boxed
    )]
    pub fn type_dep_on(e: &Expr, s: &TreeSet<FVarId>) -> u8 {
        super::type_dep_on(&LeanFVarIdSet(s), e) as u8
    }

    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.DependsOn.0.Lean.Compiler.LCNF.argDepOn", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn arg_dep_on(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        a: &Arg,
        s: &TreeSet<FVarId>,
    ) -> u8 {
        super::arg_dep_on(&LeanFVarIdSet(s), a) as u8
    }

    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.DependsOn.0.Lean.Compiler.LCNF.letValueDepOn", boxed, repr(x0 = u8))]
    pub fn let_value_dep_on(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        e: &LetValue,
        s: &TreeSet<FVarId>,
    ) -> u8 {
        super::let_value_dep_on(&LeanFVarIdSet(s), e) as u8
    }

    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.DependsOn.0.Lean.Compiler.LCNF.LetDecl.depOn", boxed, repr(x0 = u8))]
    pub fn let_decl_dep_on(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        decl: &LetDecl,
        s: &TreeSet<FVarId>,
    ) -> u8 {
        super::let_decl_dep_on(&LeanFVarIdSet(s), decl) as u8
    }

    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.DependsOn.0.Lean.Compiler.LCNF.depOn", boxed, repr(x0 = u8))]
    pub fn dep_on(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        c: &Code,
        s: &TreeSet<FVarId>,
    ) -> u8 {
        super::code_depends_on(&LeanFVarIdSet(s), c) as u8
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Arg.dependsOn", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn arg_depends_on(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        a: &Arg,
        s: &TreeSet<FVarId>,
    ) -> bool {
        super::arg_dep_on(&LeanFVarIdSet(s), a)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.LetValue.dependsOn", boxed, repr(x0 = u8))]
    pub fn let_value_depends_on(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        e: &LetValue,
        s: &TreeSet<FVarId>,
    ) -> bool {
        super::let_value_dep_on(&LeanFVarIdSet(s), e)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.LetDecl.dependsOn", boxed, repr(x0 = u8))]
    pub fn let_decl_depends_on(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        decl: &LetDecl,
        s: &TreeSet<FVarId>,
    ) -> bool {
        super::let_decl_dep_on(&LeanFVarIdSet(s), decl)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.dependsOn", boxed, repr(x0 = u8))]
    pub fn fun_decl_depends_on(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        decl: &FunDecl,
        s: &TreeSet<FVarId>,
    ) -> bool {
        super::fun_decl_depends_on(&LeanFVarIdSet(s), decl)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.CodeDecl.dependsOn", boxed, repr(x0 = u8))]
    pub fn code_decl_depends_on(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        d: &CodeDecl,
        s: &TreeSet<FVarId>,
    ) -> bool {
        super::code_decl_depends_on(&LeanFVarIdSet(s), d)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Code.dependsOn", boxed, repr(x0 = u8))]
    pub fn code_depends_on(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        c: &Code,
        s: &TreeSet<FVarId>,
    ) -> bool {
        super::code_depends_on(&LeanFVarIdSet(s), c)
    }
}
