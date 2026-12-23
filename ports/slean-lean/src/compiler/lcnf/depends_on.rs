//! Port of `Lean.Compiler.LCNF.DependsOn` (`src/Lean/Compiler/LCNF/DependsOn.lean`): whether code
//! uses a variable of a set, for either form of code ([`CodeForm`]). The answer is a `Bool`, so the set is a Rust set inside
//! the compiler and Lean's `FVarIdSet` at the exported entries ([`FVarMembership`] reads both).

use crate::compiler::lcnf::arena::{Arena, C, V};
use crate::compiler::lcnf::basic::FKey;
use crate::compiler::lcnf::code_form::{ArgNode, CodeForm, LeanCode, Node, Value};
use lean_types::lean::compiler::lcnf::basic::{
    Arg, Code, CodeDecl, CodeDeclView, CodeView, LetValue, LetValueView,
};
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::prelude::*;
use slean_base::hash::table::FxHashSet;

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
    args_dep_on(s, [ArgNode::from(a)])
}

/// `args.anyM argDepOn`.
fn args_dep_on<'a, S: FVarMembership + ?Sized>(
    s: &S,
    args: impl IntoIterator<Item = ArgNode<'a>>,
) -> bool {
    args.into_iter().any(|a| match a {
        ArgNode::Erased => false,
        ArgNode::Var(x) => fvar_dep_on(s, x),
        ArgNode::Type(e) => type_dep_on(s, e),
    })
}

/// `letValueDepOn e`.
fn value_dep_on<'a, S: FVarMembership + ?Sized, F: CodeForm<'a>>(
    s: &S,
    form: F,
    v: &Value<'a, F>,
) -> bool {
    use LetValueView as V;
    match v {
        Value::Erased | Value::Lit(_) => false,
        Value::Proj(_, _, x) => fvar_dep_on(s, x),
        Value::Var(f, args) => fvar_dep_on(s, f) || args_dep_on(s, form.args(*args)),
        Value::Const(_, _, args) => args_dep_on(s, form.args(*args)),
        Value::Impure(v) => match v.view() {
            V::Oproj { var: f, .. }
            | V::Uproj { var: f, .. }
            | V::Sproj { var: f, .. }
            | V::Reset { var: f, .. }
            | V::Box { fvar_id: f, .. }
            | V::Unbox { fvar_id: f }
            | V::IsShared { fvar_id: f } => fvar_dep_on(s, f),
            V::Reuse { var: f, args, .. } => {
                fvar_dep_on(s, f) || args_dep_on(s, LeanCode.args(args))
            }
            V::Ctor { args, .. } | V::Fap { args, .. } | V::Pap { args, .. } => {
                args_dep_on(s, LeanCode.args(args))
            }
            V::Erased | V::Lit { .. } | V::Proj { .. } | V::Fvar { .. } | V::Const { .. } => {
                value_dep_on(s, LeanCode, &LeanCode.value(v))
            }
        },
    }
}

/// `LetDecl.depOn decl` (also `LetDecl.dependsOn`).
pub(crate) fn let_decl_dep_on<S: FVarMembership + ?Sized>(
    s: &S,
    decl: &lean_types::lean::compiler::lcnf::basic::LetDecl,
) -> bool {
    type_dep_on(s, decl.r#type()) || value_dep_on(s, LeanCode, &LeanCode.value(decl.value()))
}

/// `CodeDecl.dependsOn`.
pub(crate) fn code_decl_depends_on<S: FVarMembership + ?Sized>(s: &S, d: &CodeDecl) -> bool {
    match d.view() {
        CodeDeclView::Let { decl } => let_decl_dep_on(s, decl),
        CodeDeclView::Fun { decl } | CodeDeclView::Jp { decl } => {
            type_dep_on(s, decl.r#type()) || code_depends_on(s, decl.value())
        }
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
pub(crate) fn code_depends_on<S: FVarMembership + ?Sized>(s: &S, c: &Code) -> bool {
    dep_on(s, LeanCode, c)
}

impl Arena {
    /// `c.dependsOn {x}`.
    pub fn depends_on(&self, x: V, c: C) -> bool {
        dep_on(&OneVar(&self.var(x).fvar), self, c)
    }

    /// Whether a `let` that `c` starts with depends on `x`.
    pub fn lets_depend_on(&self, x: V, mut c: C) -> bool {
        let x = OneVar(&self.var(x).fvar);
        while let Node::Let { ty, value, k, .. } = self.node(c) {
            if type_dep_on(&x, ty) || value_dep_on(&x, self, &value) {
                return true;
            }
            c = k;
        }
        false
    }
}

/// `depOn`.
fn dep_on<'a, S: FVarMembership + ?Sized, F: CodeForm<'a>>(s: &S, form: F, mut c: F::Code) -> bool {
    loop {
        let (uses, k) = match form.node(c) {
            Node::Let { ty, value, k, .. } => {
                (type_dep_on(s, ty) || value_dep_on(s, form, &value), k)
            }
            Node::Fun { ty, body, k, .. } => (type_dep_on(s, ty) || dep_on(s, form, body), k),
            Node::Cases { x, ty, alts } => {
                return type_dep_on(s, ty)
                    || fvar_dep_on(s, x)
                    || form.alts(alts).any(|a| dep_on(s, form, a.code()));
            }
            Node::Jmp(j, args) => return fvar_dep_on(s, j) || args_dep_on(s, form.args(args)),
            Node::Return(x) => return fvar_dep_on(s, x),
            Node::Unreach(_) => return false,
            Node::Do(i, k) => (instruction_dep_on(s, i), k),
        };
        if uses {
            return true;
        }
        c = k;
    }
}

/// `depOn` of an instruction that only impure code has, without what follows it.
fn instruction_dep_on<S: FVarMembership + ?Sized>(s: &S, c: &Code) -> bool {
    match c.view() {
        CodeView::Oset { fvar_id, y, .. } => fvar_dep_on(s, fvar_id) || arg_dep_on(s, y),
        CodeView::Sset { fvar_id, y, .. } | CodeView::Uset { fvar_id, y, .. } => {
            fvar_dep_on(s, fvar_id) || fvar_dep_on(s, y)
        }
        CodeView::Inc { fvar_id, .. }
        | CodeView::Dec { fvar_id, .. }
        | CodeView::Del { fvar_id, .. }
        | CodeView::SetTag { fvar_id, .. } => fvar_dep_on(s, fvar_id),
        _ => false,
    }
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above,
/// the set Lean's `FVarIdSet`.
pub mod entries {
    use super::*;
    use lean_types::lean::compiler::lcnf::basic::LetDecl;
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

    pub fn arg_depends_on(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        a: &Arg,
        s: &TreeSet<FVarId>,
    ) -> bool {
        super::arg_dep_on(&LeanFVarIdSet(s), a)
    }

    pub fn let_value_depends_on(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        e: &LetValue,
        s: &TreeSet<FVarId>,
    ) -> bool {
        super::value_dep_on(&LeanFVarIdSet(s), LeanCode, &LeanCode.value(e))
    }

    pub fn let_decl_depends_on(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        decl: &LetDecl,
        s: &TreeSet<FVarId>,
    ) -> bool {
        super::let_decl_dep_on(&LeanFVarIdSet(s), decl)
    }

    pub fn code_decl_depends_on(
        _pu: lean_types::lean::compiler::lcnf::basic::Purity,
        d: &CodeDecl,
        s: &TreeSet<FVarId>,
    ) -> bool {
        super::code_decl_depends_on(&LeanFVarIdSet(s), d)
    }
}
