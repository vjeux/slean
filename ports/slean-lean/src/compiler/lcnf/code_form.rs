//! LCNF code to read, in either of the two forms that slean has it in: Lean's objects
//! (`Lean.Compiler.LCNF.Basic`), and the flat arena of pure code that the simplifier works on ([`Arena`]). A question
//! about code is answered once, over both (spec 023 FR116): whether two pieces are the same (alpha_eqv.rs), whether a
//! piece uses a variable (depends_on.rs), and which ones it uses (`Code.collectUsed`, basic.rs).

use super::arena::{AltN, Arena, ArgN, C, CodeN, Kind, Span, V, Val};
use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Code, CodeView, CtorInfo, LetValue, LetValueView, LitValue, Param,
};
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::level::Level;
use lean_types::prelude::*;

/// A form of LCNF code: a piece of code, and lists of what's in it, are handles.
pub(crate) trait CodeForm<'a>: Copy + 'a {
    type Code: Copy;
    type Params: Copy;
    type Args: Copy;
    type Alts: Copy;

    fn node(self, c: Self::Code) -> Node<'a, Self>;
    /// Each parameter's variable and type.
    fn params(self, ps: Self::Params) -> impl Iterator<Item = (&'a FVarId, &'a Expr)>;
    fn args(self, args: Self::Args) -> impl Iterator<Item = ArgNode<'a>>;
    fn alts(self, alts: Self::Alts) -> impl Iterator<Item = AltNode<'a, Self>>;
}

/// `Code`.
pub(crate) enum Node<'a, F: CodeForm<'a>> {
    Let {
        x: &'a FVarId,
        ty: &'a Expr,
        value: Value<'a, F>,
        k: F::Code,
    },
    /// A local function, or a join point.
    Fun {
        jp: bool,
        f: &'a FVarId,
        ty: &'a Expr,
        params: F::Params,
        body: F::Code,
        k: F::Code,
    },
    Jmp(&'a FVarId, F::Args),
    Cases {
        x: &'a FVarId,
        ty: &'a Expr,
        alts: F::Alts,
    },
    Return(&'a FVarId),
    Unreach(&'a Expr),
    /// An instruction of impure code, and what follows it.
    Do(&'a Code, F::Code),
}

/// `LetValue`.
pub(crate) enum Value<'a, F: CodeForm<'a>> {
    Lit(&'a LitValue),
    Erased,
    Proj(&'a Name, &'a Nat, &'a FVarId),
    Const(&'a Name, &'a List<Level>, F::Args),
    Var(&'a FVarId, F::Args),
    /// One of impure code.
    Impure(&'a LetValue),
}

/// `Arg`.
#[derive(Clone, Copy)]
pub(crate) enum ArgNode<'a> {
    Erased,
    Var(&'a FVarId),
    Type(&'a Expr),
}

impl<'a> From<&'a Arg> for ArgNode<'a> {
    fn from(a: &'a Arg) -> Self {
        match a.view() {
            ArgView::Erased => ArgNode::Erased,
            ArgView::Fvar { fvar_id } => ArgNode::Var(fvar_id),
            ArgView::Type { expr } => ArgNode::Type(expr),
        }
    }
}

/// `Alt`.
pub(crate) enum AltNode<'a, F: CodeForm<'a>> {
    Alt(&'a Name, F::Params, F::Code),
    /// One of impure code.
    CtorAlt(&'a CtorInfo, F::Code),
    Default(F::Code),
}

impl<'a, F: CodeForm<'a>> AltNode<'a, F> {
    /// `Alt.getCode`.
    pub fn code(&self) -> F::Code {
        match self {
            AltNode::Alt(_, _, k) | AltNode::CtorAlt(_, k) | AltNode::Default(k) => *k,
        }
    }
}

/// Lean's objects.
#[derive(Clone, Copy)]
pub(crate) struct LeanCode;

impl<'a> CodeForm<'a> for LeanCode {
    type Code = &'a Code;
    type Params = &'a LArray<Param>;
    type Args = &'a LArray<Arg>;
    type Alts = &'a LArray<Alt>;

    fn node(self, c: &'a Code) -> Node<'a, Self> {
        match c.view() {
            CodeView::Let { decl, k } => Node::Let {
                x: decl.fvar_id(),
                ty: decl.r#type(),
                value: self.value(decl.value()),
                k,
            },
            CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => Node::Fun {
                jp: matches!(c.view(), CodeView::Jp { .. }),
                f: decl.fvar_id(),
                ty: decl.r#type(),
                params: decl.params(),
                body: decl.value(),
                k,
            },
            CodeView::Jmp { fvar_id, args } => Node::Jmp(fvar_id, args),
            CodeView::Cases { cases } => Node::Cases {
                x: cases.discr(),
                ty: cases.result_type(),
                alts: cases.alts(),
            },
            CodeView::Return { fvar_id } => Node::Return(fvar_id),
            CodeView::Unreach { r#type } => Node::Unreach(r#type),
            CodeView::Oset { k, .. }
            | CodeView::Sset { k, .. }
            | CodeView::Uset { k, .. }
            | CodeView::Inc { k, .. }
            | CodeView::Dec { k, .. }
            | CodeView::Del { k, .. }
            | CodeView::SetTag { k, .. } => Node::Do(c, k),
        }
    }

    fn params(self, ps: &'a LArray<Param>) -> impl Iterator<Item = (&'a FVarId, &'a Expr)> {
        ps.iter().map(|p| (p.fvar_id(), p.r#type()))
    }

    fn args(self, args: &'a LArray<Arg>) -> impl Iterator<Item = ArgNode<'a>> {
        args.iter().map(ArgNode::from)
    }

    fn alts(self, alts: &'a LArray<Alt>) -> impl Iterator<Item = AltNode<'a, Self>> {
        alts.iter().map(|a| match a.view() {
            AltView::Alt {
                ctor_name,
                params,
                code,
            } => AltNode::Alt(ctor_name, params, code),
            AltView::CtorAlt { info, code } => AltNode::CtorAlt(info, code),
            AltView::Default { code } => AltNode::Default(code),
        })
    }
}

impl LeanCode {
    pub fn value<'a>(self, v: &'a LetValue) -> Value<'a, Self> {
        match v.view() {
            LetValueView::Lit { value } => Value::Lit(value),
            LetValueView::Erased => Value::Erased,
            LetValueView::Proj {
                type_name,
                idx,
                r#struct,
            } => Value::Proj(type_name, idx, r#struct),
            LetValueView::Const {
                decl_name,
                us,
                args,
            } => Value::Const(decl_name, us, args),
            LetValueView::Fvar { fvar_id, args } => Value::Var(fvar_id, args),
            _ => Value::Impure(v),
        }
    }
}

impl<'a> CodeForm<'a> for &'a Arena {
    type Code = C;
    type Params = Span;
    type Args = Span;
    type Alts = Span;

    fn node(self, c: C) -> Node<'a, Self> {
        let id = |x: V| &self.var(x).fvar;
        match self.code(c) {
            CodeN::Let(x, k) => Node::Let {
                x: id(*x),
                ty: &self.var(*x).ty,
                value: self.value_of(*x),
                k: *k,
            },
            CodeN::Fun(f, k) | CodeN::Jp(f, k) => {
                let Kind::Fun { params, body } = self.var(*f).kind else {
                    unreachable!("a local function's variable")
                };
                Node::Fun {
                    jp: matches!(self.code(c), CodeN::Jp(..)),
                    f: id(*f),
                    ty: &self.var(*f).ty,
                    params,
                    body,
                    k: *k,
                }
            }
            CodeN::Jmp(j, args) => Node::Jmp(id(*j), *args),
            CodeN::Cases(i) => {
                let cases = &self.cases[*i as usize];
                Node::Cases {
                    x: id(cases.discr),
                    ty: &cases.result_type,
                    alts: cases.alts,
                }
            }
            CodeN::Return(x) => Node::Return(id(*x)),
            CodeN::Unreach(ty) => Node::Unreach(ty),
        }
    }

    fn params(self, ps: Span) -> impl Iterator<Item = (&'a FVarId, &'a Expr)> {
        let of = |p: &V| (&self.var(*p).fvar, &self.var(*p).ty);
        self.params_of(ps).iter().map(of)
    }

    fn args(self, args: Span) -> impl Iterator<Item = ArgNode<'a>> {
        self.args_of(args).iter().map(|a| match a {
            ArgN::Erased => ArgNode::Erased,
            ArgN::Var(x) => ArgNode::Var(&self.var(*x).fvar),
            ArgN::Type(e) => ArgNode::Type(e),
        })
    }

    fn alts(self, alts: Span) -> impl Iterator<Item = AltNode<'a, Self>> {
        self.alts_of(alts).iter().map(|a| match a {
            AltN::Alt(ctor, ps, k) => AltNode::Alt(ctor, *ps, *k),
            AltN::Default(k) => AltNode::Default(*k),
        })
    }
}

impl Arena {
    /// The value of the `let` variable `x`.
    fn value_of(&self, x: V) -> Value<'_, &Arena> {
        let Kind::Let(value) = &self.var(x).kind else {
            unreachable!("a `let`'s variable")
        };
        match value {
            Val::Lit(l) => Value::Lit(l),
            Val::Erased => Value::Erased,
            Val::Proj(ty, i, x) => Value::Proj(ty, i, &self.var(*x).fvar),
            Val::Const(f, us, args) => Value::Const(f, us, *args),
            Val::Var(f, args) => Value::Var(&self.var(*f).fvar, *args),
        }
    }
}
