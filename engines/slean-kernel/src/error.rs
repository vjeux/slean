//! What a check gives when it does not accept: a rejection (Lean's kernel throws an exception)
//! or a decline (slean cannot decide), and the exception Lean's kernel raises for a rejection
//! (spec 014 FR31).

use slean_term::decl::ConstantInfo;
use slean_term::{BinderInfo, ExprId, NameId};

/// How a check failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    /// The input is wrong: Lean's kernel throws an exception.
    Reject,
    /// The export contradicts itself: what it records of an inductive type is not what the type's own
    /// constructors make. Nothing it declares is found false, and nothing after it is checked: later
    /// checks would read the record.
    Malformed,
    /// slean cannot decide (a resource limit); never a verdict.
    Decline,
}

/// What Lean's kernel exception holds for a rejection (spec 014 FR31): its kind and its terms, in the
/// checker's store.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Detail {
    /// `unknownConstant`: the constant.
    UnknownConstant(NameId),
    /// `alreadyDeclared`: the name.
    AlreadyDeclared(NameId),
    /// `declTypeMismatch`: the declaration's value has this type.
    DeclTypeMismatch(ExprId),
    /// `declHasMVars`: the declaration, the term with a metavariable.
    DeclHasMVars(NameId, ExprId),
    /// `declHasFVars`: the declaration, the term with a free variable.
    DeclHasFVars(NameId, ExprId),
    /// `funExpected`: the application whose function's type is not a function's.
    FunExpected(ExprId),
    /// `typeExpected`: the term whose type is not a sort.
    TypeExpected(ExprId),
    /// `letTypeMismatch`: the variable, its value's type, its declared type.
    LetTypeMismatch(NameId, ExprId, ExprId),
    /// `exprTypeMismatch`: the term, its expected type.
    ExprTypeMismatch(ExprId, ExprId),
    /// `appTypeMismatch`: the application, its function's type, its argument's type.
    AppTypeMismatch(ExprId, ExprId, ExprId),
    /// `invalidProj`: the projection.
    InvalidProj(ExprId),
    /// `thmTypeIsNotProp`: the theorem, its type.
    ThmTypeIsNotProp(NameId, ExprId),
    /// No exception of Lean's kernel, but its replay's (`checkPostponedConstructors`,
    /// `checkPostponedRecursors`): an export's constructor or recursor that is not the one the kernel makes.
    NotAsMade(NameId),
    /// `other`: the message (the error's) as Lean's kernel words it.
    Other,
}

/// A rejection as Lean's kernel reports it (spec 014 FR31).
#[derive(Clone, Debug)]
pub struct Rejection {
    /// The exception's kind and terms.
    pub detail: Detail,
    /// The local context then: the variables of the binders being checked, outermost first.
    pub lctx: Vec<(u32, LocalDecl)>,
    /// Raised while a value was checked with its own declaration visible (an unsafe definition,
    /// a mutual block): Lean's exception then holds the environment with the declaration.
    pub in_value: bool,
    /// The constants an inductive block had declared by then (its types, those of its auxiliary
    /// block for nested occurrences, its constructors): Lean's exception holds the environment
    /// with them, where the names it prints are resolved.
    pub declared: Vec<ConstantInfo>,
}

impl Rejection {
    /// Each of its terms made `f` of it.
    pub(crate) fn map_terms(&mut self, f: &mut impl FnMut(ExprId) -> ExprId) {
        use Detail::*;
        match &mut self.detail {
            DeclTypeMismatch(e)
            | DeclHasMVars(_, e)
            | DeclHasFVars(_, e)
            | FunExpected(e)
            | TypeExpected(e)
            | InvalidProj(e)
            | ThmTypeIsNotProp(_, e) => *e = f(*e),
            LetTypeMismatch(_, a, b) | ExprTypeMismatch(a, b) => (*a, *b) = (f(*a), f(*b)),
            AppTypeMismatch(a, b, c) => (*a, *b, *c) = (f(*a), f(*b), f(*c)),
            AlreadyDeclared(_) | UnknownConstant(_) | NotAsMade(_) | Other => {}
        }
        for (_, d) in &mut self.lctx {
            d.ty = f(d.ty);
            d.value = d.value.map(&mut *f);
        }
    }
}

/// A kernel error.
#[derive(Clone, Debug)]
pub struct KernelError {
    /// Rejection or decline.
    pub failure: Failure,
    /// What went wrong.
    pub msg: String,
    /// Lean's exception for a rejection whose report is Lean's (spec 014 FR31); `None` when the
    /// rejection is slean's own or not yet reported as Lean reports it.
    pub detail: Option<Box<Rejection>>,
}

impl std::fmt::Display for KernelError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.msg)
    }
}

/// Result of a kernel operation.
pub type R<T> = Result<T, Box<KernelError>>;

/// A rejection.
pub fn reject<T>(msg: impl Into<String>) -> R<T> {
    Err(Box::new(KernelError {
        failure: Failure::Reject,
        msg: msg.into(),
        detail: None,
    }))
}

/// A rejection Lean's kernel reports as `Kernel.Exception.other msg`, with this message (spec 014
/// FR31).
pub fn reject_other<T>(msg: impl Into<String>) -> R<T> {
    reject_as(msg, Detail::Other, false)
}

/// A rejection Lean's kernel reports as `detail`, whose terms are closed (spec 014 FR31): raised
/// `in_value` when the declaration was visible to its own check.
pub fn reject_as<T>(msg: impl Into<String>, detail: Detail, in_value: bool) -> R<T> {
    Err(Box::new(KernelError {
        failure: Failure::Reject,
        msg: msg.into(),
        detail: Some(Box::new(Rejection {
            detail,
            lctx: Vec::new(),
            in_value,
            declared: Vec::new(),
        })),
    }))
}

/// An export that contradicts itself ([`Failure::Malformed`]).
pub(crate) fn malformed<T>(msg: impl Into<String>) -> R<T> {
    Err(Box::new(KernelError {
        failure: Failure::Malformed,
        msg: msg.into(),
        detail: None,
    }))
}

/// A decline.
pub fn decline<T>(msg: impl Into<String>) -> R<T> {
    Err(Box::new(KernelError {
        failure: Failure::Decline,
        msg: msg.into(),
        detail: None,
    }))
}

/// A local declaration (free variable).
#[derive(Clone, Copy, Debug)]
pub struct LocalDecl {
    /// User-facing name.
    pub name: NameId,
    /// Type.
    pub ty: ExprId,
    /// Value of a `let` variable.
    pub value: Option<ExprId>,
    /// Binder info.
    pub bi: BinderInfo,
}
