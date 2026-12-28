//! What a check gives when it does not accept (spec 014 FR31): an exception of Lean's kernel's, or why
//! there is no verdict. Both are values.
//!
//! **The kernel words no exception that Lean words.** Twelve kinds of `Lean.Kernel.Exception` have
//! messages of their own, which `Kernel.Exception.toMessageData` makes of what the exception holds
//! (slean-lean's `data/vocab/message_format.rs`). Here such a rejection is its [`Kind`], and
//! [`Rejection`] what it holds. Lean's kernel words only `Kernel.Exception.other`, and so does this one
//! ([`Exception::Other`]).

use slean_term::decl::ConstantInfo;
use slean_term::{BinderInfo, ExprId, NameId};

/// How a check failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    /// The input is wrong: Lean's kernel throws an exception.
    Reject,
    /// The export contradicts itself ([`KernelError::Malformed`]).
    Malformed,
    /// slean cannot decide (a resource limit); never a verdict.
    Decline,
}

/// The kinds of `Lean.Kernel.Exception` that have a message of their own, by their names in Lean.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `unknownConstant`
    UnknownConstant,
    /// `alreadyDeclared`
    AlreadyDeclared,
    /// `declTypeMismatch`
    DeclTypeMismatch,
    /// `declHasMVars`
    DeclHasMVars,
    /// `declHasFVars`
    DeclHasFVars,
    /// `funExpected`
    FunExpected,
    /// `typeExpected`
    TypeExpected,
    /// `letTypeMismatch`
    LetTypeMismatch,
    /// `exprTypeMismatch`
    ExprTypeMismatch,
    /// `appTypeMismatch`
    AppTypeMismatch,
    /// `invalidProj`
    InvalidProj,
    /// `thmTypeIsNotProp`
    ThmTypeIsNotProp,
}

impl Kind {
    /// The kind's name in Lean, for whoever has no use for a message ([`crate::kcheck`]).
    pub const fn name(self) -> &'static str {
        match self {
            Kind::UnknownConstant => "unknownConstant",
            Kind::AlreadyDeclared => "alreadyDeclared",
            Kind::DeclTypeMismatch => "declTypeMismatch",
            Kind::DeclHasMVars => "declHasMVars",
            Kind::DeclHasFVars => "declHasFVars",
            Kind::FunExpected => "funExpected",
            Kind::TypeExpected => "typeExpected",
            Kind::LetTypeMismatch => "letTypeMismatch",
            Kind::ExprTypeMismatch => "exprTypeMismatch",
            Kind::AppTypeMismatch => "appTypeMismatch",
            Kind::InvalidProj => "invalidProj",
            Kind::ThmTypeIsNotProp => "thmTypeIsNotProp",
        }
    }
}

/// What an exception of Lean's kernel holds, in the checker's store.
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
}

impl Detail {
    /// Its kind.
    pub const fn kind(&self) -> Kind {
        match self {
            Detail::UnknownConstant(_) => Kind::UnknownConstant,
            Detail::AlreadyDeclared(_) => Kind::AlreadyDeclared,
            Detail::DeclTypeMismatch(_) => Kind::DeclTypeMismatch,
            Detail::DeclHasMVars(..) => Kind::DeclHasMVars,
            Detail::DeclHasFVars(..) => Kind::DeclHasFVars,
            Detail::FunExpected(_) => Kind::FunExpected,
            Detail::TypeExpected(_) => Kind::TypeExpected,
            Detail::LetTypeMismatch(..) => Kind::LetTypeMismatch,
            Detail::ExprTypeMismatch(..) => Kind::ExprTypeMismatch,
            Detail::AppTypeMismatch(..) => Kind::AppTypeMismatch,
            Detail::InvalidProj(_) => Kind::InvalidProj,
            Detail::ThmTypeIsNotProp(..) => Kind::ThmTypeIsNotProp,
        }
    }
}

/// A rejection as Lean's kernel reports it.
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
    /// `detail`, whose terms are closed.
    pub(crate) fn closed(detail: Detail) -> Rejection {
        Rejection {
            detail,
            lctx: Vec::new(),
            in_value: false,
            declared: Vec::new(),
        }
    }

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
            AlreadyDeclared(_) | UnknownConstant(_) => {}
        }
        for (_, d) in &mut self.lctx {
            d.ty = f(d.ty);
            d.value = d.value.map(&mut *f);
        }
    }
}

/// An exception of Lean's kernel's (`Lean.Kernel.Exception`).
#[derive(Clone, Debug)]
pub enum Exception {
    /// `other`, with the kernel's message: Lean's, or of a rejection that only an export's check makes,
    /// slean's.
    Other(String),
    /// One with a message of its own, and what it holds.
    Held(Box<Rejection>),
    /// One whose terms are not read back: an export's check has no use for them, and tells which
    /// declaration is wrong.
    Bare(Kind),
}

/// Why a check stopped before it had a verdict: a limit of Lean's kernel's, or of its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    /// Past its step budget ([`crate::nbe::Worker::set_limits`]), which Lean's kernel reports as a
    /// deterministic timeout where its heartbeats run out (spec 001 DEC-6).
    Steps,
    /// Cancelled.
    Cancelled,
    /// In a process past its memory limit, which Lean's kernel reports as `excessiveMemory`.
    Memory,
    /// At its stack room ([`crate::nbe::Worker::set_stack_room`]), which Lean's kernel reports as
    /// `deepRecursion` where its stack runs out.
    Stack,
    /// Its calls nested past the scope's recursion depth, as Lean's kernel counts them ([`crate::nbe::Limits::rec_depth`]):
    /// `deepRecursion`. (spec 001 DEC-6: slean-kernel may meet its own stack's end sooner.) Or past the successors of one another that are
    /// followed ([`crate::nbe::Limits::successors`]), for which Lean's kernel nests calls and this one doesn't.
    RecDepth,
    /// It holds more values, arguments, environments or their slots than have numbers (spec 014 FR82).
    /// Lean's kernel, whose terms are pointers, has no such limit: reported as its `excessiveMemory`.
    Numbers,
}

/// Why a check does not accept.
#[derive(Clone, Debug)]
pub enum KernelError {
    /// The input is wrong: Lean's kernel throws this exception.
    Reject(Exception),
    /// The export contradicts itself: what it records of an inductive type is not what the type's own
    /// constructors make. Nothing it declares is found false, and nothing after it is checked: later
    /// checks would read the record.
    Malformed(String),
    /// A limit was reached: no verdict.
    Stopped(Limit),
    /// slean cannot decide, and why: no verdict.
    Decline(String),
}

impl KernelError {
    /// How the check failed.
    pub const fn failure(&self) -> Failure {
        match self {
            KernelError::Reject(_) => Failure::Reject,
            KernelError::Malformed(_) => Failure::Malformed,
            KernelError::Stopped(_) | KernelError::Decline(_) => Failure::Decline,
        }
    }

    /// The kind of the kernel's exception, where it has a message of its own.
    pub const fn kind(&self) -> Option<Kind> {
        match self {
            KernelError::Reject(Exception::Held(r)) => Some(r.detail.kind()),
            KernelError::Reject(Exception::Bare(kind)) => Some(*kind),
            _ => None,
        }
    }

    /// The exception and what it holds, of a check that reads its terms back.
    pub fn held(&self) -> Option<&Rejection> {
        match self {
            KernelError::Reject(Exception::Held(r)) => Some(r),
            _ => None,
        }
    }

    pub(crate) fn held_mut(&mut self) -> Option<&mut Rejection> {
        match self {
            KernelError::Reject(Exception::Held(r)) => Some(r),
            _ => None,
        }
    }

    /// Whether it is a decline for the reason `why`.
    pub fn is_decline(&self, why: &str) -> bool {
        matches!(self, KernelError::Decline(w) if w == why)
    }

    /// No verdict, where the check could not read all it asked for (spec 014 FR15).
    pub(crate) fn undecided(self) -> KernelError {
        match self {
            e @ (KernelError::Stopped(_) | KernelError::Decline(_)) => e,
            e => KernelError::Decline(e.to_string()),
        }
    }
}

/// For a reader of `slean-kcheck`'s lines and for logs, not in Lean's words.
impl std::fmt::Display for KernelError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            KernelError::Reject(Exception::Other(msg))
            | KernelError::Malformed(msg)
            | KernelError::Decline(msg) => msg,
            KernelError::Reject(Exception::Held(r)) => r.detail.kind().name(),
            KernelError::Reject(Exception::Bare(kind)) => kind.name(),
            KernelError::Stopped(Limit::Steps) => "step budget exhausted",
            KernelError::Stopped(Limit::Cancelled) => "cancelled",
            KernelError::Stopped(Limit::Memory) => "out of memory",
            KernelError::Stopped(Limit::Stack) => "out of stack",
            KernelError::Stopped(Limit::RecDepth) => {
                "a term nested past the scope's recursion depth"
            }
            KernelError::Stopped(Limit::Numbers) => "out of numbers",
        })
    }
}

/// Result of a kernel operation.
pub type R<T> = Result<T, Box<KernelError>>;

/// A rejection with the kernel's own message, `Kernel.Exception.other`.
pub fn reject<T>(msg: impl Into<String>) -> R<T> {
    Err(Box::new(KernelError::Reject(Exception::Other(msg.into()))))
}

/// The rejection `r`.
pub(crate) fn reject_as<T>(r: Rejection) -> R<T> {
    Err(Box::new(KernelError::Reject(Exception::Held(Box::new(r)))))
}

/// An export that contradicts itself ([`KernelError::Malformed`]).
pub(crate) fn malformed<T>(msg: impl Into<String>) -> R<T> {
    Err(Box::new(KernelError::Malformed(msg.into())))
}

/// No verdict: the check is at the limit `l`.
pub fn at_limit<T>(l: Limit) -> R<T> {
    Err(Box::new(KernelError::Stopped(l)))
}

/// No verdict, for the reason `msg`.
pub fn decline<T>(msg: impl Into<String>) -> R<T> {
    Err(Box::new(KernelError::Decline(msg.into())))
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
