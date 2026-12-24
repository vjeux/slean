//! How a question ends without an answer (spec 027 FR41).

use crate::{ArenaCtx, Checker, Lctx, Transparency};
use slean_term::{ExprId, NameId};
use std::borrow::Cow;

/// An exception that `Meta` itself throws, with the terms `E` and the names `N` that its message shows: the arena's,
/// where the engine throws it, or Lean's, for which slean-lean's `meta::arena::throw_meta` alone has the words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Throw<E, N> {
    /// `throwFunctionExpected (mkAppRange f 0 (i+1) args)`.
    FunctionExpected(E),
    /// `throwIncorrectNumberOfLevels c us`: the constant at the levels.
    IncorrectLevels(E),
    /// `inferProjType`'s and `checkProj`'s "invalid projection": the projection and its structure's type.
    InvalidProjection(E, E),
    /// `throwTypeExpected type`.
    TypeExpected(E),
    /// "unexpected bound variable".
    LooseBVar(E),
    /// `throwUnknownConstant c`.
    UnknownConstant(N),
    /// `instantiateValueLevelParams`' "Not a definition or theorem": a constant without a value.
    NoValue(N),
    /// `FVarId.throwUnknown`: the free variable.
    UnknownFVar(E),
    /// `throwUnknownMVar`: the metavariable.
    UnknownMVar(E),
    /// `MVarId.getDecl`'s "unknown metavariable": the metavariable.
    UndeclaredMVar(E),
    /// `LMVarId.getLevel`'s "unknown universe metavariable": the metavariable's name.
    UndeclaredLevel(N),
    /// `throwAppBuilderException op "invalid motive"` (`mkEqNDRec`, `mkEqRec`): the constant to
    /// apply and the motive.
    InvalidMotive(&'static str, E),
    /// `throwAppTypeMismatch f a`: the function and the argument.
    AppTypeMismatch(E, E),
    /// `throwLetTypeMismatchMessage`: the value, the type it hasn't got, and whether the binding is
    /// a `have`.
    LetTypeMismatch(E, E, bool),
    /// `letToHave`'s "invalid let declaration": the value, its type and the declared one.
    InvalidLet(E, E, E),
    /// `throwAppBuilderException op "result contains metavariables"`: the builder and the result.
    ResultHasMVars(&'static str, E),
    /// `realizeValue`'s: an imported constant, in an environment without the imports' realization context.
    NoRealizations,
    /// `throwError` with a text that names no term.
    Text(&'static str),
    /// `throwAbortCommand`, `reduceNative?`'s for a constant whose compilation failed (`hasCompileError`): the error is
    /// reported already.
    NoCode,
    /// `throwError` with the text that `Environment.evalConstCheck` ended with (`reduceNative?`).
    Evaluation(String),
    /// The one with which Lean's code goes on after a `panic!`, which is reported already.
    Panicked,
}

impl<E, N> Throw<E, N> {
    /// The same exception of other terms and names, which `term` and `name` make in `cx`; `None` where `term` has
    /// none for one of its terms.
    pub fn map<C: ?Sized, F, M>(
        self,
        cx: &mut C,
        mut term: impl FnMut(&mut C, E) -> Option<F>,
        name: impl FnOnce(&mut C, N) -> M,
    ) -> Option<Throw<F, M>> {
        let mut term = |e| term(cx, e);
        Some(match self {
            Throw::FunctionExpected(e) => Throw::FunctionExpected(term(e)?),
            Throw::IncorrectLevels(e) => Throw::IncorrectLevels(term(e)?),
            Throw::InvalidProjection(e, t) => Throw::InvalidProjection(term(e)?, term(t)?),
            Throw::TypeExpected(e) => Throw::TypeExpected(term(e)?),
            Throw::LooseBVar(e) => Throw::LooseBVar(term(e)?),
            Throw::UnknownConstant(c) => Throw::UnknownConstant(name(cx, c)),
            Throw::NoValue(c) => Throw::NoValue(name(cx, c)),
            Throw::UnknownFVar(x) => Throw::UnknownFVar(term(x)?),
            Throw::UnknownMVar(m) => Throw::UnknownMVar(term(m)?),
            Throw::UndeclaredMVar(m) => Throw::UndeclaredMVar(term(m)?),
            Throw::UndeclaredLevel(n) => Throw::UndeclaredLevel(name(cx, n)),
            Throw::InvalidMotive(op, e) => Throw::InvalidMotive(op, term(e)?),
            Throw::AppTypeMismatch(f, a) => Throw::AppTypeMismatch(term(f)?, term(a)?),
            Throw::LetTypeMismatch(v, t, have) => Throw::LetTypeMismatch(term(v)?, term(t)?, have),
            Throw::InvalidLet(v, vt, t) => Throw::InvalidLet(term(v)?, term(vt)?, term(t)?),
            Throw::ResultHasMVars(op, e) => Throw::ResultHasMVars(op, term(e)?),
            Throw::NoRealizations => Throw::NoRealizations,
            Throw::Text(text) => Throw::Text(text),
            Throw::NoCode => Throw::NoCode,
            Throw::Evaluation(text) => Throw::Evaluation(text),
            Throw::Panicked => Throw::Panicked,
        })
    }
}

/// An exception of `Meta`'s and where the engine throws it.
#[derive(Clone, Debug)]
pub struct Thrown {
    /// The exception, the metavariables' values in its terms: a depth that ends with it takes them back.
    pub what: Throw<ExprId, NameId>,
    /// The local context there, the message's: with every binder that the engine has open.
    pub lctx: Lctx,
    /// The transparency there: [`Throw::AppTypeMismatch`]'s message asks `Meta` for the two types.
    pub transparency: Transparency,
}

/// Why a question has no answer.
#[derive(Clone, Debug)]
pub enum Stop {
    /// `Meta` throws here. `try … catch _` catches it.
    Throws(Thrown),
    /// `Meta.throwIsDefEqStuck`: definitional equality is stuck on a metavariable under `isDefEqStuckEx` (type class
    /// resolution). `isDefEqApp`'s fallback and `trySynthInstance` catch it, and `try … catch _`.
    Stuck,
    /// An exception that code of Lean's threw which the engine ran (a closure): its host keeps it. A `runtime` one
    /// (`maxRecDepth`, `maxHeartbeats`) goes through `try … catch _`.
    Lean {
        /// Whether it's a runtime exception.
        runtime: bool,
    },
    /// The engine has no answer, and Lean throws nothing here: a limit of the engine's own, or a term that it doesn't
    /// take, with which. The caller answers the Lean way, or reports it as slean's error.
    Declined(Cow<'static, str>),
}

/// Result of a question.
pub type R<T> = Result<T, Box<Stop>>;

/// `Meta` throws `what` here.
pub fn throw<C: ArenaCtx, T>(chk: &mut Checker<'_, C>, what: Throw<ExprId, NameId>) -> R<T> {
    crate::trace(|| format!("THROW {what:?}"));
    let shown = |chk: &mut Checker<'_, C>, e| Some(crate::inst_shown(chk, e));
    Err(Box::new(Stop::Throws(Thrown {
        what: what
            .map(chk, shown, |_, n| n)
            .expect("every term with its values"),
        lctx: chk.ctx.mctx().current_lctx(),
        transparency: chk.ctx.config().transparency,
    })))
}

impl std::fmt::Display for Stop {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Stop::Throws(t) => write!(f, "{:?}", t.what),
            Stop::Stuck => f.write_str("isDefEqStuck"),
            Stop::Lean { runtime: false } => f.write_str("a Lean exception"),
            Stop::Lean { runtime: true } => f.write_str("a Lean runtime exception"),
            Stop::Declined(why) => f.write_str(why),
        }
    }
}
