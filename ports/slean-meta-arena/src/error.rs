//! How a question ends without an answer (spec 027 FR41).

use crate::{ArenaCtx, Checker, DelayedAssign, FxHashSet, Lctx, Transparency};
use slean_kernel::walk::Walk;
use slean_term::{
    ExprId, ExprView, FVarId, LevelId, LevelView, NameId, Natural, Terms as _, TermsMut as _,
};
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
    /// `throwAppBuilderException op`: what's wrong with which term, and maybe a second text with a second term.
    AppBuilder(&'static str, (&'static str, E), Option<(&'static str, E)>),
    /// `mkAppM`'s or `mkAppOptM`'s, whose name it is: too many arguments. The function applied to all that were given,
    /// and how many these are.
    TooManyArgs(&'static str, E, usize),
    /// `throwFailedToSynthesize ty`.
    NoInstance(E),
    /// `getInstances`' "type class instance expected": what is no class.
    NotAClass(E),
    /// `decLevel`'s "invalid universe level, … is not greater than 0": the level, as its sort.
    LevelNotPositive(E),
    /// `throwAppTypeMismatch f a`: the function and the argument.
    AppTypeMismatch(E, E),
    /// `throwLetTypeMismatchMessage`: the value, the type it hasn't got, and whether the binding is
    /// a `have`.
    LetTypeMismatch(E, E, bool),
    /// `letToHave`'s "invalid let declaration": the value, its type and the declared one.
    InvalidLet(E, E, E),
    /// `mkNoConfusion`'s: the constant of this name is missing, or `noConfusion_of_Nat` where that would do too.
    MissingNoConfusion(N, bool),
    /// `mkNoConfusion`'s: the sides of an equation aren't both constructors' applications.
    NoConstructors(E, E),
    /// `mkNoConfusion`'s "unexpected equality": what it is, and the type of what it's an argument of.
    UnexpectedEquality(E, E),
    /// `realizeValue`'s: an imported constant, in an environment without the imports' realization context.
    NoRealizations,
    /// `mkHCongrWithArity f n`'s: the function, the number as a literal, and how many arguments `f`'s type has instead.
    HCongrArity(E, E, usize),
    /// `throwError` with a text that names no term.
    Text(&'static str),
    /// `throwAbortCommand`, `reduceNative?`'s for a constant whose compilation failed (`hasCompileError`): the error is
    /// reported already.
    NoCode,
    /// `throwError` with the text that `Environment.evalConstCheck` ended with (`reduceNative?`).
    Evaluation(String),
    /// The same with a term after it.
    With(&'static str, E),
    /// `omega` could not prove the goal: the list of its atoms, and what is left of its problem.
    OmegaFailed(E, crate::omega::Constraints),
    /// What `MetaM` goes on with after a `panic!`, whose report is written already ([`panics`]).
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
            Throw::AppBuilder(op, (wrong, e), more) => {
                let e = term(e)?;
                let more = match more {
                    Some((text, e)) => Some((text, term(e)?)),
                    None => None,
                };
                Throw::AppBuilder(op, (wrong, e), more)
            }
            Throw::TooManyArgs(op, app, n) => Throw::TooManyArgs(op, term(app)?, n),
            Throw::NoInstance(ty) => Throw::NoInstance(term(ty)?),
            Throw::NotAClass(ty) => Throw::NotAClass(term(ty)?),
            Throw::LevelNotPositive(sort) => Throw::LevelNotPositive(term(sort)?),
            Throw::AppTypeMismatch(f, a) => Throw::AppTypeMismatch(term(f)?, term(a)?),
            Throw::LetTypeMismatch(v, t, have) => Throw::LetTypeMismatch(term(v)?, term(t)?, have),
            Throw::InvalidLet(v, vt, t) => Throw::InvalidLet(term(v)?, term(vt)?, term(t)?),
            Throw::MissingNoConfusion(c, two) => Throw::MissingNoConfusion(name(cx, c), two),
            Throw::NoConstructors(a, b) => Throw::NoConstructors(term(a)?, term(b)?),
            Throw::UnexpectedEquality(eq, ty) => Throw::UnexpectedEquality(term(eq)?, term(ty)?),
            Throw::NoRealizations => Throw::NoRealizations,
            Throw::NoCode => Throw::NoCode,
            Throw::Evaluation(text) => Throw::Evaluation(text),
            Throw::Panicked => Throw::Panicked,
            Throw::HCongrArity(f, n, k) => Throw::HCongrArity(term(f)?, term(n)?, k),
            Throw::Text(text) => Throw::Text(text),
            Throw::With(text, e) => Throw::With(text, term(e)?),
            Throw::OmegaFailed(atoms, left) => Throw::OmegaFailed(term(atoms)?, left),
        })
    }
}

/// An exception of `Meta`'s and where the engine throws it.
#[derive(Clone, Debug)]
pub struct Thrown {
    /// The exception, its terms as they stand: its message asks `Meta` about them (their types, whether two are equal).
    pub what: Throw<ExprId, NameId>,
    /// What is known there of the metavariables in it: a depth that ends with the exception takes that back.
    pub known: Known,
    /// The local context there, the message's: with every binder that the engine has open.
    pub lctx: Lctx,
    /// The transparency there: [`Throw::AppTypeMismatch`]'s message asks `Meta` for the two types.
    pub transparency: Transparency,
    /// The depth there, of metavariables and of the levels' that may be assigned: that message asks whether the types
    /// are equal, too.
    pub depth: (Natural, Natural),
}

/// What metavariables stand for at some place.
#[derive(Clone, Debug, Default)]
pub struct Known {
    /// The metavariables that have a value, and it, as it stands.
    pub exprs: Vec<(ExprId, ExprId)>,
    /// Those with a delayed assignment.
    pub delayed: Vec<(ExprId, DelayedAssign)>,
    /// The universe metavariables that have a value, and it.
    pub levels: Vec<(LevelId, LevelId)>,
}

impl Known {
    /// Of the metavariables in `terms`, in what is declared of them and of the variables there, and in all that they stand for.
    pub(crate) fn of<C: ArenaCtx>(chk: &mut Checker<'_, C>, terms: &[ExprId]) -> Known {
        let mut known = Known::default();
        if chk.ctx.mctx().nothing_assigned() {
            return known;
        }
        // (No answer reads what's read here.)
        let reads = chk.mvar_reads;
        let (mut walk, mut levels): (Walk, _) = (Walk::over(terms), Vec::new());
        while let Some(e) = walk.next(&chk.st, |_, n| n.has_mvar() || n.has_fvar()) {
            match chk.st.expr_view(e) {
                ExprView::FVar(_) => {
                    if let Some(d) = chk.local_decl(e) {
                        walk.also(d.ty);
                        d.value.into_iter().for_each(|v| walk.also(v));
                    }
                }
                ExprView::MVar(_) => {
                    crate::ensure_mvar(chk, e);
                    let m = chk.ctx.mctx();
                    if let Some(d) = m.decl(e) {
                        walk.also(d.ty);
                    }
                    if let Some(v) = m.value(e) {
                        walk.also(v);
                        known.exprs.push((e, v));
                    }
                    if let Some(d) = m.delayed(e) {
                        walk.also(d.pending);
                        known.delayed.push((e, d.clone()));
                    }
                }
                ExprView::Sort(l) => levels.push(l),
                ExprView::Const(_, ls) => levels.extend_from_slice(chk.st.levels(ls)),
                _ => {}
            }
        }
        let mut seen = FxHashSet::default();
        while let Some(l) = levels.pop() {
            if !chk.st.level(l).has_mvar() || !seen.insert(l) {
                continue;
            }
            match chk.st.level_view(l) {
                LevelView::Succ(a) => levels.push(a),
                LevelView::Max(a, b) | LevelView::IMax(a, b) => levels.extend([a, b]),
                LevelView::MVar(_) => {
                    crate::ensure_level_mvar(chk, l);
                    if let Some(v) = chk.ctx.mctx().level_value(l) {
                        levels.push(v);
                        known.levels.push((l, v));
                    }
                }
                LevelView::Zero | LevelView::Param(_) => {}
            }
        }
        chk.mvar_reads = reads;
        known
    }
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

/// A `panic!` of Lean's code: its report, and the end of a question with the exception that `MetaM` goes on with.
pub fn panics<C: ArenaCtx, T>(chk: &mut Checker<'_, C>, report: &'static str) -> R<T> {
    C::report_panic(report);
    throw(chk, Throw::Panicked)
}

/// `Meta` throws `what` here.
pub fn throw<C: ArenaCtx, T>(chk: &mut Checker<'_, C>, what: Throw<ExprId, NameId>) -> R<T> {
    crate::trace(|| format!("THROW {what:?}"));
    let mctx = chk.ctx.mctx();
    let depth = (mctx.depth.clone(), mctx.level_assign_depth.clone());
    let lctx = mctx.current_lctx();
    // Its terms, and what is declared of the binders that the engine has open.
    let mut terms = Vec::new();
    let mut note = |_: &mut (), e| {
        terms.push(e);
        Some(e)
    };
    let what = what.map(&mut (), &mut note, |_, n| n);
    let what = what.expect("the same terms");
    for k in lctx.split_own().1 {
        let x = chk.st.mk_fvar(FVarId(k & !crate::LOCAL_FVAR));
        if let Some(d) = chk.local_decl(x) {
            terms.push(d.ty);
            terms.extend(d.value);
        }
    }
    Err(Box::new(Stop::Throws(Thrown {
        what,
        known: Known::of(chk, &terms),
        lctx,
        transparency: chk.ctx.config().transparency,
        depth,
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
