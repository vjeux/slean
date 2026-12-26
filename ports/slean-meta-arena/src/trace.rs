//! What the engine traces (spec 023 FR36, FR79): the lines and the nodes of Lean's `trace[…]` and `withTraceNode…` that a
//! question comes by, each where Lean's code has it, with its text in pieces over the engine's terms. The host makes Lean's
//! messages of them. Where the question's options ask for none, each place costs one test ([`ArenaCtx::traces`]).

use crate::error::Known;
use crate::simp::OriginRef;
use crate::{ArenaCtx, Checker, R, Stop, Transparency};
use slean_base::name;
use slean_base::names::NameLit;
use slean_term::{ExprId, LevelId, NameId, Natural};

macro_rules! classes {
    ($($class:ident $name:literal,)*) => {
        /// The trace classes of what the engine traces.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Class {
            $(#[doc = concat!("`", $name, "`")] $class,)*
        }

        impl Class {
            /// All of them.
            pub const ALL: &[Class] = &[$(Class::$class,)*];

            /// Its name.
            pub const fn name(self) -> NameLit {
                match self {
                    $(Class::$class => name!($name),)*
                }
            }

            /// Its place in a set of them.
            const fn bit(self) -> u64 {
                1 << self as u64
            }
        }

        const _: () = assert!(Class::ALL.len() <= u64::BITS as usize);
    };
}

classes! {
    IsDefEq "Meta.isDefEq",
    Cache "Meta.isDefEq.cache",
    EtaStruct "Meta.isDefEq.eta.struct",
    OnFailure "Meta.isDefEq.onFailure",
    Hint "Meta.isDefEq.hint",
    Stuck "Meta.isDefEq.stuck",
    StuckMVar "Meta.isDefEq.stuckMVar",
    Transparency "Meta.isDefEq.transparency",
    ReduceBinOp "Meta.isDefEq.whnf.reduceBinOp",
    Delta "Meta.isDefEq.delta",
    UnfoldLeft "Meta.isDefEq.delta.unfoldLeft",
    UnfoldRight "Meta.isDefEq.delta.unfoldRight",
    UnfoldLeftRight "Meta.isDefEq.delta.unfoldLeftRight",
    FoApprox "Meta.isDefEq.foApprox",
    ConstApprox "Meta.isDefEq.constApprox",
    Assign "Meta.isDefEq.assign",
    CheckTypes "Meta.isDefEq.assign.checkTypes",
    BeforeMkLambda "Meta.isDefEq.assign.beforeMkLambda",
    TypeError "Meta.isDefEq.assign.typeError",
    OccursCheck "Meta.isDefEq.assign.occursCheck",
    OutOfScopeFVar "Meta.isDefEq.assign.outOfScopeFVar",
    ReadOnlyMVar "Meta.isDefEq.assign.readOnlyMVarWithBiggerLCtx",
    Diagnostics "diagnostics",
    Check "Meta.check",
    IsLevelDefEq "Meta.isLevelDefEq",
    LevelStep "Meta.isLevelDefEq.step",
    LevelStuck "Meta.isLevelDefEq.stuck",
    Postponed "Meta.isLevelDefEq.postponed",
    Synth "Meta.synthInstance",
    Instances "Meta.synthInstance.instances",
    Apply "Meta.synthInstance.apply",
    TryResolve "Meta.synthInstance.tryResolve",
    Answer "Meta.synthInstance.answer",
    NewAnswer "Meta.synthInstance.newAnswer",
    UnusedArgs "Meta.synthInstance.unusedArgs",
    Resume "Meta.synthInstance.resume",
    SynthCache "Meta.synthInstance.cache",
    SynthPending "Meta.synthPending",
    AppBuilder "Meta.appBuilder",
    AppBuilderResult "Meta.appBuilder.result",
    AppBuilderError "Meta.appBuilder.error",
    Subst "Meta.Tactic.subst",
    SimpRewrite "Meta.Tactic.simp.rewrite",
    SimpUnify "Meta.Tactic.simp.unify",
    SimpDischarge "Meta.Tactic.simp.discharge",
    SimpCongr "Meta.Tactic.simp.congr",
    SimpBackwardDefEq "Meta.Tactic.simp.backwardDefEq",
    SimpHeads "Meta.Tactic.simp.heads",
    SimpGround "Meta.Tactic.simp.ground",
    SimpDebug "Debug.Meta.Tactic.simp",
    SimpDebugCongr "Debug.Meta.Tactic.simp.congr",
    CongrThm "congr.thm",
    Omega "omega",
}

/// What a question's options ask for.
#[derive(Clone, Copy, Debug, Default)]
pub struct Asked {
    classes: u64,
    /// The metavariables are shown as they are (`pp.instantiateMVars` is off), but where Lean's code puts their values in.
    pub as_they_are: bool,
}

impl Asked {
    /// These classes.
    pub fn of(classes: impl IntoIterator<Item = Class>, as_they_are: bool) -> Asked {
        let classes = classes.into_iter().fold(0, |all, class| all | class.bit());
        Asked {
            classes,
            as_they_are,
        }
    }

    /// Whether they ask for anything.
    pub fn any(self) -> bool {
        self.classes != 0
    }

    /// Whether they ask for `class`.
    pub fn has(self, class: Class) -> bool {
        self.classes & class.bit() != 0
    }
}

/// A variable that the engine opened, as a message's local context has it: its number, its name and its type.
pub type Var = (u32, NameId, ExprId);

/// A piece of what a line or a node says.
#[derive(Clone, Debug)]
pub enum Piece {
    /// The text between two others, or nothing where it's empty.
    Text(&'static str),
    /// A string that's put in: a piece also where it's empty.
    Interpolated(&'static str),
    /// One that a program gave.
    Given(String),
    /// The same, put in: it may have several lines (`stringToMessageData`).
    Lines(String),
    /// A list of triples `(a, b, c)`.
    Triples(Vec<(usize, usize, bool)>),
    /// `Format.line`
    Line,
    /// A term.
    Term(ExprId),
    /// A term, or that there's none.
    Found(Option<ExprId>),
    /// A list of terms, `None` one that isn't there.
    List(Vec<Option<ExprId>>),
    /// An array of terms, `#[…]`.
    Array(Vec<ExprId>),
    /// A term on a line of its own (`indentExpr`).
    Indented(ExprId),
    /// A universe level.
    Level(LevelId),
    /// A name.
    Name(NameId),
    /// A constant's (`MessageData.ofConstName`).
    ConstName(NameId),
    /// A constant (`MessageData.ofConst`).
    Const(ExprId),
    /// A variable's own name, `_uniq.…`.
    Id(ExprId),
    /// Several variables' own names.
    Ids(Vec<ExprId>),
    /// A number.
    Number(Natural),
    /// `[default] `, where `trace.Meta.isDefEq.printTransparency` is on.
    Transparency(Transparency),
    /// A goal of this type, with these variables in its local context.
    Goal(Vec<Var>, ExprId),
    /// What a theorem of `simp`'s is, by the host's number of its origin (`ppOrigin`).
    Origin(OriginRef),
    /// A theorem's priority.
    Priority(crate::Priority),
    /// `repr e.toHeadIndex`
    Head(ExprId),
    /// What an exception says ([`thrown`]).
    Thrown(Exception),
    /// The same, on lines of its own (`indentD`).
    ThrownIndented(Exception),
    /// A message of its own, made of these.
    Several(Vec<Piece>),
    /// These, with the metavariables in them as they are (`pp.instantiateMVars` off).
    AsTheyAre(Vec<Piece>),
}

impl Piece {
    /// The list `[x, …]`.
    pub fn list(xs: &[ExprId]) -> Piece {
        Piece::List(xs.iter().copied().map(Some).collect())
    }

    /// `t =?= s`
    pub fn pair(t: ExprId, s: ExprId) -> [Piece; 3] {
        [Piece::Term(t), Piece::Text(" =?= "), Piece::Term(s)]
    }

    /// The terms that it shows, but for an exception's, which has what was known where it was thrown.
    fn terms(&self, terms: &mut Vec<ExprId>) {
        match self {
            Piece::Term(e) | Piece::Indented(e) | Piece::Found(Some(e)) => terms.push(*e),
            Piece::Goal(vars, e) => {
                terms.extend(vars.iter().map(|x| x.2));
                terms.push(*e);
            }
            Piece::List(es) => terms.extend(es.iter().flatten()),
            Piece::Array(es) => terms.extend(es),
            Piece::Several(says) => says.iter().for_each(|piece| piece.terms(terms)),
            _ => {}
        }
    }
}

/// What a line or a node says.
#[derive(Clone, Debug, Default)]
pub struct Says {
    /// Its text.
    pub text: Vec<Piece>,
    /// What metavariables in the types of what it shows stand for by then: how a term is printed goes by its parts' types.
    pub known: Known,
}

/// How a node ends, which its mark shows (`TraceResult`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// ✅️
    Success,
    /// ❌️
    Failure,
    /// With this term: a failure, if there's a `sorry` in it that the elaborator put there.
    Made(ExprId),
    /// 💥️, by an exception.
    Error,
}

/// What a node's computation answers, and how the node ends with it (`ExceptToTraceResult`).
pub trait Answered {
    /// How it does.
    fn outcome(&self) -> Outcome;
}

impl Answered for bool {
    fn outcome(&self) -> Outcome {
        match self {
            true => Outcome::Success,
            false => Outcome::Failure,
        }
    }
}

impl<T> Answered for Option<T> {
    fn outcome(&self) -> Outcome {
        self.is_some().outcome()
    }
}

impl Answered for ExprId {
    fn outcome(&self) -> Outcome {
        Outcome::Made(*self)
    }
}

/// (Lean's instance for every other type.)
macro_rules! success {
    ($($t:ty),*) => {$(
        impl Answered for $t {
            fn outcome(&self) -> Outcome {
                Outcome::Success
            }
        }
    )*};
}

success! { (), crate::simp::Res }

/// An exception that's shown, by its host's number.
#[derive(Clone, Copy, Debug)]
pub struct Exception(pub u32);

/// What the exception `stop` says, which has just been thrown: its host keeps it as it is now, however the question goes on.
pub fn thrown<C: ArenaCtx>(chk: &mut Checker<'_, C>, stop: &Stop) -> Piece {
    Piece::Thrown(C::keep_exception(chk, stop))
}

/// What was traced.
#[derive(Clone, Debug)]
pub enum Event {
    /// `trace[class] "…"`
    Line(Class, Says),
    /// `withTraceNodeBefore class "…"`: what comes until its [`Event::End`] is in it.
    NodeBefore(Class, Says),
    /// `withTraceNode class`: a node whose end says what it says.
    Node(Class),
    /// The end of the innermost node, and what a [`Event::Node`] says.
    End(Outcome, Says),
    /// A `withTraceNodeBefore` that an exception ended before it had made what the node says. It takes the lines away that the
    /// enclosing node has by then (`getResetTraces`), and only a node that is made gives them back.
    Lost,
    /// The local context of what comes until the matching [`Event::ContextEnd`]: the question's, and these variables that the
    /// engine opened, all of them.
    Context(Vec<Var>),
    /// The end of the innermost [`Event::Context`].
    ContextEnd,
}

/// `trace[class] "…"`, where that's asked for.
pub fn line<C: ArenaCtx, const N: usize>(
    chk: &mut Checker<'_, C>,
    class: Class,
    says: impl FnOnce() -> [Piece; N],
) {
    if C::traces(chk, class) {
        let says = said(chk, says().into());
        C::trace_push(chk, Event::Line(class, says));
    }
}

/// `withTraceNodeBefore class "…" k`
pub fn node<C: ArenaCtx, T: Answered, const N: usize>(
    chk: &mut Checker<'_, C>,
    class: Class,
    says: impl FnOnce() -> [Piece; N],
    k: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    if !C::traces(chk, class) {
        return k(chk);
    }
    let says = said(chk, says().into());
    C::trace_push(chk, Event::NodeBefore(class, says));
    let r = k(chk);
    C::trace_push(chk, Event::End(outcome(&r), Says::default()));
    r
}

/// `withTraceNode class says k`: what the node says is made once `k` is done, of its answer. An exception there, a limit's too
/// (`MonadAlwaysExcept`), is all that the node says then, and ends nothing.
pub fn node_after<C: ArenaCtx, T: Answered, const N: usize>(
    chk: &mut Checker<'_, C>,
    class: Class,
    says: impl FnOnce(&mut Checker<'_, C>, &R<T>) -> R<[Piece; N]>,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    if !C::traces(chk, class) {
        return k(chk);
    }
    C::trace_push(chk, Event::Node(class));
    let r = k(chk);
    let says = match C::always_catch(chk, |chk| says(chk, &r)) {
        Ok(Some(says)) => says.into(),
        Ok(None) => {
            const NONE: &str = "<exception thrown while producing trace node message>";
            vec![Piece::Text(NONE)]
        }
        // (The engine has no answer.)
        Err(stop) => {
            C::trace_push(chk, Event::End(Outcome::Error, Says::default()));
            return Err(stop);
        }
    };
    let says = said(chk, says);
    C::trace_push(chk, Event::End(outcome(&r), says));
    r
}

/// How a node ends whose computation answers `r`.
fn outcome<T: Answered>(r: &R<T>) -> Outcome {
    r.as_ref().map_or(Outcome::Error, Answered::outcome)
}

/// The text `says`, as a message says it now.
fn said<C: ArenaCtx>(chk: &mut Checker<'_, C>, says: Vec<Piece>) -> Says {
    let text = shown(chk, says);
    let mut terms = Vec::new();
    text.iter().for_each(|piece| piece.terms(&mut terms));
    let known = Known::of(chk, &terms);
    Says { text, known }
}

/// `says`, its terms as a message shows them now: with the metavariables' values, but where the options want them without.
fn shown<C: ArenaCtx>(chk: &mut Checker<'_, C>, mut says: Vec<Piece>) -> Vec<Piece> {
    if C::asked(chk).as_they_are {
        return says;
    }
    for piece in &mut says {
        match piece {
            Piece::Term(e) | Piece::Indented(e) | Piece::Found(Some(e)) | Piece::Goal(_, e) => {
                *e = crate::inst_shown(chk, *e);
            }
            Piece::Several(says) => *says = shown(chk, std::mem::take(says)),
            Piece::List(es) => {
                for e in es.iter_mut().flatten() {
                    *e = crate::inst_shown(chk, *e);
                }
            }
            Piece::Array(es) => {
                for e in es {
                    *e = crate::inst_shown(chk, *e);
                }
            }
            Piece::Text(_)
            | Piece::Interpolated(_)
            | Piece::Given(_)
            | Piece::Lines(_)
            | Piece::Triples(_)
            | Piece::Line
            | Piece::Found(None)
            | Piece::Level(_)
            | Piece::Name(_)
            | Piece::ConstName(_)
            | Piece::Const(_)
            | Piece::Origin(_)
            | Piece::Priority(_)
            | Piece::Head(_)
            | Piece::Id(_)
            | Piece::Ids(_)
            | Piece::Number(_)
            | Piece::Transparency(_)
            | Piece::Thrown(_)
            | Piece::ThrownIndented(_)
            | Piece::AsTheyAre(_) => {}
        }
    }
    says
}
