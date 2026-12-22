//! What the engine prints (spec 023 FR36, FR79): the lines and nodes of Lean's trace classes, recorded where
//! Lean's code prints them, in its order and with its text, for the caller to add to Meta's trace state. With
//! none of the classes on, a place that prints costs one test ([`ArenaCtx::recorder`]).

use crate::synth::TC_FVAR;
use crate::{ArenaCtx, Checker, FxHashMap, Transparency};
use slean_kernel::R;
use slean_kernel::error::LocalDecl;
use slean_term::{ExprId, ExprView, FVarId, LevelId, NameId, Terms as _, TermsMut as _};
use std::borrow::Cow;

macro_rules! classes {
    ($($class:ident = $name:literal;)*) => {
        /// A trace class the engine prints lines of.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Class {
            $(#[doc = concat!("`", $name, "`")] $class,)*
        }
        impl Class {
            /// The classes' names, in the order of `Class as usize`.
            pub const NAMES: &[&str] = &[$($name),*];
        }
    };
}

classes! {
    IsDefEq = "Meta.isDefEq";
    OnFailure = "Meta.isDefEq.onFailure";
    Cache = "Meta.isDefEq.cache";
    Stuck = "Meta.isDefEq.stuck";
    StuckMVar = "Meta.isDefEq.stuckMVar";
    Transparency = "Meta.isDefEq.transparency";
    Hint = "Meta.isDefEq.hint";
    EtaStruct = "Meta.isDefEq.eta.struct";
    ReduceBinOp = "Meta.isDefEq.whnf.reduceBinOp";
    Delta = "Meta.isDefEq.delta";
    UnfoldLeft = "Meta.isDefEq.delta.unfoldLeft";
    UnfoldRight = "Meta.isDefEq.delta.unfoldRight";
    UnfoldLeftRight = "Meta.isDefEq.delta.unfoldLeftRight";
    FoApprox = "Meta.isDefEq.foApprox";
    ConstApprox = "Meta.isDefEq.constApprox";
    Assign = "Meta.isDefEq.assign";
    BeforeMkLambda = "Meta.isDefEq.assign.beforeMkLambda";
    TypeError = "Meta.isDefEq.assign.typeError";
    CheckTypes = "Meta.isDefEq.assign.checkTypes";
    OutOfScopeFVar = "Meta.isDefEq.assign.outOfScopeFVar";
    OccursCheck = "Meta.isDefEq.assign.occursCheck";
    ReadOnlyMVar = "Meta.isDefEq.assign.readOnlyMVarWithBiggerLCtx";
    Check = "Meta.check";
    LevelPostponed = "Meta.isLevelDefEq.postponed";
    Level = "Meta.isLevelDefEq";
    LevelStep = "Meta.isLevelDefEq.step";
    LevelStuck = "Meta.isLevelDefEq.stuck";
    Whnf = "Meta.whnf";
    Synth = "Meta.synthInstance";
    SynthInstances = "Meta.synthInstance.instances";
    SynthApply = "Meta.synthInstance.apply";
    SynthTryResolve = "Meta.synthInstance.tryResolve";
    SynthAnswer = "Meta.synthInstance.answer";
    SynthNewAnswer = "Meta.synthInstance.newAnswer";
    SynthUnusedArgs = "Meta.synthInstance.unusedArgs";
    SynthResume = "Meta.synthInstance.resume";
    SynthCache = "Meta.synthInstance.cache";
    SynthPending = "Meta.synthPending";
}

/// The classes that are on.
#[derive(Clone, Copy, Debug, Default)]
pub struct Classes(u64);

const _: () = assert!(Class::NAMES.len() <= 64);

impl Classes {
    /// The classes `on` answers `true` for, asked by their names' indices ([`Class::NAMES`]).
    pub fn of(mut on: impl FnMut(usize) -> bool) -> Classes {
        Classes((0..Class::NAMES.len()).fold(0, |s, i| s | (on(i) as u64) << i))
    }

    /// Whether `class` is on.
    pub fn has(self, class: Class) -> bool {
        self.0 >> class as usize & 1 != 0
    }

    /// Whether one is on.
    pub fn any(self) -> bool {
        self.0 != 0
    }
}

/// A piece of a message.
#[derive(Clone, Debug)]
pub enum Part {
    /// Text.
    Text(Cow<'static, str>),
    /// A term.
    Term(ExprId),
    /// `indentExpr e`: a term on lines of its own.
    Indented(ExprId),
    /// A list of terms.
    Terms(Vec<ExprId>),
    /// An array of terms, `#[..]`.
    Array(Vec<ExprId>),
    /// A universe level.
    Level(LevelId),
    /// A declaration.
    Name(NameId),
    /// `Format.line`
    Line,
    /// The transparency, printed under `trace.Meta.isDefEq.printTransparency`.
    Transparency(Transparency),
}

impl Part {
    /// Its terms.
    fn terms(&mut self) -> &mut [ExprId] {
        match self {
            Part::Term(e) | Part::Indented(e) => std::slice::from_mut(e),
            Part::Terms(es) | Part::Array(es) => es,
            Part::Text(_) | Part::Level(_) | Part::Name(_) | Part::Line | Part::Transparency(_) => {
                &mut []
            }
        }
    }
}

impl From<&'static str> for Part {
    fn from(s: &'static str) -> Self {
        Part::Text(s.into())
    }
}
impl From<String> for Part {
    fn from(s: String) -> Self {
        Part::Text(s.into())
    }
}
impl From<ExprId> for Part {
    fn from(e: ExprId) -> Self {
        Part::Term(e)
    }
}
impl From<&[ExprId]> for Part {
    fn from(es: &[ExprId]) -> Self {
        Part::Terms(es.to_vec())
    }
}
impl From<LevelId> for Part {
    fn from(l: LevelId) -> Self {
        Part::Level(l)
    }
}
impl From<NameId> for Part {
    fn from(n: NameId) -> Self {
        Part::Name(n)
    }
}
impl From<Transparency> for Part {
    fn from(t: Transparency) -> Self {
        Part::Transparency(t)
    }
}

/// A trace message.
pub type Message = Vec<Part>;

/// A message of its pieces, each anything [`Part`] is made from.
macro_rules! msg {
    ($($part:expr),* $(,)?) => { vec![$(crate::trace::Part::from($part)),*] };
}
pub(crate) use msg;

/// A message as it was when it was made: its terms' assigned metavariables instantiated.
#[derive(Clone, Debug)]
pub struct Line {
    /// Its pieces.
    pub parts: Message,
    /// The engine's variables it prints among, by their numbers ([`Recorder::locals`]): those of the
    /// binders open where it was made, and those it names.
    pub locals: Vec<u32>,
}

/// How a node's body ended: ✅️, ❌️ or 💥️ (`ExceptToTraceResult`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// It succeeded.
    Ok,
    /// It answered `false` or `none`.
    Fail,
    /// It threw.
    Threw,
}

/// What a node's body answers.
pub trait Answer {
    /// Whether the node succeeded (`ExceptToTraceResult`): `false` for `false` and `none`.
    fn holds(&self) -> bool {
        true
    }
}
impl Answer for bool {
    fn holds(&self) -> bool {
        *self
    }
}
impl<T> Answer for Option<T> {
    fn holds(&self) -> bool {
        self.is_some()
    }
}
impl Answer for () {}

impl Outcome {
    fn of<T: Answer>(r: &R<T>) -> Outcome {
        match r {
            Ok(v) if v.holds() => Outcome::Ok,
            Ok(_) => Outcome::Fail,
            Err(_) => Outcome::Threw,
        }
    }
}

/// What was printed.
#[derive(Clone, Debug)]
pub enum Event {
    /// `trace[class] line`.
    Line(Class, Line),
    /// The start of a node: ``withTraceNodeBefore class (fun _ => return line)``, or
    /// ``withTraceNode class``, whose message its end brings.
    Open(Class, Option<Line>),
    /// The end of the innermost open node.
    Close(Outcome, Option<Line>),
    /// `Meta.check e transparency`'s ``withTraceNode `Meta.check``, open until its [`Event::Close`].
    Check(ExprId, Transparency),
}

/// What a question prints ([`ArenaCtx::recorder`]).
#[derive(Clone, Debug, Default)]
pub struct Recorder {
    on: Classes,
    /// The lines and nodes, in order.
    pub events: Vec<Event>,
    /// The engine's variables the lines print among, as they were declared then.
    pub locals: FxHashMap<u32, LocalDecl>,
}

impl Recorder {
    /// A recorder of the classes `on`.
    pub fn new(on: Classes) -> Recorder {
        Recorder {
            on,
            ..Default::default()
        }
    }

    /// Whether `class` is on.
    pub fn on(&self, class: Class) -> bool {
        self.on.has(class)
    }
}

/// Whether `class` is on.
pub(crate) fn on<C: ArenaCtx>(chk: &mut Checker<'_, C>, class: Class) -> bool {
    C::recorder(chk).is_some_and(|r| r.on(class))
}

fn push<C: ArenaCtx>(chk: &mut Checker<'_, C>, ev: Event) {
    if let Some(r) = C::recorder(chk) {
        r.events.push(ev);
    }
}

/// `parts` as they print now.
pub(crate) fn line<C: ArenaCtx>(chk: &mut Checker<'_, C>, mut parts: Message) -> Line {
    let mut todo = Vec::new();
    for e in parts.iter_mut().flat_map(Part::terms) {
        *e = crate::inst(chk, *e);
        todo.push(*e);
    }
    let engines = |i: u32| i & crate::ctx::FOREIGN_FVAR == 0 && i & TC_FVAR == 0;
    let mut locals: Vec<u32> = chk.ctx.mctx().open_locals().to_vec();
    locals.retain(|&i| engines(i));
    for &i in &locals {
        todo.push(chk.st.mk_fvar(FVarId(i)));
    }
    // The variables the terms name, and those their declarations name.
    let mut seen = rustc_hash::FxHashSet::default();
    while let Some(x) = todo.pop() {
        if !chk.st.expr(x).has_fvar() || !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            ExprView::FVar(FVarId(i)) if engines(i) => {
                let known = C::recorder(chk).and_then(|r| r.locals.get(&i).copied());
                let d = match known {
                    Some(d) => d,
                    None => {
                        let Some(mut d) = chk.local_decl(x) else {
                            continue;
                        };
                        d.ty = crate::inst(chk, d.ty);
                        d.value = d.value.map(|v| crate::inst(chk, v));
                        if let Some(r) = C::recorder(chk) {
                            r.locals.insert(i, d);
                        }
                        d
                    }
                };
                todo.push(d.ty);
                todo.extend(d.value);
                locals.push(i);
            }
            ExprView::App(f, a) => todo.extend([f, a]),
            ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _) => todo.extend([d, b]),
            ExprView::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            ExprView::MData(_, b) | ExprView::Proj(_, _, b) => todo.push(b),
            _ => {}
        }
    }
    // In the order the engine opened them.
    locals.sort_unstable();
    locals.dedup();
    Line { parts, locals }
}

/// `trace[class] msg`.
pub(crate) fn message<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    class: Class,
    msg: impl FnOnce() -> Message,
) {
    if on(chk, class) {
        let line = line(chk, msg());
        push(chk, Event::Line(class, line));
    }
}

/// ``withTraceNodeBefore class (fun _ => return msg) k``.
pub(crate) fn node<C: ArenaCtx, T: Answer>(
    chk: &mut Checker<'_, C>,
    class: Class,
    msg: impl FnOnce(&mut Checker<'_, C>) -> Message,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    if !on(chk, class) {
        return k(chk);
    }
    let msg = msg(chk);
    let msg = line(chk, msg);
    push(chk, Event::Open(class, Some(msg)));
    let r = k(chk);
    push(chk, Event::Close(Outcome::of(&r), None));
    r
}

/// ``withTraceNode class (fun r => return msg r) k``: the message is made after `k`.
pub(crate) fn node_after<C: ArenaCtx, T: Answer>(
    chk: &mut Checker<'_, C>,
    class: Class,
    msg: impl FnOnce(&R<T>) -> Message,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<T>,
) -> R<T> {
    if !on(chk, class) {
        return k(chk);
    }
    open(chk, class);
    let r = k(chk);
    let msg = line(chk, msg(&r));
    close(chk, &r, msg);
    r
}

/// The start of a ``withTraceNode class`` whose end [`close`] records.
pub(crate) fn open<C: ArenaCtx>(chk: &mut Checker<'_, C>, class: Class) {
    push(chk, Event::Open(class, None));
}

/// The end of the innermost node, whose body answered `r`, with its message.
pub(crate) fn close<C: ArenaCtx, T: Answer>(chk: &mut Checker<'_, C>, r: &R<T>, msg: Line) {
    push(chk, Event::Close(Outcome::of(r), Some(msg)));
}

/// `trace[Meta.whnf] e`, a step of `whnfCore` ([`crate::ctx::ReduceCtx::trace_whnf_step`]).
pub fn whnf_step<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) {
    message(chk, Class::Whnf, || msg![e]);
}

/// ``withTraceNode `Meta.whnf (fun _ => return m!"Non-easy whnf: {e}")``, where `whnf` begins
/// (`None`) and where it ends: its term, and whether it answered
/// ([`crate::ctx::ReduceCtx::trace_whnf_node`]).
pub fn whnf_node<C: ArenaCtx>(chk: &mut Checker<'_, C>, end: Option<(ExprId, bool)>) {
    match end {
        None => open(chk, Class::Whnf),
        Some((e, answered)) => {
            let outcome = if answered {
                Outcome::Ok
            } else {
                Outcome::Threw
            };
            let msg = line(chk, msg!["Non-easy whnf: ", e]);
            push(chk, Event::Close(outcome, Some(msg)));
        }
    }
}

/// `Meta.check e transparency`'s node around `k`.
pub(crate) fn check_node<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    transparency: Transparency,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<bool>,
) -> R<bool> {
    if !on(chk, Class::Check) {
        return k(chk);
    }
    push(chk, Event::Check(e, transparency));
    let r = k(chk);
    push(chk, Event::Close(Outcome::of(&r), None));
    r
}
