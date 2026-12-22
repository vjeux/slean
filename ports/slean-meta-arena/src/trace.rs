//! What the engine prints (spec 023 FR36, FR79, spec 027 FR27): the lines and nodes of Lean's trace classes,
//! recorded where Lean's code prints them, in its order and with its text, for the caller to add to Meta's
//! trace state. With none of the classes on, a place that prints costs one test ([`ArenaCtx::recorder`]).

use crate::simp::OriginRef;
use crate::synth::TC_FVAR;
use crate::{ArenaCtx, Checker, FxHashMap, Transparency};
use slean_kernel::R;
use slean_kernel::error::LocalDecl;
use slean_term::{ExprId, ExprView, FVarId, LevelId, NameId, Terms as _};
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
    SimpRewrite = "Meta.Tactic.simp.rewrite";
    SimpUnify = "Meta.Tactic.simp.unify";
    SimpDischarge = "Meta.Tactic.simp.discharge";
    SimpCongr = "Meta.Tactic.simp.congr";
    SimpBackwardDefEq = "Meta.Tactic.simp.backwardDefEq";
    SimpHeads = "Meta.Tactic.simp.heads";
    SimpGround = "Meta.Tactic.simp.ground";
    SimpDebug = "Debug.Meta.Tactic.simp";
    SimpDebugCongr = "Debug.Meta.Tactic.simp.congr";
    CongrThm = "congr.thm";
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

/// `checkEmoji`
pub(crate) const CHECK: &str = "✅️";
/// `crossEmoji`
pub(crate) const CROSS: &str = "❌️";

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
    /// `.ofConst e`: a constant, by its name.
    Const(ExprId),
    /// `repr e.toHeadIndex`
    HeadIndex(ExprId),
    /// `ppOrigin` of a simp theorem's origin, which is no hypothesis of the engine's.
    Origin(OriginRef),
    /// `ppOrigin (.decl n)`
    Decl(NameId),
    /// A message of the host's, by its number there.
    Host(u32),
}

impl Part {
    /// Its terms.
    fn terms(&mut self) -> &mut [ExprId] {
        match self {
            Part::Term(e) | Part::Indented(e) | Part::Const(e) | Part::HeadIndex(e) => {
                std::slice::from_mut(e)
            }
            Part::Terms(es) | Part::Array(es) => es,
            Part::Text(_)
            | Part::Level(_)
            | Part::Name(_)
            | Part::Line
            | Part::Transparency(_)
            | Part::Origin(_)
            | Part::Decl(_)
            | Part::Host(_) => &mut [],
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
impl From<bool> for Part {
    fn from(b: bool) -> Self {
        Part::Text(if b { "true" } else { "false" }.into())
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
    /// The names it prints among.
    pub scope: Scope,
}

/// What a line's context has of the engine's own: the variables of the binders open where it was made, the
/// variables and metavariables it names, and the last metavariable of the same user name as one of those (which
/// takes the name from it, `ppMVar`). Each in the order it was made.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Scope {
    /// The variables, by their numbers.
    pub locals: Vec<u32>,
    /// The metavariables.
    pub mvars: Vec<ExprId>,
}

/// The variables and metavariables of [`Scope`]s, as they were declared.
#[derive(Clone, Debug, Default)]
pub struct Decls {
    /// The variables, by their numbers.
    pub locals: FxHashMap<u32, LocalDecl>,
    /// The metavariables.
    pub mvars: FxHashMap<ExprId, MVar>,
}

/// A metavariable of the engine's.
#[derive(Clone, Copy, Debug)]
pub struct MVar {
    /// Its type.
    pub ty: ExprId,
    /// Its user name: a telescope's binder.
    pub user_name: NameId,
    /// `MetavarDecl.index`, the number it prints with.
    pub index: u64,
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
    /// `Meta.check e transparency` of the line's term, which failed: why, the host's own check says.
    Check(Line, Transparency),
    /// What code of Lean's the host ran printed, by its number there.
    Host(u32),
}

/// What a question prints ([`ArenaCtx::recorder`]).
#[derive(Clone, Debug, Default)]
pub struct Recorder {
    on: Classes,
    /// The lines and nodes, in order.
    pub events: Vec<Event>,
    /// What their contexts declare.
    pub decls: Decls,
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

/// Adds `ev`, if a class is on.
pub fn push<C: ArenaCtx>(chk: &mut Checker<'_, C>, ev: Event) {
    if let Some(r) = C::recorder(chk) {
        r.events.push(ev);
    }
}

/// `parts` as they print now.
pub(crate) fn line<C: ArenaCtx>(chk: &mut Checker<'_, C>, mut parts: Message) -> Line {
    let mut terms = Vec::new();
    for e in parts.iter_mut().flat_map(Part::terms) {
        *e = crate::inst(chk, *e);
        terms.push(*e);
    }
    let decls = C::recorder(chk).map(|r| std::mem::take(&mut r.decls));
    let mut decls = decls.unwrap_or_default();
    let scope = scope_of(chk, terms, &mut decls);
    if let Some(r) = C::recorder(chk) {
        r.decls = decls;
    }
    Line { parts, scope }
}

/// The scope of a line with `terms` (their assigned metavariables instantiated), its declarations in `decls`.
pub fn scope_of<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    terms: Vec<ExprId>,
    decls: &mut Decls,
) -> Scope {
    let mut todo = terms;
    let engines = |i: u32| i & crate::ctx::FOREIGN_FVAR == 0 && i & TC_FVAR == 0;
    for c in chk.ctx.mctx().open_locals().to_vec() {
        todo.push(crate::assign::of_lctx_code(chk, c));
    }
    let mut locals: Vec<u32> = Vec::new();
    let mut mvars: Vec<(usize, ExprId)> = Vec::new();
    let mut seen = rustc_hash::FxHashSet::default();
    while let Some(x) = todo.pop() {
        let d = chk.st.expr(x);
        if !(d.has_fvar() || d.has_expr_mvar()) || !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            ExprView::FVar(FVarId(i)) if engines(i) => {
                locals.push(i);
                let mut d = decls.locals.get(&i).copied();
                if d.is_none()
                    && let Some(mut l) = chk.local_decl(x)
                {
                    l.ty = crate::inst(chk, l.ty);
                    l.value = l.value.map(|v| crate::inst(chk, v));
                    decls.locals.insert(i, l);
                    d = Some(l);
                }
                if let Some(l) = d {
                    todo.push(l.ty);
                    todo.extend(l.value);
                }
            }
            ExprView::MVar(_) => {
                let mctx = chk.ctx.mctx();
                let (Some(at), Some(d)) = (mctx.decl_index(x), mctx.decl(x)) else {
                    continue;
                };
                let (ty, user_name) = (d.ty, d.user_name);
                let last = |d: &&crate::MVarDecl| d.user_name == user_name;
                if user_name != NameId::ANONYMOUS
                    && let Some(d) = mctx.decls().iter().rev().find(last)
                {
                    todo.push(d.term);
                }
                let mut d = decls.mvars.get(&x).copied();
                let mut made = mctx.created_mvar_indices().iter().rev();
                if d.is_none()
                    && let Some(&(_, index, _)) = made.find(|(m, ..)| *m == x)
                {
                    let ty = crate::inst(chk, ty);
                    let m = MVar {
                        ty,
                        user_name,
                        index,
                    };
                    decls.mvars.insert(x, m);
                    d = Some(m);
                }
                // (One the question came with is declared where the line is printed.)
                if let Some(m) = d {
                    mvars.push((at, x));
                    todo.push(m.ty);
                }
            }
            ExprView::App(f, a) => todo.extend([f, a]),
            ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _) => todo.extend([d, b]),
            ExprView::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            ExprView::MData(_, b) | ExprView::Proj(_, _, b) => todo.push(b),
            _ => {}
        }
    }
    locals.sort_unstable();
    locals.dedup();
    mvars.sort_unstable();
    let mvars = mvars.into_iter().map(|(_, m)| m).collect();
    Scope { locals, mvars }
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
    let term = line(chk, msg![e]);
    let start = C::recorder(chk).map_or(0, |r| r.events.len());
    let r = node_after(chk, Class::Check, |_| msg![e], k);
    if !matches!(r, Ok(true))
        && let Some(rec) = C::recorder(chk)
    {
        rec.events.truncate(start);
        rec.events.push(Event::Check(term, transparency));
    }
    r
}
