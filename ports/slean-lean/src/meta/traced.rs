//! What the engine traced ([`slean_meta_arena::trace`]) on its way into Lean's trace (spec 023 FR36, FR79): its lines and nodes
//! become Lean's messages, each in the context where it was traced.

use super::arena_codec::{encode_level, encode_trace_expr};
use super::synth_shadow::{TraceMVar, trace_fvar_id};
use super::*;
use crate::core::rt::message::{self, ToMessageData as _, indent_expr, of_str, push_chunk};
use crate::core::rt::trace::{
    OpenNode, TraceM as _, TraceResultKind, add_trace, close_node, is_tracing_enabled_for,
    open_node, open_node_before, reset_traces,
};
use crate::meta::imports::MetaResult;
use lean_types::lean::expr::FVarId as LeanFVarId;
use lean_types::lean::level::{Level, LevelMVarId};
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::message::MessageData;
use slean_meta_arena::trace::{self, Asked, Class, Event, Outcome, Piece};
use slean_meta_arena::{Checker, Stop};

names! {
    PP_INSTANTIATE_MVARS = "pp.instantiateMVars";
    N_SLEAN_TR = "_slean_tr";
}

/// The name of a class.
fn name_of(class: Class) -> &'static Name {
    static NAMES: crate::sync::LazyLock<Vec<lean_obj::Shared<Name>>> =
        crate::sync::LazyLock::new(|| {
            let name = |class: &Class| crate::data::names::of(class.name());
            let names = Class::ALL.iter().map(name);
            names.map(lean_obj::Shared::new).collect()
        });
    NAMES[class as usize].get()
}

/// What the options ask the engine to trace. It's worked out once for the same options: each class asked for makes objects,
/// which count as heartbeats (spec 001 FR5), and Lean asks for a class only where a line of it comes by.
pub(crate) fn asked(m: &MetaM<'_>) -> Asked {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use slean_base::session_cache::Fresh as _;
    slean_base::session_cache! {
        /// The last answer, by the options and the classes that take on their parent's.
        static LAST: RefCell<Option<([Obj; 2], Asked)>> = const { RefCell::new(None) };
    }
    let c = m.inner();
    if !c.options().has_trace() {
        return Asked::default();
    }
    let cold = c.ctx().to_cold();
    let goes_by = [
        cold.options().as_obj(),
        cold.inherited_trace_options().as_obj(),
    ];
    LAST.with_fresh(|last| {
        if let Some((by, asked)) = &*last.borrow()
            && by.iter().zip(goes_by).all(|(a, b)| a.ptr_eq(b))
        {
            return *asked;
        }
        let classes = Class::ALL.iter().copied();
        let classes = classes.filter(|&class| is_tracing_enabled_for(c, name_of(class)));
        let values = crate::pp::delab_options::get_pp_instantiate_mvars(c.options());
        let asked = Asked::of(classes, !values);
        *last.borrow_mut() = Some((goes_by.map(Obj::clone), asked));
        asked
    })
}

/// A piece of a message on Lean's terms.
enum Shown {
    /// What's made of it already.
    Message(MessageData),
    /// `[default] `, where the option says so.
    Transparency(&'static str),
    /// What an exception says, `true` on lines of its own (`indentD`).
    Thrown(Thrown, bool),
    /// A goal of this type, with the engine's variables in its local context.
    Goal(Vec<Declared>, Expr),
    /// A message whose metavariables are shown as they are.
    AsTheyAre(MessageData),
}

/// An exception that's shown.
pub(crate) enum Thrown {
    /// One of `Meta`'s.
    Meta(MetaException),
    /// `throwIsDefEqStuck`
    Stuck,
    /// One that code of Lean's threw.
    Lean(lean_types::lean::exception::Exception),
    /// A limit's, or an interruption.
    Limit(slean_meta_arena::DefEqStop),
    /// That of a type class search that a limit ended.
    Search(synth_shadow::SearchError),
    /// Something that Lean has no exception for.
    Other,
}

/// A variable that the engine opened, with its name and its type.
type Declared = (LeanFVarId, Name, Expr);

/// What a line or a node says, on Lean's terms.
struct Says {
    text: Vec<Shown>,
    /// What metavariables stand for there.
    known: super::Shown,
}

/// An event on Lean's terms.
enum Step {
    Line(Class, Says),
    NodeBefore(Class, Says),
    Node(Class),
    End(TraceResultKind, Says),
    Lost,
    Context(Vec<Declared>),
    ContextEnd,
}

/// Which of the engine's metavariables there are when something is traced.
#[derive(Clone, Copy, Default)]
pub(crate) struct Then {
    /// How many it had made.
    made: usize,
    /// How many of them were still there: of those made at the same place, the last one is.
    there: usize,
}

impl Then {
    pub(super) fn now(mctx: &slean_meta_arena::MCtx) -> Then {
        Then {
            made: mctx.created_mvar_indices().len(),
            there: mctx.created_mark().mvars,
        }
    }
}

/// What was traced, on Lean's terms, and the metavariables that the engine made.
#[derive(Default)]
pub(crate) struct Traced {
    steps: Vec<(Then, Step)>,
    mvars: Vec<TraceMVar>,
    lmvars: Vec<(LevelMVarId, lean_obj::Nat)>,
}

impl Traced {
    /// The events of a question, with the metavariables that it made. (Lean has their terms already.)
    pub(super) fn of(chk: &mut Checker<'_, MetaCtx<'_>>, events: Vec<(Then, Event)>) -> Traced {
        if events.is_empty() {
            return Traced::default();
        }
        let _off = OffTheCount::from_here();
        let mut on_lean = OnLean {
            chk,
            memo: FxHashMap::default(),
        };
        let steps = events.into_iter();
        let steps = steps.map(|(then, ev)| (then, step(&mut on_lean, ev)));
        let steps = steps.collect();
        on_lean.chk.ctx.shown_exceptions.clear();
        Traced {
            steps,
            mvars: synth_shadow::encode_trace_mvars(chk),
            lmvars: synth_shadow::encode_trace_lmvars(chk),
        }
    }

    /// The events of a question about universe levels.
    pub(crate) fn of_levels(events: Vec<Event>, mut level: impl FnMut(LevelId) -> Level) -> Traced {
        let steps = events.into_iter();
        Traced {
            steps: steps
                .map(|ev| (Then::default(), step(&mut level, ev)))
                .collect(),
            ..Traced::default()
        }
    }

    /// Without the failed `Meta.check` that it ends with, which Meta's own `check` traces again as it finds the message.
    pub(super) fn drop_failed_check(&mut self) {
        let mut open = Vec::new();
        let mut last = None;
        for (i, (_, step)) in self.steps.iter().enumerate() {
            match step {
                Step::Node(_) | Step::NodeBefore(..) => open.push(i),
                Step::End(..) => last = open.pop().map(|start| (start, i)),
                Step::Line(..) | Step::Lost | Step::Context(_) | Step::ContextEnd => {}
            }
        }
        if let Some((start, end)) = last
            && end + 1 == self.steps.len()
            && matches!(self.steps[start].1, Step::Node(Class::Check))
        {
            self.steps.truncate(start);
        }
    }

    /// Whether there's nothing.
    pub(crate) fn is_empty(&self) -> bool {
        self.steps.is_empty()
    }

    /// All of it, into the trace of `m`.
    pub(crate) fn into_trace(self, m: &mut MetaM<'_>) -> MetaResult<()> {
        Replay::default().run(m, self)
    }
}

/// How a message shows what the engine has.
trait Shows {
    fn level(&mut self, l: LevelId) -> Level;
    fn term(&mut self, _: ExprId) -> Expr {
        unreachable!("{NO_TERM}")
    }
    fn name(&mut self, _: NameId) -> Name {
        unreachable!("{NO_TERM}")
    }
    /// A variable's own name.
    fn id(&mut self, _: ExprId) -> Name {
        unreachable!("{NO_TERM}")
    }
    /// The one with this number.
    fn fvar_id(&mut self, _: u32) -> LeanFVarId {
        unreachable!("{NO_TERM}")
    }
    /// The origin of a theorem of `simp`'s (`ppOrigin`).
    fn origin(&mut self, _: slean_meta_arena::simp::OriginRef) -> MessageData {
        unreachable!("{NO_TERM}")
    }
    fn thrown(&mut self, _: trace::Exception) -> Thrown {
        unreachable!("{NO_TERM}")
    }
    /// What metavariables stood for.
    fn known(&mut self, _: &slean_meta_arena::error::Known) -> super::Shown {
        super::Shown::default()
    }
}

const NO_TERM: &str = "a question about universe levels traces nothing else";

/// The engine's terms on Lean's.
struct OnLean<'a, 'c, 'm> {
    chk: &'a mut Checker<'c, MetaCtx<'m>>,
    memo: FxHashMap<ExprId, Expr>,
}

impl Shows for OnLean<'_, '_, '_> {
    fn level(&mut self, l: LevelId) -> Level {
        encode_level(self.chk, l)
    }
    fn term(&mut self, e: ExprId) -> Expr {
        encode_trace_expr(self.chk, e, &mut self.memo)
    }
    fn name(&mut self, n: NameId) -> Name {
        self.chk.ctx.name_obj(&self.chk.st, n)
    }
    fn id(&mut self, x: ExprId) -> Name {
        use lean_types::lean::expr::FVarIdApi as _;
        let TExprView::FVar(FVarId(i)) = self.chk.st.expr_view(x) else {
            unreachable!("a variable")
        };
        own_fvar_id(self.chk, i).name().clone()
    }
    fn fvar_id(&mut self, i: u32) -> LeanFVarId {
        trace_fvar_id(self.chk, i)
    }
    fn origin(&mut self, o: slean_meta_arena::simp::OriginRef) -> MessageData {
        crate::simp::simp_theorems::pp_origin(&simp_native::origin_at(self.chk, o))
    }
    fn thrown(&mut self, trace::Exception(i): trace::Exception) -> Thrown {
        std::mem::replace(
            &mut self.chk.ctx.shown_exceptions[i as usize],
            Thrown::Other,
        )
    }
    fn known(&mut self, known: &slean_meta_arena::error::Known) -> super::Shown {
        known_of(self.chk, known, |chk, e| {
            Some(encode_trace_expr(chk, e, &mut self.memo))
        })
    }
}

impl<F: FnMut(LevelId) -> Level> Shows for F {
    fn level(&mut self, l: LevelId) -> Level {
        self(l)
    }
}

/// `ev` on Lean's terms.
fn step(on: &mut impl Shows, ev: Event) -> Step {
    match ev {
        Event::Line(class, says) => Step::Line(class, said(on, says)),
        Event::NodeBefore(class, says) => Step::NodeBefore(class, said(on, says)),
        Event::Node(class) => Step::Node(class),
        Event::End(outcome, says) => {
            let mark = match outcome {
                Outcome::Success => TraceResultKind::Success,
                Outcome::Failure => TraceResultKind::Failure,
                Outcome::Error => TraceResultKind::Error,
                Outcome::Made(e) if crate::data::util::sorry::has_synthetic_sorry(&on.term(e)) => {
                    TraceResultKind::Failure
                }
                Outcome::Made(_) => TraceResultKind::Success,
            };
            Step::End(mark, said(on, says))
        }
        Event::Lost => Step::Lost,
        Event::Context(vars) => Step::Context(on_lean(on, vars)),
        Event::ContextEnd => Step::ContextEnd,
    }
}

/// Variables that the engine opened, on Lean's terms.
fn on_lean(on: &mut impl Shows, vars: Vec<trace::Var>) -> Vec<Declared> {
    let vars = vars.into_iter();
    vars.map(|(i, n, ty)| (on.fvar_id(i), on.name(n), on.term(ty)))
        .collect()
}

/// What a line or a node says, on Lean's terms.
fn said(on: &mut impl Shows, says: trace::Says) -> Says {
    Says {
        known: on.known(&says.known),
        text: shown(on, says.text),
    }
}

/// `says` on Lean's terms.
fn shown(on: &mut impl Shows, says: Vec<Piece>) -> Vec<Shown> {
    let none = || of_str("<not-available>");
    let list = |xs: Vec<MessageData>| {
        let xs = xs.into_iter().rev();
        message::of_list(xs.fold(lean_types::List::nil(), |l, x| lean_types::List::cons(x, l)))
    };
    let mut shown: Vec<Shown> = Vec::new();
    for piece in says {
        let made = match piece {
            Piece::Text("") => continue,
            Piece::Text(text) | Piece::Interpolated(text) => of_str(text),
            Piece::Given(text) => message::of_text(&text),
            Piece::Lines(text) => of_str(&text),
            Piece::Triples(ts) => {
                let word = |x: String| message::of_text(&x);
                // `(a, b)`: `.paren (a ++ "," ++ Format.line ++ b)`
                let pair = |a, b| {
                    let line = message::of_format(crate::core::rt::views::Format::line());
                    let both = crate::m!(a, ",", line, b);
                    crate::data::vocab::message::message_paren(both)
                };
                let ts = ts.into_iter();
                let ts = ts.map(|(a, b, c)| {
                    let rest = pair(word(b.to_string()), word(c.to_string()));
                    pair(word(a.to_string()), rest)
                });
                list(ts.collect())
            }
            Piece::Line => message::of_format(crate::core::rt::views::Format::line()),
            Piece::Term(e) => on.term(e).to_message_data(),
            Piece::Found(e) => e.map_or_else(none, |e| on.term(e).to_message_data()),
            Piece::List(es) => {
                let es = es.into_iter();
                let es = es.map(|e| e.map_or_else(none, |e| on.term(e).to_message_data()));
                list(es.collect())
            }
            Piece::Array(es) => {
                let es: Vec<Expr> = es.into_iter().map(|e| on.term(e)).collect();
                message::of_array_expr(&crate::meta::basic::expr_array(&es))
            }
            Piece::Indented(e) => indent_expr(&on.term(e)),
            Piece::Level(l) => on.level(l).to_message_data(),
            Piece::Name(n) => on.name(n).to_message_data(),
            Piece::ConstName(n) => {
                crate::data::vocab::message_format::of_const_name_port(on.name(n), false)
            }
            Piece::Const(c) => crate::pp::pretty_printer::entries5::of_const(on.term(c)),
            Piece::Origin(o) => on.origin(o),
            Piece::Priority(slean_meta_arena::Priority::Word(p)) => {
                message::of_text(&p.to_string())
            }
            Piece::Priority(slean_meta_arena::Priority::Big(p)) => message::of_text(&p.to_string()),
            Piece::Head(e) => head(on.term(e)),
            Piece::Id(x) => on.id(x).to_message_data(),
            Piece::Ids(xs) => {
                let ids = xs.into_iter().map(|x| on.id(x).to_message_data());
                list(ids.collect())
            }
            Piece::Number(n) => lean_obj::Nat::from(&n).to_message_data(),
            Piece::Transparency(t) => {
                shown.push(Shown::Transparency(t.text()));
                continue;
            }
            Piece::Thrown(ex) => {
                shown.push(Shown::Thrown(on.thrown(ex), false));
                continue;
            }
            Piece::ThrownIndented(ex) => {
                shown.push(Shown::Thrown(on.thrown(ex), true));
                continue;
            }
            Piece::Several(says) => joined(shown_plainly(on, says)),
            Piece::Goal(vars, ty) => {
                let vars = on_lean(on, vars);
                shown.push(Shown::Goal(vars, on.term(ty)));
                continue;
            }
            Piece::AsTheyAre(says) => {
                let made = joined(shown_plainly(on, says));
                shown.push(Shown::AsTheyAre(made));
                continue;
            }
        };
        match shown.last_mut() {
            Some(Shown::Message(before)) => {
                *before = MessageData::compose(before.clone(), made);
            }
            _ => shown.push(Shown::Message(made)),
        }
    }
    shown
}

/// `says`, which has only terms, levels, names and text in it, as messages.
fn shown_plainly(on: &mut impl Shows, says: Vec<Piece>) -> impl Iterator<Item = MessageData> {
    let made = shown(on, says).into_iter();
    made.map(|piece| match piece {
        Shown::Message(made) => made,
        _ => unreachable!("a piece that's made when the trace is replayed"),
    })
}

/// `repr e.toHeadIndex`
fn head(e: Expr) -> MessageData {
    let head = crate::core::head_index::to_head_index(e);
    message::of_format(
        lean_types::lean::head_index::lean_inst_repr_head_index_repr::<crate::data::derive_rt::Rt>(
            head,
            &lean_obj::Nat::small(0),
        ),
    )
}

/// One message of several (`m!`).
fn joined(says: impl IntoIterator<Item = MessageData>) -> MessageData {
    let mut said = None;
    for piece in says {
        push_chunk(&mut said, piece);
    }
    said.unwrap_or_else(|| of_str(""))
}

/// Lean's trace while the engine's steps go into it, all at once or, in a run of `simp`'s, in several parts.
#[derive(Default)]
pub(crate) struct Replay {
    /// The nodes that aren't at their end.
    open: Vec<Option<OpenNode>>,
    /// The local contexts that aren't, but for the question's.
    contexts: Vec<LocalContext>,
    /// How many goals were shown.
    goals: usize,
}

impl Replay {
    /// The steps `t`, one by one, each where those of the engine's metavariables are declared that there were then: a name (`?a`)
    /// is the last one's of these. Afterwards none is.
    pub(crate) fn run(&mut self, m: &mut MetaM<'_>, t: Traced) -> MetaResult<()> {
        let mctx = m.mctx();
        m.with_mctx(mctx, |m| self.steps(m, t))
    }

    fn steps(&mut self, m: &mut MetaM<'_>, t: Traced) -> MetaResult<()> {
        let question = m.lctx().clone();
        synth_shadow::declare_lmvars(m, t.lmvars);
        let mut mvars = t.mvars.into_iter();
        let mut declared = 0;
        // With none of them, with the first one, with the first two, …
        let mut with = vec![m.mctx()];
        for (then, step) in t.steps {
            for x in mvars.by_ref().take(then.made.saturating_sub(declared)) {
                with.truncate(x.place + 1);
                let before = with.last().expect("the question's own").clone();
                with.push(m.with_mctx(before, |m| {
                    synth_shadow::declare_mvar(m, x);
                    m.mctx()
                }));
            }
            declared = declared.max(then.made);
            let mctx = with[then.there].clone();
            let lctx = self.contexts.last().unwrap_or(&question).clone();
            m.with_mctx(mctx, |m| {
                m.with_lctx(lctx, |m| self.step(m, &question, step))
            })?;
        }
        Ok(())
    }

    /// One of them; `question`: the question's local context.
    fn step(&mut self, m: &mut MetaM<'_>, question: &LocalContext, step: Step) -> MetaResult<()> {
        match step {
            Step::Line(class, says) => knowing(m, says.known, |m| {
                let says = self.message(m, question, says.text)?;
                add_trace(m, name_of(class), says)
            })?,
            Step::NodeBefore(class, says) => {
                let node = knowing(m, says.known, |m| {
                    let says = |m: &mut MetaM<'_>| self.message(m, question, says.text);
                    open_node_before(m, name_of(class), says)
                })?;
                self.open.push(node);
            }
            Step::Node(class) => {
                let node = open_node(m.inner_mut(), name_of(class));
                self.open.push(node);
            }
            Step::End(mark, says) => {
                if let Some(node) = self.open.pop().expect("the end of a node that began") {
                    knowing(m, says.known, |m| {
                        let says = |m: &mut MetaM<'_>| self.message(m, question, says.text);
                        close_node(m, node, mark, says, true, "")
                    })?;
                }
            }
            Step::Lost => reset_traces(m.inner_mut()),
            Step::Context(vars) => {
                self.contexts.push(lctx_with(question.clone(), vars));
            }
            Step::ContextEnd => {
                self.contexts.pop();
            }
        }
        Ok(())
    }

    /// The message of a line or a node.
    fn message(
        &mut self,
        m: &mut MetaM<'_>,
        question: &LocalContext,
        says: Vec<Shown>,
    ) -> MetaResult<MessageData> {
        let mut said = Vec::with_capacity(says.len());
        for piece in says {
            said.push(match piece {
                Shown::Message(made) => made,
                Shown::Transparency(t) => {
                    use crate::lean_globals::lean::meta::expr_def_eq as options;
                    let print = options::TRACE_META_IS_DEF_EQ_PRINT_TRANSPARENCY.get();
                    if !crate::data::data::options::get(m.options(), print) {
                        continue;
                    }
                    crate::m!("[", t, "] ")
                }
                Shown::Thrown(thrown, indented) => {
                    let says = thrown.message(m);
                    match indented {
                        true => message::indent_d(says),
                        false => says,
                    }
                }
                Shown::Goal(vars, ty) => self.goal(m, lctx_with(question.clone(), vars), ty),
                Shown::AsTheyAre(made) => {
                    crate::meta::synth_instance::with_options_unrestricted_meta(
                        m,
                        |o| {
                            let option = PP_INSTANTIATE_MVARS.get().clone();
                            crate::core::rt::imports::options_set_bool(o, option, false)
                        },
                        &|m| m.add_message_context(made.clone()),
                    )?
                }
            });
        }
        Ok(joined(said))
    }

    /// A goal of the type `ty` in the local context `lctx`, declared for its message.
    fn goal(&mut self, m: &mut MetaM<'_>, lctx: LocalContext, ty: Expr) -> MessageData {
        use lean_types::lean::expr::MVarIdApi as _;
        self.goals += 1;
        let n = lean_obj::Nat::small(self.goals);
        let id = lean_types::lean::expr::MVarId::mk(Name::num(N_SLEAN_TR.get().clone(), n));
        let insts = m.local_instances().clone();
        m.modify_mctx(|mctx| {
            crate::data::vocab::metavar_context::add_expr_mvar_decl(
                mctx,
                id.clone(),
                Name::anonymous(),
                lctx,
                insts,
                ty,
                lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
                lean_obj::Nat::small(0),
            )
        });
        MessageData::of_goal(id)
    }
}

impl Thrown {
    /// The exception that `stop` is where it has just been thrown: how the question goes on can change it.
    pub(super) fn of(chk: &mut Checker<'_, MetaCtx<'_>>, stop: &Stop) -> Thrown {
        if let Stop::Stuck = stop {
            return Thrown::Stuck;
        }
        if let Some(ex) = exception_of(chk, stop) {
            return Thrown::Meta(ex);
        }
        if let Stop::Lean { runtime } = stop {
            // (A search's own exception, once a limit has ended it, is no limit's any more.)
            if let (false, Some(ex)) = (*runtime, &chk.ctx.search_error) {
                return Thrown::Search((**ex).clone());
            }
            if let Some(ex) = simp_native::thrown() {
                return Thrown::Lean(ex);
            }
        }
        let limit = chk.ctx.defeq_stop.get().or(chk.ctx.ended_by.get());
        limit.map_or(Thrown::Other, Thrown::Limit)
    }

    /// `ex.toMessageData`
    fn message(self, m: &mut MetaM<'_>) -> MessageData {
        let mctx = m.mctx();
        let thrown: MetaResult<()> = match self {
            Thrown::Meta(ex) => throw_exception(m, ex),
            Thrown::Stuck => crate::meta::basic_misc::throw_is_def_eq_stuck(),
            Thrown::Lean(ex) => Err(ex),
            Thrown::Limit(stop) => throw_stop(m, stop),
            Thrown::Search(ex) => ex.throw(m),
            Thrown::Other => Ok(()),
        };
        m.modify_mctx(|_| mctx);
        let says = crate::core::rt::imports::exception_to_message_data;
        // Lean catches every exception here
        thrown.map_or_else(says, |()| of_str(""))
    }
}

/// `k`, where metavariables stand for what was `known` of them: a message keeps the context that it's made in.
fn knowing<R>(m: &mut MetaM<'_>, known: super::Shown, k: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
    let mctx = known.known_in(m.mctx());
    m.with_mctx(mctx, k)
}

/// `lctx` with the engine's variables `vars`.
fn lctx_with(lctx: LocalContext, vars: Vec<Declared>) -> LocalContext {
    vars.into_iter().fold(lctx, |lctx, (id, name, ty)| {
        crate::data::vocab::local_context::mk_local_decl(
            lctx,
            id,
            name,
            ty,
            lean_types::lean::expr::BinderInfo::Default,
            lean_types::lean::local_context::LocalDeclKind::Default,
        )
    })
}
