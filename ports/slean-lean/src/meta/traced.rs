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

/// What the options ask the engine to trace.
pub(crate) fn asked(m: &MetaM<'_>) -> Asked {
    let c = m.inner();
    if !c.options().has_trace() {
        return Asked::default();
    }
    let classes = Class::ALL.iter().copied();
    let classes = classes.filter(|&class| is_tracing_enabled_for(c, name_of(class)));
    let values = crate::pp::delab_options::get_pp_instantiate_mvars(c.options());
    Asked::of(classes, !values)
}

/// A piece of a message on Lean's terms.
enum Shown {
    /// What's made of it already.
    Message(MessageData),
    /// `[default] `, where the option says so.
    Transparency(&'static str),
    /// What an exception says.
    Thrown(Thrown),
    /// A goal of this type, with the engine's variables in its local context.
    Goal(Vec<(u32, Name, Expr)>, Expr),
    /// A message whose metavariables are shown as they are.
    AsTheyAre(MessageData),
}

/// An exception that's shown.
pub(crate) enum Thrown {
    /// One of `Meta`'s.
    Meta(MetaException),
    /// `throwIsDefEqStuck`
    Stuck,
    /// A limit's, or an interruption.
    Limit(slean_meta_arena::DefEqStop),
    /// That of a type class search that a limit ended.
    Search(synth_shadow::SearchError),
    /// Something that Lean has no exception for.
    Other,
}

/// An event on Lean's terms.
enum Step {
    Line(Class, Vec<Shown>),
    NodeBefore(Class, Vec<Shown>),
    Node(Class),
    End(TraceResultKind, Vec<Shown>),
    Lost,
    Context(Vec<(u32, Name, Expr)>),
    ContextEnd,
}

/// What was traced, on Lean's terms: each step with how many metavariables the engine had made by then, and these.
#[derive(Default)]
pub(crate) struct Traced {
    steps: Vec<(usize, Step)>,
    mvars: Vec<TraceMVar>,
    lmvars: Vec<(LevelMVarId, u64)>,
}

impl Traced {
    /// The events of a question, with the metavariables that it made.
    pub(super) fn of(chk: &mut Checker<'_, MetaCtx<'_>>, events: Vec<(usize, Event)>) -> Traced {
        if events.is_empty() {
            return Traced::default();
        }
        let mut on_lean = OnLean {
            chk,
            memo: FxHashMap::default(),
        };
        let steps = events.into_iter();
        let steps = steps.map(|(made, ev)| (made, step(&mut on_lean, ev)));
        let steps = steps.collect();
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
            steps: steps.map(|ev| (0, step(&mut level, ev))).collect(),
            ..Traced::default()
        }
    }

    /// Whether there's nothing.
    pub(crate) fn is_empty(&self) -> bool {
        self.steps.is_empty()
    }

    /// Into the trace of `m`, whose metavariable context has the engine's metavariables meanwhile.
    pub(crate) fn into_trace(self, m: &mut MetaM<'_>) -> MetaResult<()> {
        let mctx = m.mctx();
        m.with_mctx(mctx, |m| Replay::default().run(m, self))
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
    fn thrown(&mut self, _: trace::Exception) -> Thrown {
        unreachable!("{NO_TERM}")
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
    fn thrown(&mut self, trace::Exception(i): trace::Exception) -> Thrown {
        std::mem::replace(
            &mut self.chk.ctx.shown_exceptions[i as usize],
            Thrown::Other,
        )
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
        Event::Line(class, says) => Step::Line(class, shown(on, says)),
        Event::NodeBefore(class, says) => Step::NodeBefore(class, shown(on, says)),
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
            Step::End(mark, shown(on, says))
        }
        Event::Lost => Step::Lost,
        Event::Context(vars) => Step::Context(on_lean(on, vars)),
        Event::ContextEnd => Step::ContextEnd,
    }
}

/// Variables that the engine opened, on Lean's terms.
fn on_lean(on: &mut impl Shows, vars: Vec<trace::Var>) -> Vec<(u32, Name, Expr)> {
    let vars = vars.into_iter();
    vars.map(|(i, n, ty)| (i, on.name(n), on.term(ty)))
        .collect()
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
            Piece::Text(text) => of_str(text),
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
            Piece::Id(x) => on.id(x).to_message_data(),
            Piece::Ids(xs) => {
                let ids = xs.into_iter().map(|x| on.id(x).to_message_data());
                list(ids.collect())
            }
            Piece::Number(n) => n.to_message_data(),
            Piece::Transparency(t) => {
                shown.push(Shown::Transparency(t.text()));
                continue;
            }
            Piece::Thrown(ex) => {
                shown.push(Shown::Thrown(on.thrown(ex)));
                continue;
            }
            Piece::Goal(vars, ty) => {
                let vars = on_lean(on, vars);
                shown.push(Shown::Goal(vars, on.term(ty)));
                continue;
            }
            Piece::AsTheyAre(says) => {
                let made = self::shown(on, says).into_iter().map(|piece| match piece {
                    Shown::Message(made) => made,
                    _ => unreachable!("what's shown as it is has levels only"),
                });
                shown.push(Shown::AsTheyAre(joined(made)));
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

/// One message of several (`m!`).
fn joined(says: impl IntoIterator<Item = MessageData>) -> MessageData {
    let mut said = None;
    for piece in says {
        push_chunk(&mut said, piece);
    }
    said.unwrap_or_else(|| of_str(""))
}

/// Lean's trace while the engine's steps go into it.
#[derive(Default)]
struct Replay {
    /// The nodes that aren't at their end.
    open: Vec<Option<OpenNode>>,
    /// The local contexts that aren't, but for the question's.
    contexts: Vec<LocalContext>,
    /// How many goals were shown.
    goals: usize,
}

impl Replay {
    /// The steps `t`, one by one, each where the engine's metavariables of then are declared.
    fn run(&mut self, m: &mut MetaM<'_>, t: Traced) -> MetaResult<()> {
        let mut mvars = t.mvars.into_iter();
        let mut declared = 0;
        synth_shadow::declare_lmvars(m, t.lmvars);
        for (made, step) in t.steps {
            for x in mvars.by_ref().take(made.saturating_sub(declared)) {
                synth_shadow::declare_mvar(m, x);
            }
            declared = declared.max(made);
            let lctx = self.contexts.last().unwrap_or(m.lctx()).clone();
            m.with_lctx(lctx, |m| self.step(m, step))?;
        }
        Ok(())
    }

    fn step(&mut self, m: &mut MetaM<'_>, step: Step) -> MetaResult<()> {
        match step {
            Step::Line(class, says) => {
                let says = self.message(m, says)?;
                add_trace(m, name_of(class), says)?;
            }
            Step::NodeBefore(class, says) => {
                let node = open_node_before(m, name_of(class), |m| self.message(m, says))?;
                self.open.push(node);
            }
            Step::Node(class) => {
                let node = open_node(m.inner_mut(), name_of(class));
                self.open.push(node);
            }
            Step::End(mark, says) => {
                if let Some(node) = self.open.pop().expect("the end of a node that began") {
                    close_node(m, node, mark, |m| self.message(m, says), true, "")?;
                }
            }
            Step::Lost => reset_traces(m.inner_mut()),
            Step::Context(vars) => {
                let lctx = lctx_with(m.lctx().clone(), vars);
                self.contexts.push(lctx);
            }
            Step::ContextEnd => {
                self.contexts.pop();
            }
        }
        Ok(())
    }

    /// The message of a line or a node.
    fn message(&mut self, m: &mut MetaM<'_>, says: Vec<Shown>) -> MetaResult<MessageData> {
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
                Shown::Thrown(thrown) => thrown.message(m),
                Shown::Goal(vars, ty) => self.goal(m, vars, ty),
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

    /// A goal of the type `ty` in this local context with the engine's variables `vars`, declared for its message.
    fn goal(&mut self, m: &mut MetaM<'_>, vars: Vec<(u32, Name, Expr)>, ty: Expr) -> MessageData {
        use lean_types::lean::expr::MVarIdApi as _;
        self.goals += 1;
        let n = lean_obj::Nat::small(self.goals);
        let id = lean_types::lean::expr::MVarId::mk(Name::num(N_SLEAN_TR.get().clone(), n));
        let (lctx, insts) = (
            lctx_with(m.lctx().clone(), vars),
            m.local_instances().clone(),
        );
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
        // (A search's own exception, once a limit has ended it, is no limit's any more.)
        if let (Stop::Lean { runtime: false }, Some(ex)) = (stop, &chk.ctx.search_error) {
            return Thrown::Search((**ex).clone());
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

/// The question's local context, which `lctx` is or [`Step::Context`] made `lctx` of, with the engine's variables `vars` and no
/// other of them.
fn lctx_with(mut lctx: LocalContext, vars: Vec<(u32, Name, Expr)>) -> LocalContext {
    use crate::data::vocab::local_context::{fvar_id, is_empty, last_decl, mk_local_decl, pop};
    use lean_types::lean::expr::FVarIdApi as _;
    let own = |d: &lean_types::lean::local_context::LocalDecl| {
        let id = fvar_id(d);
        matches!(id.name().view(), NameView::Num { pre, .. } if pre == N_SLEAN_TR.get())
    };
    while !is_empty(&lctx) && last_decl(&lctx).get().is_some_and(own) {
        lctx = pop(lctx);
    }
    for (i, name, ty) in vars {
        lctx = mk_local_decl(
            lctx,
            trace_fvar_id(i),
            name,
            ty,
            lean_types::lean::expr::BinderInfo::Default,
            lean_types::lean::local_context::LocalDeclKind::Default,
        );
    }
    lctx
}
