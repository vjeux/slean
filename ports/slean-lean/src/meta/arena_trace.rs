//! The engine's lines and terms in Lean's messages: what a question printed
//! ([`slean_meta_arena::trace::Recorder`]) added to Meta's trace state (spec 023 FR36, FR79, spec 027 FR27),
//! and a term an exception or a diagnostic names, each in the context it was made in.

use super::{MetaCtx, synth_shadow};
use crate::core::rt::CoreOps as _;
use crate::core::rt::message::{
    MessageData, indent_expr, of_array_expr, of_expr, of_format, of_list,
};
use crate::core::rt::trace::{
    TraceM as _, add_trace, append_traces, is_tracing_enabled_for, with_trace_node,
    with_trace_node_before,
};
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps as _, TransparencyMode, expr_array};
use crate::meta::imports::MetaResult;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::{BinderInfo, FVarId, MVarId};
use lean_types::lean::level::LevelMVarId;
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::metavar_context::MetavarContext;
use lean_types::lean::util::trace::TraceElem;
use slean_leanobj::fx::FxHashMap;
use slean_meta_arena::simp::OriginRef;
use slean_meta_arena::trace::{Class, Classes, Event, Line, Outcome, Part, Recorder, Scope};
use slean_term::{ExprId, LevelId, LevelView as TLevelView, NameId, Terms as _};
use std::cell::{Cell, RefCell};

type Checker<'b, 'c> = slean_meta_arena::Checker<'b, MetaCtx<'c>>;
type Traces = PersistentArray<TraceElem>;

crate::static_name! {
    PRINT_TRANSPARENCY = "trace.Meta.isDefEq.printTransparency";
    PP_INSTANTIATE_MVARS = "pp.instantiateMVars";
    LOCAL = "_slean_tr";
}

/// The names of the engine's trace classes, by `Class as usize`.
static CLASSES: lean_obj::LeanLazy<lean_obj::LArray<Name>> = lean_obj::LeanLazy::new(|| {
    let names = Class::NAMES.iter();
    lean_obj::LArray::from_vec(
        names
            .map(|s| crate::core::rt::names::name_dotted(s))
            .collect(),
    )
});

fn class_name(class: Class) -> &'static Name {
    CLASSES.get().get(class as usize).expect("a class's name")
}

/// The engine's trace classes that are on, if one is.
pub(crate) fn classes_on(m: &MetaM<'_>) -> Option<Classes> {
    if !m.inner().options().has_trace() {
        return None;
    }
    let names = CLASSES.get();
    let on = |i| {
        names
            .get(i)
            .is_some_and(|n| is_tracing_enabled_for(m.inner(), n))
    };
    let on = Classes::of(on);
    on.any().then_some(on)
}

// ---------------------------------------------------------------------------------------------
// The engine's names in Lean's contexts

/// The engine's variable `i` in Lean's messages.
pub(super) fn local_id(i: u32) -> FVarId {
    use lean_types::lean::expr::FVarIdApi as _;
    FVarId::mk(Name::num(
        LOCAL.get().clone(),
        lean_obj::Nat::from_u64(i.into()),
    ))
}

/// [`slean_meta_arena::trace::Decls`], Lean's terms.
struct Decls {
    locals: FxHashMap<u32, Local>,
    mvars: FxHashMap<ExprId, MVar>,
    lmvars: Vec<LevelMVarId>,
}

/// One of the engine's variables.
struct Local {
    id: FVarId,
    name: Name,
    ty: Expr,
    value: Option<Expr>,
    bi: BinderInfo,
}

struct MVar {
    id: MVarId,
    name: Name,
    ty: Expr,
    index: lean_obj::Nat,
}

impl Decls {
    fn none() -> Decls {
        Decls {
            locals: FxHashMap::default(),
            mvars: FxHashMap::default(),
            lmvars: Vec::new(),
        }
    }

    fn of(
        chk: &Checker<'_, '_>,
        decls: slean_meta_arena::trace::Decls,
        memo: &mut FxHashMap<ExprId, Expr>,
    ) -> Decls {
        let name = |n: NameId| chk.ctx.name_obj(&chk.st, n);
        let mut expr = |e| synth_shadow::encode_trace_expr(chk, e, memo);
        let local = |(i, d): (u32, slean_kernel::error::LocalDecl)| {
            let local = Local {
                id: local_id(i),
                name: name(d.name),
                ty: expr(d.ty),
                value: d.value.map(&mut expr),
                bi: match d.bi {
                    slean_term::BinderInfo::Default => BinderInfo::Default,
                    slean_term::BinderInfo::Implicit => BinderInfo::Implicit,
                    slean_term::BinderInfo::StrictImplicit => BinderInfo::StrictImplicit,
                    slean_term::BinderInfo::InstImplicit => BinderInfo::InstImplicit,
                },
            };
            (i, local)
        };
        let locals = decls.locals.into_iter().map(local).collect();
        let mvar = |(x, d): (ExprId, slean_meta_arena::trace::MVar)| {
            let slean_term::ExprView::MVar(n) = chk.st.expr_view(x) else {
                unreachable!("a metavariable")
            };
            let mvar = MVar {
                id: MVarId::mk(name(n)),
                name: name(d.user_name),
                ty: expr(d.ty),
                index: lean_obj::Nat::from_u64(d.index),
            };
            (x, mvar)
        };
        let mvars = decls.mvars.into_iter().map(mvar).collect();
        let lmvars = chk.ctx.arena.all_lmvars().iter();
        let lmvars = lmvars.filter_map(|d| match chk.st.level_view(d.level) {
            TLevelView::MVar(n) => Some(LevelMVarId::mk(name(n))),
            _ => None,
        });
        Decls {
            locals,
            mvars,
            lmvars: lmvars.collect(),
        }
    }

    /// `mctx` with the engine's universe metavariables.
    fn declare_lmvars(&self, mut mctx: MetavarContext) -> MetavarContext {
        use crate::data::vocab::metavar_context::{add_level_mvar_decl, find_level_index_q};
        for id in &self.lmvars {
            if find_level_index_q(&mctx, id).get().is_none() {
                mctx = add_level_mvar_decl(mctx, id.clone());
            }
        }
        mctx
    }

    /// `mctx` and `lctx` with what `scope` holds of the engine's.
    fn declare(
        &self,
        m: &MetaM<'_>,
        scope: &Scope,
        mctx: &MetavarContext,
        lctx: &LocalContext,
    ) -> (MetavarContext, LocalContext) {
        use crate::data::vocab::local_context::{mk_let_decl, mk_local_decl};
        use crate::data::vocab::metavar_context::{add_expr_mvar_decl, find_decl_q};
        use lean_types::lean::metavar_context::MetavarContextApi as _;
        let (mut mctx, base) = (mctx.clone(), lctx);
        for d in scope.mvars.iter().filter_map(|x| self.mvars.get(x)) {
            if find_decl_q(&mctx, &d.id).get().is_none() {
                mctx = add_expr_mvar_decl(
                    mctx.with_mvar_counter(d.index.clone()),
                    d.id.clone(),
                    d.name.clone(),
                    base.clone(),
                    m.local_instances().clone(),
                    d.ty.clone(),
                    lean_types::lean::metavar_context::MetavarKind::Natural,
                    lean_obj::Nat::small(0),
                );
            }
        }
        let kind = lean_types::lean::local_context::LocalDeclKind::Default;
        let mut lctx = base.clone();
        for l in scope.locals.iter().filter_map(|i| self.locals.get(i)) {
            let (id, name, ty) = (l.id.clone(), l.name.clone(), l.ty.clone());
            lctx = match &l.value {
                Some(v) => mk_let_decl(lctx, id, name, ty, v.clone(), false, kind),
                None => mk_local_decl(lctx, id, name, ty, l.bi, kind),
            };
        }
        (mctx, lctx)
    }
}

/// A term of the engine's in a message of Meta's.
pub(crate) struct EngineTerm {
    e: Expr,
    scope: Scope,
    decls: Decls,
}

impl EngineTerm {
    /// `e` as the metavariable context instantiates it now.
    pub(super) fn of(chk: &mut Checker<'_, '_>, e: ExprId) -> EngineTerm {
        let e = slean_meta_arena::inst(chk, e);
        let mut decls = Default::default();
        let scope = slean_meta_arena::trace::scope_of(chk, vec![e], &mut decls);
        let mut memo = FxHashMap::default();
        EngineTerm {
            e: synth_shadow::encode_trace_expr(chk, e, &mut memo),
            decls: Decls::of(chk, decls, &mut memo),
            scope,
        }
    }

    /// Runs `k` on the term where Meta's contexts declare what it mentions of the engine's.
    pub(super) fn within<R>(
        self,
        m: &mut MetaM<'_>,
        k: impl FnOnce(&mut MetaM<'_>, Expr) -> R,
    ) -> R {
        let mctx = self.decls.declare_lmvars(m.mctx());
        let (mctx, lctx) = self.decls.declare(m, &self.scope, &mctx, m.lctx());
        m.with_mctx(mctx, |m| m.with_lctx(lctx, |m| k(m, self.e)))
    }
}

// ---------------------------------------------------------------------------------------------
// The recording

/// What a question prints: the engine's record, and Lean's own traces and messages in it.
pub(crate) struct Recording {
    pub(super) engine: Recorder,
    /// What each piece of Lean's code the question called printed ([`Event::Host`]).
    printed: Vec<Traces>,
    /// The messages of [`Part::Host`].
    messages: Vec<MessageData>,
}

/// The recording of a question, where one of the engine's classes is on.
pub(super) fn recording(m: &MetaM<'_>) -> Option<Box<Recording>> {
    let engine = Recorder::new(classes_on(m)?);
    Some(Box::new(Recording {
        engine,
        printed: Vec::new(),
        messages: Vec::new(),
    }))
}

/// Code of Lean's that the engine called printed `traces`.
pub(super) fn lean_printed(chk: &mut Checker<'_, '_>, traces: Traces) {
    if traces.size().to_small() == Some(0) {
        return;
    }
    if let Some(r) = &mut chk.ctx.recorder {
        let i = r.printed.len() as u32;
        r.printed.push(traces);
        slean_meta_arena::trace::push(chk, Event::Host(i));
    }
}

/// The message `msg` of Lean's as a piece of a line.
pub(super) fn message_part(chk: &mut Checker<'_, '_>, msg: MessageData) -> Option<Part> {
    let r = chk.ctx.recorder.as_mut()?;
    r.messages.push(msg);
    Some(Part::Host(r.messages.len() as u32 - 1))
}

/// A line as Lean's message.
struct Shown {
    msg: MessageData,
    scope: Scope,
}

/// [`Event`], its terms Lean's.
enum Printed {
    Line(Class, Shown),
    Open(Class, Option<Shown>),
    Close(Outcome, Option<Shown>),
    Check(Expr, Scope, TransparencyMode),
    Lean(Traces),
}

/// What a question printed.
pub(crate) struct Printout {
    events: Vec<Printed>,
    decls: Decls,
    /// Meta's metavariable context where the question started; none, the current one's.
    mctx: Option<MetavarContext>,
}

/// How the pieces of a question's lines become Lean's.
pub(crate) trait Encode {
    fn level(&mut self, l: LevelId) -> Level;
    fn name(&mut self, n: NameId) -> Name;
    fn expr(&mut self, _: ExprId) -> Expr {
        unreachable!("a line without terms")
    }
    fn origin(&mut self, _: OriginRef) -> MessageData {
        unreachable!("a line of no `simp`")
    }
    fn lean_message(&mut self, _: u32) -> MessageData {
        unreachable!("a line without a message of Lean's")
    }
    fn lean_printed(&mut self, _: u32) -> Traces {
        unreachable!("a question that calls no code of Lean's")
    }
    /// `trace.Meta.isDefEq.printTransparency`
    fn transparency(&self) -> bool {
        false
    }
}

struct OfMeta<'a, 'b, 'c> {
    chk: &'a mut Checker<'b, 'c>,
    memo: FxHashMap<ExprId, Expr>,
    transparency: bool,
    printed: Vec<Traces>,
    messages: Vec<MessageData>,
}

impl Encode for OfMeta<'_, '_, '_> {
    fn level(&mut self, l: LevelId) -> Level {
        super::encode_level(self.chk, l)
    }
    fn name(&mut self, n: NameId) -> Name {
        self.chk.ctx.name_obj(&self.chk.st, n)
    }
    fn expr(&mut self, e: ExprId) -> Expr {
        synth_shadow::encode_trace_expr(self.chk, e, &mut self.memo)
    }
    fn origin(&mut self, o: OriginRef) -> MessageData {
        let o = super::simp_native::origin_of(self.chk, o);
        crate::simp::simp_theorems::pp_origin(&o)
    }
    fn lean_message(&mut self, i: u32) -> MessageData {
        self.messages[i as usize].clone()
    }
    fn lean_printed(&mut self, i: u32) -> Traces {
        self.printed[i as usize].clone()
    }
    fn transparency(&self) -> bool {
        self.transparency
    }
}

/// `line` as Lean's message.
fn shown(line: Line, enc: &mut dyn Encode) -> Shown {
    let part = |p: Part| match p {
        Part::Text(s) => m!(&*s),
        Part::Term(e) => of_expr(&enc.expr(e)),
        Part::Indented(e) => indent_expr(&enc.expr(e)),
        Part::Terms(es) => {
            let es = es.into_iter().map(|e| of_expr(&enc.expr(e)));
            of_list(lean_types::List::from_vec(es.collect()))
        }
        Part::Array(es) => {
            let es: Vec<Expr> = es.into_iter().map(|e| enc.expr(e)).collect();
            of_array_expr(&expr_array(&es))
        }
        Part::Level(l) => m!(enc.level(l)),
        Part::Name(n) => m!(enc.name(n)),
        Part::Line => of_format(Format::line()),
        Part::Transparency(t) if enc.transparency() => m!("[", t.to_str(), "] "),
        Part::Transparency(_) => m!(""),
        Part::Const(e) => crate::pp::pretty_printer::entries5::of_const(enc.expr(e)),
        Part::HeadIndex(e) => {
            let h = crate::core::head_index::to_head_index(enc.expr(e));
            of_format(
                ::lean_types::lean::head_index::lean_inst_repr_head_index_repr::<
                    crate::data::derive_rt::Rt,
                >(h, &lean_obj::Nat::small(0)),
            )
        }
        Part::Origin(o) => enc.origin(o),
        Part::Decl(n) => crate::data::vocab::message_format::of_const_name_port(enc.name(n), false),
        Part::Host(i) => enc.lean_message(i),
    };
    let msg = line.parts.into_iter().map(part);
    Shown {
        msg: msg
            .reduce(MessageData::compose)
            .expect("a message has parts"),
        scope: line.scope,
    }
}

/// `events` as Lean's.
fn printed(events: Vec<Event>, enc: &mut dyn Encode) -> Vec<Printed> {
    let event = |ev| match ev {
        Event::Line(class, line) => Printed::Line(class, shown(line, enc)),
        Event::Open(class, line) => Printed::Open(class, line.map(|l| shown(l, enc))),
        Event::Close(outcome, line) => Printed::Close(outcome, line.map(|l| shown(l, enc))),
        Event::Check(line, t) => {
            let [Part::Term(e)] = line.parts[..] else {
                unreachable!("the term checked")
            };
            Printed::Check(enc.expr(e), line.scope, super::of_arena_transparency(t))
        }
        Event::Host(i) => Printed::Lean(enc.lean_printed(i)),
    };
    events.into_iter().map(event).collect()
}

/// What the question printed: `None` for nothing.
pub(super) fn take(chk: &mut Checker<'_, '_>) -> Option<Box<Printout>> {
    let Recording {
        engine,
        printed: lean,
        messages,
    } = *chk.ctx.recorder.take()?;
    if engine.events.is_empty() {
        return None;
    }
    let transparency = {
        let opts = <lean_types::lean::data::options::Options as lean_obj::Value>::cast_ref(
            &chk.ctx.options,
        );
        crate::data::data::options::get_bool(opts, PRINT_TRANSPARENCY.get(), false)
    };
    let mctx = chk.ctx.synth_seed.as_ref().map(|s| s.mctx.clone());
    let mut enc = OfMeta {
        chk,
        memo: FxHashMap::default(),
        transparency,
        printed: lean,
        messages,
    };
    Some(Box::new(Printout {
        events: printed(engine.events, &mut enc),
        decls: Decls::of(enc.chk, engine.decls, &mut enc.memo),
        mctx,
    }))
}

/// What a universe question printed (`crate::meta::level_def_eq`), in Meta's own context.
pub(crate) fn of_levels(r: Recorder, enc: &mut dyn Encode) -> Printout {
    Printout {
        events: printed(r.events, enc),
        decls: Decls::none(),
        mctx: None,
    }
}

/// Adds what the question printed to Meta's trace state.
pub(crate) fn print(m: &mut MetaM<'_>, p: &Printout) -> MetaResult<()> {
    let mctx = p.mctx.clone().unwrap_or_else(|| m.mctx());
    let printer = Printer {
        p,
        next: Cell::new(0),
        mctx: p.decls.declare_lmvars(mctx),
        lctx: m.lctx().clone(),
        last: RefCell::default(),
    };
    printer.print(m)
}

struct Printer<'p> {
    p: &'p Printout,
    /// The next event.
    next: Cell<usize>,
    /// Meta's contexts, with the question's universe metavariables.
    mctx: MetavarContext,
    lctx: LocalContext,
    /// The last line's scope, and its contexts.
    last: RefCell<Option<(&'p Scope, MetavarContext, LocalContext)>>,
}

impl<'p> Printer<'p> {
    /// The events up to the end of the innermost open node, or all.
    fn print(&self, m: &mut MetaM<'_>) -> MetaResult<()> {
        while let Some(ev) = self.p.events.get(self.next.get()) {
            if matches!(ev, Printed::Close(..)) {
                return Ok(());
            }
            self.next.set(self.next.get() + 1);
            match ev {
                Printed::Close(..) => unreachable!("left for its node"),
                Printed::Line(class, line) => {
                    let msg = line.msg.clone();
                    self.at(m, &line.scope, |m| add_trace(m, class_name(*class), msg))?;
                }
                Printed::Open(class, before) => {
                    let after = Cell::new(None);
                    let body = |m: &mut MetaM<'_>| {
                        self.print(m)?;
                        let (outcome, line) = self.close();
                        after.set(line);
                        match outcome {
                            Outcome::Ok => Ok(true),
                            Outcome::Fail => Ok(false),
                            Outcome::Threw => crate::meta::basic_misc::throw_is_def_eq_stuck(),
                        }
                    };
                    let cls = class_name(*class);
                    // What the body threw is the question's to throw.
                    let _ = if let Some(line) = before {
                        let msg = |m: &mut MetaM<'_>| self.message(m, *class, line);
                        with_trace_node_before(m, cls, msg, body, true, "")
                    } else {
                        let msg = |m: &mut MetaM<'_>, _: &_| match after.take() {
                            Some(line) => self.message(m, *class, line),
                            None => Ok(m!("")),
                        };
                        with_trace_node(m, cls, msg, body, true, "")
                    };
                }
                // Meta's own check says why it fails, which the engine's does not.
                Printed::Check(e, scope, transparency) => {
                    let check = |m: &mut MetaM<'_>| crate::meta::check::check(m, e, *transparency);
                    let _ = self.at(m, scope, check);
                }
                Printed::Lean(traces) => append_traces(m.inner_mut(), traces),
            }
        }
        Ok(())
    }

    /// The end of the innermost open node.
    fn close(&self) -> (Outcome, Option<&'p Shown>) {
        let Some(Printed::Close(outcome, line)) = self.p.events.get(self.next.get()) else {
            unreachable!("a node closes");
        };
        self.next.set(self.next.get() + 1);
        (*outcome, line.as_ref())
    }

    /// `f` in the contexts of `scope`.
    fn at<R>(&self, m: &mut MetaM<'_>, scope: &'p Scope, f: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
        let known = match &*self.last.borrow() {
            Some((last, mctx, lctx)) if *last == scope => Some((mctx.clone(), lctx.clone())),
            _ => None,
        };
        let (mctx, lctx) = known.unwrap_or_else(|| {
            let (mctx, lctx) = self.p.decls.declare(m, scope, &self.mctx, &self.lctx);
            *self.last.borrow_mut() = Some((scope, mctx.clone(), lctx.clone()));
            (mctx, lctx)
        });
        m.with_mctx(mctx, |m| m.with_lctx(lctx, f))
    }

    /// `line`'s message with its context, for a node of `class`.
    fn message(&self, m: &mut MetaM<'_>, class: Class, line: &'p Shown) -> MetaResult<MessageData> {
        self.at(m, &line.scope, |m| {
            if class != Class::Level {
                return m.add_message_context(line.msg.clone());
            }
            // `isLevelDefEqAuxImpl`: `withOptions (pp.instantiateMVars.set · false)`.
            crate::meta::synth_instance::with_options_unrestricted_meta(
                m,
                |o| {
                    let name = PP_INSTANTIATE_MVARS.get().clone();
                    crate::core::rt::imports::options_set_bool(o, name, false)
                },
                &|m| m.add_message_context(line.msg.clone()),
            )
        })
    }
}
