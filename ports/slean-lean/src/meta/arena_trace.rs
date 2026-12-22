//! What the native engine printed for a question ([`slean_meta_arena::trace::Recorder`]) as Lean's
//! messages, added to Meta's trace state, each in the context it was made in (spec 023 FR36, FR79).

use super::{MetaCtx, synth_shadow};
use crate::core::rt::CoreOps as _;
use crate::core::rt::message::{
    MessageData, indent_expr, of_array_expr, of_expr, of_format, of_list,
};
use crate::core::rt::trace::{
    TraceM as _, add_trace, is_tracing_enabled_for, with_trace_node, with_trace_node_before,
};
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps as _, TransparencyMode, expr_array};
use crate::meta::imports::MetaResult;
use lean_types::lean::expr::{BinderInfo, FVarId, MVarId};
use lean_types::lean::level::LevelMVarId;
use lean_types::lean::local_context::LocalContext;
use slean_leanobj::fx::FxHashMap;
use slean_meta_arena::trace::{Class, Classes, Event, Line, Outcome, Part, Recorder};
use slean_term::{ExprId, LevelId, LevelView as TLevelView, NameId, Terms as _};
use std::cell::{Cell, RefCell};

crate::static_name! {
    PRINT_TRANSPARENCY = "trace.Meta.isDefEq.printTransparency";
    PP_INSTANTIATE_MVARS = "pp.instantiateMVars";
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

/// A recorder of what a question prints, where one of the engine's classes is on.
pub(crate) fn recorder(m: &MetaM<'_>) -> Option<Box<Recorder>> {
    classes_on(m).map(|on| Box::new(Recorder::new(on)))
}

/// A line as Lean's message, and the engine's variables it prints among.
struct Shown {
    msg: MessageData,
    locals: Vec<u32>,
}

/// [`Event`], its terms Lean's.
enum Printed {
    Line(Class, Shown),
    Open(Class, Option<Shown>),
    Close(Outcome, Option<Shown>),
    Check(Expr, TransparencyMode),
}

/// One of the engine's variables, as the lines declare it.
struct Local {
    id: FVarId,
    name: Name,
    ty: Expr,
    value: Option<Expr>,
    bi: BinderInfo,
}

/// What a question printed.
pub(crate) struct Printout {
    events: Vec<Printed>,
    locals: FxHashMap<u32, Local>,
    /// The metavariables the question made: their counters and types.
    mvars: Vec<(MVarId, u64, Expr)>,
    lmvars: Vec<LevelMVarId>,
    /// The user names of metavariables the lines name (a rewrite's telescope).
    pub(super) mvar_names: Vec<(MVarId, Name)>,
}

/// How a question's terms, levels and names become Lean's.
pub(crate) trait Encode {
    fn expr(&mut self, e: ExprId) -> Expr;
    fn level(&mut self, l: LevelId) -> Level;
    fn name(&mut self, n: NameId) -> Name;
}

struct OfMeta<'a, 'c> {
    chk: &'a slean_meta_arena::Checker<'c, MetaCtx<'c>>,
    memo: FxHashMap<ExprId, Expr>,
}

impl Encode for OfMeta<'_, '_> {
    fn expr(&mut self, e: ExprId) -> Expr {
        synth_shadow::encode_trace_expr(self.chk, e, &mut self.memo)
    }
    fn level(&mut self, l: LevelId) -> Level {
        super::encode_level(self.chk, l)
    }
    fn name(&mut self, n: NameId) -> Name {
        self.chk.ctx.name_obj(&self.chk.st, n)
    }
}

/// `line` as Lean's message; `transparency`: `trace.Meta.isDefEq.printTransparency`.
fn shown(line: Line, enc: &mut dyn Encode, transparency: bool) -> Shown {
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
        Part::Transparency(t) if transparency => m!("[", t.to_str(), "] "),
        Part::Transparency(_) => m!(""),
    };
    let msg = line.parts.into_iter().map(part);
    Shown {
        msg: msg
            .reduce(MessageData::compose)
            .expect("a message has parts"),
        locals: line.locals,
    }
}

/// `events` as Lean's.
fn printed(events: Vec<Event>, enc: &mut dyn Encode, transparency: bool) -> Vec<Printed> {
    let event = |ev| match ev {
        Event::Line(class, line) => Printed::Line(class, shown(line, enc, transparency)),
        Event::Open(class, line) => Printed::Open(class, line.map(|l| shown(l, enc, transparency))),
        Event::Close(outcome, line) => {
            Printed::Close(outcome, line.map(|l| shown(l, enc, transparency)))
        }
        Event::Check(e, t) => Printed::Check(enc.expr(e), super::of_arena_transparency(t)),
    };
    events.into_iter().map(event).collect()
}

/// What the question printed, taken from its recorder: `None` for nothing.
pub(super) fn take(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> Option<Box<Printout>> {
    let r = chk.ctx.recorder.as_deref_mut()?;
    let (events, locals) = (std::mem::take(&mut r.events), std::mem::take(&mut r.locals));
    if events.is_empty() {
        return None;
    }
    let transparency = {
        let opts = <lean_types::lean::data::options::Options as lean_obj::Value>::cast_ref(
            &chk.ctx.options,
        );
        crate::data::data::options::get_bool(opts, PRINT_TRANSPARENCY.get(), false)
    };
    let lmvars = chk.ctx.arena.all_lmvars().iter();
    let lmvars = lmvars.filter_map(|d| match chk.st.level_view(d.level) {
        TLevelView::MVar(n) => Some(LevelMVarId::mk(chk.ctx.name_obj(&chk.st, n))),
        _ => None,
    });
    let lmvars = lmvars.collect();
    let mvars = synth_shadow::encode_trace_mvars(chk);
    let mut enc = OfMeta {
        chk,
        memo: FxHashMap::default(),
    };
    let events = printed(events, &mut enc, transparency);
    let local = |(i, d): (u32, slean_kernel::error::LocalDecl)| {
        let local = Local {
            id: synth_shadow::trace_fvar_id(i),
            name: enc.name(d.name),
            ty: enc.expr(d.ty),
            value: d.value.map(|v| enc.expr(v)),
            bi: match d.bi {
                slean_term::BinderInfo::Default => BinderInfo::Default,
                slean_term::BinderInfo::Implicit => BinderInfo::Implicit,
                slean_term::BinderInfo::StrictImplicit => BinderInfo::StrictImplicit,
                slean_term::BinderInfo::InstImplicit => BinderInfo::InstImplicit,
            },
        };
        (i, local)
    };
    Some(Box::new(Printout {
        events,
        locals: locals.into_iter().map(local).collect(),
        mvars,
        lmvars,
        mvar_names: Vec::new(),
    }))
}

/// What a universe question printed (`crate::meta::level_def_eq`), in Meta's own context.
pub(crate) fn of_levels(r: Recorder, enc: &mut dyn Encode) -> Printout {
    Printout {
        events: printed(r.events, enc, false),
        locals: FxHashMap::default(),
        mvars: Vec::new(),
        lmvars: Vec::new(),
        mvar_names: Vec::new(),
    }
}

/// Adds what the question printed to Meta's trace state: its metavariables declared, those of
/// Meta's as they were before it.
pub(crate) fn print(m: &mut MetaM<'_>, p: Printout) -> MetaResult<()> {
    let mctx = synth_shadow::trace_mctx(m, p.mvars, p.lmvars, &p.mvar_names);
    let printer = Printer {
        events: &p.events,
        next: Cell::new(0),
        locals: &p.locals,
        lctx: m.lctx().clone(),
        last: RefCell::default(),
    };
    m.with_mctx(mctx, |m| printer.print(m))
}

struct Printer<'p> {
    events: &'p [Printed],
    next: Cell<usize>,
    locals: &'p FxHashMap<u32, Local>,
    /// Meta's local context.
    lctx: LocalContext,
    /// The last line's context, by its variables.
    last: RefCell<Option<(Vec<u32>, LocalContext)>>,
}

impl<'p> Printer<'p> {
    /// The events up to the end of the innermost open node, or all.
    fn print(&self, m: &mut MetaM<'_>) -> MetaResult<()> {
        while let Some(ev) = self.events.get(self.next.get()) {
            if matches!(ev, Printed::Close(..)) {
                return Ok(());
            }
            self.next.set(self.next.get() + 1);
            match ev {
                Printed::Close(..) => unreachable!("left for its node"),
                Printed::Line(class, line) => {
                    let msg = line.msg.clone();
                    self.at(m, line, |m| add_trace(m, class_name(*class), msg))?;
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
                Printed::Check(e, transparency) => self.check(m, e, *transparency)?,
            }
        }
        Ok(())
    }

    /// The end of the innermost open node.
    fn close(&self) -> (Outcome, Option<&'p Shown>) {
        let Some(Printed::Close(outcome, line)) = self.events.get(self.next.get()) else {
            unreachable!("a node closes");
        };
        self.next.set(self.next.get() + 1);
        (*outcome, line.as_ref())
    }

    /// `Meta.check e transparency`'s node.
    fn check(&self, m: &mut MetaM<'_>, e: &Expr, transparency: TransparencyMode) -> MetaResult<()> {
        let start = self.next.get();
        let mut open = 1;
        let len = self.events[start..].iter().position(|ev| {
            open += match ev {
                Printed::Open(..) | Printed::Check(..) => 1,
                Printed::Close(..) => -1,
                Printed::Line(..) => 0,
            };
            open == 0
        });
        let end = start + len.expect("a node closes");
        if matches!(self.events[end], Printed::Close(Outcome::Ok, _)) {
            let msg = |_: &mut MetaM<'_>, _: &_| Ok(m!(e.clone()));
            let body = |m: &mut MetaM<'_>| {
                self.print(m)?;
                self.close();
                Ok(())
            };
            return with_trace_node(m, class_name(Class::Check), msg, body, true, "");
        }
        // The engine's check has no error to print: Meta's own says why.
        self.next.set(end + 1);
        let _ = crate::meta::check::check(m, e, transparency);
        Ok(())
    }

    /// `f` in the context `line` was made in: the engine's variables it prints among declared.
    fn at<R>(&self, m: &mut MetaM<'_>, line: &Shown, f: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
        if line.locals.is_empty() {
            return f(m);
        }
        let known = match &*self.last.borrow() {
            Some((locals, lctx)) if *locals == line.locals => Some(lctx.clone()),
            _ => None,
        };
        let lctx = known.unwrap_or_else(|| {
            use crate::data::vocab::local_context::{mk_let_decl, mk_local_decl};
            let kind = lean_types::lean::local_context::LocalDeclKind::Default;
            let mut lctx = self.lctx.clone();
            for l in line.locals.iter().filter_map(|i| self.locals.get(i)) {
                let (id, name, ty) = (l.id.clone(), l.name.clone(), l.ty.clone());
                lctx = match &l.value {
                    Some(v) => mk_let_decl(lctx, id, name, ty, v.clone(), false, kind),
                    None => mk_local_decl(lctx, id, name, ty, l.bi, kind),
                };
            }
            *self.last.borrow_mut() = Some((line.locals.clone(), lctx.clone()));
            lctx
        });
        m.with_lctx(lctx, f)
    }

    /// `line`'s message with its context, for a node of `class`.
    fn message(&self, m: &mut MetaM<'_>, class: Class, line: &Shown) -> MetaResult<MessageData> {
        self.at(m, line, |m| {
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
