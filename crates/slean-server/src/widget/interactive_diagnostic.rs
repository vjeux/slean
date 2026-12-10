//! Port of `Lean.Widget.InteractiveDiagnostic` (`src/Lean/Widget/InteractiveDiagnostic.lean`):
//! messages as interactive text whose embeds (expressions, goals, widgets, traces) the infoview
//! renders, and their LSP diagnostics. The derived instances (`StrictOrLazy`'s, `MsgEmbed`'s and
//! `DiagnosticWith`'s `RpcEncodable`, `Inhabited`, `TypeName`) and the instance constants stay
//! compiled.

use crate::server::rpc::basic::with_rpc_ref_mk;
use crate::support;
use crate::widget::interactive_code::tag_code_infos;
use crate::widget::interactive_goal::{goal_to_interactive, interactive_goal_pretty};
use crate::widget::tagged_text::{pretty_tagged, strip_tags};
use lean_calls::init::data::format::basic as format_calls;
use lean_calls::init::dynamic as dynamic_calls;
use lean_calls::lean::data::lsp::utf16;
use lean_calls::lean::elab::info_tree::main as info_main;
use lean_calls::lean::expr as expr_calls;
use lean_calls::lean::linter::deprecated as deprecated_calls;
use lean_calls::lean::linter::unused_variables as unused_calls;
use lean_calls::lean::message as message_calls;
use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{Int, LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::data::format::basic::{FlattenBehavior, Format};
use lean_types::init::dynamic::TypeName;
use lean_types::init::prelude::{Name, NameView};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::lsp::basic_aux::{Position as LspPosition, Range};
use lean_types::lean::data::lsp::diagnostics::{
    DiagnosticCode, DiagnosticSeverity, DiagnosticTag, DiagnosticWith, LeanDiagnosticTag,
};
use lean_types::lean::data::position::{FileMap, Position};
use lean_types::lean::elab::info_tree::types::{CommandContextInfo, ContextInfo};
use lean_types::lean::expr::{Expr, ExprApi};
use lean_types::lean::message::{
    BaseMessage, MessageData, MessageDataContext, MessageDataView, MessageSeverity, NamingContext,
    TraceData,
};
use lean_types::lean::widget::interactive_diagnostic::{
    EmbedFmt, EmbedFmtView, LazyTraceChildren, MsgEmbed, MsgEmbedView, StrictOrLazy,
    StrictOrLazyView,
};
use lean_types::lean::widget::tagged_text::{TaggedText, TaggedTextView};
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption, Prod};

type InteractiveMessage = TaggedText<MsgEmbed>;

/// `Lean.Widget.InteractiveDiagnostic.toDiagnostic diag`: the diagnostic with its message
/// printed.
pub fn interactive_diagnostic_to_diagnostic(
    diag: DiagnosticWith<InteractiveMessage>,
) -> DiagnosticWith<LString> {
    let msg = interactive_diagnostic_to_diagnostic_pretty_tt(diag.message().clone());
    let d: DiagnosticWith<Obj> = DiagnosticWith::from_obj(diag.into_obj());
    DiagnosticWith::from_obj(d.with_message(msg.into_obj()).into_obj())
}

/// `Lean.Widget.InteractiveDiagnostic.toDiagnostic.prettyTt tt`: the message's text, embeds
/// printed.
pub fn interactive_diagnostic_to_diagnostic_pretty_tt(tt: InteractiveMessage) -> LString {
    static TRACE: LeanLazy<LString> = LeanLazy::new(|| LString::new("(trace)"));
    fn rw(tt: &InteractiveMessage) -> TaggedText<Obj> {
        match tt.view() {
            TaggedTextView::Text { a0: s } => TaggedText::text(s.clone()),
            TaggedTextView::Append { a0: as_ } => TaggedText::append(as_.iter().map(rw).collect()),
            TaggedTextView::Tag { a0: e, .. } => match e.view() {
                MsgEmbedView::Expr { a0: tt } => {
                    TaggedText::text(strip_tags(TaggedText::from_obj(tt.clone().into_obj())))
                }
                MsgEmbedView::Goal { a0: g } => {
                    let f = interactive_goal_pretty(g.clone());
                    TaggedText::text(format_calls::pretty(
                        f,
                        &Nat::small(120),
                        Nat::small(0),
                        Nat::small(0),
                    ))
                }
                MsgEmbedView::Widget { alt, .. } => {
                    TaggedText::text(interactive_diagnostic_to_diagnostic_pretty_tt(alt.clone()))
                }
                MsgEmbedView::Trace { .. } => TaggedText::text(TRACE.get().clone()),
                _ => unreachable!(),
            },
            _ => unreachable!(),
        }
    }
    strip_tags(rw(&tt))
}

/// `Lean.Widget.mkPPContext nCtx ctx`.
pub fn mk_pp_context(
    n_ctx: &NamingContext,
    ctx: &MessageDataContext,
) -> lean_types::lean::data::pp_context::PPContext {
    lean_types::lean::data::pp_context::PPContext::mk(
        ctx.env().clone(),
        ctx.mctx().clone(),
        ctx.lctx().clone(),
        ctx.opts().clone(),
        n_ctx.curr_namespace().clone(),
        n_ctx.open_decls().clone(),
    )
}

/// The state of `msgToInteractiveAux` (`MsgFmtM := StateT (Array EmbedFmt) IO`).
struct Embeds(Vec<EmbedFmt>);

impl Embeds {
    /// `pushEmbed e`: the embed's index.
    fn push(&mut self, e: EmbedFmt) -> Nat {
        let n = Nat::small(self.0.len());
        self.0.push(e);
        n
    }
}

fn nil() -> Format {
    Format::nil()
}

fn text(s: &str) -> Format {
    Format::text(LString::new(s))
}

/// `Lean.Widget.msgToInteractiveAux msgData` (IO): the message's format, its outermost tags
/// referring to the embeds collected along.
pub fn msg_to_interactive_aux(msg_data: MessageData) -> Result<Obj, IoError> {
    let mut st = Embeds(Vec::new());
    let n_ctx = NamingContext::mk(Name::anonymous(), List::nil());
    let fmt = msg_to_interactive_aux_go(&mut st, &n_ctx, None, &msg_data)?;
    Ok(Prod::<Format, LArray<EmbedFmt>>::new(fmt, LArray::from_vec(st.0)).into_obj())
}

/// `Lean.Widget.msgToInteractiveAux.mkContextInfo nCtx ctx`: the context of a code embed (its
/// name generator prefixed `_diag` so ids made by `ppExprWithInfos` do not collide with
/// `ctx.mctx`'s).
pub fn msg_to_interactive_aux_mk_context_info(
    n_ctx: &NamingContext,
    ctx: &MessageDataContext,
) -> ContextInfo {
    static DIAG: LeanLazy<Name> = LeanLazy::new(|| support::name(&["_diag"]));
    let ngen = lean_types::init::meta_types::NameGenerator::mk(DIAG.get().clone(), Nat::small(1));
    let cci = CommandContextInfo::mk(
        ctx.env().clone(),
        LOption::none(),
        lean_calls::lean::data::position::INST_INHABITED_FILE_MAP_DEFAULT
            .get()
            .clone(),
        ctx.mctx().clone(),
        ctx.opts().clone(),
        n_ctx.curr_namespace().clone(),
        n_ctx.open_decls().clone(),
        ngen,
    );
    ContextInfo::mk(cci, LOption::none(), LArray::new())
}

fn with_ignore_tags(st: &mut Embeds, fmt: Format) -> Format {
    let t = st.push(EmbedFmt::ignore_tags());
    Format::tag(t, fmt)
}

/// `Lean.Widget.msgToInteractiveAux.go nCtx ctx? msg`.
fn msg_to_interactive_aux_go(
    st: &mut Embeds,
    n_ctx: &NamingContext,
    ctx: Option<&MessageDataContext>,
    msg: &MessageData,
) -> Result<Format, IoError> {
    Ok(match msg.view() {
        MessageDataView::OfFormatWithInfos { a0: fwi } => match ctx {
            None => with_ignore_tags(st, fwi.fmt_().clone()),
            Some(ctx) => {
                let e = EmbedFmt::code(
                    msg_to_interactive_aux_mk_context_info(n_ctx, ctx),
                    fwi.infos().clone(),
                );
                let t = st.push(e);
                Format::tag(t, fwi.fmt_().clone())
            }
        },
        MessageDataView::OfGoal { a0: mvar_id } => match ctx {
            // `"goal " ++ format (mkMVar mvarId)`.
            None => Format::append(
                text("goal "),
                Format::text(expr_calls::dbg_to_string(&Expr::mvar(mvar_id.clone()))),
            ),
            Some(ctx) => {
                let e = EmbedFmt::goal(
                    msg_to_interactive_aux_mk_context_info(n_ctx, ctx),
                    ctx.lctx().clone(),
                    mvar_id.clone(),
                );
                Format::tag(st.push(e), nil())
            }
        },
        MessageDataView::OfWidget { a0: wi, a1: d } => {
            let alt = msg_to_interactive_aux_go(st, n_ctx, ctx, d)?;
            let t = st.push(EmbedFmt::widget(wi.clone(), alt));
            Format::tag(t, nil())
        }
        MessageDataView::WithContext { a0: c, a1: d } => {
            msg_to_interactive_aux_go(st, n_ctx, Some(c), d)?
        }
        MessageDataView::WithNamingContext { a0: n, a1: d } => {
            msg_to_interactive_aux_go(st, n, ctx, d)?
        }
        MessageDataView::Tagged { a1: d, .. } => msg_to_interactive_aux_go(st, n_ctx, ctx, d)?,
        MessageDataView::OfOriginatingSyntax { a1: d, .. } => {
            msg_to_interactive_aux_go(st, n_ctx, ctx, d)?
        }
        MessageDataView::Nest { a0: n, a1: d } => Format::nest(
            Int::of_nat(n),
            msg_to_interactive_aux_go(st, n_ctx, ctx, d)?,
        ),
        MessageDataView::Compose { a0: d1, a1: d2 } => {
            let d1 = msg_to_interactive_aux_go(st, n_ctx, ctx, d1)?;
            let d2 = msg_to_interactive_aux_go(st, n_ctx, ctx, d2)?;
            Format::append(d1, d2)
        }
        MessageDataView::Group { a0: d } => Format::group(
            msg_to_interactive_aux_go(st, n_ctx, ctx, d)?,
            FlattenBehavior::AllOrNone,
        ),
        MessageDataView::Trace {
            data,
            msg: header,
            children,
        } => msg_to_interactive_aux_go_trace(st, n_ctx, ctx, data, header, children)?,
        MessageDataView::OfLazy { f, .. } => {
            let pp = match ctx {
                Some(c) => LOption::some(mk_pp_context(n_ctx, c)),
                None => LOption::none(),
            };
            let dyn_ = support::run_base_io(f, vec![pp.into_obj()]);
            let tn: TypeName<MessageData> = message_data_type_name();
            match dynamic_calls::get_q_impl(&dyn_, &tn).get() {
                Some(m) => msg_to_interactive_aux_go(
                    st,
                    n_ctx,
                    ctx,
                    &MessageData::from_obj(m.clone().into_obj()),
                )?,
                None => {
                    return Err(IoError::user_error(LString::new(
                        "MessageData.ofLazy: expected MessageData in Dynamic",
                    )));
                }
            }
        }
        _ => unreachable!(),
    })
}

/// `TypeName MessageData` (`instTypeNameMessageData`).
fn message_data_type_name() -> TypeName<MessageData> {
    TypeName::from_obj(
        message_calls::INST_TYPE_NAME_MESSAGE_DATA
            .get()
            .clone()
            .into_obj(),
    )
}

/// The `.trace data header children` case of `msgToInteractiveAux.go`.
fn msg_to_interactive_aux_go_trace(
    st: &mut Embeds,
    n_ctx: &NamingContext,
    ctx: Option<&MessageDataContext>,
    data: &TraceData,
    header: &MessageData,
    children: &LArray<MessageData>,
) -> Result<Format, IoError> {
    if matches!(data.cls().view(), NameView::Anonymous) {
        // Sequence of top-level traces collected by `addTraceAsMessages`: not indented, not
        // separated (the client never puts trace nodes on the same line).
        let mut fs = Vec::with_capacity(children.len());
        for c in children.iter() {
            fs.push(msg_to_interactive_aux_go(st, n_ctx, ctx, c)?);
        }
        // `Format.join`: `xs.foldl (· ++ ·) ""`.
        return Ok(fs.into_iter().fold(text(""), Format::append));
    }
    let mut header = Format::nest(
        Int::from_i64(4),
        msg_to_interactive_aux_go(st, n_ctx, ctx, header)?,
    );
    if let Some(r) = data.result_q().get() {
        // `f!"{r.toEmoji} {header}"`.
        let emoji = message_calls::to_emoji(r.get() as u8);
        header = Format::append(Format::append(Format::text(emoji), text(" ")), header);
    }
    if data.start_time() != 0.0 {
        // `f!"[{data.stopTime - data.startTime}] {header}"`.
        let d = float_to_string(data.stop_time() - data.start_time());
        header = Format::append(
            Format::append(Format::append(text("["), Format::text(d)), text("] ")),
            header,
        );
    }
    let nodes: StrictOrLazy<LArray<Format>, LArray<MessageData>> =
        if data.collapsed() && !children.is_empty() {
            let wrapped: Vec<MessageData> = children
                .iter()
                .map(|child| {
                    let c = match ctx {
                        Some(ctx) => MessageData::with_context(ctx.clone(), child.clone()),
                        None => child.clone(),
                    };
                    MessageData::with_naming_context(n_ctx.clone(), c)
                })
                .collect();
            let def = message_calls::MAX_TRACE_CHILDREN.get();
            let block_size = match ctx {
                Some(c) => support::get_nat(c.opts(), def.name(), def.def_value()),
                None => def.def_value().clone(),
            };
            let block_size = block_size.to_u64().map_or(usize::MAX, |n| n as usize);
            let chopped = msg_to_interactive_aux_chop_up_children(data.cls(), block_size, &wrapped);
            StrictOrLazy::lazy(LArray::from_vec(chopped))
        } else {
            let mut fs = Vec::with_capacity(children.len());
            for c in children.iter() {
                fs.push(msg_to_interactive_aux_go(st, n_ctx, ctx, c)?);
            }
            StrictOrLazy::strict(LArray::from_vec(fs))
        };
    let e = EmbedFmt::trace(data.cls().clone(), header, data.collapsed(), nodes);
    Ok(Format::tag(st.push(e), nil()))
}

lean_obj::import! {
    /// `Float.toString`.
    fn float_to_string(a: f64) -> LString = "lean_float_to_string";
}

/// `Lean.Widget.msgToInteractiveAux.chopUpChildren cls blockSize children`: the children after
/// the first `blockSize` moved into nested "more" nodes.
fn msg_to_interactive_aux_chop_up_children(
    cls: &Name,
    block_size: usize,
    children: &[MessageData],
) -> Vec<MessageData> {
    // `+ 1` to make it idempotent.
    if block_size > 0 && children.len() > block_size.saturating_add(1) {
        let more =
            msg_to_interactive_aux_chop_up_children(cls, block_size, &children[block_size..]);
        let mut out: Vec<MessageData> = children[..block_size].to_vec();
        let data = TraceData::mk(
            cls.clone(),
            LOption::none(),
            0.0,
            0.0,
            true,
            LString::new(""),
        );
        // `f!"{children.size - blockSize} more entries..."`, as a message.
        let n = (children.len() - block_size).to_string();
        let f = Format::append(Format::text(LString::new(&n)), text(" more entries..."));
        out.push(MessageData::trace(
            data,
            message_calls::of_format(f),
            LArray::from_vec(more),
        ));
        out
    } else {
        children.to_vec()
    }
}

/// `default : InteractiveMessage` (`text ""`).
fn tt_default() -> InteractiveMessage {
    TaggedText::text(LString::new(""))
}

/// `Lean.Widget.msgToInteractive msgData hasWidgets indent` (IO): the message as interactive
/// text; without widget support, plain text.
pub fn msg_to_interactive(
    msg_data: MessageData,
    has_widgets: bool,
    indent: Nat,
) -> Result<InteractiveMessage, IoError> {
    if !has_widgets {
        let f = message_calls::format(msg_data, LOption::none());
        let tt = pretty_tagged(f, Nat::small(0), &Nat::small(120));
        return Ok(strip_rewrite(&tt));
    }
    let r = Prod::<Format, LArray<EmbedFmt>>::from_obj(msg_to_interactive_aux(msg_data)?);
    let (fmt, embeds) = r.view();
    fmt_to_tt(embeds, fmt.clone(), indent)
}

/// `tt.rewrite fun _ tt => .text tt.stripTags`.
fn strip_rewrite(tt: &TaggedText<Prod<Nat, Nat>>) -> InteractiveMessage {
    match tt.view() {
        TaggedTextView::Text { a0: s } => TaggedText::text(s.clone()),
        TaggedTextView::Append { a0: as_ } => {
            TaggedText::append(as_.iter().map(strip_rewrite).collect())
        }
        TaggedTextView::Tag { a1: a, .. } => {
            TaggedText::text(strip_tags(TaggedText::from_obj(a.clone().into_obj())))
        }
        _ => unreachable!(),
    }
}

/// `Lean.Widget.msgToInteractive.fmtToTT embeds fmt indent` (IO): `fmt` pretty-printed from
/// `indent`, each tag replaced by its embed.
pub fn msg_to_interactive_fmt_to_tt(
    embeds: LArray<EmbedFmt>,
    fmt: Format,
    indent: Nat,
) -> Result<InteractiveMessage, IoError> {
    fmt_to_tt(&embeds, fmt, indent)
}

fn fmt_to_tt(
    embeds: &LArray<EmbedFmt>,
    fmt: Format,
    indent: Nat,
) -> Result<InteractiveMessage, IoError> {
    let tt = pretty_tagged(fmt, indent.clone(), &Nat::small(120));
    fmt_rewrite(embeds, &indent, &tt)
}

fn fmt_rewrite(
    embeds: &LArray<EmbedFmt>,
    indent: &Nat,
    tt: &TaggedText<Prod<Nat, Nat>>,
) -> Result<InteractiveMessage, IoError> {
    match tt.view() {
        TaggedTextView::Text { a0: s } => Ok(TaggedText::text(s.clone())),
        TaggedTextView::Append { a0: as_ } => {
            let mut out = Vec::with_capacity(as_.len());
            for a in as_.iter() {
                out.push(fmt_rewrite(embeds, indent, a)?);
            }
            Ok(TaggedText::append(LArray::from_vec(out)))
        }
        TaggedTextView::Tag { a0: nc, a1: sub } => {
            let (n, col) = nc.view();
            let e = embed_at(embeds, n);
            match e.view() {
                EmbedFmtView::Code { ctx, infos } => {
                    let c = tag_code_infos(
                        ctx.clone(),
                        infos.clone().into_obj(),
                        TaggedText::from_obj(sub.clone().into_obj()),
                    );
                    Ok(TaggedText::tag(MsgEmbed::expr(c), tt_default()))
                }
                EmbedFmtView::Goal { ctx, lctx, g } => {
                    let g = g.clone();
                    let act = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(
                        0,
                        move |m, _| {
                            goal_to_interactive(m, g.clone())
                                .map(Value::into_obj)
                                .map_err(Value::into_obj)
                        },
                    );
                    let goal: lean_types::lean::widget::interactive_goal::InteractiveGoal =
                        info_main::context_info_run_meta_m(
                            ctx.clone(),
                            lctx.clone(),
                            act.into_obj(),
                        )?;
                    Ok(TaggedText::tag(MsgEmbed::goal(goal), tt_default()))
                }
                EmbedFmtView::Widget { wi, alt } => {
                    let alt = fmt_to_tt(embeds, alt.clone(), col.clone())?;
                    Ok(TaggedText::tag(
                        MsgEmbed::widget(wi.clone(), alt),
                        tt_default(),
                    ))
                }
                EmbedFmtView::Trace {
                    cls,
                    msg,
                    collapsed,
                    children,
                } => {
                    // Absolute column: the request's indentation (a nested lazy trace request)
                    // plus the offset inside `fmt`.
                    let col = indent.add(col);
                    let col2 = col.add(&Nat::small(2));
                    let children = match children.view() {
                        StrictOrLazyView::Lazy { a0: cs } => {
                            let mut refs = Vec::with_capacity(cs.len());
                            for c in cs.iter() {
                                refs.push(
                                    lean_types::lean::server::rpc::basic::WithRpcRef::from_obj(
                                        with_rpc_ref_mk(c.clone().into_obj()).into_obj(),
                                    ),
                                );
                            }
                            let ltc = LazyTraceChildren::mk(col2, LArray::from_vec(refs));
                            StrictOrLazy::lazy(
                                lean_types::lean::server::rpc::basic::WithRpcRef::from_obj(
                                    with_rpc_ref_mk(ltc.into_obj()).into_obj(),
                                ),
                            )
                        }
                        StrictOrLazyView::Strict { a0: cs } => {
                            let mut out = Vec::with_capacity(cs.len());
                            for c in cs.iter() {
                                out.push(fmt_to_tt(embeds, c.clone(), col2.clone())?);
                            }
                            StrictOrLazy::strict(LArray::from_vec(out))
                        }
                        _ => unreachable!(),
                    };
                    let msg = fmt_to_tt(embeds, msg.clone(), col)?;
                    Ok(TaggedText::tag(
                        MsgEmbed::trace(indent.clone(), cls.clone(), msg, collapsed, children),
                        tt_default(),
                    ))
                }
                EmbedFmtView::IgnoreTags => Ok(TaggedText::text(strip_tags(TaggedText::from_obj(
                    sub.clone().into_obj(),
                )))),
                _ => unreachable!(),
            }
        }
        _ => unreachable!(),
    }
}

/// `embeds[n]!`.
fn embed_at(embeds: &LArray<EmbedFmt>, n: &Nat) -> EmbedFmt {
    match n.to_u64().and_then(|i| embeds.get(i as usize)) {
        Some(e) => e.clone(),
        None => {
            let msg = lean_calls::init::util::mk_panic_message_with_decl(
                &LString::new("Init.GetElem"),
                &LString::new("getElem!"),
                Nat::small(0),
                Nat::small(0),
                &LString::new("index out of bounds"),
            );
            lean_calls::init::prelude::panic_core::<EmbedFmt>(
                &lean_types::init::prelude::Inhabited::from_obj(EmbedFmt::ignore_tags().into_obj()),
                msg,
            )
        }
    }
}

/// `Lean.Widget.msgToInteractiveDiagnostic text m hasWidgets` (BaseIO): the message as an LSP
/// diagnostic with an interactive message.
pub fn msg_to_interactive_diagnostic(
    text: FileMap,
    m: BaseMessage<MessageData>,
    has_widgets: bool,
) -> DiagnosticWith<InteractiveMessage> {
    let text = &text;
    let low: LspPosition = utf16::lean_pos_to_lsp_pos(text.clone(), m.pos().clone());
    let full_high = utf16::lean_pos_to_lsp_pos(
        text.clone(),
        m.end_pos()
            .get()
            .cloned()
            .unwrap_or_else(|| m.pos().clone()),
    );
    let high = match m.end_pos().get() {
        Some(end_pos) => {
            // Truncate messages that are more than one line long: a workaround to avoid big
            // blocks of red squiggly lines in VS Code.
            let end_pos = if !m.keep_full_range() && end_pos.line() > m.pos().line() {
                Position::mk(m.pos().line().add(&Nat::small(1)), Nat::small(0))
            } else {
                end_pos.clone()
            };
            utf16::lean_pos_to_lsp_pos(text.clone(), end_pos)
        }
        None => low.clone(),
    };
    let range = Range::mk(low.clone(), high);
    let full_range = Range::mk(low, full_high);
    let severity = match m.severity() {
        MessageSeverity::Information => DiagnosticSeverity::Information,
        MessageSeverity::Warning => DiagnosticSeverity::Warning,
        MessageSeverity::Error => DiagnosticSeverity::Error,
    };
    let is_silent = if m.is_silent() {
        LOption::some(Boxed::new(true))
    } else {
        LOption::none()
    };
    static SOURCE: LeanLazy<LString> = LeanLazy::new(|| LString::new("Lean 4"));
    let tags = if deprecated_calls::is_deprecation_warning(m.data().clone()) {
        LOption::some(LArray::from_vec(vec![Boxed::new(
            DiagnosticTag::Deprecated,
        )]))
    } else if unused_calls::is_unused_variable_warning(m.data().clone()) {
        LOption::some(LArray::from_vec(vec![Boxed::new(
            DiagnosticTag::Unnecessary,
        )]))
    } else {
        LOption::none()
    };
    let lean_tags = if has_tag(&m, unsolved_goals_name()) {
        LOption::some(LArray::from_vec(vec![Boxed::new(
            LeanDiagnosticTag::UnsolvedGoals,
        )]))
    } else if has_tag(&m, goals_accomplished_name()) {
        LOption::some(LArray::from_vec(vec![Boxed::new(
            LeanDiagnosticTag::GoalsAccomplished,
        )]))
    } else {
        LOption::none()
    };
    let message = match msg_to_interactive(m.data().clone(), has_widgets, Nat::small(0)) {
        Ok(msg) => msg,
        Err(ex) => {
            let s = lean_calls::init::system::io_error::to_string(ex);
            TaggedText::text(LString::new(&format!(
                "[error when printing message: {}]",
                s.as_str()
            )))
        }
    };
    let kind = message_calls::message_kind(&m);
    let code = match message_calls::error_name_of_kind_q(&kind).get() {
        Some(n) => LOption::some(DiagnosticCode::string(support::name_to_string(n))),
        None => LOption::none(),
    };
    DiagnosticWith::mk(
        range,
        LOption::some(full_range),
        LOption::some(Boxed::new(severity)),
        is_silent,
        code,
        LOption::some(SOURCE.get().clone()),
        message,
        tags,
        lean_tags,
        LOption::none(),
        LOption::none(),
    )
}

fn unsolved_goals_name() -> &'static Name {
    static N: LeanLazy<Name> = LeanLazy::new(|| support::name(&["Tactic", "unsolvedGoals"]));
    N.get()
}

fn goals_accomplished_name() -> &'static Name {
    static N: LeanLazy<Name> = LeanLazy::new(|| support::name(&["goalsAccomplished"]));
    N.get()
}

/// `m.data.hasTag (· == n)`.
fn has_tag(m: &BaseMessage<MessageData>, n: &'static Name) -> bool {
    let p = Closure::from_fn(1, move |a| support::of_bool(Name::cast_ref(&a[0]) == n));
    message_calls::has_tag(p.into_obj(), m.data().clone())
}

#[allow(dead_code)]
fn _unused(_: Obj) -> Result<Obj, Obj> {
    decode_est_out(Obj::boxed(0))
}

/// `Lean.Widget.msgToInteractiveAux.go nCtx ctx? msg` in `MsgFmtM` (the embeds so far given and
/// returned).
pub fn msg_to_interactive_aux_go_export(
    n_ctx: NamingContext,
    ctx_q: LOption<MessageDataContext>,
    msg: MessageData,
    st: LArray<EmbedFmt>,
) -> Result<Prod<Format, LArray<EmbedFmt>>, IoError> {
    let mut embeds = Embeds(st.iter().cloned().collect());
    let f = msg_to_interactive_aux_go(&mut embeds, &n_ctx, ctx_q.get(), &msg)?;
    Ok(Prod::new(f, LArray::from_vec(embeds.0)))
}

/// `Lean.Widget.msgToInteractiveAux.pushEmbed e` in `MsgFmtM`: the embed's index.
pub fn msg_to_interactive_aux_push_embed(
    e: EmbedFmt,
    st: LArray<EmbedFmt>,
) -> Result<Prod<Nat, LArray<EmbedFmt>>, IoError> {
    let n = Nat::small(st.len());
    Ok(Prod::new(n, st.push(e)))
}

/// `Lean.Widget.msgToInteractiveAux.withIgnoreTags fmt` in `MsgFmtM`.
pub fn msg_to_interactive_aux_with_ignore_tags(
    fmt: Format,
    st: LArray<EmbedFmt>,
) -> Result<Prod<Format, LArray<EmbedFmt>>, IoError> {
    let n = Nat::small(st.len());
    Ok(Prod::new(
        Format::tag(n, fmt),
        st.push(EmbedFmt::ignore_tags()),
    ))
}

// The module's constants and instances, built here (spec 002 FR16).

lean_obj::import! {
    pap fn msg_embed_enc_pap() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1_" / 2;
    pap fn msg_embed_dec_pap() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1____boxed" / 2;
}

/// `Lean.Widget.instRpcEncodableMsgEmbed` (`deriving RpcEncodable`).
pub fn inst_rpc_encodable_msg_embed() -> lean_types::lean::server::rpc::basic::RpcEncodable<
    lean_types::lean::widget::interactive_diagnostic::MsgEmbed,
> {
    crate::support::rpc_encodable(msg_embed_enc_pap(), msg_embed_dec_pap())
}

/// `Lean.Widget.instTypeNameInteractiveMessage` (`deriving TypeName` on the `InteractiveMessage`
/// abbreviation: its name).
pub fn inst_type_name_interactive_message() -> lean_types::init::dynamic::TypeName<
    lean_types::lean::widget::tagged_text::TaggedText<
        lean_types::lean::widget::interactive_diagnostic::MsgEmbed,
    >,
> {
    lean_types::init::dynamic::TypeName::from_obj(
        crate::support::name(&["Lean", "Widget", "InteractiveMessage"]).into_obj(),
    )
}

/// `Lean.Widget.instTypeNameInteractiveMessage.unsafe_1`: the same name.
pub fn inst_type_name_interactive_message_unsafe_1() -> lean_types::init::dynamic::TypeName<
    lean_types::lean::widget::tagged_text::TaggedText<
        lean_types::lean::widget::interactive_diagnostic::MsgEmbed,
    >,
> {
    inst_type_name_interactive_message()
}

/// `Lean.Widget.instTypeNameLazyTraceChildren` (`deriving TypeName`).
pub fn inst_type_name_lazy_trace_children() -> lean_types::init::dynamic::TypeName<
    lean_types::lean::widget::interactive_diagnostic::LazyTraceChildren,
> {
    lean_types::init::dynamic::TypeName::from_obj(
        crate::support::name(&["Lean", "Widget", "LazyTraceChildren"]).into_obj(),
    )
}

/// `Lean.Widget.instInhabitedEmbedFmt.default` (`deriving Inhabited`: the first inhabited
/// constructor, `.trace default default default (.strict #[])`).
pub fn inst_inhabited_embed_fmt_default()
-> lean_types::lean::widget::interactive_diagnostic::EmbedFmt {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::widget::interactive_diagnostic::{
        EmbedFmt, EmbedFmtApi as _, StrictOrLazy, StrictOrLazyApi as _,
    };
    EmbedFmt::trace(
        lean_types::init::prelude::Name::anonymous(),
        Format::nil(),
        false,
        StrictOrLazy::strict(lean_obj::LArray::new()),
    )
}

/// `Lean.Widget.instInhabitedEmbedFmt`.
pub fn inst_inhabited_embed_fmt()
-> lean_types::init::prelude::Inhabited<lean_types::lean::widget::interactive_diagnostic::EmbedFmt>
{
    lean_types::init::prelude::Inhabited::from_obj(inst_inhabited_embed_fmt_default().into_obj())
}

/// `Lean.Widget.instInhabitedMsgEmbed.default` (`deriving Inhabited`: `.expr default`, the text
/// `""`).
pub fn inst_inhabited_msg_embed_default()
-> lean_types::lean::widget::interactive_diagnostic::MsgEmbed {
    use lean_types::lean::widget::interactive_diagnostic::{MsgEmbed, MsgEmbedApi as _};
    use lean_types::lean::widget::tagged_text::{TaggedText, TaggedTextApi as _};
    MsgEmbed::expr(TaggedText::text(lean_obj::LString::new("")))
}

/// `Lean.Widget.instInhabitedMsgEmbed`.
pub fn inst_inhabited_msg_embed()
-> lean_types::init::prelude::Inhabited<lean_types::lean::widget::interactive_diagnostic::MsgEmbed>
{
    lean_types::init::prelude::Inhabited::from_obj(inst_inhabited_msg_embed_default().into_obj())
}

lean_obj::import! {
    pap fn strict_or_lazy_enc_pap(a: lean_obj::Obj, b: lean_obj::Obj, ia: lean_obj::Obj, ib: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1_" / 6;
    pap fn strict_or_lazy_dec_pap(a: lean_obj::Obj, b: lean_obj::Obj, ia: lean_obj::Obj, ib: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____boxed" / 6;
    pap fn diagnostic_with_enc_pap(a: lean_obj::Obj, ia: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableDiagnosticWith_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_" / 4;
    pap fn diagnostic_with_dec_pap(a: lean_obj::Obj, ia: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableDiagnosticWith_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed" / 4;
}

/// `Lean.Widget.instInhabitedStrictOrLazy.default` (`deriving Inhabited`: `.strict default`).
pub fn inst_inhabited_strict_or_lazy_default(
    inst: lean_types::init::prelude::Inhabited<lean_obj::Obj>,
) -> lean_types::lean::widget::interactive_diagnostic::StrictOrLazy<lean_obj::Obj, lean_obj::Obj> {
    use lean_types::lean::widget::interactive_diagnostic::{StrictOrLazy, StrictOrLazyApi as _};
    StrictOrLazy::strict(lean_obj::Value::into_obj(inst))
}

/// `Lean.Widget.instInhabitedStrictOrLazy`.
pub fn inst_inhabited_strict_or_lazy(
    inst: lean_types::init::prelude::Inhabited<lean_obj::Obj>,
) -> lean_types::init::prelude::Inhabited<
    lean_types::lean::widget::interactive_diagnostic::StrictOrLazy<lean_obj::Obj, lean_obj::Obj>,
> {
    lean_types::init::prelude::Inhabited::from_obj(lean_obj::Value::into_obj(
        inst_inhabited_strict_or_lazy_default(inst),
    ))
}

/// `Lean.Widget.instRpcEncodableStrictOrLazy` (`deriving RpcEncodable`).
pub fn inst_rpc_encodable_strict_or_lazy(
    ia: lean_types::lean::server::rpc::basic::RpcEncodable<lean_obj::Obj>,
    ib: lean_types::lean::server::rpc::basic::RpcEncodable<lean_obj::Obj>,
) -> lean_types::lean::server::rpc::basic::RpcEncodable<
    lean_types::lean::widget::interactive_diagnostic::StrictOrLazy<lean_obj::Obj, lean_obj::Obj>,
> {
    let (ia, ib) = (lean_obj::Value::into_obj(ia), lean_obj::Value::into_obj(ib));
    let e = || lean_obj::Obj::boxed(0);
    crate::support::rpc_encodable(
        strict_or_lazy_enc_pap(e(), e(), ia.clone(), ib.clone()),
        strict_or_lazy_dec_pap(e(), e(), ia, ib),
    )
}

/// `Lean.Widget.instRpcEncodableDiagnosticWith` (`deriving RpcEncodable`).
pub fn inst_rpc_encodable_diagnostic_with(
    ia: lean_types::lean::server::rpc::basic::RpcEncodable<lean_obj::Obj>,
) -> lean_types::lean::server::rpc::basic::RpcEncodable<
    lean_types::lean::data::lsp::diagnostics::DiagnosticWith<lean_obj::Obj>,
> {
    let ia = lean_obj::Value::into_obj(ia);
    crate::support::rpc_encodable(
        diagnostic_with_enc_pap(lean_obj::Obj::boxed(0), ia.clone()),
        diagnostic_with_dec_pap(lean_obj::Obj::boxed(0), ia),
    )
}

/// `Lean.Widget.instInhabitedStrictOrLazy._redArg`.
pub fn inst_inhabited_strict_or_lazy_red_arg(inst: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::Value::into_obj(inst_inhabited_strict_or_lazy(lean_obj::Value::from_obj(
        inst,
    )))
}

/// `Lean.Widget.instInhabitedStrictOrLazy.default._redArg`.
pub fn inst_inhabited_strict_or_lazy_default_red_arg(inst: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::Value::into_obj(inst_inhabited_strict_or_lazy_default(
        lean_obj::Value::from_obj(inst),
    ))
}
