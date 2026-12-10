//! Lean/Message.lean: `inlineExpr` and `inlineExprTrailing`, whose `.lazy` messages close over
//! the expression with Lean's own lambdas (exported from here, so the closures are ordinary Lean
//! closures), and `MessageData.ofExpr`'s `hasSyntheticSorry` lambda they share.

use super::message::{indent_d, message_of_format};
use super::message_format::message_lazy;
use lean_obj::closure::Closure;
use lean_obj::{LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::lean::data::pp_context::PPContext;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::lean::metavar_context::MetavarContext;
use lean_types::prelude::*;

lean_obj::import! {
    /// `inlineExpr e maxInlineLength`'s rendering, over `e` and `maxInlineLength`.
    pap fn inline_lam_0_pap(e: Obj, max: Obj) -> Closure = "l_Lean_inlineExpr___lam__0___boxed" / 4;
    /// `inlineExpr e`'s message without a context, over `e`.
    pap fn inline_lam_2_pap(e: Obj) -> Closure = "l_Lean_inlineExpr___lam__2___boxed" / 3;
    /// `inlineExprTrailing e maxInlineLength`'s rendering, over `e` and `maxInlineLength`.
    pap fn trailing_lam_0_pap(e: Obj, max: Obj) -> Closure = "l_Lean_inlineExprTrailing___lam__0___boxed" / 4;
    /// `inlineExprTrailing e`'s message without a context, over `e`.
    pap fn trailing_lam_2_pap(e: Obj) -> Closure = "l_Lean_inlineExprTrailing___lam__2___boxed" / 3;
    /// `fun mctx => (instantiateMVarsCore mctx e).1.hasSyntheticSorry`, over `e`.
    pap fn of_expr_lam_0_pap(e: Obj) -> Closure = "l_Lean_MessageData_ofExpr___lam__0___boxed" / 2;
}

fn text(s: &str) -> MessageData {
    message_of_format(Format::text(LString::new(s)))
}

// The closed terms (spec 002 FR16).
static OPEN: LeanLazy<MessageData> = LeanLazy::new(|| text(" `"));
static CLOSE_SPACE: LeanLazy<MessageData> = LeanLazy::new(|| text("` "));
static CLOSE: LeanLazy<MessageData> = LeanLazy::new(|| text("`"));
static NEWLINE: LeanLazy<MessageData> = LeanLazy::new(|| text("\n"));

/// `render.positions.length > maxInlineLength || render.any (· == '\n')`.
fn too_long(render: &LString, max: &Nat) -> bool {
    let s = render.as_str();
    let n = Nat::from_u64(s.chars().count() as u64);
    *max < n || s.contains('\n')
}

/// `" `" ++ msg ++ close`.
fn quoted(msg: MessageData, close: &MessageData) -> MessageData {
    MessageData::compose(MessageData::compose(OPEN.get().clone(), msg), close.clone())
}

/// The exported lambdas.
pub mod lambdas {
    use super::*;

    fn render(e: Obj, max: &Obj, ctx: &Obj, trailing: bool) -> MessageData {
        let msg = super::super::message_format::of_expr_port(Expr::from_obj(e));
        let r =
            lean_calls::lean::message::format_expensively(PPContext::cast_ref(ctx), msg.clone());
        if too_long(&r, Nat::cast_ref(max)) {
            if trailing {
                indent_d(msg)
            } else {
                MessageData::compose(indent_d(msg), NEWLINE.get().clone())
            }
        } else if trailing {
            quoted(msg, CLOSE.get())
        } else {
            quoted(msg, CLOSE_SPACE.get())
        }
    }

    /// `inlineExpr`'s `fun ctx => do …` (BaseIO).
    pub fn inline_lam_0(e: Obj, max: &Obj, ctx: &Obj) -> Obj {
        render(e, max, ctx, false).into_obj()
    }

    /// `inlineExpr`'s `fun () => return " `" ++ MessageData.ofExpr e ++ "` "` (BaseIO).
    pub fn inline_lam_2(e: Obj, _unit: Obj) -> Obj {
        quoted(
            super::super::message_format::of_expr_port(Expr::from_obj(e)),
            CLOSE_SPACE.get(),
        )
        .into_obj()
    }

    /// `inlineExprTrailing`'s `fun ctx => do …` (BaseIO).
    pub fn trailing_lam_0(e: Obj, max: &Obj, ctx: &Obj) -> Obj {
        render(e, max, ctx, true).into_obj()
    }

    /// `inlineExprTrailing`'s `fun () => return " `" ++ MessageData.ofExpr e ++ "`"` (BaseIO).
    pub fn trailing_lam_2(e: Obj, _unit: Obj) -> Obj {
        quoted(
            super::super::message_format::of_expr_port(Expr::from_obj(e)),
            CLOSE.get(),
        )
        .into_obj()
    }

    /// `MessageData.ofExpr`'s `fun mctx => (instantiateMVarsCore mctx e).1.hasSyntheticSorry`.
    pub fn of_expr_lam_0(e: Obj, mctx: Obj) -> u8 {
        let r = lean_calls::lean::metavar_context::instantiate_m_vars_core(
            MetavarContext::from_obj(mctx),
            Expr::from_obj(e),
        );
        crate::util::sorry::has_synthetic_sorry(r.fst()) as u8
    }
}

/// `inlineExpr e maxInlineLength`.
pub fn inline_expr(e: Expr, max: Nat) -> MessageData {
    message_lazy(
        inline_lam_0_pap(e.clone().into_obj(), max.into_obj()).into_obj(),
        of_expr_lam_0_pap(e.clone().into_obj()).into_obj(),
        inline_lam_2_pap(e.into_obj()).into_obj(),
    )
}

/// `inlineExprTrailing e maxInlineLength`.
pub fn inline_expr_trailing(e: Expr, max: Nat) -> MessageData {
    message_lazy(
        trailing_lam_0_pap(e.clone().into_obj(), max.into_obj()).into_obj(),
        of_expr_lam_0_pap(e.clone().into_obj()).into_obj(),
        trailing_lam_2_pap(e.into_obj()).into_obj(),
    )
}

/// `MessageData.withExprHover` and the monad-generic `withExprHoverM`, `addMessageContextPartial`
/// and `addMessageContextFull` (Lean/Message.lean).
pub mod hover {
    use super::*;
    use lean_containers::TreeMapExt;
    use lean_types::init::prelude::{Monad, Name, Syntax};
    use lean_types::lean::elab::info_tree::types::{
        DelabTermInfo, DelabTermInfoApi, ElabInfo, ElabInfoApi, Info, InfoApi, TermInfo,
        TermInfoApi,
    };
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi};
    use lean_types::lean::local_context::{LocalContext, MonadLCtx, MonadLCtxApi};
    use lean_types::lean::metavar_context::{MonadMCtx, MonadMCtxApi};
    use lean_types::lean::util::pp_ext::{FormatWithInfos, FormatWithInfosApi};
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use std::rc::Rc;

    lean_obj::import! {
        /// `withExprHover`'s `fun _ => pure docString`, over the doc string.
        pap fn doc_lam_0_pap(doc: Obj) -> Closure = "l_Lean_MessageData_withExprHover___lam__0___boxed" / 3;
    }

    /// `{ elaborator := `Delab.withExprHover, stx := .missing }`, a closed term.
    static ELAB_INFO: LeanLazy<ElabInfo> = LeanLazy::new(|| {
        ElabInfo::mk(
            Name::str(
                Name::str(Name::anonymous(), LString::new("Delab")),
                LString::new("withExprHover"),
            ),
            Syntax::missing(),
        )
    });

    /// `withExprHover`'s `_lam_0`: `fun _ => pure doc` (IO).
    pub fn doc_lam_0(doc: Obj, _ctx: &Obj) -> Obj {
        doc
    }

    /// `MessageData.withExprHover fmt expr lctx location? docString? mkDocString? explicit`: `fmt`
    /// tagged with a delaborator term info for `expr` (its hover).
    pub fn with_expr_hover(
        fmt: Format,
        expr: Expr,
        lctx: LocalContext,
        location_q: lean_types::Option<
            lean_types::lean::data::declaration_range::DeclarationLocation,
        >,
        doc_string_q: lean_types::Option<LString>,
        mk_doc_string_q: lean_types::Option<Obj>,
        explicit: bool,
    ) -> MessageData {
        let term_info = TermInfo::mk(
            ELAB_INFO.get().clone(),
            lctx,
            lean_types::Option::from_option(None),
            expr,
            false,
            false,
        );
        // `mkDocString? <|> docString?.map (fun _ => pure ·)`
        let mk_doc = match mk_doc_string_q.get() {
            Some(_) => mk_doc_string_q.clone(),
            None => match doc_string_q.get() {
                Some(d) => lean_types::Option::from_option(Some(
                    doc_lam_0_pap(d.clone().into_obj()).into_obj(),
                )),
                None => lean_types::Option::from_option(None),
            },
        };
        let info =
            Info::of_delab_term_info(DelabTermInfo::mk(term_info, location_q, mk_doc, explicit));
        // `.ofList [(0, info)]`
        let infos: TreeMap<Nat, Info> =
            TreeMap::empty().insert(|a: &Nat, b: &Nat| a.cmp(b), Nat::small(0), info);
        MessageData::of_format_with_infos(FormatWithInfos::mk(
            Format::tag(Nat::small(0), fmt),
            infos,
        ))
    }

    /// `withExprHoverM fmt expr lctx? location? docString? mkDocString? explicit` (over the caller's
    /// `Monad` and `MonadLCtx` dictionaries): `lctx?.getDM getLCtx`, then `withExprHover`.
    #[allow(clippy::too_many_arguments)]
    pub fn with_expr_hover_m(
        inst_monad: Monad<Obj>,
        inst_lctx: MonadLCtx<Obj>,
        fmt: Format,
        expr: Expr,
        lctx_q: lean_types::Option<LocalContext>,
        location_q: lean_types::Option<
            lean_types::lean::data::declaration_range::DeclarationLocation,
        >,
        doc_string_q: lean_types::Option<LString>,
        mk_doc_string_q: lean_types::Option<Obj>,
        explicit: bool,
    ) -> Obj {
        let d = Rc::new(crate::monad::Dict::new(&inst_monad));
        let k = move |lctx: Obj| {
            with_expr_hover(
                fmt.clone(),
                expr.clone(),
                LocalContext::from_obj(lctx),
                location_q.clone(),
                doc_string_q.clone(),
                mk_doc_string_q.clone(),
                explicit,
            )
            .into_obj()
        };
        match lctx_q.get() {
            Some(lctx) => d.pure(k(lctx.clone().into_obj())),
            None => {
                let d2 = d.clone();
                d.bind(inst_lctx.get_l_ctx().clone(), move |lctx| d2.pure(k(lctx)))
            }
        }
    }

    /// `addMessageContextPartial msgData` (over the caller's `Monad`, `MonadEnv` and
    /// `MonadOptions` dictionaries): the environment (dependency recording off) and the options
    /// as the message's context.
    pub fn add_message_context_partial(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: lean_types::lean::data::options::MonadOptions<Obj>,
        msg: MessageData,
    ) -> Obj {
        use lean_types::lean::data::options::MonadOptionsApi;
        let d = Rc::new(crate::monad::Dict::new(&inst_monad));
        let (d2, d3) = (d.clone(), d.clone());
        let get_opts = inst_opts.get_options_unrestricted().clone();
        d.bind(inst_env.get_env().clone(), move |env| {
            let env =
                lean_calls::lean::environment::set_recording_deps(Value::from_obj(env), false);
            let (d3, msg) = (d3.clone(), msg.clone());
            d2.bind(get_opts.clone(), move |opts| {
                d3.pure(
                    with_context(
                        env.clone(),
                        mctx_empty(),
                        lean_calls::lean::local_context::EMPTY.get().clone(),
                        Value::from_obj(opts),
                        msg.clone(),
                    )
                    .into_obj(),
                )
            })
        })
    }

    /// `addMessageContextFull msgData`: the environment, metavariable and local contexts and the
    /// options as the message's context.
    pub fn add_message_context_full(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        inst_lctx: MonadLCtx<Obj>,
        inst_opts: lean_types::lean::data::options::MonadOptions<Obj>,
        msg: MessageData,
    ) -> Obj {
        use lean_types::lean::data::options::MonadOptionsApi;
        let d = Rc::new(crate::monad::Dict::new(&inst_monad));
        let get_mctx = inst_mctx.get_m_ctx().clone();
        let get_lctx = inst_lctx.get_l_ctx().clone();
        let get_opts = inst_opts.get_options_unrestricted().clone();
        let d1 = d.clone();
        d.bind(inst_env.get_env().clone(), move |env| {
            let env =
                lean_calls::lean::environment::set_recording_deps(Value::from_obj(env), false);
            let (d2, get_lctx, get_opts, msg) =
                (d1.clone(), get_lctx.clone(), get_opts.clone(), msg.clone());
            d1.bind(get_mctx.clone(), move |mctx| {
                let (d3, env, get_opts, msg) =
                    (d2.clone(), env.clone(), get_opts.clone(), msg.clone());
                d2.bind(get_lctx.clone(), move |lctx| {
                    let (d4, env, mctx, msg) = (d3.clone(), env.clone(), mctx.clone(), msg.clone());
                    d3.bind(get_opts.clone(), move |opts| {
                        d4.pure(
                            with_context(
                                env.clone(),
                                Value::from_obj(mctx.clone()),
                                Value::from_obj(lctx.clone()),
                                Value::from_obj(opts),
                                msg.clone(),
                            )
                            .into_obj(),
                        )
                    })
                })
            })
        })
    }

    /// `{}` : `MetavarContext` (its `Inhabited` instance's value).
    fn mctx_empty() -> lean_types::lean::metavar_context::MetavarContext {
        lean_types::lean::metavar_context::MetavarContext::cast_ref(
            lean_calls::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
                .get()
                .as_obj(),
        )
        .clone()
    }

    /// `MessageData.withContext { env, mctx, lctx, opts } msg`.
    fn with_context(
        env: lean_types::lean::environment::LeanEnvironment,
        mctx: lean_types::lean::metavar_context::MetavarContext,
        lctx: LocalContext,
        opts: lean_types::lean::data::options::Options,
        msg: MessageData,
    ) -> MessageData {
        use lean_types::lean::message::{MessageDataContext, MessageDataContextApi};
        MessageData::with_context(MessageDataContext::mk(env, mctx, lctx, opts), msg)
    }
}

/// Small definitions of Lean/Message.lean.
pub mod misc {
    use super::*;
    use lean_types::lean::message::{
        BaseMessage, BaseMessageApi, MessageLog, MessageLogApi, TraceData, TraceDataApi,
    };

    /// `msg.kind`: `msg.data.kind`.
    pub fn message_kind(msg: &BaseMessage<MessageData>) -> lean_types::init::prelude::Name {
        crate::vocab::message::kind(msg.data())
    }

    /// `log.msgs`: the unreported messages.
    pub fn message_log_msgs(
        log: &MessageLog,
    ) -> lean_types::lean::data::persistent_array::PersistentArray<BaseMessage<MessageData>> {
        log.unreported().clone()
    }

    /// `msg.toMessage`: `{ msg with data := msg.data }` (the string as a message).
    pub fn serial_message_to_message(
        msg: lean_types::lean::message::SerialMessage,
    ) -> BaseMessage<MessageData> {
        use lean_types::lean::message::SerialMessageApi;
        let base = msg.to_base_message().clone();
        let data = base.data().clone();
        let msg: BaseMessage<MessageData> = BaseMessage::from_obj(base.into_obj());
        msg.with_data(message_of_format(Format::text(data)))
    }

    /// `toTraceElem e cls`: `.trace { cls } (toMessageData e) #[]`.
    pub fn to_trace_elem(
        inst: lean_types::lean::message::ToMessageData<Obj>,
        e: Obj,
        cls: lean_types::init::prelude::Name,
    ) -> MessageData {
        let data = TraceData::mk(
            cls,
            lean_types::Option::from_option(None),
            0.0,
            0.0,
            true,
            LString::new(""),
        );
        let msg = MessageData::from_obj(Closure::cast_ref(&inst.into_obj()).apply1(e));
        MessageData::trace(data, msg, lean_obj::LArray::new())
    }
}
