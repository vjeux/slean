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
        let r = crate::data::vocab::message_format::format_expensively(
            PPContext::cast_ref(ctx),
            msg.clone(),
        );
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
    #[lean_obj::lean_export("Lean.inlineExpr._lam_0", world, boxed)]
    pub fn inline_lam_0(e: Obj, max: &Obj, ctx: &Obj) -> Obj {
        render(e, max, ctx, false).into_obj()
    }

    /// `inlineExpr`'s `fun () => return " `" ++ MessageData.ofExpr e ++ "` "` (BaseIO).
    #[lean_obj::lean_export("Lean.inlineExpr._lam_2", world, boxed)]
    pub fn inline_lam_2(e: Obj, _unit: Obj) -> Obj {
        quoted(
            super::super::message_format::of_expr_port(Expr::from_obj(e)),
            CLOSE_SPACE.get(),
        )
        .into_obj()
    }

    /// `inlineExprTrailing`'s `fun ctx => do …` (BaseIO).
    #[lean_obj::lean_export("Lean.inlineExprTrailing._lam_0", world, boxed)]
    pub fn trailing_lam_0(e: Obj, max: &Obj, ctx: &Obj) -> Obj {
        render(e, max, ctx, true).into_obj()
    }

    /// `inlineExprTrailing`'s `fun () => return " `" ++ MessageData.ofExpr e ++ "`"` (BaseIO).
    #[lean_obj::lean_export("Lean.inlineExprTrailing._lam_2", world, boxed)]
    pub fn trailing_lam_2(e: Obj, _unit: Obj) -> Obj {
        quoted(
            super::super::message_format::of_expr_port(Expr::from_obj(e)),
            CLOSE.get(),
        )
        .into_obj()
    }

    /// `MessageData.ofExpr`'s `fun mctx => (instantiateMVarsCore mctx e).1.hasSyntheticSorry`.
    #[lean_obj::lean_export("Lean.MessageData.ofExpr._lam_0", boxed)]
    pub fn of_expr_lam_0(e: Obj, mctx: Obj) -> u8 {
        let r = crate::data::vocab::metavar_context::instantiate::instantiate_mvars_core(
            MetavarContext::from_obj(mctx),
            Expr::from_obj(e),
        );
        crate::data::util::sorry::has_synthetic_sorry(r.fst()) as u8
    }
}

/// `inlineExpr e maxInlineLength`'s default length, which Lean's own code never changes.
const MAX_INLINE_LENGTH: usize = 30;

/// `inlineExpr e`.
pub fn inline_expr(e: Expr) -> MessageData {
    inline_expr_within(e, Nat::small(MAX_INLINE_LENGTH))
}

/// `inlineExprTrailing e`.
pub fn inline_expr_trailing(e: Expr) -> MessageData {
    inline_expr_trailing_within(e, Nat::small(MAX_INLINE_LENGTH))
}

/// `inlineExpr e maxInlineLength`.
#[lean_obj::lean_export("Lean.inlineExpr")]
pub fn inline_expr_within(e: Expr, max: Nat) -> MessageData {
    message_lazy(
        inline_lam_0_pap(e.clone().into_obj(), max.into_obj()).into_obj(),
        of_expr_lam_0_pap(e.clone().into_obj()).into_obj(),
        inline_lam_2_pap(e.into_obj()).into_obj(),
    )
}

/// `inlineExprTrailing e maxInlineLength`.
#[lean_obj::lean_export("Lean.inlineExprTrailing")]
pub fn inline_expr_trailing_within(e: Expr, max: Nat) -> MessageData {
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
    use slean_rt::containers::TreeMapExt;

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
    #[lean_obj::lean_export("Lean.MessageData.withExprHover._lam_0", world, boxed)]
    pub fn doc_lam_0(doc: Obj, _ctx: &Obj) -> Obj {
        doc
    }

    /// `MessageData.withExprHover fmt expr lctx location? docString? mkDocString? explicit`: `fmt`
    /// tagged with a delaborator term info for `expr` (its hover).
    #[lean_obj::lean_export("Lean.MessageData.withExprHover", boxed)]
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
    #[lean_obj::lean_export("Lean.MessageData.withExprHoverM", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9), red_arg_boxed)]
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
        let d = crate::data::monad::Dict::new(&inst_monad);
        // The continuation's Lean values are its captures (spec 003 FR13).
        let caps = vec![
            fmt.into_obj(),
            expr.into_obj(),
            location_q.into_obj(),
            doc_string_q.into_obj(),
            mk_doc_string_q.into_obj(),
        ];
        fn k(c: &[Obj], lctx: Obj, explicit: bool) -> Obj {
            with_expr_hover(
                Value::from_obj(c[0].clone()),
                Value::from_obj(c[1].clone()),
                LocalContext::from_obj(lctx),
                Value::from_obj(c[2].clone()),
                Value::from_obj(c[3].clone()),
                Value::from_obj(c[4].clone()),
                explicit,
            )
            .into_obj()
        }
        match lctx_q.get() {
            Some(lctx) => d.pure(k(&caps, lctx.clone().into_obj(), explicit)),
            None => {
                let mut caps = caps;
                caps.push(d.inst());
                d.bind_with(inst_lctx.get_l_ctx().clone(), caps, move |c, lctx| {
                    crate::data::monad::Dict::of(&c[5]).pure(k(c, lctx, explicit))
                })
            }
        }
    }

    /// `addMessageContextPartial msgData` (over the caller's `Monad`, `MonadEnv` and
    /// `MonadOptions` dictionaries): the environment (dependency recording off) and the options
    /// as the message's context.
    #[lean_obj::lean_export("Lean.addMessageContextPartial", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn add_message_context_partial(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_opts: lean_types::lean::data::options::MonadOptions<Obj>,
        msg: MessageData,
    ) -> Obj {
        use crate::data::monad::Dict;
        let d = Dict::new(&inst_monad);
        let get_opts =
            lean_types::lean::data::options::MonadOptionsApi::get_options_unrestricted(&inst_opts)
                .clone();
        let caps = vec![d.inst(), get_opts, msg.into_obj()];
        d.bind_with(inst_env.get_env().clone(), caps, |c, env| {
            let env: lean_types::lean::environment::LeanEnvironment =
                crate::env::environment::set_recording_deps(Value::from_obj(env), false);
            let caps = vec![c[0].clone(), env.into_obj(), c[2].take()];
            Dict::of(&c[0]).bind_with(c[1].take(), caps, |c, opts| {
                Dict::of(&c[0]).pure(
                    with_context(
                        Value::from_obj(c[1].take()),
                        mctx_empty(),
                        crate::lean_globals::lean::local_context::EMPTY
                            .get()
                            .clone(),
                        Value::from_obj(opts),
                        MessageData::cast_ref(&c[2]).clone(),
                    )
                    .into_obj(),
                )
            })
        })
    }

    /// `addMessageContextFull msgData`: the environment, metavariable and local contexts and the
    /// options as the message's context.
    #[lean_obj::lean_export("Lean.addMessageContextFull", erased = [0], red_arg(x1, x2, x3, x4, x5, x6))]
    pub fn add_message_context_full(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_mctx: MonadMCtx<Obj>,
        inst_lctx: MonadLCtx<Obj>,
        inst_opts: lean_types::lean::data::options::MonadOptions<Obj>,
        msg: MessageData,
    ) -> Obj {
        use crate::data::monad::Dict;
        let d = Dict::new(&inst_monad);
        // Captures: `[Monad, getMCtx, getLCtx, getOptions, msg]`, then each step's result.
        let caps = vec![
            d.inst(),
            inst_mctx.get_m_ctx().clone(),
            inst_lctx.get_l_ctx().clone(),
            lean_types::lean::data::options::MonadOptionsApi::get_options_unrestricted(&inst_opts)
                .clone(),
            msg.into_obj(),
        ];
        d.bind_with(inst_env.get_env().clone(), caps, |c, env| {
            let env: lean_types::lean::environment::LeanEnvironment =
                crate::env::environment::set_recording_deps(Value::from_obj(env), false);
            let mut caps = c.to_vec();
            caps.push(env.into_obj());
            Dict::of(&c[0]).bind_with(c[1].clone(), caps, |c, mctx| {
                let mut caps = c.to_vec();
                caps.push(mctx);
                Dict::of(&c[0]).bind_with(c[2].clone(), caps, |c, lctx| {
                    let mut caps = c.to_vec();
                    caps.push(lctx);
                    Dict::of(&c[0]).bind_with(c[3].clone(), caps, |c, opts| {
                        Dict::of(&c[0]).pure(
                            with_context(
                                Value::from_obj(c[5].take()),
                                Value::from_obj(c[6].take()),
                                Value::from_obj(c[7].take()),
                                Value::from_obj(opts),
                                MessageData::cast_ref(&c[4]).clone(),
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
            crate::lean_globals::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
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
    #[lean_obj::lean_export("Lean.Message.kind", boxed)]
    pub fn message_kind(msg: &BaseMessage<MessageData>) -> lean_types::init::prelude::Name {
        crate::data::vocab::message::kind(msg.data())
    }

    /// `log.msgs`: the unreported messages.
    #[lean_obj::lean_export("Lean.MessageLog.msgs", boxed)]
    pub fn message_log_msgs(
        log: &MessageLog,
    ) -> lean_types::lean::data::persistent_array::PersistentArray<BaseMessage<MessageData>> {
        log.unreported().clone()
    }

    /// `msg.toMessage`: `{ msg with data := msg.data }` (the string as a message).
    #[lean_obj::lean_export("Lean.SerialMessage.toMessage")]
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
    #[lean_obj::lean_export("Lean.toTraceElem", erased = [0], red_arg(x1, x2, x3))]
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

/// Lean/Message.lean's coercion and `ToMessageData` instances: closed terms (spec 002 FR16), the
/// compiled code's closures of the functions they wrap, shared as the compiled constants are
/// (`instToMessageDataName` and `MessageData.instCoeName` are one object, and so on).
pub mod insts {
    use super::*;
    lean_obj::import! {
        pap fn of_name_pap() -> Closure = "l_Lean_MessageData_ofName" / 1;
        pap fn of_expr_pap() -> Closure = "l_Lean_MessageData_ofExpr" / 1;
        pap fn of_level_pap() -> Closure = "l_Lean_MessageData_ofLevel" / 1;
        pap fn of_syntax_pap() -> Closure = "l_Lean_MessageData_ofSyntax" / 1;
        pap fn of_format_pap() -> Closure = "l_Lean_MessageData_ofFormat" / 1;
        pap fn of_list_pap() -> Closure = "l_Lean_MessageData_ofList" / 1;
        pap fn string_to_message_data_pap() -> Closure = "l_Lean_stringToMessageData" / 1;
        pap fn message_log_append_pap() -> Closure = "l_Lean_MessageLog_append" / 2;
        pap fn id_pap(alpha: Obj) -> Closure = "l_id___boxed" / 2;
        pap fn comp_pap(a: Obj, b: Obj, c: Obj, f: Obj, g: Obj) -> Closure = "l_Function_comp" / 6;
        pap fn coe_string_lam_0_pap() -> Closure = "l_Lean_MessageData_instCoeString___lam__0" / 1;
        pap fn coe_mvar_id_lam_0_pap() -> Closure = "l_Lean_MessageData_instCoeMVarId___lam__0" / 1;
        pap fn coe_list_expr_lam_0_pap() -> Closure = "l_Lean_MessageData_instCoeListExpr___lam__0" / 1;
        pap fn coe_array_expr_lam_0_pap() -> Closure = "l_Lean_MessageData_instCoeArrayExpr___lam__0___boxed" / 1;
        pap fn coe_option_expr_lam_0_pap() -> Closure = "l_Lean_MessageData_instCoeOptionExpr___lam__0" / 1;
        pap fn to_md_option_expr_lam_0_pap() -> Closure = "l_Lean_instToMessageDataOptionExpr___lam__0" / 1;
        pap fn append_lam_0_pap() -> Closure = "l_Lean_MessageData_instAppend___lam__0" / 2;
        pap fn serial_to_string_lam_0_pap() -> Closure = "l_Lean_SerialMessage_instToString___lam__0" / 1;
    }

    static COE_NAME: LeanLazy<Obj> = LeanLazy::new(|| of_name_pap().into_obj());
    static COE_EXPR: LeanLazy<Obj> = LeanLazy::new(|| of_expr_pap().into_obj());
    static COE_LEVEL: LeanLazy<Obj> = LeanLazy::new(|| of_level_pap().into_obj());
    static COE_SYNTAX: LeanLazy<Obj> = LeanLazy::new(|| of_syntax_pap().into_obj());
    static COE_LIST: LeanLazy<Obj> = LeanLazy::new(|| of_list_pap().into_obj());
    static TO_MD_STRING: LeanLazy<Obj> = LeanLazy::new(|| string_to_message_data_pap().into_obj());
    /// `instCoeString._closed_0`: `fun s => .text s`.
    static COE_STRING_0: LeanLazy<Obj> = LeanLazy::new(|| coe_string_lam_0_pap().into_obj());
    /// `instCoeString._closed_1`: `ofFormat`, also `instToMessageDataFormat`.
    static COE_STRING_1: LeanLazy<Obj> = LeanLazy::new(|| of_format_pap().into_obj());
    /// `instCoeString._closed_2`: `ofFormat ∘ Format.text`.
    static COE_STRING_2: LeanLazy<Obj> = LeanLazy::new(|| {
        comp_pap(
            Obj::boxed(0),
            Obj::boxed(0),
            Obj::boxed(0),
            COE_STRING_1.get().clone(),
            COE_STRING_0.get().clone(),
        )
        .into_obj()
    });
    static COE_MVAR_ID: LeanLazy<Obj> = LeanLazy::new(|| coe_mvar_id_lam_0_pap().into_obj());
    static COE_LIST_EXPR: LeanLazy<Obj> = LeanLazy::new(|| coe_list_expr_lam_0_pap().into_obj());
    static COE_ARRAY_EXPR: LeanLazy<Obj> = LeanLazy::new(|| coe_array_expr_lam_0_pap().into_obj());
    static COE_OPTION_EXPR: LeanLazy<Obj> =
        LeanLazy::new(|| coe_option_expr_lam_0_pap().into_obj());
    static TO_MD_OPTION_EXPR: LeanLazy<Obj> =
        LeanLazy::new(|| to_md_option_expr_lam_0_pap().into_obj());
    /// `instToMessageDataMessageData._closed_0`: `id` (its type erased).
    static TO_MD_MD: LeanLazy<Obj> = LeanLazy::new(|| id_pap(Obj::boxed(0)).into_obj());
    static MD_APPEND: LeanLazy<Obj> = LeanLazy::new(|| append_lam_0_pap().into_obj());
    static LOG_APPEND: LeanLazy<Obj> = LeanLazy::new(|| message_log_append_pap().into_obj());
    static SERIAL_TO_STRING: LeanLazy<Obj> =
        LeanLazy::new(|| serial_to_string_lam_0_pap().into_obj());
    /// `MessageData.nil._closed_0`: `ofFormat .nil`.
    static NIL: LeanLazy<MessageData> = LeanLazy::new(|| message_of_format(Format::nil()));
    /// `instCoeArrayExpr._lam_0._closed_2`: `ofFormat (.text "#[")`.
    static ARRAY_OPEN: LeanLazy<MessageData> =
        LeanLazy::new(|| message_of_format(Format::text(LString::new("#["))));
    /// `instCoeOptionExpr._lam_0._closed_2`: `ofFormat (.text "none")`.
    static NONE_TEXT: LeanLazy<MessageData> =
        LeanLazy::new(|| message_of_format(Format::text(LString::new("none"))));
    /// `instToMessageDataOptionExpr._lam_0._closed_2`: `ofFormat (.text "<not-available>")`.
    static NOT_AVAILABLE: LeanLazy<MessageData> =
        LeanLazy::new(|| message_of_format(Format::text(LString::new("<not-available>"))));
    /// `errorNameSuffix._closed_0`.
    static ERROR_NAME_SUFFIX: LeanLazy<LString> = LeanLazy::new(|| LString::new("_namedError"));

    #[lean_obj::lean_export("Lean.MessageData.instCoeName", module = "Lean.Message")]
    pub fn inst_coe_name() -> Obj {
        COE_NAME.get().clone()
    }
    #[lean_obj::lean_export("Lean.instToMessageDataName", module = "Lean.Message")]
    pub fn inst_to_message_data_name() -> Obj {
        COE_NAME.get().clone()
    }
    #[lean_obj::lean_export("Lean.MessageData.instCoeExpr", module = "Lean.Message")]
    pub fn inst_coe_expr() -> Obj {
        COE_EXPR.get().clone()
    }
    #[lean_obj::lean_export("Lean.instToMessageDataExpr", module = "Lean.Message")]
    pub fn inst_to_message_data_expr() -> Obj {
        COE_EXPR.get().clone()
    }
    #[lean_obj::lean_export("Lean.MessageData.instCoeLevel", module = "Lean.Message")]
    pub fn inst_coe_level() -> Obj {
        COE_LEVEL.get().clone()
    }
    #[lean_obj::lean_export("Lean.instToMessageDataLevel", module = "Lean.Message")]
    pub fn inst_to_message_data_level() -> Obj {
        COE_LEVEL.get().clone()
    }
    #[lean_obj::lean_export("Lean.MessageData.instCoeSyntax", module = "Lean.Message")]
    pub fn inst_coe_syntax() -> Obj {
        COE_SYNTAX.get().clone()
    }
    #[lean_obj::lean_export("Lean.instToMessageDataSyntax", module = "Lean.Message")]
    pub fn inst_to_message_data_syntax() -> Obj {
        COE_SYNTAX.get().clone()
    }
    #[lean_obj::lean_export("Lean.MessageData.instCoeList", module = "Lean.Message")]
    pub fn inst_coe_list() -> Obj {
        COE_LIST.get().clone()
    }
    #[lean_obj::lean_export("Lean.instToMessageDataString", module = "Lean.Message")]
    pub fn inst_to_message_data_string() -> Obj {
        TO_MD_STRING.get().clone()
    }
    #[lean_obj::lean_export("Lean.MessageData.instCoeFormat", module = "Lean.Message")]
    pub fn inst_coe_format() -> Obj {
        COE_STRING_1.get().clone()
    }
    #[lean_obj::lean_export("Lean.instToMessageDataFormat", module = "Lean.Message")]
    pub fn inst_to_message_data_format() -> Obj {
        COE_STRING_1.get().clone()
    }
    #[lean_obj::lean_export("Lean.MessageData.instCoeString", module = "Lean.Message")]
    pub fn inst_coe_string() -> Obj {
        COE_STRING_2.get().clone()
    }
    #[lean_obj::lean_export("Lean.MessageData.instCoeMVarId", module = "Lean.Message")]
    pub fn inst_coe_mvar_id() -> Obj {
        COE_MVAR_ID.get().clone()
    }
    #[lean_obj::lean_export("Lean.instToMessageDataMVarId", module = "Lean.Message")]
    pub fn inst_to_message_data_mvar_id() -> Obj {
        COE_MVAR_ID.get().clone()
    }
    #[lean_obj::lean_export("Lean.MessageData.instCoeListExpr", module = "Lean.Message")]
    pub fn inst_coe_list_expr() -> Obj {
        COE_LIST_EXPR.get().clone()
    }
    #[lean_obj::lean_export("Lean.MessageData.instCoeArrayExpr", module = "Lean.Message")]
    pub fn inst_coe_array_expr() -> Obj {
        COE_ARRAY_EXPR.get().clone()
    }
    #[lean_obj::lean_export("Lean.MessageData.instCoeOptionExpr", module = "Lean.Message")]
    pub fn inst_coe_option_expr() -> Obj {
        COE_OPTION_EXPR.get().clone()
    }
    #[lean_obj::lean_export("Lean.instToMessageDataOptionExpr", module = "Lean.Message")]
    pub fn inst_to_message_data_option_expr() -> Obj {
        TO_MD_OPTION_EXPR.get().clone()
    }
    #[lean_obj::lean_export("Lean.instToMessageDataMessageData", module = "Lean.Message")]
    pub fn inst_to_message_data_message_data() -> Obj {
        TO_MD_MD.get().clone()
    }
    #[lean_obj::lean_export("Lean.MessageData.instAppend", module = "Lean.Message")]
    pub fn inst_append() -> Obj {
        MD_APPEND.get().clone()
    }
    #[lean_obj::lean_export("Lean.MessageLog.instAppend", module = "Lean.Message")]
    pub fn message_log_inst_append() -> Obj {
        LOG_APPEND.get().clone()
    }
    #[lean_obj::lean_export("Lean.SerialMessage.instToString", module = "Lean.Message")]
    pub fn serial_message_inst_to_string() -> Obj {
        SERIAL_TO_STRING.get().clone()
    }
    /// `MessageData.nil`.
    #[lean_obj::lean_export("Lean.MessageData.nil", module = "Lean.Message")]
    pub fn nil() -> MessageData {
        NIL.get().clone()
    }
    /// `errorNameSuffix`.
    #[lean_obj::lean_export("Lean.errorNameSuffix", module = "Lean.Message")]
    pub fn error_name_suffix() -> LString {
        ERROR_NAME_SUFFIX.get().clone()
    }

    /// The instances' lambdas.
    pub mod lambdas {
        use super::*;

        /// `instCoeString._lam_0`: `.text s`.
        #[lean_obj::lean_export("Lean.MessageData.instCoeString._lam_0")]
        pub fn coe_string_lam_0(s: Obj) -> Obj {
            Format::text(LString::from_obj(s)).into_obj()
        }
        /// `instCoeMVarId._lam_0`: `.ofGoal m`.
        #[lean_obj::lean_export("Lean.MessageData.instCoeMVarId._lam_0")]
        pub fn coe_mvar_id_lam_0(m: Obj) -> Obj {
            MessageData::of_goal(lean_types::lean::expr::MVarId::from_obj(m)).into_obj()
        }
        /// `instCoeListExpr._lam_0`: `.ofList (es.map ofExpr)`.
        #[lean_obj::lean_export("Lean.MessageData.instCoeListExpr._lam_0")]
        pub fn coe_list_expr_lam_0(es: Obj) -> Obj {
            use lean_types::ListApi;
            let es = lean_types::List::<Expr>::from_obj(es);
            let v: Vec<MessageData> = es.iter().map(|e| of_expr(e.clone())).collect();
            crate::data::vocab::message::message_of_list(lean_types::List::from_vec(v)).into_obj()
        }
        /// `instCoeArrayExpr._lam_0`: `arrayExpr.toMessageData es 0 "#["`.
        #[lean_obj::lean_export("Lean.MessageData.instCoeArrayExpr._lam_0", boxed)]
        pub fn coe_array_expr_lam_0(es: &Obj) -> Obj {
            let es = lean_obj::LArray::<Expr>::cast_ref(es);
            crate::data::vocab::message::message_array_expr(
                es,
                Nat::small(0),
                ARRAY_OPEN.get().clone(),
            )
            .into_obj()
        }
        /// `instCoeOptionExpr._lam_0`: `none` as text, else the expression.
        #[lean_obj::lean_export("Lean.MessageData.instCoeOptionExpr._lam_0")]
        pub fn coe_option_expr_lam_0(o: Obj) -> Obj {
            match lean_types::Option::<Expr>::cast_ref(&o).get() {
                None => NONE_TEXT.get().clone().into_obj(),
                Some(e) => of_expr(e.clone()).into_obj(),
            }
        }
        /// `instToMessageDataOptionExpr._lam_0`: `<not-available>`, else the expression.
        #[lean_obj::lean_export("Lean.instToMessageDataOptionExpr._lam_0")]
        pub fn to_md_option_expr_lam_0(o: Obj) -> Obj {
            match lean_types::Option::<Expr>::cast_ref(&o).get() {
                None => NOT_AVAILABLE.get().clone().into_obj(),
                Some(e) => of_expr(e.clone()).into_obj(),
            }
        }
        /// `MessageData.instAppend._lam_0`: `.compose a b`.
        #[lean_obj::lean_export("Lean.MessageData.instAppend._lam_0")]
        pub fn append_lam_0(a: Obj, b: Obj) -> Obj {
            MessageData::compose(MessageData::from_obj(a), MessageData::from_obj(b)).into_obj()
        }
        /// `SerialMessage.instToString._lam_0`: `msg.toString` (without the end position).
        #[lean_obj::lean_export("Lean.SerialMessage.instToString._lam_0")]
        pub fn serial_to_string_lam_0(msg: Obj) -> Obj {
            let msg = lean_types::lean::message::SerialMessage::from_obj(msg);
            crate::data::vocab::message_format::serial_message_to_string(msg, false).into_obj()
        }
    }

    fn of_expr(e: Expr) -> MessageData {
        crate::data::vocab::message_format::of_expr_port(e)
    }
}

/// Lean/Message.lean's parametric `ToMessageData` instances: closures of their lambdas over the
/// element instances, as the compiled code builds them.
pub mod param_insts {
    use super::*;
    type ToMd<T> = lean_types::lean::message::ToMessageData<T>;

    lean_obj::import! {
        pap fn list_lam_0_pap(inst: Obj) -> Closure = "l_Lean_instToMessageDataList___redArg___lam__0" / 2;
        pap fn array_lam_0_pap(inst: Obj) -> Closure = "l_Lean_instToMessageDataArray___redArg___lam__0" / 2;
        pap fn option_lam_0_pap(inst: Obj) -> Closure = "l_Lean_instToMessageDataOption___redArg___lam__0" / 2;
        pap fn prod_lam_0_pap(ia: Obj, ib: Obj) -> Closure = "l_Lean_instToMessageDataProd___redArg___lam__0" / 3;
        pap fn comp_pap(a: Obj, b: Obj, c: Obj, f: Obj, g: Obj) -> Closure = "l_Function_comp" / 6;
        pap fn of_format_pap() -> Closure = "l_Lean_MessageData_ofFormat" / 1;
        pap fn of_syntax_pap() -> Closure = "l_Lean_MessageData_ofSyntax" / 1;
    }

    /// `ofFormat (.text "some (")`, `ofFormat (.text ")")`, `ofFormat (.text "none")`,
    /// `ofFormat (.text ",")` and `ofFormat .line`.
    static SOME_OPEN: LeanLazy<MessageData> =
        LeanLazy::new(|| message_of_format(Format::text(LString::new("some ("))));
    static CLOSE: LeanLazy<MessageData> =
        LeanLazy::new(|| message_of_format(Format::text(LString::new(")"))));
    static NONE_TEXT: LeanLazy<MessageData> =
        LeanLazy::new(|| message_of_format(Format::text(LString::new("none"))));
    static COMMA: LeanLazy<MessageData> =
        LeanLazy::new(|| message_of_format(Format::text(LString::new(","))));
    static LINE: LeanLazy<MessageData> = LeanLazy::new(|| message_of_format(Format::line()));
    /// `MessageData.instCoeSyntax._closed_0`, `instToMessageDataTSyntax`'s value.
    static COE_SYNTAX: LeanLazy<Obj> = LeanLazy::new(|| of_syntax_pap().into_obj());

    fn apply(inst: &Obj, x: Obj) -> MessageData {
        MessageData::from_obj(Closure::cast_ref(inst).apply1(x))
    }

    /// `instToMessageDataList`: `fun as => .ofList (as.map toMessageData)`.
    #[lean_obj::lean_export("Lean.instToMessageDataList", erased = [0], red_arg(x1))]
    pub fn inst_list(inst: ToMd<Obj>) -> ToMd<lean_types::List<Obj>> {
        Value::from_obj(list_lam_0_pap(inst.into_obj()).into_obj())
    }
    /// `instToMessageDataArray`: `fun as => .ofList (as.toList.map toMessageData)`.
    #[lean_obj::lean_export("Lean.instToMessageDataArray", erased = [0], red_arg(x1))]
    pub fn inst_array(inst: ToMd<Obj>) -> ToMd<lean_obj::LArray<Obj>> {
        Value::from_obj(array_lam_0_pap(inst.into_obj()).into_obj())
    }
    /// `instToMessageDataOption`: `none`, or `some (…)`.
    #[lean_obj::lean_export("Lean.instToMessageDataOption", erased = [0], red_arg(x1))]
    pub fn inst_option(inst: ToMd<Obj>) -> ToMd<lean_types::Option<Obj>> {
        Value::from_obj(option_lam_0_pap(inst.into_obj()).into_obj())
    }
    /// `instToMessageDataProd`: `(a, b)` as `paren (a ++ "," ++ .line ++ b)`.
    #[lean_obj::lean_export("Lean.instToMessageDataProd", erased = [0, 1], red_arg(x2, x3))]
    pub fn inst_prod(ia: ToMd<Obj>, ib: ToMd<Obj>) -> ToMd<lean_types::Prod<Obj, Obj>> {
        Value::from_obj(prod_lam_0_pap(ia.into_obj(), ib.into_obj()).into_obj())
    }
    /// `instToMessageDataOfToFormat`: `ofFormat ∘ format`.
    #[lean_obj::lean_export("Lean.instToMessageDataOfToFormat", erased = [0], red_arg(x1))]
    pub fn inst_of_to_format(
        inst: lean_types::init::data::format::basic::ToFormat<Obj>,
    ) -> ToMd<Obj> {
        let f = comp_pap(
            Obj::boxed(0),
            Obj::boxed(0),
            Obj::boxed(0),
            of_format_pap().into_obj(),
            inst.into_obj(),
        );
        Value::from_obj(f.into_obj())
    }
    /// `instToMessageDataTSyntax`: `MessageData.ofSyntax`.
    #[lean_obj::lean_export("Lean.instToMessageDataTSyntax", boxed, red_arg(void), red_arg_boxed)]
    pub fn inst_tsyntax(
        _ks: &lean_types::List<lean_types::init::prelude::Name>,
    ) -> ToMd<lean_types::init::prelude::TSyntax> {
        Value::from_obj(COE_SYNTAX.get().clone())
    }

    /// The instances' lambdas.
    pub mod lambdas {
        use super::*;
        use lean_types::ListApi;

        #[lean_obj::lean_export("Lean.instToMessageDataList._redArg._lam_0")]
        pub fn list_lam_0(inst: Obj, xs: Obj) -> Obj {
            let xs = lean_types::List::<Obj>::from_obj(xs);
            let v: Vec<MessageData> = xs.iter().map(|x| apply(&inst, x.clone())).collect();
            crate::data::vocab::message::message_of_list(lean_types::List::from_vec(v)).into_obj()
        }
        #[lean_obj::lean_export("Lean.instToMessageDataArray._redArg._lam_0")]
        pub fn array_lam_0(inst: Obj, xs: Obj) -> Obj {
            let xs = lean_obj::LArray::<Obj>::from_obj(xs);
            let v: Vec<MessageData> = xs.iter().map(|x| apply(&inst, x.clone())).collect();
            crate::data::vocab::message::message_of_list(lean_types::List::from_vec(v)).into_obj()
        }
        #[lean_obj::lean_export("Lean.instToMessageDataOption._redArg._lam_0")]
        pub fn option_lam_0(inst: Obj, o: Obj) -> Obj {
            match lean_types::Option::<Obj>::cast_ref(&o).get() {
                None => NONE_TEXT.get().clone().into_obj(),
                Some(x) => {
                    let m = MessageData::compose(SOME_OPEN.get().clone(), apply(&inst, x.clone()));
                    MessageData::compose(m, CLOSE.get().clone()).into_obj()
                }
            }
        }
        #[lean_obj::lean_export("Lean.instToMessageDataProd._redArg._lam_0")]
        pub fn prod_lam_0(ia: Obj, ib: Obj, p: Obj) -> Obj {
            use lean_types::{Prod, ProdApi};
            let p = Prod::<Obj, Obj>::from_obj(p);
            let m = MessageData::compose(apply(&ia, p.fst().clone()), COMMA.get().clone());
            let m = MessageData::compose(m, LINE.get().clone());
            let m = MessageData::compose(m, apply(&ib, p.snd().clone()));
            crate::data::vocab::message::message_paren(m).into_obj()
        }
    }
}

/// `MessageData.ofUserName userName` (Lean/Message.lean, over the caller's `Monad`/`MonadLCtx`),
/// as the compiled code builds it: the name with a hover on its local, or `ofName` when no local
/// has that user name.
pub mod user_name {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, Name, PureApi};
    use lean_types::lean::local_context::{LocalContext, MonadLCtx, MonadLCtxApi};

    lean_obj::import! {
        pap fn lam_0_pap(user: Obj, simp: Obj, pure: Obj, inst_monad: Obj, inst_lctx: Obj) -> Closure = "l_Lean_MessageData_ofUserName___redArg___lam__0___boxed" / 6;
    }

    /// `MessageData.ofUserName userName`.
    #[lean_obj::lean_export("Lean.MessageData.ofUserName", erased = [0], red_arg(x1, x2, x3))]
    pub fn of_user_name(inst_monad: Monad<Obj>, inst_lctx: MonadLCtx<Obj>, user_name: Name) -> Obj {
        let simp = slean_init::core_data::init::prelude::name_simp_macro_scopes(user_name.clone());
        let pure = inst_monad.to_applicative().to_pure().pure().clone();
        let k = lam_0_pap(
            user_name.into_obj(),
            simp.into_obj(),
            pure,
            inst_monad.clone().into_obj(),
            inst_lctx.clone().into_obj(),
        );
        Closure::cast_ref(inst_monad.to_bind().bind()).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            inst_lctx.get_l_ctx().clone(),
            k.into_obj(),
        )
    }

    /// `ofUserName`'s continuation over the local context.
    #[lean_obj::lean_export("Lean.MessageData.ofUserName._redArg._lam_0", boxed)]
    pub fn of_user_name_lam_0(
        user: &Obj,
        simp: Obj,
        pure: Obj,
        inst_monad: Obj,
        inst_lctx: Obj,
        lctx: &Obj,
    ) -> Obj {
        let lctx = LocalContext::cast_ref(lctx);
        let simp = Name::from_obj(simp);
        match super::super::local_context::find_from_user_name_q(lctx, Name::cast_ref(user)).get() {
            None => Closure::from_obj(pure).into_apply2(
                Obj::boxed(0),
                crate::data::vocab::message::message_of_name(simp).into_obj(),
            ),
            Some(decl) => {
                let s =
                    slean_init::core_data::init::data::to_string::name::name_to_string(simp, true);
                let e =
                    crate::data::vocab::expr::mk_fvar(super::super::local_context::fvar_id(decl));
                super::hover::with_expr_hover_m(
                    Value::from_obj(inst_monad),
                    Value::from_obj(inst_lctx),
                    Format::text(s),
                    e,
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    false,
                )
            }
        }
    }
}

/// `instAddMessageContextOfMonadLift`, `MessageLog.forM` and `Kernel.Exception.toMessageData`'s
/// declaration-type-mismatch lambda (Lean/Message.lean), as the compiled code builds them.
pub mod misc2 {
    use super::*;

    lean_obj::import! {
        pap fn lift_lam_0_pap(ctx: Obj, lift: Obj) -> Closure = "l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0" / 3;
        fn persistent_array_for_m(inst_monad: Obj, t: Obj, f: Obj, i: &Obj) -> Obj = "l_Lean_PersistentArray_forM___redArg";
    }

    /// `instAddMessageContextOfMonadLift`: `⟨fun msg => liftM (addMessageContext msg)⟩`.
    #[lean_obj::lean_export("Lean.instAddMessageContextOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
    pub fn inst_add_message_context_of_monad_lift(
        lift: lean_types::init::prelude::MonadLift<Obj>,
        ctx: lean_types::lean::message::AddMessageContext<Obj>,
    ) -> lean_types::lean::message::AddMessageContext<Obj> {
        Value::from_obj(lift_lam_0_pap(ctx.into_obj(), lift.into_obj()).into_obj())
    }
    /// `fun msg => monadLift (addMessageContext msg)`.
    #[lean_obj::lean_export("Lean.instAddMessageContextOfMonadLift._redArg._lam_0")]
    pub fn lift_lam_0(ctx: Obj, lift: Obj, msg: Obj) -> Obj {
        let m = Closure::from_obj(ctx).into_apply1(msg);
        Closure::from_obj(lift).into_apply2(Obj::boxed(0), m)
    }

    /// `MessageLog.forM log f`: `f` on the unreported messages, in order.
    #[lean_obj::lean_export("Lean.MessageLog.forM", erased = [0], red_arg(x1, x2, x3))]
    pub fn message_log_for_m(
        inst_monad: lean_types::init::prelude::Monad<Obj>,
        log: lean_types::lean::message::MessageLog,
        f: Obj,
    ) -> Obj {
        use lean_types::lean::message::MessageLogApi;
        persistent_array_for_m(
            inst_monad.into_obj(),
            log.unreported().clone().into_obj(),
            f,
            &Nat::small(0).into_obj(),
        )
    }

    static MISMATCH_PRE: LeanLazy<MessageData> = LeanLazy::new(|| {
        super::super::message_format::string_to_message_data_port(LString::new(
            "(kernel) declaration type mismatch, '",
        ))
    });
    static MISMATCH_MID: LeanLazy<MessageData> = LeanLazy::new(|| {
        super::super::message_format::string_to_message_data_port(LString::new("' has type"))
    });
    static MISMATCH_POST: LeanLazy<MessageData> = LeanLazy::new(|| {
        super::super::message_format::string_to_message_data_port(LString::new(
            "\nbut it is expected to have type",
        ))
    });

    /// `Kernel.Exception.toMessageData`'s `declTypeMismatch` message.
    #[lean_obj::lean_export("Lean.Kernel.Exception.toMessageData._lam_0")]
    pub fn kernel_mismatch_lam_0(ty: Obj, n: Obj, expected: Obj) -> Obj {
        let m = MessageData::compose(
            MISMATCH_PRE.get().clone(),
            super::super::message::message_of_name(lean_types::init::prelude::Name::from_obj(n)),
        );
        let m = MessageData::compose(m, MISMATCH_MID.get().clone());
        let m = MessageData::compose(
            m,
            super::super::message_format::indent_expr_port(Expr::from_obj(ty)),
        );
        let m = MessageData::compose(m, MISMATCH_POST.get().clone());
        MessageData::compose(
            m,
            super::super::message_format::indent_expr_port(Expr::from_obj(expected)),
        )
        .into_obj()
    }
}

/// `Message.toJson msg` (Lean/Message.lean): the serialized fields, `data` as its string and its
/// `kind`.
pub mod to_json {
    use super::*;
    use lean_types::lean::data::json::basic::{Json, JsonApi};
    use lean_types::lean::message::{BaseMessage, BaseMessageApi};
    type Message = BaseMessage<MessageData>;
    use lean_types::{List, ListApi, Prod, ProdApi};

    fn pair(k: &str, v: Json) -> Prod<LString, Json> {
        Prod::new(LString::new(k), v)
    }

    /// `Message.toJson msg`.
    #[lean_obj::lean_export("Lean.Message.toJson", world, boxed)]
    pub fn message_to_json(msg: Message) -> Json {
        let data = msg.data().clone();
        let s = super::super::message_format::message_to_string(data.clone());
        let kind = super::super::message::kind(&data);
        let end_pos = match msg.end_pos().get() {
            None => Json::null(),
            Some(p) => ::lean_types::lean::data::position::lean_inst_to_json_position_to_json::<
                crate::data::derive_rt::Rt,
            >(p.clone()),
        };
        let pairs = vec![
            pair("fileName", Json::str(msg.file_name().clone())),
            pair(
                "pos",
                ::lean_types::lean::data::position::lean_inst_to_json_position_to_json::<
                    crate::data::derive_rt::Rt,
                >(msg.pos().clone()),
            ),
            pair("endPos", end_pos),
            pair("keepFullRange", Json::bool(msg.keep_full_range())),
            pair(
                "severity",
                lean_types::lean::message::lean_inst_to_json_message_severity_to_json::<
                    crate::data::derive_rt::Rt,
                >(msg.severity()),
            ),
            pair("isSilent", Json::bool(msg.is_silent())),
            pair("caption", Json::str(msg.caption().clone())),
            pair("data", Json::str(s)),
            pair(
                "kind",
                Json::str(
                    slean_init::core_data::init::data::to_string::name::name_to_string(kind, true),
                ),
            ),
        ];
        crate::data::data::json::mk_obj(&List::from_vec(pairs))
    }
}

/// `instToMessageDataSubarray` (Lean/Message.lean): `toMessageData as.toArray` as a list, as the
/// compiled code builds it (a closure of its `_lam_1` over the copying step and the element
/// instance).
pub mod subarray_inst {
    use super::*;

    lean_obj::import! {
        pap fn lam_1_pap(step: Obj, inst: Obj) -> Closure = "l_Lean_instToMessageDataSubarray___redArg___lam__1" / 3;
        pap fn lam_0_pap() -> Closure = "l_Lean_instToMessageDataSubarray___redArg___lam__0" / 3;
    }

    /// `_closed_0`: the copying step.
    static STEP: LeanLazy<Obj> = LeanLazy::new(|| lam_0_pap().into_obj());

    /// `instToMessageDataSubarray` (`_redArg`: the element instance).
    #[lean_obj::lean_export("Lean.instToMessageDataSubarray", erased = [0], red_arg(x1))]
    pub fn inst_to_message_data_subarray(
        inst: lean_types::lean::message::ToMessageData<Obj>,
    ) -> lean_types::lean::message::ToMessageData<Obj> {
        Value::from_obj(lam_1_pap(STEP.get().clone(), inst.into_obj()).into_obj())
    }

    /// The subarray's elements, `start` to `stop`.
    fn elements(sub: &Obj) -> Vec<Obj> {
        let c = sub.ctor().expect("Subarray");
        let arr = lean_obj::LArray::<Obj>::cast_ref(c.field(0));
        let start = Nat::cast_ref(c.field(1))
            .to_u64()
            .map_or(usize::MAX, |n| n as usize);
        let stop = Nat::cast_ref(c.field(2))
            .to_u64()
            .map_or(usize::MAX, |n| n as usize);
        (start..stop.min(arr.len()))
            .map(|i| arr.get(i).expect("in range").clone())
            .collect()
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `fun as => .ofList (as.toArray.toList.map toMessageData)`.
        #[lean_obj::lean_export("Lean.instToMessageDataSubarray._redArg._lam_1")]
        pub fn subarray_lam_1(_step: Obj, inst: Obj, sub: Obj) -> Obj {
            let mds: Vec<MessageData> = elements(&sub)
                .into_iter()
                .map(|x| MessageData::from_obj(Closure::cast_ref(&inst).apply1(x)))
                .collect();
            crate::data::vocab::message::message_of_list(lean_types::List::from_vec(mds)).into_obj()
        }
        /// The copying step of `Subarray.toArray`: the next element pushed, then the rest (`rec`).
        #[lean_obj::lean_export("Lean.instToMessageDataSubarray._redArg._lam_0")]
        pub fn subarray_lam_0(sub: Obj, acc: Obj, rec: Obj) -> Obj {
            let c = sub.ctor().expect("Subarray");
            let (arr, start, stop) = (
                c.field(0).clone(),
                Nat::cast_ref(c.field(1)).clone(),
                Nat::cast_ref(c.field(2)).clone(),
            );
            if start.lt(&stop) {
                let i = start.to_u64().map_or(usize::MAX, |n| n as usize);
                let x = lean_obj::LArray::<Obj>::cast_ref(&arr)
                    .get(i)
                    .expect("in range")
                    .clone();
                let mut acc = lean_obj::LArray::<Obj>::from_obj(acc);
                acc = acc.push(x);
                let mut sub = sub;
                {
                    let mut c = sub.make_mut().expect("Subarray");
                    c.set(1, start.add(&Nat::small(1)).into_obj());
                }
                Closure::from_obj(rec).into_apply3(sub, acc.into_obj(), Obj::boxed(0))
            } else {
                acc
            }
        }
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "message_inline/derived.rs"]
pub mod derived;
