//! Lean module `Lean.Message`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.AddMessageContext", trivial)]
pub struct AddMessageContext<T0> {
    add_message_context: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.BaseMessage")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(skip(ToJson, FromJson))]
pub struct BaseMessage<T0> {
    file_name: lean_obj::LString,
    pos: crate::lean::data::position::Position,
    end_pos: crate::Option<crate::lean::data::position::Position>,
    keep_full_range: bool,
    #[lean(scalar = u8)]
    severity: MessageSeverity,
    is_silent: bool,
    caption: lean_obj::LString,
    data: T0,
}

#[lean_obj::lean_enum("Lean.MessageData")]
#[derive(LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = <MessageData as MessageDataApi>::of_goal(<crate::lean::expr::MVarId as crate::derive::Inhabited>::default_value()))]
pub enum MessageData {
    OfFormatWithInfos(crate::lean::util::pp_ext::FormatWithInfos),
    OfGoal(crate::lean::expr::MVarId),
    OfWidget(crate::lean::widget::types::WidgetInstance, MessageData),
    WithContext(MessageDataContext, MessageData),
    WithNamingContext(NamingContext, MessageData),
    Nest(lean_obj::Nat, MessageData),
    Group(MessageData),
    Compose(MessageData, MessageData),
    Tagged(crate::init::prelude::Name, MessageData),
    Trace {
        data: TraceData,
        msg: MessageData,
        children: lean_obj::LArray<MessageData>,
    },
    OfLazy {
        f: lean_obj::Obj,
        has_synthetic_sorry: lean_obj::Obj,
    },
    OfOriginatingSyntax(crate::init::prelude::Syntax, MessageData),
}

#[lean_obj::lean_struct("Lean.MessageDataContext")]
pub struct MessageDataContext {
    env: crate::lean::environment::LeanEnvironment,
    mctx: crate::lean::metavar_context::MetavarContext,
    lctx: crate::lean::local_context::LocalContext,
    opts: crate::lean::data::options::Options,
}

#[lean_obj::lean_struct("Lean.MessageLog")]
#[derive(LeanInhabited)]
#[lean(default = <MessageLog as MessageLogApi>::mk(<crate::lean::data::persistent_array::PersistentArray<BaseMessage<MessageData>> as crate::lean::data::persistent_array::PersistentArrayApi<BaseMessage<MessageData>>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<BaseMessage<MessageData>> as crate::lean::data::persistent_array::PersistentArrayNodeApi<BaseMessage<MessageData>>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<BaseMessage<MessageData>>>>::new()), <lean_obj::LArray<BaseMessage<MessageData>>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0)), <crate::lean::data::persistent_array::PersistentArray<BaseMessage<MessageData>> as crate::lean::data::persistent_array::PersistentArrayApi<BaseMessage<MessageData>>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<BaseMessage<MessageData>> as crate::lean::data::persistent_array::PersistentArrayNodeApi<BaseMessage<MessageData>>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<BaseMessage<MessageData>>>>::new()), <lean_obj::LArray<BaseMessage<MessageData>>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0)), <crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name> as crate::lean_std::data::tree_set::basic::TreeSetApi<crate::init::prelude::Name>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::init::prelude::Name, lean_obj::Obj>>::leaf())))))]
pub struct MessageLog {
    reported: crate::lean::data::persistent_array::PersistentArray<BaseMessage<MessageData>>,
    unreported: crate::lean::data::persistent_array::PersistentArray<BaseMessage<MessageData>>,
    logged_kinds: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
}

#[lean_obj::lean_enum("Lean.MessageSeverity")]
#[derive(LeanToJson, LeanFromJson, LeanBEq, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = MessageSeverity::Information)]
pub enum MessageSeverity {
    Information,
    Warning,
    Error,
}

#[lean_obj::lean_struct("Lean.NamingContext")]
pub struct NamingContext {
    curr_namespace: crate::init::prelude::Name,
    open_decls: crate::List<crate::lean::data::open_decl::OpenDecl>,
}

#[lean_obj::lean_struct("Lean.SerialMessage")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "fileName", get = to_base_message.file_name, ty = lean_obj::LString)]
#[lean(field = "pos", get = to_base_message.pos, ty = crate::lean::data::position::Position)]
#[lean(field = "endPos", get = to_base_message.end_pos, ty = crate::Option<crate::lean::data::position::Position>)]
#[lean(field = "keepFullRange", get = to_base_message.keep_full_range, ty = bool)]
#[lean(field = "severity", get = to_base_message.severity, ty = MessageSeverity)]
#[lean(field = "isSilent", get = to_base_message.is_silent, ty = bool)]
#[lean(field = "caption", get = to_base_message.caption, ty = lean_obj::LString)]
#[lean(field = "data", get = to_base_message.data, ty = lean_obj::LString)]
#[lean(field = "kind", get = kind, ty = crate::init::prelude::Name)]
#[lean(mk = <SerialMessage as SerialMessageApi>::mk(<BaseMessage<lean_obj::LString> as BaseMessageApi<lean_obj::LString>>::mk(file_name, pos, end_pos, keep_full_range, severity, is_silent, caption, data), kind))]
pub struct SerialMessage {
    to_base_message: BaseMessage<lean_obj::LString>,
    kind: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.ToMessageData", trivial)]
pub struct ToMessageData<T0> {
    to_message_data: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.TraceData")]
pub struct TraceData {
    cls: crate::init::prelude::Name,
    #[lean("result?")]
    result_q: crate::Option<crate::Boxed<TraceResult>>,
    start_time: f64,
    stop_time: f64,
    collapsed: bool,
    tag: lean_obj::LString,
}

#[lean_obj::lean_enum("Lean.TraceResult")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = TraceResult::Success)]
pub enum TraceResult {
    Success,
    Failure,
    Error,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AddMessageContext<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct BaseMessage<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct MessageData;
    pub struct MessageDataContext;
    pub struct MessageLog;
    pub struct NamingContext;
    pub struct SerialMessage;
    pub struct ToMessageData<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct TraceData;
}
