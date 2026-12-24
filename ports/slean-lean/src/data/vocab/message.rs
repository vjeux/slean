//! Lean/Message.lean, its pure part: severities and trace results as strings, the structural
//! queries of `MessageData` (tags, kinds, traces, originating syntax), the error-name tags, and
//! the `MessageLog` operations. Formatting (`MessageData.format`, the lazy `of*` constructors)
//! and serialization stay Lean's.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::message::{
    BaseMessage, BaseMessageApi, MessageData, MessageDataApi, MessageDataView, MessageLog,
    MessageLogApi, MessageSeverity, TraceDataApi, TraceResult,
};
use lean_types::lean::util::pp_ext::{FormatWithInfos, FormatWithInfosApi};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use lean_types::{List, Prod, ProdApi};
use slean_rt::containers::TreeMapExt;

type LOption<T> = lean_types::Option<T>;
type Message = BaseMessage<MessageData>;
type PArr = PersistentArray<Obj>;

macro_rules! strings {
    ($($id:ident = $s:literal;)*) => {$(
        static $id: LeanLazy<LString> = LeanLazy::new(|| LString::new($s));
    )*};
}
// Closed terms (spec 002 FR16).
strings! {
    S_INFORMATION = "information";
    S_WARNING = "warning";
    S_ERROR = "error";
    S_SUCCESS_EMOJI = "✅️";
    S_FAILURE_EMOJI = "❌️";
    S_ERROR_EMOJI = "💥️";
}
/// `errorNameSuffix`.
const ERROR_NAME_SUFFIX: &str = "_namedError";
static NESTED: LeanLazy<LString> = LeanLazy::new(|| LString::new("nested"));
static ERROR_NAME_SUFFIX_STR: LeanLazy<LString> = LeanLazy::new(|| LString::new(ERROR_NAME_SUFFIX));
/// `MessageData.nil`'s and `indentD`'s formats: `ofFormat Format.nil`, `ofFormat Format.line`.
static OF_LINE: LeanLazy<MessageData> = LeanLazy::new(|| of_format(Format::line()));

/// `MessageSeverity.toString s`.
#[lean_obj::lean_export("Lean.MessageSeverity.toString", boxed, repr(x0 = u8))]
pub fn severity_to_string(s: MessageSeverity) -> LString {
    match s {
        MessageSeverity::Information => &S_INFORMATION,
        MessageSeverity::Warning => &S_WARNING,
        MessageSeverity::Error => &S_ERROR,
    }
    .get()
    .clone()
}
/// `TraceResult.toEmoji r`.
#[lean_obj::lean_export("Lean.TraceResult.toEmoji", boxed, repr(x0 = u8))]
pub fn trace_result_to_emoji(r: TraceResult) -> LString {
    match r {
        TraceResult::Success => &S_SUCCESS_EMOJI,
        TraceResult::Failure => &S_FAILURE_EMOJI,
        TraceResult::Error => &S_ERROR_EMOJI,
    }
    .get()
    .clone()
}
/// `MessageData.ofFormat fmt`: no infos.
fn of_format(fmt: Format) -> MessageData {
    let infos = TreeMap::empty();
    MessageData::of_format_with_infos(FormatWithInfos::mk(fmt, infos))
}

/// `MessageData.hasTag p msg`: a tag (or trace class) satisfying `p`, outside lazy subtrees.
#[lean_obj::lean_export("Lean.MessageData.hasTag", boxed)]
pub fn has_tag(p: Obj, msg: MessageData) -> bool {
    let p = Closure::from_obj(p);
    has_tag_u(
        &|n: &Name| p.clone().into_apply1(n.clone().into_obj()).unbox() == Some(1),
        &msg,
    )
}
fn has_tag_u(p: &dyn Fn(&Name) -> bool, msg: &MessageData) -> bool {
    match msg.view() {
        MessageDataView::WithContext { a1, .. }
        | MessageDataView::WithNamingContext { a1, .. }
        | MessageDataView::Nest { a1, .. }
        | MessageDataView::OfOriginatingSyntax { a1, .. } => has_tag_u(p, a1),
        MessageDataView::Group { a0 } => has_tag_u(p, a0),
        MessageDataView::Compose { a0, a1 } => has_tag_u(p, a0) || has_tag_u(p, a1),
        MessageDataView::Tagged { a0, a1 } => p(a0) || has_tag_u(p, a1),
        MessageDataView::Trace {
            data,
            msg,
            children,
        } => p(data.cls()) || has_tag_u(p, msg) || children.iter().any(|c| has_tag_u(p, c)),
        _ => false,
    }
}
fn kind_u(msg: &MessageData) -> Name {
    let mut m = msg;
    loop {
        match m.view() {
            MessageDataView::WithContext { a1, .. }
            | MessageDataView::WithNamingContext { a1, .. }
            | MessageDataView::OfOriginatingSyntax { a1, .. } => m = a1,
            MessageDataView::Tagged { a0, .. } => return a0.clone(),
            MessageDataView::Trace { data, .. } => return data.cls().clone(),
            _ => return Name::anonymous(),
        }
    }
}
/// `MessageData.kind msg`: the top-level tag, `anonymous` if none.
#[lean_obj::lean_export("Lean.MessageData.kind", boxed)]
pub fn kind(msg: &MessageData) -> Name {
    kind_u(msg)
}
/// `MessageData.originatingSyntax? msg`.
#[lean_obj::lean_export("Lean.MessageData.originatingSyntax?")]
pub fn originating_syntax_q(msg: MessageData) -> Prod<LOption<Syntax>, MessageData> {
    match msg.view() {
        MessageDataView::OfOriginatingSyntax { a0, a1 } => {
            Prod::new(LOption::from_option(Some(a0.clone())), a1.clone())
        }
        _ => Prod::new(LOption::from_option(None), msg),
    }
}
fn is_trace_u(msg: &MessageData) -> bool {
    let mut m = msg;
    loop {
        match m.view() {
            MessageDataView::WithContext { a1, .. }
            | MessageDataView::WithNamingContext { a1, .. }
            | MessageDataView::Tagged { a1, .. }
            | MessageDataView::OfOriginatingSyntax { a1, .. } => m = a1,
            MessageDataView::Trace { .. } => return true,
            _ => return false,
        }
    }
}
/// `MessageData.isTrace msg`.
#[lean_obj::lean_export("Lean.MessageData.isTrace", boxed)]
pub fn is_trace(msg: &MessageData) -> bool {
    is_trace_u(msg)
}
/// `MessageData.composePreservingKind msg msg'`: `msg'` appended inside `msg`'s tag.
#[lean_obj::lean_export("Lean.MessageData.composePreservingKind")]
pub fn compose_preserving_kind(msg: MessageData, msg2: MessageData) -> MessageData {
    match msg.view() {
        MessageDataView::WithContext { a0, a1 } => {
            MessageData::with_context(a0.clone(), compose_preserving_kind(a1.clone(), msg2))
        }
        MessageDataView::WithNamingContext { a0, a1 } => {
            MessageData::with_naming_context(a0.clone(), compose_preserving_kind(a1.clone(), msg2))
        }
        MessageDataView::Tagged { a0, a1 } => {
            MessageData::tagged(a0.clone(), MessageData::compose(a1.clone(), msg2))
        }
        MessageDataView::OfOriginatingSyntax { a0, a1 } => MessageData::of_originating_syntax(
            a0.clone(),
            compose_preserving_kind(a1.clone(), msg2),
        ),
        _ => MessageData::compose(msg, msg2),
    }
}

// ----- Error names -----

/// `kindOfErrorName errorName`.
#[lean_obj::lean_export("Lean.kindOfErrorName")]
pub fn kind_of_error_name(n: Name) -> Name {
    Name::str(n, ERROR_NAME_SUFFIX_STR.get().clone())
}
/// `MessageData.tagWithErrorName msg name`.
#[lean_obj::lean_export("Lean.MessageData.tagWithErrorName")]
pub fn tag_with_error_name(msg: MessageData, name: Name) -> MessageData {
    MessageData::tagged(kind_of_error_name(name), msg)
}
/// `stripNestedTags.stripNestedNamePrefix n`: `nested` right after the root dropped.
fn strip_nested_name_prefix(n: &Name) -> Name {
    match n.view() {
        NameView::Str { pre, str } => {
            let p = strip_nested_name_prefix(pre);
            if p.view_is_anonymous() && str.as_bytes() == NESTED.get().as_bytes() {
                Name::anonymous()
            } else {
                Name::str(p, str.clone())
            }
        }
        NameView::Num { pre, i } => Name::num(strip_nested_name_prefix(pre), i.clone()),
        _ => Name::anonymous(),
    }
}
/// `stripNestedTags.stripNestedNamePrefix n` (private), its compiled entry.
#[lean_obj::lean_export(
    "_private.Lean.Message.0.Lean.MessageData.stripNestedTags.stripNestedNamePrefix"
)]
pub fn strip_nested_name_prefix_e(n: Name) -> Name {
    strip_nested_name_prefix(&n)
}
trait AnonymousTest {
    fn view_is_anonymous(&self) -> bool;
}
impl AnonymousTest for Name {
    fn view_is_anonymous(&self) -> bool {
        matches!(self.view(), NameView::Anonymous)
    }
}
/// `MessageData.stripNestedTags msg`.
#[lean_obj::lean_export("Lean.MessageData.stripNestedTags")]
pub fn strip_nested_tags(msg: MessageData) -> MessageData {
    match msg.view() {
        MessageDataView::WithContext { a0, a1 } => {
            MessageData::with_context(a0.clone(), strip_nested_tags(a1.clone()))
        }
        MessageDataView::WithNamingContext { a0, a1 } => {
            MessageData::with_naming_context(a0.clone(), strip_nested_tags(a1.clone()))
        }
        MessageDataView::Tagged { a0, a1 } => {
            MessageData::tagged(strip_nested_name_prefix(a0), a1.clone())
        }
        MessageDataView::OfOriginatingSyntax { a0, a1 } => {
            MessageData::of_originating_syntax(a0.clone(), strip_nested_tags(a1.clone()))
        }
        _ => msg,
    }
}
fn error_name_of_kind(n: &Name) -> Option<Name> {
    match n.view() {
        NameView::Str { pre, str } if str.as_str() == ERROR_NAME_SUFFIX => Some(pre.clone()),
        _ => None,
    }
}
/// `errorNameOfKind? n`.
#[lean_obj::lean_export("Lean.errorNameOfKind?", boxed)]
pub fn error_name_of_kind_q(n: &Name) -> LOption<Name> {
    LOption::from_option(error_name_of_kind(n))
}
/// `MessageData.errorName? msg`.
#[lean_obj::lean_export("Lean.MessageData.errorName?", boxed)]
pub fn message_data_error_name_q(msg: &MessageData) -> LOption<Name> {
    LOption::from_option(error_name_of_kind(&kind_u(msg)))
}
/// `Message.errorName? msg`.
#[lean_obj::lean_export("Lean.Message.errorName?", boxed)]
pub fn message_error_name_q(msg: &Message) -> LOption<Name> {
    LOption::from_option(error_name_of_kind(&kind_u(msg.data())))
}
/// `Message.isTrace msg`.
#[lean_obj::lean_export("Lean.Message.isTrace", boxed)]
pub fn message_is_trace(msg: &Message) -> bool {
    is_trace_u(msg.data())
}

// ----- MessageLog -----

use crate::data::data::persistent_array as pa;

fn severity_of(m: &Obj) -> MessageSeverity {
    Message::cast_ref(m).severity()
}
fn parr(p: &PersistentArray<Message>) -> PArr {
    PArr::from_obj(p.clone().into_obj())
}
fn typed(p: PArr) -> PersistentArray<Message> {
    PersistentArray::from_obj(p.into_obj())
}
fn log_of(unreported: PArr) -> MessageLog {
    // `{ unreported := … }`: a fresh log, `reported` and `loggedKinds` at their defaults.
    let empty: &MessageLog = crate::lean_globals::lean::message::EMPTY.get();
    empty.clone().with_unreported(typed(unreported))
}
/// `MessageLog.reportedPlusUnreported log`.
#[lean_obj::lean_export("Lean.MessageLog.reportedPlusUnreported")]
pub fn reported_plus_unreported(log: MessageLog) -> PersistentArray<Message> {
    typed(pa::append(parr(log.reported()), &parr(log.unreported())))
}
/// `MessageLog.hasUnreported log`.
#[lean_obj::lean_export("Lean.MessageLog.hasUnreported", boxed)]
pub fn has_unreported(log: &MessageLog) -> bool {
    !pa::is_empty(&parr(log.unreported()))
}
/// `MessageLog.add msg log`.
#[lean_obj::lean_export("Lean.MessageLog.add")]
pub fn add(msg: Message, log: MessageLog) -> MessageLog {
    let u = parr(log.unreported());
    log.with_unreported(typed(pa::push(u, msg.into_obj())))
}
fn any_error(p: &PArr) -> bool {
    pa::elems(p)
        .iter()
        .any(|m| severity_of(m) == MessageSeverity::Error)
}
/// `MessageLog.hasErrors log`: an error, reported or not.
#[lean_obj::lean_export("Lean.MessageLog.hasErrors", boxed)]
pub fn has_errors(log: &MessageLog) -> bool {
    any_error(&parr(log.reported())) || any_error(&parr(log.unreported()))
}
/// `MessageLog.markAllReported log`.
#[lean_obj::lean_export("Lean.MessageLog.markAllReported")]
pub fn mark_all_reported(log: MessageLog) -> MessageLog {
    let reported = pa::append(parr(log.reported()), &parr(log.unreported()));
    log.with_unreported(typed(pa::empty()))
        .with_reported(typed(reported))
}
fn map_severity(log: &MessageLog, to: MessageSeverity) -> MessageLog {
    let f = Closure::from_fn(1, move |mut args| {
        let m = args.remove(0);
        if severity_of(&m) == MessageSeverity::Error {
            Message::from_obj(m).with_severity(to).into_obj()
        } else {
            m
        }
    });
    log_of(pa::map(f.into_obj(), parr(log.unreported())))
}
/// `MessageLog.errorsToWarnings log`.
#[lean_obj::lean_export("Lean.MessageLog.errorsToWarnings")]
pub fn errors_to_warnings(log: MessageLog) -> MessageLog {
    map_severity(&log, MessageSeverity::Warning)
}
/// `MessageLog.errorsToInfos log`.
#[lean_obj::lean_export("Lean.MessageLog.errorsToInfos")]
pub fn errors_to_infos(log: MessageLog) -> MessageLog {
    map_severity(&log, MessageSeverity::Information)
}
fn only(log: &MessageLog, s: MessageSeverity) -> MessageLog {
    let p = Closure::from_fn(1, move |args| {
        Obj::boxed((severity_of(&args[0]) == s) as usize)
    });
    log_of(pa::filter(parr(log.unreported()), p.into_obj()))
}
/// `MessageLog.getInfoMessages log`.
#[lean_obj::lean_export("Lean.MessageLog.getInfoMessages")]
pub fn get_info_messages(log: MessageLog) -> MessageLog {
    only(&log, MessageSeverity::Information)
}
/// `MessageLog.getWarningMessages log`.
#[lean_obj::lean_export("Lean.MessageLog.getWarningMessages")]
pub fn get_warning_messages(log: MessageLog) -> MessageLog {
    only(&log, MessageSeverity::Warning)
}
/// `MessageLog.toList log`.
#[lean_obj::lean_export("Lean.MessageLog.toList", boxed)]
pub fn to_list(log: &MessageLog) -> List<Message> {
    List::from_obj(pa::to_list(&parr(log.unreported())).into_obj())
}
/// `MessageLog.toArray log`.
#[lean_obj::lean_export("Lean.MessageLog.toArray", boxed)]
pub fn to_array(log: &MessageLog) -> LArray<Message> {
    LArray::from_obj(pa::to_array(&parr(log.unreported())).into_obj())
}
/// `MessageData.nestD msg`.
#[lean_obj::lean_export("Lean.MessageData.nestD")]
pub fn nest_d(msg: MessageData) -> MessageData {
    MessageData::nest(Nat::small(2), msg)
}
/// `indentD msg`: `nestD (Format.line ++ msg)`.
#[lean_obj::lean_export("Lean.indentD")]
pub fn indent_d(msg: MessageData) -> MessageData {
    nest_d(MessageData::compose(OF_LINE.get().clone(), msg))
}

// ----- MessageData builders (Lean/Message.lean) -----

/// A string literal as `MessageData`: the `Coe String MessageData` in scope for these builders is
/// `ofFormat ∘ format` (one text), not `stringToMessageData`.
fn s(text: &str) -> MessageData {
    of_format(Format::text(LString::new(text)))
}
fn cat(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}
/// `MessageData.ofFormat fmt`.
#[lean_obj::lean_export("Lean.MessageData.ofFormat")]
pub fn message_of_format(fmt: Format) -> MessageData {
    of_format(fmt)
}
/// `MessageData.ofName n`: `format n`.
#[lean_obj::lean_export("Lean.MessageData.ofName")]
pub fn message_of_name(n: Name) -> MessageData {
    of_format(Format::text(
        slean_init::core_data::init::data::to_string::name::name_to_string(n, true),
    ))
}
/// `MessageData.bracket l f r`: `group (nest l.length (l ++ f ++ r))`.
#[lean_obj::lean_export("Lean.MessageData.bracket")]
pub fn message_bracket(l: LString, f: MessageData, r: LString) -> MessageData {
    let (l, r) = (&l, &r);
    let len = Nat::small(l.as_str().chars().count());
    let inner = cat(
        cat(of_format(Format::text(l.clone())), f),
        of_format(Format::text(r.clone())),
    );
    MessageData::group(MessageData::nest(len, inner))
}
/// `MessageData.paren f`.
#[lean_obj::lean_export("Lean.MessageData.paren")]
pub fn message_paren(f: MessageData) -> MessageData {
    message_bracket(LString::new("("), f, LString::new(")"))
}
/// `MessageData.sbracket f`.
#[lean_obj::lean_export("Lean.MessageData.sbracket")]
pub fn message_sbracket(f: MessageData) -> MessageData {
    message_bracket(LString::new("["), f, LString::new("]"))
}
fn join_sep_u(xs: &[MessageData], sep: &MessageData) -> MessageData {
    match xs {
        [] => of_format(Format::nil()),
        [a] => a.clone(),
        [a, rest @ ..] => cat(cat(a.clone(), sep.clone()), join_sep_u(rest, sep)),
    }
}
/// `MessageData.joinSep xs sep`: `a ++ sep ++ joinSep as sep`, nested to the right.
#[lean_obj::lean_export("Lean.MessageData.joinSep")]
pub fn message_join_sep(xs: List<MessageData>, sep: MessageData) -> MessageData {
    let v: Vec<MessageData> = xs.iter().cloned().collect();
    join_sep_u(&v, &sep)
}
fn of_list_u(v: &[MessageData]) -> MessageData {
    if v.is_empty() {
        return s("[]");
    }
    let sep = cat(
        of_format(Format::text(LString::new(","))),
        of_format(Format::line()),
    );
    message_sbracket(join_sep_u(v, &sep))
}
/// `MessageData.ofList xs`.
#[lean_obj::lean_export("Lean.MessageData.ofList")]
pub fn message_of_list(xs: List<MessageData>) -> MessageData {
    let v: Vec<MessageData> = xs.iter().cloned().collect();
    of_list_u(&v)
}
/// `MessageData.ofArray msgs`.
#[lean_obj::lean_export("Lean.MessageData.ofArray")]
pub fn message_of_array(msgs: LArray<MessageData>) -> MessageData {
    let v: Vec<MessageData> = msgs.iter().cloned().collect();
    of_list_u(&v)
}
fn serial_list(xs: List<MessageData>, word: &str) -> MessageData {
    let v: Vec<MessageData> = xs.iter().cloned().collect();
    match v.as_slice() {
        [] => s("– none –"),
        [x] => x.clone(),
        [x0, x1] => cat(cat(x0.clone(), s(&format!(" {word} "))), x1.clone()),
        [init @ .., last] => cat(
            cat(join_sep_u(init, &s(", ")), s(&format!(", {word} "))),
            last.clone(),
        ),
    }
}
/// `MessageData.orList xs`: `a, b, or c`.
#[lean_obj::lean_export("Lean.MessageData.orList")]
pub fn message_or_list(xs: List<MessageData>) -> MessageData {
    serial_list(xs, "or")
}
/// `MessageData.andList xs`: `a, b, and c`.
#[lean_obj::lean_export("Lean.MessageData.andList")]
pub fn message_and_list(xs: List<MessageData>) -> MessageData {
    serial_list(xs, "and")
}
fn labeled(label: &str, m: MessageData) -> MessageData {
    let line = || of_format(Format::line());
    cat(cat(cat(line(), line()), s(label)), m)
}
/// `MessageData.note m`: two line breaks, `Note: `, then `m`.
#[lean_obj::lean_export("Lean.MessageData.note")]
pub fn message_note(m: MessageData) -> MessageData {
    labeled("Note: ", m)
}
/// `MessageData.hint' m`.
#[lean_obj::lean_export("Lean.MessageData.hint'")]
pub fn message_hint_prime(m: MessageData) -> MessageData {
    labeled("Hint: ", m)
}
/// `MessageData.arrayExpr.toMessageData es i acc`: `acc` then the expressions from `i`, separated
/// by `, `, then `]`.
#[lean_obj::lean_export("Lean.MessageData.arrayExpr.toMessageData", boxed)]
pub fn message_array_expr(
    es: &LArray<lean_types::lean::expr::Expr>,
    i: Nat,
    acc: MessageData,
) -> MessageData {
    let start = i.to_u64().map_or(usize::MAX, |i| i as usize);
    let mut acc = acc;
    for (k, e) in es.iter().enumerate().skip(start) {
        let me = crate::data::vocab::message_format::of_expr_port(e.clone());
        acc = if k == 0 {
            cat(acc, me)
        } else {
            cat(cat(acc, s(", ")), me)
        };
    }
    cat(acc, s("]"))
}
fn has_synthetic_sorry_u(
    mctx: Option<&lean_types::lean::metavar_context::MetavarContext>,
    m: &MessageData,
) -> bool {
    use lean_types::lean::message::MessageDataContextApi;
    match m.view() {
        MessageDataView::OfLazy {
            has_synthetic_sorry,
            ..
        } => {
            let mctx = match mctx {
                Some(c) => c.clone(),
                None => crate::lean_globals::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
                    .get()
                    .default()
                    .clone(),
            };
            Closure::cast_ref(has_synthetic_sorry)
                .apply1(mctx.into_obj())
                .unbox()
                == Some(1)
        }
        MessageDataView::WithContext { a0, a1 } => has_synthetic_sorry_u(Some(a0.mctx()), a1),
        MessageDataView::WithNamingContext { a1, .. }
        | MessageDataView::Nest { a1, .. }
        | MessageDataView::Tagged { a1, .. } => has_synthetic_sorry_u(mctx, a1),
        MessageDataView::Group { a0 } => has_synthetic_sorry_u(mctx, a0),
        MessageDataView::Compose { a0, a1 } => {
            has_synthetic_sorry_u(mctx, a0) || has_synthetic_sorry_u(mctx, a1)
        }
        MessageDataView::Trace { msg, children, .. } => {
            has_synthetic_sorry_u(mctx, msg)
                || children.iter().any(|c| has_synthetic_sorry_u(mctx, c))
        }
        MessageDataView::OfOriginatingSyntax { a1, .. } => has_synthetic_sorry_u(mctx, a1),
        _ => false,
    }
}
/// `MessageData.hasSyntheticSorry msg`.
#[lean_obj::lean_export("Lean.MessageData.hasSyntheticSorry", boxed)]
pub fn message_has_synthetic_sorry(m: MessageData) -> bool {
    has_synthetic_sorry_u(None, &m)
}

/// `MessageLog.append l₁ l₂`: the reported and unreported messages concatenated, the logged kinds
/// merged.
#[lean_obj::lean_export("Lean.MessageLog.append")]
pub fn message_log_append(l1: MessageLog, l2: MessageLog) -> MessageLog {
    let reported = pa::append(parr(l1.reported()), &parr(l2.reported()));
    let unreported = pa::append(parr(l1.unreported()), &parr(l2.unreported()));
    let kinds = crate::data::data::name_map::basic::name_set_append(
        l1.logged_kinds().clone(),
        l2.logged_kinds().clone(),
    );
    MessageLog::mk(typed(reported), typed(unreported), kinds)
}

/// `MessageData.hasSyntheticSorry.visit mctx? msg` (private): the compiled entry.
#[lean_obj::lean_export(
    "_private.Lean.Message.0.Lean.MessageData.hasSyntheticSorry.visit",
    boxed
)]
pub fn has_synthetic_sorry_visit(
    mctx: lean_types::Option<lean_types::lean::metavar_context::MetavarContext>,
    m: MessageData,
) -> bool {
    has_synthetic_sorry_u(mctx.get(), &m)
}

/// Lean/Message.lean's closed terms reached at initialization (spec 002 FR16): built once.
pub mod closed_terms {
    use super::*;
    use lean_obj::LeanLazy;
    use lean_types::lean::data::persistent_array::PersistentArray;
    use slean_rt::containers::PersistentArrayExt;

    lean_obj::import! {
        pap fn severity_to_string_pap() -> lean_obj::closure::Closure = "l_Lean_MessageSeverity_toString___boxed" / 1;
    }

    /// `MessageLog.empty` (`instInhabitedMessageLog.default`'s `_closed_2`): both message arrays
    /// one shared empty `PersistentArray`, no logged kinds.
    static MESSAGE_LOG_EMPTY: LeanLazy<MessageLog> = LeanLazy::new(|| {
        let pa = PersistentArray::<Message>::empty();
        MessageLog::mk(
            pa.clone(),
            pa,
            crate::data::data::name_map::basic::name_set_empty(),
        )
    });
    /// `MessageLog.empty`.
    #[lean_obj::lean_export("Lean.MessageLog.empty", module = "Lean.Message")]
    pub fn message_log_empty() -> MessageLog {
        MESSAGE_LOG_EMPTY.get().clone()
    }
    /// `instTypeNameMessageData`: the type's name, `Lean.MessageData` (a `TypeName` is its name).
    static TYPE_NAME_MESSAGE_DATA: LeanLazy<Name> = LeanLazy::new(|| {
        slean_init::core_data::init::prelude::name_mk_str2(
            LString::new("Lean"),
            LString::new("MessageData"),
        )
    });
    /// `instTypeNameMessageData`.
    #[lean_obj::lean_export("Lean.instTypeNameMessageData", module = "Lean.Message")]
    pub fn inst_type_name_message_data() -> Name {
        TYPE_NAME_MESSAGE_DATA.get().clone()
    }
    /// `instToStringMessageSeverity`: `⟨MessageSeverity.toString⟩`.
    static TO_STRING_SEVERITY: LeanLazy<Obj> =
        LeanLazy::new(|| severity_to_string_pap().into_obj());
    /// `instToStringMessageSeverity`.
    #[lean_obj::lean_export("Lean.instToStringMessageSeverity", module = "Lean.Message")]
    pub fn inst_to_string_message_severity() -> Obj {
        TO_STRING_SEVERITY.get().clone()
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instImpl._@.Lean.Message.4238524789._hygCtx._hyg.139", module = "Lean.Message")] pub c_l_lean_instimpl_00_x40_lean_message_4238524789_hygctx_hyg_139 "Lean.instImpl._@.Lean.Message.4238524789._hygCtx._hyg.139" = {
        let v733_x_1 = s("MessageData");
        let v733_x_2 = c_l_lean_instimpl_closed_0_00_x40_lean_message_4238524789_hygctx_hyg_139();
        f_l_lean_name_mkstr2(v733_x_2.clone(), v733_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_instimpl_closed_0_00_x40_lean_message_4238524789_hygctx_hyg_139 "Lean.instImpl._closed_0._@.Lean.Message.4238524789._hygCtx._hyg.139" = { s("Lean") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.termM!_", module = "Lean.Message")] pub c_l_lean_termm_x21 "Lean.termM!_" = {
        let v1741_x_1 = nat(0);
        let v1752_x_1 = s("term");
        let v1741_x_2 = f_l_lean_name_mkstr1(v1752_x_1.clone());
        let v1742_x_1 = ctor(7, [v1741_x_2.clone(), v1741_x_1.clone()], 0).finish();
        let v1750_x_1 = s("interpolatedStr");
        let v1742_x_2 = f_l_lean_name_mkstr1(v1750_x_1.clone());
        let v1743_x_1 = ctor(1, [v1742_x_2.clone(), v1742_x_1.clone()], 0).finish();
        let v1748_x_1 = s("m!");
        let v1743_x_2 = ctor(5, [v1748_x_1.clone()], 0).finish();
        let v1746_x_1 = s("andthen");
        let v1743_x_3 = f_l_lean_name_mkstr1(v1746_x_1.clone());
        let v1744_x_1 = ctor(2, [v1743_x_3.clone(), v1743_x_2.clone(), v1743_x_1.clone()], 0).finish();
        let v1744_x_2 = nat(1024);
        let v1740_x_1 = s("termM!_");
        let v1740_x_2 = c_l_lean_instimpl_closed_0_00_x40_lean_message_4238524789_hygctx_hyg_139();
        let v1744_x_3 = f_l_lean_name_mkstr2(v1740_x_2.clone(), v1740_x_1.clone());
        ctor(3, [v1744_x_3.clone(), v1744_x_2.clone(), v1744_x_1.clone()], 0).finish()
    } }
}
