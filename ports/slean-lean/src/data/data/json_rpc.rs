//! Lean/Data/JsonRpc.lean: JSON-RPC request ids and messages: the order of ids, the
//! `ofMessage?` views, message metadata (`Message.metaData`, `MessageMetaData.toMessage`, and
//! `parseMessageMetaData`, the server's partial reader of compressed messages) and message kinds.
//! The hand-written instances (`ToJson`/`FromJson Message`, ids, error codes, the `Coe`s) are here
//! too (the stream functions are `stream_io`'s); the derived instances are lean-derive's.

use super::json_parse::{P, R, error_message, fail};
use lean_obj::closure::Closure;
use lean_obj::{LString, Value};
use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
use lean_types::lean::data::json::basic::{Json, JsonApi};
use lean_types::lean::data::json_rpc::{
    Message, MessageApi, MessageKind, MessageMetaData, MessageMetaDataApi, MessageMetaDataView,
    MessageView, Notification, NotificationApi, Request, RequestApi, RequestID, RequestIDApi,
    RequestIDView, Response, ResponseApi, ResponseError, ResponseErrorApi,
};
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;

/// `RequestID.lt a b`: strings before numbers before `null`... as Lean orders them.
#[lean_obj::lean_export("Lean.JsonRpc.RequestID.lt", boxed)]
pub fn request_id_lt(a: RequestID, b: RequestID) -> bool {
    match (a.view(), b.view()) {
        (RequestIDView::Str { s: x }, RequestIDView::Str { s: y }) => x.as_str() < y.as_str(),
        (RequestIDView::Num { n: x }, RequestIDView::Num { n: y }) => {
            super::json::lt(x.clone(), y.clone())
        }
        (RequestIDView::Null, RequestIDView::Num { .. }) => true,
        (RequestIDView::Null, RequestIDView::Str { .. }) => true,
        (RequestIDView::Num { .. }, RequestIDView::Str { .. }) => true,
        _ => false,
    }
}
/// `toJson params?` for an optional structured value.
fn params_json(p: &LOption<lean_types::lean::data::json::basic::Structured>) -> Json {
    match p.get() {
        None => Json::null(),
        Some(s) => super::json_from_to::structured_to_json(s.clone()),
    }
}
/// `Request.ofMessage? m`.
#[lean_obj::lean_export("Lean.JsonRpc.Request.ofMessage?")]
pub fn request_of_message_q(m: Message) -> LOption<Request<Json>> {
    match m.view() {
        MessageView::Request {
            id,
            method,
            params_q,
        } => LOption::some(Request::mk(
            id.clone(),
            method.clone(),
            params_json(params_q),
        )),
        _ => LOption::none(),
    }
}
/// `Notification.ofMessage? m`.
#[lean_obj::lean_export("Lean.JsonRpc.Notification.ofMessage?")]
pub fn notification_of_message_q(m: Message) -> LOption<Notification<Json>> {
    match m.view() {
        MessageView::Notification { method, params_q } => {
            LOption::some(Notification::mk(method.clone(), params_json(params_q)))
        }
        _ => LOption::none(),
    }
}
/// `Response.ofMessage? m`.
#[lean_obj::lean_export("Lean.JsonRpc.Response.ofMessage?")]
pub fn response_of_message_q(m: Message) -> LOption<Response<Json>> {
    match m.view() {
        MessageView::Response { id, result } => {
            LOption::some(Response::mk(id.clone(), result.clone()))
        }
        _ => LOption::none(),
    }
}
/// `ResponseError.ofMessage? m`.
#[lean_obj::lean_export("Lean.JsonRpc.ResponseError.ofMessage?")]
pub fn response_error_of_message_q(m: Message) -> LOption<ResponseError<Json>> {
    match m.view() {
        MessageView::ResponseError {
            id,
            code,
            message,
            data_q,
        } => LOption::some(ResponseError::mk(
            id.clone(),
            code,
            message.clone(),
            data_q.clone(),
        )),
        _ => LOption::none(),
    }
}
/// `Message.metaData m`.
#[lean_obj::lean_export("Lean.JsonRpc.Message.metaData")]
pub fn message_meta_data(m: Message) -> MessageMetaData {
    match m.view() {
        MessageView::Request { id, method, .. } => {
            MessageMetaData::request(id.clone(), method.clone())
        }
        MessageView::Notification { method, .. } => MessageMetaData::notification(method.clone()),
        MessageView::Response { id, .. } => MessageMetaData::response(id.clone()),
        MessageView::ResponseError {
            id,
            code,
            message,
            data_q,
        } => MessageMetaData::response_error(id.clone(), code, message.clone(), data_q.clone()),
        _ => unreachable!("Message has four constructors"),
    }
}
/// `MessageMetaData.toMessage m`.
#[lean_obj::lean_export("Lean.JsonRpc.MessageMetaData.toMessage")]
pub fn meta_data_to_message(m: MessageMetaData) -> Message {
    match m.view() {
        MessageMetaDataView::Request { id, method } => {
            Message::request(id.clone(), method.clone(), LOption::none())
        }
        MessageMetaDataView::Notification { method } => {
            Message::notification(method.clone(), LOption::none())
        }
        MessageMetaDataView::Response { id } => Message::response(id.clone(), Json::null()),
        MessageMetaDataView::ResponseError {
            id,
            code,
            message,
            data_q,
        } => Message::response_error(id.clone(), code, message.clone(), data_q.clone()),
        _ => unreachable!("MessageMetaData has four constructors"),
    }
}
/// `MessageKind.ofMessage m`.
#[lean_obj::lean_export("Lean.JsonRpc.MessageKind.ofMessage", boxed, ret_repr = u8)]
pub fn message_kind_of_message(m: &Message) -> MessageKind {
    match m.view() {
        MessageView::Request { .. } => MessageKind::Request,
        MessageView::Notification { .. } => MessageKind::Notification,
        MessageView::Response { .. } => MessageKind::Response,
        _ => MessageKind::ResponseError,
    }
}

// `parseMessageMetaData`.

impl P<'_> {
    /// `skip`: one character, if any.
    fn skip1(&mut self) -> R<()> {
        self.any().map(|_| ())
    }
    /// `messageMetaDataParser.parseStr`: a string literal.
    fn parse_str(&mut self) -> R<String> {
        if self.peek()? != '"' {
            return fail("expected \"");
        }
        self.pos += 1;
        self.str()
    }
    /// `messageMetaDataParser.parseRequestID`: a number, a string or `null`, each alternative tried
    /// when the previous failed without consuming input.
    fn parse_request_id(&mut self) -> R<RequestID> {
        let start = self.pos;
        match self.num() {
            Ok(n) => return Ok(RequestID::num(n)),
            Err(e) if self.pos != start => return Err(e),
            Err(_) => {}
        }
        match self.parse_str() {
            Ok(s) => return Ok(RequestID::str(LString::new(&s))),
            Err(e) if self.pos != start => return Err(e),
            Err(_) => {}
        }
        self.skip_string("null")?;
        Ok(RequestID::null())
    }
    fn meta_data(&mut self, input: &LString) -> R<MessageMetaData> {
        self.skip1()?;
        let k = self.parse_str()?;
        self.skip1()?;
        match k.as_str() {
            "id" => {
                let id = self.parse_request_id()?;
                self.skip1()?;
                self.parse_str()?;
                self.skip1()?;
                self.parse_str()?;
                self.skip1()?;
                match self.parse_str()?.as_str() {
                    "method" => {
                        self.skip1()?;
                        let method = self.parse_str()?;
                        Ok(MessageMetaData::request(id, LString::new(&method)))
                    }
                    "result" => Ok(MessageMetaData::response(id)),
                    _ => fail("expected `method` or `result` field"),
                }
            }
            "jsonrpc" => {
                self.parse_str()?;
                self.skip1()?;
                self.parse_str()?;
                self.skip1()?;
                let method = self.parse_str()?;
                Ok(MessageMetaData::notification(LString::new(&method)))
            }
            "error" => {
                let parsed = super::json_parse::parse(input.clone());
                match parsed.view() {
                    ExceptView::Ok { a0 } => {
                        let inst = Closure::from_obj(
                            crate::lean_globals::lean::data::json_rpc::INST_FROM_JSON_MESSAGE
                                .get()
                                .clone()
                                .into_obj(),
                        );
                        let r: Except<LString, Message> =
                            Except::from_obj(inst.into_apply1(a0.clone().into_obj()));
                        match r.view() {
                            ExceptView::Ok { a0: m } => match m.view() {
                                MessageView::ResponseError {
                                    id,
                                    code,
                                    message,
                                    data_q,
                                } => Ok(MessageMetaData::response_error(
                                    id.clone(),
                                    code,
                                    message.clone(),
                                    data_q.clone(),
                                )),
                                _ => fail("expected response error message kind"),
                            },
                            ExceptView::Error { a0: e } => fail(e.as_str()),
                        }
                    }
                    ExceptView::Error { a0 } => fail(a0.as_str()),
                }
            }
            _ => fail("expected `id`, `jsonrpc` or `error` field"),
        }
    }
}

/// A `Parser` iterator: the string and a byte position (`String.Pos` is its byte index).
type StrIt =
    lean_types::init::core::Sigma<LString, lean_types::init::data::string::defs::StringPos>;
type ParseResult<T> = lean_types::lean_std::internal::parsec::basic::ParseResult<T, StrIt>;

fn it_parts(it: &StrIt) -> (LString, usize) {
    let v = it.view();
    let pos = lean_obj::Nat::cast_ref(v.snd.as_obj())
        .to_u64()
        .map_or(usize::MAX, |p| p as usize);
    (v.fst.clone(), pos)
}

/// The `ParseResult` of a parse of `s` that stopped at `pos`.
fn parse_result<T: Value>(s: &LString, pos: usize, r: R<T>) -> ParseResult<T> {
    use lean_types::init::core::SigmaApi as _;
    use lean_types::lean_std::internal::parsec::basic::{
        Error, ErrorApi as _, ParseResultApi as _,
    };
    let it = StrIt::mk(
        s.clone(),
        Value::from_obj(lean_obj::Nat::from_u64(pos as u64).into_obj()),
    );
    match r {
        Ok(v) => ParseResult::success(it, v),
        Err(super::json_parse::E::Eof) => ParseResult::error(it, Error::eof()),
        Err(super::json_parse::E::Other(m)) => {
            ParseResult::error(it, Error::other(LString::new(&m)))
        }
    }
}

/// `messageMetaDataParser input` (`Parser MessageMetaData`) from `it`.
#[lean_obj::lean_export("_private.Lean.Data.JsonRpc.0.Lean.JsonRpc.messageMetaDataParser")]
pub fn message_meta_data_parser(input: LString, it: StrIt) -> ParseResult<MessageMetaData> {
    let (s, pos) = it_parts(&it);
    let mut p = P { s: s.as_str(), pos };
    let r = p.meta_data(&input);
    parse_result(&s, p.pos, r)
}

/// `messageMetaDataParser.parseStr` from `it`.
#[lean_obj::lean_export("_private.Lean.Data.JsonRpc.0.Lean.JsonRpc.messageMetaDataParser.parseStr")]
pub fn message_meta_data_parser_parse_str(it: StrIt) -> ParseResult<LString> {
    let (s, pos) = it_parts(&it);
    let mut p = P { s: s.as_str(), pos };
    let r = p.parse_str().map(|x| LString::new(&x));
    parse_result(&s, p.pos, r)
}

/// `messageMetaDataParser.parseRequestID` from `it`.
#[lean_obj::lean_export(
    "_private.Lean.Data.JsonRpc.0.Lean.JsonRpc.messageMetaDataParser.parseRequestID"
)]
pub fn message_meta_data_parser_parse_request_id(it: StrIt) -> ParseResult<RequestID> {
    let (s, pos) = it_parts(&it);
    let mut p = P { s: s.as_str(), pos };
    let r = p.parse_request_id();
    parse_result(&s, p.pos, r)
}

/// `parseMessageMetaData input`: the metadata of a compressed JSON-RPC message.
#[lean_obj::lean_export("Lean.JsonRpc.parseMessageMetaData")]
pub fn parse_message_meta_data(input: LString) -> Except<LString, MessageMetaData> {
    let mut p = P {
        s: input.as_str(),
        pos: 0,
    };
    match p.meta_data(&input) {
        Ok(m) => Except::ok(m),
        Err(e) => Except::error(LString::new(&error_message(p.pos, e))),
    }
}

// ## The hand-written instances (their functions; the compiler's lambdas take raw objects)

use lean_obj::{Int, Nat, Obj};
use lean_types::lean::data::json::basic::{JsonNumber, JsonView, Structured};

use lean_types::lean::data::json::from_to_json::basic::{FromJson, ToJson};
use lean_types::lean::data::json_rpc::ErrorCode;

/// `ErrorCode`'s JSON numbers, in constructor order.
const ERROR_CODES: [i64; 12] = [
    -32700, -32600, -32601, -32602, -32603, -32002, -32001, -32801, -32800, -32900, -32901, -32902,
];

fn json_int(k: i64) -> Json {
    Json::num(JsonNumber::mk(Int::from_i64(k), Nat::small(0)))
}

/// `toJson (o : Option α)` at `ToJson α := inst`: `null` for `none`.
fn opt_to_json(inst: &Obj, o: &LOption<Obj>) -> Json {
    match o.get() {
        Some(v) => Json::from_obj(Closure::cast_ref(inst).apply1(v.clone())),
        None => Json::null(),
    }
}

fn str_except(r: Result<Obj, LString>) -> Obj {
    match r {
        Ok(v) => Except::<LString, Obj>::ok(v).into_obj(),
        Err(e) => Except::<LString, Obj>::error(e).into_obj(),
    }
}

/// `Lean.JsonRpc.instOfNatRequestID n`: `⟨RequestID.num n⟩`.
#[lean_obj::lean_export("Lean.JsonRpc.instOfNatRequestID")]
pub fn inst_of_nat_request_id(n: Nat) -> lean_types::init::prelude::OfNat<RequestID> {
    Value::from_obj(RequestID::num(JsonNumber::mk(Int::of_nat(&n), Nat::small(0))).into_obj())
}

/// `Lean.JsonRpc.instToStringRequestID._lam_0`: `"\"s\""`, the number, or `null`.
#[lean_obj::lean_export("Lean.JsonRpc.instToStringRequestID._lam_0")]
pub fn to_string_request_id(rid: Obj) -> Obj {
    let s = match RequestID::from_obj(rid).view() {
        RequestIDView::Str { s } => format!("\"{}\"", s.as_str()),
        RequestIDView::Num { n } => crate::data::data::json::to_string(n.clone())
            .as_str()
            .to_string(),
        RequestIDView::Null => "null".to_string(),
        _ => unreachable!(),
    };
    LString::new(&s).into_obj()
}

/// `Lean.JsonRpc.instCoeStringRequestID._lam_0`: `RequestID.str`.
#[lean_obj::lean_export("Lean.JsonRpc.instCoeStringRequestID._lam_0")]
pub fn coe_string_request_id(s: Obj) -> Obj {
    RequestID::str(LString::from_obj(s)).into_obj()
}

/// `Lean.JsonRpc.instCoeJsonNumberRequestID._lam_0`: `RequestID.num`.
#[lean_obj::lean_export("Lean.JsonRpc.instCoeJsonNumberRequestID._lam_0")]
pub fn coe_json_number_request_id(n: Obj) -> Obj {
    RequestID::num(JsonNumber::from_obj(n)).into_obj()
}

/// `Lean.JsonRpc.instDecidableLtRequestID a b`: `RequestID.lt a b`.
#[lean_obj::lean_export("Lean.JsonRpc.instDecidableLtRequestID", boxed)]
pub fn inst_decidable_lt_request_id(a: RequestID, b: RequestID) -> bool {
    request_id_lt(a, b)
}

/// `Lean.JsonRpc.instFromJsonErrorCode._lam_0`: the error code of its JSON number.
#[lean_obj::lean_export("Lean.JsonRpc.instFromJsonErrorCode._lam_0", boxed)]
pub fn from_json_error_code(j: &Obj) -> Obj {
    if let JsonView::Num { n } = Json::cast_ref(j).view()
        && n.exponent().is_zero()
        && let Some(m) = n.mantissa().to_i64()
        && let Some(k) = ERROR_CODES.iter().position(|&c| c == m)
    {
        return Except::<LString, Obj>::ok(Obj::boxed(k)).into_obj();
    }
    str_except(Err(LString::new("expected error code")))
}

/// `Lean.JsonRpc.instToJsonErrorCode._lam_0`.
#[lean_obj::lean_export("Lean.JsonRpc.instToJsonErrorCode._lam_0", boxed)]
pub fn to_json_error_code(code: u8) -> Obj {
    json_int(ERROR_CODES[code as usize]).into_obj()
}

/// `Lean.JsonRpc.instFromJsonRequestID._lam_0`: a string or a number.
#[lean_obj::lean_export("Lean.JsonRpc.instFromJsonRequestID._lam_0")]
pub fn from_json_request_id(j: Obj) -> Obj {
    match Json::from_obj(j).view() {
        JsonView::Str { s } => str_except(Ok(RequestID::str(s.clone()).into_obj())),
        JsonView::Num { n } => str_except(Ok(RequestID::num(n.clone()).into_obj())),
        _ => str_except(Err(LString::new(
            "a request id needs to be a number or a string",
        ))),
    }
}

/// `Lean.JsonRpc.instToJsonRequestID._lam_0`.
#[lean_obj::lean_export("Lean.JsonRpc.instToJsonRequestID._lam_0")]
pub fn to_json_request_id(rid: Obj) -> Obj {
    request_id_to_json(&RequestID::from_obj(rid)).into_obj()
}

fn request_id_to_json(rid: &RequestID) -> Json {
    match rid.view() {
        RequestIDView::Str { s } => Json::str(s.clone()),
        RequestIDView::Num { n } => Json::num(n.clone()),
        RequestIDView::Null => Json::null(),
        _ => unreachable!(),
    }
}

fn kv(k: &str, v: Json) -> lean_types::Prod<LString, Json> {
    lean_types::Prod::new(LString::new(k), v)
}

/// `Lean.JsonRpc.instToJsonMessage._lam_0 instStructured instJson m`: the message's JSON object,
/// `"jsonrpc": "2.0"` first, optional fields only when present.
#[lean_obj::lean_export("Lean.JsonRpc.instToJsonMessage._lam_0")]
pub fn to_json_message(_inst_structured: Obj, _inst_json: Obj, m: Obj) -> Obj {
    message_to_json(&Message::from_obj(m)).into_obj()
}

pub(crate) fn message_to_json(m: &Message) -> Json {
    let structured = |p: &LOption<Structured>| {
        p.get()
            .map(|s| crate::data::data::json_from_to::structured_to_json(s.clone()))
    };
    let mut fields = vec![kv("jsonrpc", Json::str(LString::new("2.0")))];
    match m.view() {
        MessageView::Request {
            id,
            method,
            params_q,
        } => {
            fields.push(kv("id", request_id_to_json(id)));
            fields.push(kv("method", Json::str(method.clone())));
            if let Some(p) = structured(params_q) {
                fields.push(kv("params", p));
            }
        }
        MessageView::Notification { method, params_q } => {
            fields.push(kv("method", Json::str(method.clone())));
            if let Some(p) = structured(params_q) {
                fields.push(kv("params", p));
            }
        }
        MessageView::Response { id, result } => {
            fields.push(kv("id", request_id_to_json(id)));
            fields.push(kv("result", result.clone()));
        }
        MessageView::ResponseError {
            id,
            code,
            message,
            data_q,
        } => {
            fields.push(kv("id", request_id_to_json(id)));
            let mut err = vec![
                kv("code", json_int(ERROR_CODES[code as usize])),
                kv("message", Json::str(message.clone())),
            ];
            if let Some(d) = data_q.get() {
                err.push(kv("data", d.clone()));
            }
            fields.push(kv(
                "error",
                crate::data::data::json::mk_obj(&lean_types::List::from_vec(err)),
            ));
        }
        _ => unreachable!(),
    }
    crate::data::data::json::mk_obj(&lean_types::List::from_vec(fields))
}

/// `j.getObjVal? k`.
fn get_val(j: &Json, k: &str) -> Result<Json, LString> {
    match crate::data::data::json::get_obj_val_q(j.clone(), &LString::new(k)).view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.clone()),
        _ => unreachable!(),
    }
}

/// `j.getObjValAs? α k`: `fromJson? (j.getObjValD k)`, a missing property read as `null`.
fn get_as(j: &Json, k: &str, from: impl Fn(Json) -> Result<Obj, LString>) -> Result<Obj, LString> {
    from(get_val(j, k).unwrap_or_else(|_| Json::null()))
}

fn request_id_from_json(j: Json) -> Result<Obj, LString> {
    match Except::<LString, Obj>::from_obj(from_json_request_id(j.into_obj())).view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.clone()),
        _ => unreachable!(),
    }
}

fn string_from_json(j: Json) -> Result<Obj, LString> {
    match crate::data::data::json::get_str_q(j).view() {
        ExceptView::Ok { a0 } => Ok(a0.clone().into_obj()),
        ExceptView::Error { a0 } => Err(a0.clone()),
        _ => unreachable!(),
    }
}

fn structured_from_json(j: Json) -> Result<Obj, LString> {
    let inst =
        crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_STRUCTURED
            .get()
            .clone();
    match Except::<LString, Obj>::from_obj(
        Closure::from_obj(inst.into_obj()).into_apply1(j.into_obj()),
    )
    .view()
    {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.clone()),
        _ => unreachable!(),
    }
}

/// `Lean.JsonRpc.instFromJsonMessage._lam_0 ... j` (its first four arguments are the decoders it
/// uses): version 2.0, then a request, a notification, a response or a response error, the first
/// that decodes.
#[lean_obj::lean_export("Lean.JsonRpc.instFromJsonMessage._lam_0")]
pub fn from_json_message(_i1: Obj, _i2: Obj, _i3: Obj, _i4: Obj, j: Obj) -> Obj {
    str_except(message_from_json(&Json::from_obj(j)).map(Value::into_obj))
}

pub(crate) fn message_from_json(j: &Json) -> Result<Message, LString> {
    match crate::data::data::json::get_obj_val_q(j.clone(), &LString::new("jsonrpc")).view() {
        ExceptView::Ok { a0 } => {
            if !matches!(a0.view(), JsonView::Str { s } if s.as_str() == "2.0") {
                return Err(LString::new("only version 2.0 of JSON RPC is supported"));
            }
        }
        ExceptView::Error { a0 } => return Err(a0.clone()),
        _ => unreachable!(),
    }
    let params = || {
        get_as(j, "params", structured_from_json)
            .ok()
            .map(Structured::from_obj)
    };
    let opt = |o: Option<Structured>| match o {
        Some(s) => LOption::some(s),
        None => LOption::none(),
    };
    let request = || -> Result<Message, LString> {
        let id = RequestID::from_obj(get_as(j, "id", request_id_from_json)?);
        let method = LString::from_obj(get_as(j, "method", string_from_json)?);
        Ok(Message::request(id, method, opt(params())))
    };
    let notification = || -> Result<Message, LString> {
        let method = LString::from_obj(get_as(j, "method", string_from_json)?);
        Ok(Message::notification(method, opt(params())))
    };
    let response = || -> Result<Message, LString> {
        let id = RequestID::from_obj(get_as(j, "id", request_id_from_json)?);
        let result = get_val(j, "result")?;
        Ok(Message::response(id, result))
    };
    let response_error = || -> Result<Message, LString> {
        let id = RequestID::from_obj(get_as(j, "id", request_id_from_json)?);
        let err = get_val(j, "error")?;
        let code = get_as(&err, "code", |v| {
            match Except::<LString, Obj>::from_obj(from_json_error_code(v.as_obj())).view() {
                ExceptView::Ok { a0 } => Ok(a0.clone()),
                ExceptView::Error { a0 } => Err(a0.clone()),
                _ => unreachable!(),
            }
        })?;
        let message = LString::from_obj(get_as(&err, "message", string_from_json)?);
        let data = get_val(&err, "data").ok();
        let data = match data {
            Some(d) => LOption::some(d),
            None => LOption::none(),
        };
        Ok(Message::response_error(
            id,
            ErrorCode::from_repr(code.unbox().unwrap_or(0) as u8),
            message,
            data,
        ))
    };
    // `a <|> b`: `b` when `a` fails.
    request()
        .or_else(|_| notification())
        .or_else(|_| response())
        .or_else(|_| response_error())
}

/// `toStructured? v |>.toOption` at `ToJson α := inst`.
fn to_structured_opt(inst: &Obj, v: Obj) -> LOption<Structured> {
    let r =
        crate::data::data::json_from_to::to_structured_q::<Obj>(Value::from_obj(inst.clone()), v);
    match r.view() {
        ExceptView::Ok { a0 } => LOption::some(a0.clone()),
        _ => LOption::none(),
    }
}

/// `(r : Request α) : Message` (`instCoeOutRequestMessageOfToJson`'s function).
#[lean_obj::lean_export("Lean.JsonRpc.instCoeOutRequestMessageOfToJson._redArg._lam_0")]
pub fn coe_out_request_message(inst: Obj, r: Obj) -> Obj {
    let r = Request::<Obj>::from_obj(r);
    Message::request(
        r.id().clone(),
        r.method().clone(),
        to_structured_opt(&inst, r.param().clone()),
    )
    .into_obj()
}

/// `(n : Notification α) : Message`.
#[lean_obj::lean_export("Lean.JsonRpc.instCoeOutNotificationMessageOfToJson._redArg._lam_0")]
pub fn coe_out_notification_message(inst: Obj, n: Obj) -> Obj {
    let n = Notification::<Obj>::from_obj(n);
    Message::notification(
        n.method().clone(),
        to_structured_opt(&inst, n.param().clone()),
    )
    .into_obj()
}

/// `(r : Response α) : Message`.
#[lean_obj::lean_export("Lean.JsonRpc.instCoeOutResponseMessageOfToJson._redArg._lam_0")]
pub fn coe_out_response_message(inst: Obj, r: Obj) -> Obj {
    let r = Response::<Obj>::from_obj(r);
    Message::response(
        r.id().clone(),
        Json::from_obj(Closure::from_obj(inst).into_apply1(r.result().clone())),
    )
    .into_obj()
}

/// `(r : ResponseError α) : Message`.
#[lean_obj::lean_export("Lean.JsonRpc.instCoeOutResponseErrorMessageOfToJson._redArg._lam_0")]
pub fn coe_out_response_error_message(inst: Obj, r: Obj) -> Obj {
    let r = ResponseError::<Obj>::from_obj(r);
    let data = match r.data_q().get() {
        Some(d) => LOption::some(Json::from_obj(
            Closure::from_obj(inst).into_apply1(d.clone()),
        )),
        None => LOption::none(),
    };
    Message::response_error(r.id().clone(), r.code(), r.message().clone(), data).into_obj()
}

/// `(r : ResponseError Unit) : Message` (`instCoeOutResponseErrorUnitMessage._lam_0`).
#[lean_obj::lean_export("Lean.JsonRpc.instCoeOutResponseErrorUnitMessage._lam_0")]
pub fn coe_out_response_error_unit_message(r: Obj) -> Obj {
    let r = ResponseError::<Obj>::from_obj(r);
    Message::response_error(
        r.id().clone(),
        r.code(),
        r.message().clone(),
        LOption::none(),
    )
    .into_obj()
}

fn coe_closure(inst: Obj, f: fn(Obj, Obj) -> Obj) -> Obj {
    let inst = lean_obj::Shared::new(inst);
    crate::data::data::lsp::closure_fn(1, move |a| f(inst.get().clone(), a[0].clone())).into_obj()
}

/// `Lean.JsonRpc.instCoeOutRequestMessageOfToJson`.
#[lean_obj::lean_export("Lean.JsonRpc.instCoeOutRequestMessageOfToJson", erased = [0])]
pub fn inst_coe_out_request_message(
    inst: ToJson<Obj>,
) -> lean_types::init::coe::CoeOut<Request<Obj>> {
    Value::from_obj(coe_closure(inst.into_obj(), coe_out_request_message))
}
#[lean_obj::lean_export("Lean.JsonRpc.instCoeOutRequestMessageOfToJson._redArg")]
pub fn inst_coe_out_request_message_red_arg(inst: Obj) -> Obj {
    coe_closure(inst, coe_out_request_message)
}

/// `Lean.JsonRpc.instCoeOutNotificationMessageOfToJson`.
#[lean_obj::lean_export("Lean.JsonRpc.instCoeOutNotificationMessageOfToJson", erased = [0])]
pub fn inst_coe_out_notification_message(
    inst: ToJson<Obj>,
) -> lean_types::init::coe::CoeOut<Notification<Obj>> {
    Value::from_obj(coe_closure(inst.into_obj(), coe_out_notification_message))
}
#[lean_obj::lean_export("Lean.JsonRpc.instCoeOutNotificationMessageOfToJson._redArg")]
pub fn inst_coe_out_notification_message_red_arg(inst: Obj) -> Obj {
    coe_closure(inst, coe_out_notification_message)
}

/// `Lean.JsonRpc.instCoeOutResponseMessageOfToJson`.
#[lean_obj::lean_export("Lean.JsonRpc.instCoeOutResponseMessageOfToJson", erased = [0])]
pub fn inst_coe_out_response_message(
    inst: ToJson<Obj>,
) -> lean_types::init::coe::CoeOut<Response<Obj>> {
    Value::from_obj(coe_closure(inst.into_obj(), coe_out_response_message))
}
#[lean_obj::lean_export("Lean.JsonRpc.instCoeOutResponseMessageOfToJson._redArg")]
pub fn inst_coe_out_response_message_red_arg(inst: Obj) -> Obj {
    coe_closure(inst, coe_out_response_message)
}

/// `Lean.JsonRpc.instCoeOutResponseErrorMessageOfToJson`.
#[lean_obj::lean_export("Lean.JsonRpc.instCoeOutResponseErrorMessageOfToJson", erased = [0])]
pub fn inst_coe_out_response_error_message(
    inst: ToJson<Obj>,
) -> lean_types::init::coe::CoeOut<ResponseError<Obj>> {
    Value::from_obj(coe_closure(inst.into_obj(), coe_out_response_error_message))
}
#[lean_obj::lean_export("Lean.JsonRpc.instCoeOutResponseErrorMessageOfToJson._redArg")]
pub fn inst_coe_out_response_error_message_red_arg(inst: Obj) -> Obj {
    coe_closure(inst, coe_out_response_error_message)
}

/// `Lean.JsonRpc.instFromJsonNotification._lam_0 instStructured inst j`: a notification message
/// whose parameters decode.
#[lean_obj::lean_export("Lean.JsonRpc.instFromJsonNotification._redArg._lam_0")]
pub fn from_json_notification(inst_structured: Obj, inst: Obj, j: Obj) -> Obj {
    let msg = match message_from_json(&Json::from_obj(j)) {
        Ok(m) => m,
        Err(e) => return str_except(Err(e)),
    };
    let MessageView::Notification { method, params_q } = msg.view() else {
        return str_except(Err(LString::new("not a notification")));
    };
    let pj = opt_to_json(
        &inst_structured,
        &LOption::<Obj>::from_obj(params_q.clone().into_obj()),
    );
    match Except::<LString, Obj>::from_obj(Closure::from_obj(inst).into_apply1(pj.into_obj()))
        .view()
    {
        ExceptView::Ok { a0 } => {
            str_except(Ok(
                Notification::<Obj>::mk(method.clone(), a0.clone()).into_obj()
            ))
        }
        ExceptView::Error { a0 } => str_except(Err(a0.clone())),
        _ => unreachable!(),
    }
}

lean_obj::import! {
    pap fn structured_to_json_pap() -> Closure = "l_Lean_Json_Structured_toJson" / 1;
}

/// `Lean.JsonRpc.instFromJsonNotification`.
#[lean_obj::lean_export("Lean.JsonRpc.instFromJsonNotification", erased = [0], red_arg(x1))]
pub fn inst_from_json_notification(inst: FromJson<Obj>) -> FromJson<Notification<Obj>> {
    Value::from_obj(inst_from_json_notification_red_arg(inst.into_obj()))
}
pub fn inst_from_json_notification_red_arg(inst: Obj) -> Obj {
    let (s, inst) = (
        lean_obj::Shared::new(structured_to_json_pap().into_obj()),
        lean_obj::Shared::new(inst),
    );
    crate::data::data::lsp::closure_fn(1, move |a| {
        from_json_notification(s.get().clone(), inst.get().clone(), a[0].clone())
    })
    .into_obj()
}

// ### The instance constants whose value is their function's closure (spec 002 FR16): built here, so
// nothing is copied from the compiled original.

lean_obj::import! {
    pap fn inst_coe_json_number_request_id_pap() -> lean_obj::closure::Closure = "l_Lean_JsonRpc_instCoeJsonNumberRequestID___lam__0" / 1;
}
/// `Lean.JsonRpc.instCoeJsonNumberRequestID`: its function's closure.
#[lean_obj::lean_export(
    "Lean.JsonRpc.instCoeJsonNumberRequestID",
    module = "Lean.Data.JsonRpc"
)]
pub fn inst_coe_json_number_request_id() -> lean_obj::Obj {
    inst_coe_json_number_request_id_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_coe_out_response_error_unit_message_pap() -> lean_obj::closure::Closure = "l_Lean_JsonRpc_instCoeOutResponseErrorUnitMessage___lam__0" / 1;
}
/// `Lean.JsonRpc.instCoeOutResponseErrorUnitMessage`: its function's closure.
#[lean_obj::lean_export(
    "Lean.JsonRpc.instCoeOutResponseErrorUnitMessage",
    module = "Lean.Data.JsonRpc"
)]
pub fn inst_coe_out_response_error_unit_message() -> lean_obj::Obj {
    inst_coe_out_response_error_unit_message_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_coe_string_request_id_pap() -> lean_obj::closure::Closure = "l_Lean_JsonRpc_instCoeStringRequestID___lam__0" / 1;
}
/// `Lean.JsonRpc.instCoeStringRequestID`: its function's closure.
#[lean_obj::lean_export("Lean.JsonRpc.instCoeStringRequestID", module = "Lean.Data.JsonRpc")]
pub fn inst_coe_string_request_id() -> lean_obj::Obj {
    inst_coe_string_request_id_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_error_code_pap() -> lean_obj::closure::Closure = "l_Lean_JsonRpc_instFromJsonErrorCode___lam__0___boxed" / 1;
}
/// `Lean.JsonRpc.instFromJsonErrorCode`: its function's closure.
#[lean_obj::lean_export("Lean.JsonRpc.instFromJsonErrorCode", module = "Lean.Data.JsonRpc")]
pub fn inst_from_json_error_code() -> lean_obj::Obj {
    inst_from_json_error_code_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_request_id_pap() -> lean_obj::closure::Closure = "l_Lean_JsonRpc_instFromJsonRequestID___lam__0" / 1;
}
/// `Lean.JsonRpc.instFromJsonRequestID`: its function's closure.
#[lean_obj::lean_export("Lean.JsonRpc.instFromJsonRequestID", module = "Lean.Data.JsonRpc")]
pub fn inst_from_json_request_id() -> lean_obj::Obj {
    inst_from_json_request_id_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_error_code_pap() -> lean_obj::closure::Closure = "l_Lean_JsonRpc_instToJsonErrorCode___lam__0___boxed" / 1;
}
/// `Lean.JsonRpc.instToJsonErrorCode`: its function's closure.
#[lean_obj::lean_export("Lean.JsonRpc.instToJsonErrorCode", module = "Lean.Data.JsonRpc")]
pub fn inst_to_json_error_code() -> lean_obj::Obj {
    inst_to_json_error_code_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_request_id_pap() -> lean_obj::closure::Closure = "l_Lean_JsonRpc_instToJsonRequestID___lam__0" / 1;
}
/// `Lean.JsonRpc.instToJsonRequestID`: its function's closure.
#[lean_obj::lean_export("Lean.JsonRpc.instToJsonRequestID", module = "Lean.Data.JsonRpc")]
pub fn inst_to_json_request_id() -> lean_obj::Obj {
    inst_to_json_request_id_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_string_request_id_pap() -> lean_obj::closure::Closure = "l_Lean_JsonRpc_instToStringRequestID___lam__0" / 1;
}
/// `Lean.JsonRpc.instToStringRequestID`: its function's closure.
#[lean_obj::lean_export("Lean.JsonRpc.instToStringRequestID", module = "Lean.Data.JsonRpc")]
pub fn inst_to_string_request_id() -> lean_obj::Obj {
    inst_to_string_request_id_pap().into_obj()
}

/// `Lean.JsonRpc.instToJsonMessage`: its function's closure (the instances it is closed over are
/// `Structured`'s and `Json`'s, which the function inlines).
#[lean_obj::lean_export("Lean.JsonRpc.instToJsonMessage", module = "Lean.Data.JsonRpc")]
pub fn inst_to_json_message() -> lean_obj::Obj {
    crate::data::data::lsp::closure_fn(1, |a| {
        message_to_json(&Message::from_obj(a[0].clone())).into_obj()
    })
    .into_obj()
}

/// `Lean.JsonRpc.instFromJsonMessage`: its function's closure.
#[lean_obj::lean_export("Lean.JsonRpc.instFromJsonMessage", module = "Lean.Data.JsonRpc")]
pub fn inst_from_json_message() -> lean_obj::Obj {
    crate::data::data::lsp::closure_fn(1, |a| {
        str_except(message_from_json(&Json::from_obj(a[0].clone())).map(Value::into_obj))
    })
    .into_obj()
}

/// `Lean.JsonRpc.RequestID.ltProp`: `⟨fun a b => RequestID.lt a b = true⟩` (a proposition: erased).
#[lean_obj::lean_export("Lean.JsonRpc.RequestID.ltProp", module = "Lean.Data.JsonRpc")]
pub fn request_id_lt_prop() -> lean_obj::Obj {
    Obj::boxed(0)
}
/// `Lean.JsonRpc.instLTRequestID`: `RequestID.ltProp` (erased).
#[lean_obj::lean_export("Lean.JsonRpc.instLTRequestID", module = "Lean.Data.JsonRpc")]
pub fn inst_lt_request_id() -> lean_obj::Obj {
    Obj::boxed(0)
}
