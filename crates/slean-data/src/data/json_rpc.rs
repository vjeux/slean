//! Lean/Data/JsonRpc.lean: JSON-RPC request ids and messages: the order of ids, the
//! `ofMessage?` views, message metadata (`Message.metaData`, `MessageMetaData.toMessage`, and
//! `parseMessageMetaData`, the server's partial reader of compressed messages) and message kinds.
//! Derived instances, the hand-written ones (`ToJson`/`FromJson Message`, ids, error codes) and the
//! stream functions stay Lean's.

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
pub fn notification_of_message_q(m: Message) -> LOption<Notification<Json>> {
    match m.view() {
        MessageView::Notification { method, params_q } => {
            LOption::some(Notification::mk(method.clone(), params_json(params_q)))
        }
        _ => LOption::none(),
    }
}
/// `Response.ofMessage? m`.
pub fn response_of_message_q(m: Message) -> LOption<Response<Json>> {
    match m.view() {
        MessageView::Response { id, result } => {
            LOption::some(Response::mk(id.clone(), result.clone()))
        }
        _ => LOption::none(),
    }
}
/// `ResponseError.ofMessage? m`.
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
                            lean_calls::lean::data::json_rpc::INST_FROM_JSON_MESSAGE
                                .get()
                                .clone()
                                .into_obj(),
                        );
                        let r: Except<LString, Message> =
                            Except::from_obj(inst.apply1(a0.clone().into_obj()));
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

/// `parseMessageMetaData input`: the metadata of a compressed JSON-RPC message.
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
