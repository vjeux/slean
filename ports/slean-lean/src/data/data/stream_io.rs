//! The stream I/O of the JSON-RPC/LSP transport: Lean/Data/Json/Stream.lean (`readUTF8`,
//! `readJson`, `writeJson`), Lean/Data/JsonRpc.lean (`readMessage`, `writeMessage`,
//! `writeResponseError`) and Lean/Data/Lsp/Communication.lean (the `Content-Length` framing:
//! `readHeaderFields`, `readLspHeader`, `readLspMessage`, `readLspMessageAsString`,
//! `writeSerializedLspMessage`, `writeLspMessage`, `writeLspResponseError`). A stream is Lean's
//! `IO.FS.Stream`, a structure of `IO` closures; the generic `…As` readers and writers stay
//! compiled (they take `FromJson`/`ToJson` instances).

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::ffi::IntoBoxed;
use lean_obj::{LByteArray as ByteArray, LString, Nat, Obj, Value};
use lean_types::ProdApi;
use lean_types::init::prelude::ExceptView;
use lean_types::init::system::io::Stream;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::data::json_rpc::{Message, MessageApi, ResponseError, ResponseErrorApi};
use lean_types::prelude::*;

type IoResult<T> = Result<T, IoError>;

fn field(s: &Stream, i: usize) -> &Closure {
    Closure::cast_ref(
        s.as_obj()
            .ctor()
            .expect("IO.FS.Stream: a structure")
            .field(i),
    )
}
fn io(r: Obj) -> IoResult<Obj> {
    decode_est_out(r).map_err(IoError::from_obj)
}
fn user_error(msg: String) -> IoError {
    IoError::user_error(LString::new(&msg))
}
fn err_string(e: &IoError) -> String {
    slean_init::system::init::system::io_error::to_string(e.clone())
        .as_str()
        .to_string()
}
/// `h.read (USize.ofNat nBytes)`.
fn read(h: &Stream, n_bytes: &Nat) -> IoResult<ByteArray> {
    // `USize.ofNat`: the value modulo 2^64 (the low limb of a big number).
    let n = n_bytes.to_u64().unwrap_or_else(|| {
        n_bytes
            .limbs()
            .and_then(|l| l.first().copied())
            .unwrap_or(0)
    }) as usize;
    io(field(h, 1).apply2(n.into_boxed(), Obj::boxed(0))).map(ByteArray::from_obj)
}
/// `h.getLine`.
fn get_line(h: &Stream) -> IoResult<LString> {
    io(field(h, 3).apply1(Obj::boxed(0))).map(LString::from_obj)
}
/// `h.putStr s`.
pub(crate) fn put_str(h: &Stream, s: LString) -> IoResult<()> {
    io(field(h, 4).apply2(s.into_obj(), Obj::boxed(0))).map(drop)
}
/// `h.flush`.
fn flush(h: &Stream) -> IoResult<()> {
    io(field(h, 0).apply1(Obj::boxed(0))).map(drop)
}
fn utf8(bytes: &ByteArray) -> IoResult<LString> {
    match std::str::from_utf8(bytes.as_slice()) {
        Ok(s) => Ok(LString::new(s)),
        Err(_) => Err(user_error("invalid UTF-8".to_string())),
    }
}

/// `IO.FS.Stream.readExactly h nBytes` (Lean v4.38 `Lean/Data/Json/Stream.lean`).
fn read_exactly(h: &Stream, n_bytes: &Nat) -> IoResult<ByteArray> {
    let target = n_bytes.to_u64().unwrap_or(0) as usize;
    let first = read(h, n_bytes)?;
    if first.as_slice().len() >= target {
        return Ok(first);
    }
    let mut buf = first.as_slice().to_vec();
    while buf.len() < target {
        let rem = Nat::small(target - buf.len());
        let chunk = read(h, &rem)?;
        let slice = chunk.as_slice();
        if slice.is_empty() {
            return Err(user_error(format!(
                "Stream was closed after {} of {} bytes",
                buf.len(),
                target
            )));
        }
        buf.extend_from_slice(slice);
    }
    Ok(ByteArray::from_slice(&buf))
}

/// `IO.FS.Stream.readUTF8 h nBytes`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.readUTF8", io, boxed)]
pub fn read_utf8(h: Stream, n_bytes: &Nat) -> IoResult<LString> {
    utf8(&read_exactly(&h, n_bytes)?)
}
/// `IO.FS.Stream.readJson h nBytes`: a parse error is `IO.ofExcept`'s user error.
#[lean_obj::lean_export("Lean.IO.FS.Stream.readJson", io, boxed)]
pub fn read_json(h: Stream, n_bytes: &Nat) -> IoResult<Json> {
    read_json_u(&h, n_bytes)
}
fn read_json_u(h: &Stream, n_bytes: &Nat) -> IoResult<Json> {
    let s = utf8(&read_exactly(h, n_bytes)?)?;
    let parsed = crate::data::data::json_parse::parse(s);
    match parsed.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(IoError::user_error(a0.clone())),
    }
}
/// `IO.FS.Stream.writeJson h j`: the compressed text, then a flush.
#[lean_obj::lean_export("Lean.IO.FS.Stream.writeJson", io, boxed, types(ret = "()"))]
pub fn write_json(h: Stream, j: Json) -> IoResult<Obj> {
    write_json_u(&h, j)
}
fn write_json_u(h: &Stream, j: Json) -> IoResult<Obj> {
    put_str(h, crate::data::data::json::compress(j))?;
    flush(h)?;
    Ok(Obj::boxed(0))
}
fn from_json_message(j: &Json) -> Result<Message, LString> {
    let inst = crate::lean_globals::lean::data::json_rpc::INST_FROM_JSON_MESSAGE
        .get()
        .clone();
    let r = Closure::from_obj(inst.into_obj()).apply1(j.clone().into_obj());
    let r = lean_types::init::prelude::Except::<LString, Message>::from_obj(r);
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.clone()),
    }
}
fn to_json_message(m: Message) -> Json {
    let inst = crate::lean_globals::lean::data::json_rpc::INST_TO_JSON_MESSAGE
        .get()
        .clone();
    Json::from_obj(Closure::from_obj(inst.into_obj()).apply1(m.into_obj()))
}
/// `IO.FS.Stream.readMessage h nBytes`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.readMessage", io, boxed)]
pub fn read_message(h: Stream, n_bytes: &Nat) -> IoResult<Message> {
    read_message_u(&h, n_bytes)
}
fn read_message_u(h: &Stream, n_bytes: &Nat) -> IoResult<Message> {
    let j = read_json_u(h, n_bytes)?;
    match from_json_message(&j) {
        Ok(m) => Ok(m),
        Err(inner) => Err(user_error(format!(
            "JSON '{}' did not have the format of a JSON-RPC message.\n{}",
            crate::data::data::json::compress(j).as_str(),
            inner.as_str()
        ))),
    }
}
/// `IO.FS.Stream.writeMessage h m`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.writeMessage", io, boxed, types(ret = "()"))]
pub fn write_message(h: Stream, m: Message) -> IoResult<Obj> {
    write_json_u(&h, to_json_message(m))
}
fn response_error_message(e: &ResponseError<Obj>) -> Message {
    Message::response_error(
        e.id().clone(),
        e.code(),
        e.message().clone(),
        lean_types::Option::none(),
    )
}
/// `IO.FS.Stream.writeResponseError h e`: `Message.responseError e.id e.code e.message none`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.writeResponseError", io, boxed, types(ret = "()"))]
pub fn write_response_error(h: Stream, e: ResponseError<Obj>) -> IoResult<Obj> {
    write_json_u(&h, to_json_message(response_error_message(&e)))
}

/// `readHeaderFields h`: header lines up to the empty line.
fn read_header_fields(h: &Stream) -> IoResult<Vec<(LString, LString)>> {
    let mut out = Vec::new();
    loop {
        let l = get_line(h)?;
        if l.as_str().is_empty() {
            return Err(user_error("Stream was closed".to_string()));
        }
        if l.as_str() == "\r\n" {
            return Ok(out);
        }
        match crate::data::data::lsp::parse_header_field(l.clone()).get() {
            Some(p) => out.push((p.fst().clone(), p.snd().clone())),
            None => {
                if crate::data::data::lsp::is_lean3_request(l.clone()) {
                    return Err(user_error("A Lean 3 request was received. Please ensure that your editor has a Lean 4 compatible extension installed. For VSCode, this is\n\n    https://github.com/leanprover/vscode-lean4 ".to_string()));
                }
                let q = slean_init::core_data::init::data::repr::string_quote(l);
                return Err(user_error(format!("Invalid header field: {}", q.as_str())));
            }
        }
    }
}
/// `readLspHeader h`: the `Content-Length`.
fn read_lsp_header(h: &Stream) -> IoResult<Nat> {
    let fields = read_header_fields(h)?;
    match fields.iter().find(|(k, _)| k.as_str() == "Content-Length") {
        Some((_, length)) => match string_to_nat_q(length.as_str()) {
            Some(n) => Ok(n),
            None => Err(user_error(format!(
                "Content-Length header field value '{}' is not a Nat",
                length.as_str()
            ))),
        },
        None => {
            let shown: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("({}, {})", k.as_str(), v.as_str()))
                .collect();
            Err(user_error(format!(
                "No Content-Length field in header: [{}]",
                shown.join(", ")
            )))
        }
    }
}
/// `String.toNat? s` (v4.36: `_` separates digits, never leading, trailing or doubled).
fn string_to_nat_q(s: &str) -> Option<Nat> {
    let mut last_was_digit = false;
    for c in s.chars() {
        if c == '_' {
            if !last_was_digit {
                return None;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return None;
        }
    }
    if !last_was_digit {
        return None;
    }
    let ten = Nat::small(10);
    Some(s.chars().filter(|c| *c != '_').fold(Nat::small(0), |n, c| {
        n.mul(&ten).add(&Nat::small((c as u8 - b'0') as usize))
    }))
}
/// `IO.FS.Stream.readLspMessage h`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.readLspMessage", io, boxed)]
pub fn read_lsp_message(h: Stream) -> IoResult<Message> {
    let h = &h;
    let r = read_lsp_header(h).and_then(|n| read_message_u(h, &n));
    r.map_err(|e| user_error(format!("Cannot read LSP message: {}", err_string(&e))))
}
/// `IO.FS.Stream.readLspMessageAsString h`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.readLspMessageAsString", io, boxed)]
pub fn read_lsp_message_as_string(h: Stream) -> IoResult<LString> {
    let h = &h;
    let r = read_lsp_header(h).and_then(|n| utf8(&read_exactly(h, &n)?));
    r.map_err(|e| user_error(format!("Cannot read LSP message: {}", err_string(&e))))
}
/// `IO.FS.Stream.writeSerializedLspMessage h msg`: header and body in one `putStr`, then a flush.
#[lean_obj::lean_export(
    "Lean.IO.FS.Stream.writeSerializedLspMessage",
    io,
    boxed,
    types(ret = "()")
)]
pub fn write_serialized_lsp_message(h: Stream, msg: &LString) -> IoResult<Obj> {
    write_serialized_u(&h, msg)
}
fn write_serialized_u(h: &Stream, msg: &LString) -> IoResult<Obj> {
    let s = msg.as_str();
    put_str(
        h,
        LString::new(&format!("Content-Length: {}\r\n\r\n{s}", s.len())),
    )?;
    flush(h)?;
    Ok(Obj::boxed(0))
}
/// `IO.FS.Stream.writeLspMessage h msg`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.writeLspMessage", io, boxed, types(ret = "()"))]
pub fn write_lsp_message(h: Stream, msg: Message) -> IoResult<Obj> {
    let body = crate::data::data::json::compress(to_json_message(msg));
    write_serialized_u(&h, &body)
}
/// `IO.FS.Stream.writeLspResponseError h e`.
#[lean_obj::lean_export(
    "Lean.IO.FS.Stream.writeLspResponseError",
    io,
    boxed,
    types(ret = "()")
)]
pub fn write_lsp_response_error(h: Stream, e: ResponseError<Obj>) -> IoResult<Obj> {
    write_lsp_message(h, response_error_message(&e))
}
/// `readLspHeader h` (private, exported for its compiled callers).
#[lean_obj::lean_export(
    "_private.Lean.Data.Lsp.Communication.0.Lean.IO.FS.Stream.readLspHeader",
    io,
    boxed
)]
pub fn read_lsp_header_port(h: Stream) -> IoResult<Nat> {
    read_lsp_header(&h)
}

// ----- Typed requests, notifications and responses (`[FromJson α]`/`[ToJson α]`) -----

use lean_types::lean::data::json::from_to_json::basic::{FromJson, ToJson};

use lean_types::lean::data::json::basic::{
    JsonApi, JsonView, Structured, StructuredApi, StructuredView,
};
use lean_types::lean::data::json_rpc::{
    MessageView, Notification, NotificationApi, Request, RequestApi, RequestID, RequestIDView,
    Response, ResponseApi,
};

type LOption<T> = lean_types::Option<T>;

/// `toJson v` through the instance (a class with one method is the method).
fn to_json_with(inst: &Obj, v: Obj) -> Json {
    Json::from_obj(Closure::cast_ref(inst).apply1(v))
}
/// `fromJson? j` through the instance.
fn from_json_with(inst: &Obj, j: &Json) -> Result<Obj, LString> {
    let r = Closure::cast_ref(inst).apply1(j.clone().into_obj());
    let r = lean_types::init::prelude::Except::<LString, Obj>::from_obj(r);
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.clone()),
    }
}
/// `(toStructured? v).toOption`: the JSON when it is an array or an object.
fn to_structured_q(inst: &Obj, v: Obj) -> LOption<Structured> {
    let j = to_json_with(inst, v);
    match j.view() {
        JsonView::Arr { elems } => LOption::some(Structured::arr(elems.clone())),
        JsonView::Obj { kv_pairs } => LOption::some(Structured::obj_(kv_pairs.clone())),
        _ => LOption::none(),
    }
}
/// `toJson params?` for `Option Structured`.
fn params_json(p: &LOption<Structured>) -> Json {
    match p.get().map(|s| s.view()) {
        None => Json::null(),
        Some(StructuredView::Arr { elems }) => Json::arr(elems.clone()),
        Some(StructuredView::Obj { kv_pairs }) => Json::obj_(kv_pairs.clone()),
        Some(_) => unreachable!(),
    }
}
fn compress(j: &Json) -> String {
    crate::data::data::json::compress(j.clone())
        .as_str()
        .to_owned()
}
/// `toString id` for a `RequestID`.
fn request_id_string(id: &RequestID) -> String {
    match id.view() {
        RequestIDView::Str { s } => format!("\"{}\"", s.as_str()),
        RequestIDView::Num { n } => crate::data::data::json::to_string(n.clone())
            .as_str()
            .to_owned(),
        RequestIDView::Null => "null".to_owned(),
        _ => unreachable!(),
    }
}
/// `IO.FS.Stream.readRequestAs h nBytes expectedMethod α`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.readRequestAs", erased = [3], io, boxed, red_arg(x0, x1 borrowed, x2, x4, void), red_arg_boxed)]
pub fn read_request_as(
    h: Stream,
    n_bytes: &Nat,
    expected_method: LString,
    inst: FromJson<Obj>,
) -> IoResult<Request<Obj>> {
    read_request_as_u(&h, n_bytes, expected_method, inst.as_obj())
}
fn read_request_as_u(
    h: &Stream,
    n_bytes: &Nat,
    expected_method: LString,
    inst: &Obj,
) -> IoResult<Request<Obj>> {
    let m = read_message_u(h, n_bytes)?;
    match m.view() {
        MessageView::Request {
            id,
            method,
            params_q,
        } => {
            if method.as_str() != expected_method.as_str() {
                return Err(user_error(format!(
                    "Expected method '{}', got method '{}'",
                    expected_method.as_str(),
                    method.as_str()
                )));
            }
            let j = params_json(params_q);
            match from_json_with(inst, &j) {
                Ok(v) => Ok(Request::mk(id.clone(), expected_method, v)),
                Err(inner) => Err(user_error(format!(
                    "Unexpected param '{}' for method '{}'\n{}",
                    compress(&j),
                    expected_method.as_str(),
                    inner.as_str()
                ))),
            }
        }
        _ => Err(user_error(format!(
            "Expected JSON-RPC request, got: '{}'",
            compress(&to_json_message(m.clone()))
        ))),
    }
}
/// `IO.FS.Stream.readNotificationAs h nBytes expectedMethod α`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.readNotificationAs", erased = [3], io, boxed, red_arg(x0, x1 borrowed, x2, x4, void), red_arg_boxed)]
pub fn read_notification_as(
    h: Stream,
    n_bytes: &Nat,
    expected_method: LString,
    inst: FromJson<Obj>,
) -> IoResult<Notification<Obj>> {
    read_notification_as_u(&h, n_bytes, expected_method, inst.as_obj())
}
fn read_notification_as_u(
    h: &Stream,
    n_bytes: &Nat,
    expected_method: LString,
    inst: &Obj,
) -> IoResult<Notification<Obj>> {
    let m = read_message_u(h, n_bytes)?;
    match m.view() {
        MessageView::Notification { method, params_q } => {
            if method.as_str() != expected_method.as_str() {
                return Err(user_error(format!(
                    "Expected method '{}', got method '{}'",
                    expected_method.as_str(),
                    method.as_str()
                )));
            }
            let j = params_json(params_q);
            match from_json_with(inst, &j) {
                Ok(v) => Ok(Notification::mk(expected_method, v)),
                Err(inner) => Err(user_error(format!(
                    "Unexpected param '{}' for method '{}'\n{}",
                    compress(&j),
                    expected_method.as_str(),
                    inner.as_str()
                ))),
            }
        }
        _ => Err(user_error(format!(
            "Expected JSON-RPC notification, got: '{}'",
            compress(&to_json_message(m.clone()))
        ))),
    }
}
/// `IO.FS.Stream.readResponseAs h nBytes expectedID α`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.readResponseAs", erased = [3], io, boxed, red_arg(x0, x1 borrowed, x2, x4, void), red_arg_boxed)]
pub fn read_response_as(
    h: Stream,
    n_bytes: &Nat,
    expected_id: RequestID,
    inst: FromJson<Obj>,
) -> IoResult<Response<Obj>> {
    read_response_as_u(&h, n_bytes, expected_id, inst.as_obj())
}
fn read_response_as_u(
    h: &Stream,
    n_bytes: &Nat,
    expected_id: RequestID,
    inst: &Obj,
) -> IoResult<Response<Obj>> {
    let m = read_message_u(h, n_bytes)?;
    match m.view() {
        MessageView::Response { id, result } => {
            if !::lean_types::lean::data::json_rpc::lean_json_rpc_inst_beq_request_id_beq::<
                crate::data::derive_rt::Rt,
            >(id, &expected_id)
            {
                return Err(user_error(format!(
                    "Expected id {}, got id {}",
                    request_id_string(&expected_id),
                    request_id_string(id)
                )));
            }
            match from_json_with(inst, result) {
                Ok(v) => Ok(Response::mk(expected_id, v)),
                Err(inner) => Err(user_error(format!(
                    "Unexpected result '{}'\n{}",
                    compress(result),
                    inner.as_str()
                ))),
            }
        }
        _ => Err(user_error(format!(
            "Expected JSON-RPC response, got: '{}'",
            compress(&to_json_message(m.clone()))
        ))),
    }
}
/// `IO.FS.Stream.writeRequest h r`: as `Message.request` with structured parameters.
fn request_message(inst: &Obj, r: &Request<Obj>) -> Message {
    let params = to_structured_q(inst, r.param().clone());
    Message::request(r.id().clone(), r.method().clone(), params)
}
fn notification_message(inst: &Obj, n: &Notification<Obj>) -> Message {
    let params = to_structured_q(inst, n.param().clone());
    Message::notification(n.method().clone(), params)
}
fn response_message(inst: &Obj, r: &Response<Obj>) -> Message {
    Message::response(r.id().clone(), to_json_with(inst, r.result().clone()))
}
fn response_error_data_message(inst: &Obj, e: &ResponseError<Obj>) -> Message {
    let data = match e.data_q().get() {
        Some(d) => LOption::some(to_json_with(inst, d.clone())),
        None => LOption::none(),
    };
    Message::response_error(e.id().clone(), e.code(), e.message().clone(), data)
}
#[lean_obj::lean_export("Lean.IO.FS.Stream.writeRequest", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed, types(ret = "()"))]
pub fn write_request(inst: ToJson<Obj>, h: Stream, r: Request<Obj>) -> IoResult<Obj> {
    write_json_u(&h, to_json_message(request_message(inst.as_obj(), &r)))
}
/// `IO.FS.Stream.writeNotification h n`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.writeNotification", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed, types(ret = "()"))]
pub fn write_notification(inst: ToJson<Obj>, h: Stream, n: Notification<Obj>) -> IoResult<Obj> {
    write_json_u(&h, to_json_message(notification_message(inst.as_obj(), &n)))
}
/// `IO.FS.Stream.writeResponse h r`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.writeResponse", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed, types(ret = "()"))]
pub fn write_response(inst: ToJson<Obj>, h: Stream, r: Response<Obj>) -> IoResult<Obj> {
    write_json_u(&h, to_json_message(response_message(inst.as_obj(), &r)))
}
/// `IO.FS.Stream.writeResponseErrorWithData h e`: the data through `toJson`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.writeResponseErrorWithData", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed, types(ret = "()"))]
pub fn write_response_error_with_data(
    inst: ToJson<Obj>,
    h: Stream,
    e: ResponseError<Obj>,
) -> IoResult<Obj> {
    let data = match e.data_q().get() {
        Some(d) => LOption::some(to_json_with(inst.as_obj(), d.clone())),
        None => LOption::none(),
    };
    let m = Message::response_error(e.id().clone(), e.code(), e.message().clone(), data);
    write_json_u(&h, to_json_message(m))
}

// ----- The same over LSP framing (Lean/Data/Lsp/Communication.lean) -----

fn lsp_read<T>(
    h: &Stream,
    what: &str,
    read: impl FnOnce(&Stream, &Nat) -> IoResult<T>,
) -> IoResult<T> {
    let r = read_lsp_header_port(h.clone()).and_then(|n| read(h, &n));
    r.map_err(|e| user_error(format!("Cannot read LSP {what}: {}", err_string(&e))))
}
/// [`read_lsp_request_as`] at the parameters' view, for Rust callers holding typed views (spec
/// 016 FR54: Rust callers call it directly; the export keeps the `Obj` signature).
pub fn read_lsp_request_as_typed<T: Value>(
    h: Stream,
    expected_method: LString,
    inst: FromJson<T>,
) -> IoResult<Request<T>> {
    read_lsp_request_as(h, expected_method, lean_obj::retype(inst)).map(lean_obj::retype)
}
/// `IO.FS.Stream.readLspRequestAs h expectedMethod α`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.readLspRequestAs", erased = [2], io, boxed, red_arg(x0, x1, x3, void), red_arg_boxed)]
pub fn read_lsp_request_as(
    h: Stream,
    expected_method: LString,
    inst: FromJson<Obj>,
) -> IoResult<Request<Obj>> {
    lsp_read(&h, "request", |h, n| {
        read_request_as_u(h, n, expected_method, inst.as_obj())
    })
}
/// [`read_lsp_notification_as`] at the parameters' view (spec 016).
pub fn read_lsp_notification_as_typed<T: Value>(
    h: Stream,
    expected_method: LString,
    inst: FromJson<T>,
) -> IoResult<Notification<T>> {
    read_lsp_notification_as(h, expected_method, lean_obj::retype(inst)).map(lean_obj::retype)
}
/// `IO.FS.Stream.readLspNotificationAs h expectedMethod α`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.readLspNotificationAs", erased = [2], io, boxed, red_arg(x0, x1, x3, void), red_arg_boxed)]
pub fn read_lsp_notification_as(
    h: Stream,
    expected_method: LString,
    inst: FromJson<Obj>,
) -> IoResult<Notification<Obj>> {
    lsp_read(&h, "notification", |h, n| {
        read_notification_as_u(h, n, expected_method, inst.as_obj())
    })
}
/// `IO.FS.Stream.readLspResponseAs h expectedID α`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.readLspResponseAs", erased = [2], io, boxed, red_arg(x0, x1, x3, void), red_arg_boxed)]
pub fn read_lsp_response_as(
    h: Stream,
    expected_id: RequestID,
    inst: FromJson<Obj>,
) -> IoResult<Response<Obj>> {
    lsp_read(&h, "response", |h, n| {
        read_response_as_u(h, n, expected_id, inst.as_obj())
    })
}
/// `IO.FS.Stream.writeLspRequest h r`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.writeLspRequest", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed, types(ret = "()"))]
pub fn write_lsp_request(inst: ToJson<Obj>, h: Stream, r: Request<Obj>) -> IoResult<Obj> {
    write_lsp_message(h, request_message(inst.as_obj(), &r))
}
/// `IO.FS.Stream.writeLspNotification h n`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.writeLspNotification", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed, types(ret = "()"))]
pub fn write_lsp_notification(inst: ToJson<Obj>, h: Stream, n: Notification<Obj>) -> IoResult<Obj> {
    write_lsp_message(h, notification_message(inst.as_obj(), &n))
}
/// `IO.FS.Stream.writeLspResponse h r`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.writeLspResponse", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed, types(ret = "()"))]
pub fn write_lsp_response(inst: ToJson<Obj>, h: Stream, r: Response<Obj>) -> IoResult<Obj> {
    write_lsp_message(h, response_message(inst.as_obj(), &r))
}
/// `IO.FS.Stream.writeLspResponseErrorWithData h e`.
#[lean_obj::lean_export("Lean.IO.FS.Stream.writeLspResponseErrorWithData", erased = [0], io, boxed, red_arg(x1, x2, x3, void), red_arg_boxed, types(ret = "()"))]
pub fn write_lsp_response_error_with_data(
    inst: ToJson<Obj>,
    h: Stream,
    e: ResponseError<Obj>,
) -> IoResult<Obj> {
    write_lsp_message(h, response_error_data_message(inst.as_obj(), &e))
}
