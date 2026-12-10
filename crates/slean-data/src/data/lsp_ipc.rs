//! Lean/Data/Lsp/Ipc.lean: the test client's side of the server protocol (`IpcM`, a reader of
//! the server process): its streams, typed requests and responses, `shutdown`, waiting for the
//! process, and merging diagnostics notifications.

use crate::data::stream_io::{
    read_lsp_message, read_lsp_request_as, write_lsp_notification, write_lsp_request,
};
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::system::io::{Child, ChildApi, Stream};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};
use lean_types::lean::data::json::basic::{Json, JsonApi};
use lean_types::lean::data::json::from_to_json::basic::{FromJson, ToJson};
use lean_types::lean::data::json_rpc::{
    MessageView, Notification, NotificationApi, Request, RequestApi, RequestID, RequestIDApi,
    Response, ResponseApi,
};

type IoResult<T> = Result<T, IoError>;

fn user_error(msg: String) -> IoError {
    IoError::user_error(LString::new(&msg))
}
/// `Ipc.stdin`: the server's input as a stream.
pub fn stdin(child: &Child) -> IoResult<Stream> {
    Ok(lean_calls::init::system::io::of_handle(
        child.stdin().clone(),
    ))
}
/// `Ipc.stdout`: the server's output as a stream.
pub fn stdout(child: &Child) -> IoResult<Stream> {
    Ok(lean_calls::init::system::io::of_handle(
        child.stdout().clone(),
    ))
}
/// `Ipc.writeRequest r`.
pub fn write_request(inst: ToJson<Obj>, r: Request<Obj>, child: &Child) -> IoResult<Obj> {
    write_lsp_request(inst, stdin(child)?, r)
}
/// `Ipc.writeNotification n`.
pub fn write_notification(inst: ToJson<Obj>, n: Notification<Obj>, child: &Child) -> IoResult<Obj> {
    write_lsp_notification(inst, stdin(child)?, n)
}
/// `Ipc.readMessage`.
pub fn read_message(child: &Child) -> IoResult<lean_types::lean::data::json_rpc::Message> {
    read_lsp_message(stdout(child)?)
}
/// `Ipc.readRequestAs expectedMethod α`.
pub fn read_request_as(
    expected_method: LString,
    inst: FromJson<Obj>,
    child: &Child,
) -> IoResult<Request<Obj>> {
    read_lsp_request_as(stdout(child)?, expected_method, inst)
}
fn request_id_string(id: &RequestID) -> String {
    use lean_types::lean::data::json_rpc::RequestIDView;
    match id.view() {
        RequestIDView::Str { s } => format!("\"{}\"", s.as_str()),
        RequestIDView::Num { n } => lean_calls::lean::data::json::basic::to_string(n.clone())
            .as_str()
            .to_owned(),
        RequestIDView::Null => "null".to_owned(),
        _ => unreachable!(),
    }
}
fn compress(j: &Json) -> String {
    crate::data::json::compress(j.clone()).as_str().to_owned()
}
/// `Ipc.readResponseAs expectedID α`: the response, skipping notifications and requests from the
/// server in between.
pub fn read_response_as(
    expected_id: RequestID,
    inst: FromJson<Obj>,
    child: &Child,
) -> IoResult<Response<Obj>> {
    loop {
        let m = read_lsp_message(stdout(child)?)?;
        match m.view() {
            MessageView::Response { id, result } => {
                if !lean_calls::lean::data::json_rpc::inst_b_eq_request_id_beq(id, &expected_id) {
                    return Err(user_error(format!(
                        "Expected id {}, got id {}",
                        request_id_string(&expected_id),
                        request_id_string(id)
                    )));
                }
                let r = lean_obj::closure::Closure::cast_ref(inst.as_obj())
                    .apply1(result.clone().into_obj());
                let r = lean_types::init::prelude::Except::<LString, Obj>::from_obj(r);
                return match r.view() {
                    lean_types::init::prelude::ExceptView::Ok { a0 } => {
                        Ok(Response::mk(expected_id, a0.clone()))
                    }
                    lean_types::init::prelude::ExceptView::Error { a0 } => Err(user_error(
                        format!("Unexpected result '{}'\n{}", compress(result), a0.as_str()),
                    )),
                    _ => unreachable!(),
                };
            }
            MessageView::Notification { .. } | MessageView::Request { .. } => continue,
            _ => {
                let j = Json::from_obj(
                    lean_obj::closure::Closure::cast_ref(
                        lean_calls::lean::data::json_rpc::INST_TO_JSON_MESSAGE
                            .get()
                            .as_obj(),
                    )
                    .apply1(m.clone().into_obj()),
                );
                return Err(user_error(format!(
                    "Expected JSON-RPC response, got: '{}'",
                    compress(&j)
                )));
            }
        }
    }
}
/// `Ipc.waitForExit`: the server's exit code.
pub fn wait_for_exit(child: &Child) -> IoResult<u32> {
    lean_calls::init::system::io::child_wait(
        lean_calls::lean::data::lsp::ipc::IPC_STDIO_CONFIG.get(),
        child,
    )
}
/// `Ipc.shutdown requestNo`: the `shutdown` request, then `exit` once its response arrives (other
/// messages in between are ignored).
pub fn shutdown(request_no: Nat, child: &Child) -> IoResult<Obj> {
    let request_no = &request_no;
    let h_in = stdout(child)?;
    let h_out = stdin(child)?;
    let id = || {
        RequestID::num(lean_calls::lean::data::json::basic::from_nat(
            request_no.clone(),
        ))
    };
    // `ToJson Json` is `id`.
    let json_inst = ToJson::<Obj>::from_obj(
        lean_obj::closure::Closure::from_fn(1, |mut args| args.pop().expect("the JSON")).into_obj(),
    );
    write_lsp_request(
        json_inst.clone(),
        h_out.clone(),
        Request::mk(id(), LString::new("shutdown"), Json::null().into_obj()),
    )?;
    loop {
        let m = read_lsp_message(h_in.clone())?;
        if let MessageView::Response { id: rid, .. } = m.view() {
            if !lean_calls::lean::data::json_rpc::inst_b_eq_request_id_beq(rid, &id()) {
                return Err(user_error(format!(
                    "Expected id {}, got id {}",
                    request_no,
                    request_id_string(rid)
                )));
            }
            write_lsp_notification(
                json_inst,
                h_out,
                Notification::mk(LString::new("exit"), Json::null().into_obj()),
            )?;
            return Ok(Obj::boxed(0));
        }
    }
}
