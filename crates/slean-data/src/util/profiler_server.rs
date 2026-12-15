//! Port of `Lean.Util.ProfilerServer` (`src/Lean/Util/ProfilerServer.lean`): serving a Firefox
//! Profiler profile over HTTP and opening it in the user's browser.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::system::io::{
    SpawnArgs, SpawnArgsApi as _, Stdio, StdioConfig, StdioConfigApi as _,
};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::prelude::*;

/// `openInBrowser url`: best effort, the platform's "open this URL in the default browser"
/// command (`cmd /c start "" url`, `open url` or `xdg-open url`) with its output discarded, and
/// any error ignored (the URL is also printed for the user).
pub fn open_in_browser(url: LString) -> Result<(), IoError> {
    let (cmd, args): (&str, Vec<LString>) = if cfg!(windows) {
        (
            "cmd",
            vec![
                LString::new("/c"),
                LString::new("start"),
                LString::new(""),
                url,
            ],
        )
    } else if cfg!(target_os = "macos") {
        ("open", vec![url])
    } else {
        ("xdg-open", vec![url])
    };
    let stdio = StdioConfig::mk(Stdio::Null, Stdio::Null, Stdio::Null);
    let spawn_args = SpawnArgs::mk(
        stdio.clone(),
        LString::new(cmd),
        LArray::from_vec(args),
        lean_types::Option::none(),
        LArray::new(),
        true,
        false,
    );
    // `try … catch _ => pure ()`.
    if let Ok(child) = lean_calls::init::system::io::spawn(spawn_args) {
        let _ = lean_calls::init::system::io::child_wait(&stdio, &child);
    }
    Ok(())
}

// `Profile.serve profile`: its `Async.block do …` as compiled code runs it, a chain of
// `BaseAsync.bind` continuations (each a Lean closure of the step's result and the world, its Lean
// values as captures) over Std.Http's server, specialized for this module as compiled code
// specializes it (`Server.serve`, `Body.Any.ofReplayableBody`, `IO.eprintln`).

lean_obj::global! {
    /// `Std.Http.Response.ok`.
    pub static RESPONSE_OK: lean_obj::Obj = "l_Std_Http_Response_ok";
    /// `instance : Handler StatelessHandler` (the type of `Handler.ofFn f`).
    pub static INST_HANDLER_STATELESS_HANDLER: lean_obj::Obj = "l_Std_Http_Server_instHandlerStatelessHandler";
}

lean_obj::import! {
    fn bind_async_task(prio: Obj, sync: u8, x: Obj, f: Obj) -> Obj =
        "l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask"(_, _, prio, sync, x, f);
    fn task_map_core(f: Obj, t: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_map_core";
    fn task_bind_core(x: Obj, f: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_bind_core";
    fn handler_of_fn(f: Obj) -> Obj = "l_Std_Http_Server_Handler_ofFn";
    fn response_builder_header_bang(b: Obj, k: LString, v: LString) -> Obj = "l_Std_Http_Response_Builder_header_x21";
    fn response_builder_json(b: Obj, s: Obj) -> Obj = "l_Std_Http_Response_Builder_json";
    /// `Std.Http.Server.serve addr handler config backlog` (generic: its erased handler type and
    /// `Handler` instance first).
    fn server_serve(sigma: Obj, inst: Obj, addr: Obj, handler: Obj, config: Obj, backlog: u32) -> Obj =
        "l_Std_Http_Server_serve";
    fn socket_address_port(a: &Obj) -> u16 = "l_Std_Net_SocketAddress_port";
    fn ipv4_of_parts(a: u8, b: u8, c: u8, d: u8) -> Obj = "l_Std_Net_IPv4Addr_ofParts";
    fn async_sleep(ms: &Obj) -> Obj = "l_Std_Async_sleep";
    fn cancellation_context_cancel(ctx: Obj, reason: Obj) -> Obj = "l_Std_CancellationContext_cancel";
    fn channel_recv(ch: Obj) -> Obj = "l_Std_Channel_recv___redArg"(_, ch);
}

/// `MaybeTask.pure v`.
fn mt_pure(v: Obj) -> Obj {
    Obj::new_ctor(0, [v], 0).finish()
}

/// `MaybeTask.ofTask t`.
fn mt_of_task(t: Obj) -> Obj {
    Obj::new_ctor(1, [t], 0).finish()
}

/// `Except.ok v`.
fn except_ok(v: Obj) -> Obj {
    Obj::new_ctor(1, [v], 0).finish()
}

/// `Except.error e`.
fn except_error(e: Obj) -> Obj {
    Obj::new_ctor(0, [e], 0).finish()
}

/// An `Except`'s value, or `None` for an error.
fn except_value(x: &Obj) -> Option<Obj> {
    let c = x.ctor().expect("an Except");
    (c.tag() == 1).then(|| c.field(0).clone())
}

/// A continuation of `BaseAsync.bind`: a closure of the step's `Except` result and the world.
fn cont(caps: Vec<Obj>, f: impl Fn(&[Obj], Obj) -> Obj + Send + Sync + 'static) -> Obj {
    Closure::from_fn_with(caps, 2, move |c, mut args| {
        let _world = args.pop();
        f(c, args.pop().expect("the step's result"))
    })
    .into_obj()
}

/// `bindAsyncTask prio false x k`, the compiled `BaseAsync.bind` of the do block.
fn bind(prio: &Obj, x: Obj, k: Obj) -> Obj {
    bind_async_task(prio.clone(), 0, x, k)
}

/// `fun x => .ok x` (`Profile.serve._lam_0`).
fn serve_lam_0() -> Obj {
    crate::data::lsp::closure_fn(1, |mut a| except_ok(a.pop().expect("the value"))).into_obj()
}

/// The last step's continuation (`_lam_1` over `_lam_0`): the task's value as `.ok`.
fn serve_lam_1(k0: Obj) -> Obj {
    cont(vec![k0], |c, x| {
        let Some(t) = except_value(&x) else {
            return mt_pure(x);
        };
        mt_of_task(task_map_core(c[0].clone(), t, 0, 0, 0))
    })
}

/// `Async.block`'s task step (`_lam_2`): a `MaybeTask` as a task.
fn serve_lam_2() -> Obj {
    crate::data::lsp::closure_fn(1, |mut a| {
        let m = a.pop().expect("the MaybeTask");
        let c = m.ctor().expect("a MaybeTask");
        if c.tag() == 0 {
            lean_types::Task::<Obj>::pure(c.field(0).clone()).into_obj()
        } else {
            c.field(0).clone()
        }
    })
    .into_obj()
}

/// The handler's response with its body made replayable (`_lam_3`).
fn serve_lam_3(r: Obj) -> Obj {
    cont(vec![r], |c, x| {
        if except_value(&x).is_none() {
            return mt_pure(x);
        }
        let r = c[0].ctor().expect("a Response");
        let (head, body, ext) = (r.field(0).clone(), r.field(1).clone(), r.field(2).clone());
        mt_pure(except_ok(
            Obj::new_ctor(0, [head, of_replayable_body(body), ext], 0).finish(),
        ))
    })
}

/// `done.resolve ()`, then the response (`_lam_4`).
fn serve_lam_4(promise: Obj, prio: Obj) -> Obj {
    cont(vec![promise, prio], |c, x| {
        let Some(r) = except_value(&x) else {
            return mt_pure(x);
        };
        let promise = lean_types::init::system::promise::Promise::<Obj>::cast_ref(&c[0]);
        let u = lean_calls::init::system::promise::resolve(Obj::boxed(0), promise);
        bind(&c[1], mt_pure(except_ok(u)), serve_lam_3(r))
    })
}

/// `Response.ok |>.header! "Access-Control-Allow-Origin" "*"`.
fn response_builder() -> Obj {
    static B: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        response_builder_header_bang(
            RESPONSE_OK.get().clone(),
            LString::new("Access-Control-Allow-Origin"),
            LString::new("*"),
        )
    });
    B.get().clone()
}

/// The handler (`_lam_5`): the profile as JSON, then `_lam_4`.
fn serve_lam_5(profile: Obj, prio: Obj, k: Obj) -> Obj {
    Closure::from_fn_with(vec![profile, prio, k], 3, |c, _args| {
        let x = response_builder_json(response_builder(), c[0].clone());
        bind(&c[1], x, c[2].clone())
    })
    .into_obj()
}

/// `server.shutdownAndWait`'s wait (`_lam_6`): the shutdown channel's next value.
fn serve_lam_6(chan: Obj, prio: Obj, k: Obj) -> Obj {
    cont(vec![chan, prio, k], |c, x| {
        if except_value(&x).is_none() {
            return mt_pure(x);
        }
        let t = channel_recv(c[0].clone());
        bind(&c[1], mt_pure(except_ok(t)), c[2].clone())
    })
}

/// `server.shutdownAndWait`'s cancellation (`_lam_7`).
fn serve_lam_7(ctx: Obj, prio: Obj, k: Obj) -> Obj {
    cont(vec![ctx, prio, k], |c, x| {
        if except_value(&x).is_none() {
            return mt_pure(x);
        }
        // `CancellationReason.shutdown`.
        let u = cancellation_context_cancel(c[0].clone(), Obj::boxed(1));
        bind(&c[1], mt_pure(except_ok(u)), c[2].clone())
    })
}

/// `Async.sleep 200` (`_lam_8`).
fn serve_lam_8(prio: Obj, k: Obj) -> Obj {
    cont(vec![prio, k], |c, x| {
        if except_value(&x).is_none() {
            return mt_pure(x);
        }
        let ms = lean_obj::Int::from_i64(200).into_obj();
        bind(&c[0], async_sleep(&ms), c[1].clone())
    })
}

/// `Async.ofAsyncTask (.ofPurePromise done)`'s value (`_lam_9`): `none` (a dropped promise) is
/// an error.
fn serve_lam_9() -> Obj {
    crate::data::lsp::closure_fn(1, |mut a| {
        let opt = a.pop().expect("the promise's result");
        match opt.ctor() {
            Some(c) => except_ok(c.field(0).clone()),
            None => except_error(
                lean_calls::init::system::io_error::user_error(LString::new(
                    "the promise linked to the Async Task was dropped",
                ))
                .into_obj(),
            ),
        }
    })
    .into_obj()
}

/// Waiting for the request (`_lam_10`).
fn serve_lam_10(promise: Obj, prio: Obj, k: Obj) -> Obj {
    cont(vec![promise, prio, k], |c, x| {
        if except_value(&x).is_none() {
            return mt_pure(x);
        }
        let promise = lean_types::init::system::promise::Promise::<Obj>::cast_ref(&c[0]);
        let result = lean_calls::init::system::promise::result_q(promise);
        let prio = Nat::cast_ref(&c[1]).to_u64().unwrap_or(0) as u32;
        let t = task_map_core(serve_lam_9(), result.into_obj(), prio, 1, 0);
        bind(&c[1], mt_of_task(t), c[2].clone())
    })
}

/// `openInBrowser viewerUrl` as a `BaseIO` action of `Except` (`_lam_11`).
fn serve_lam_11(url: Obj) -> Obj {
    Closure::from_fn_with(vec![url], 1, |c, _world| {
        let _ = open_in_browser(LString::from_obj(c[0].clone()));
        except_ok(Obj::boxed(0))
    })
    .into_obj()
}

/// `IO.asTask (prio := .dedicated) (openInBrowser viewerUrl)` (`_lam_12`).
fn serve_lam_12(open: Obj, prio: Obj, k: Obj) -> Obj {
    cont(vec![open, prio, k], |c, x| {
        if except_value(&x).is_none() {
            return mt_pure(x);
        }
        // `Task.Priority.dedicated`.
        let t = lean_calls::init::system::io::base_io_as_task::<Obj>(c[0].clone(), Nat::small(9));
        bind(&c[1], mt_pure(except_ok(t.into_obj())), c[2].clone())
    })
}

/// `IO.eprintln s!"trace.profiler: opening {viewerUrl}"` (`_lam_13`).
fn serve_lam_13(viewer_url: Obj, prio: Obj, k: Obj) -> Obj {
    cont(vec![viewer_url, prio, k], |c, x| {
        if except_value(&x).is_none() {
            return mt_pure(x);
        }
        let msg = format!(
            "trace.profiler: opening {}",
            LString::cast_ref(&c[0]).as_str()
        );
        let r = match eprintln_spec(LString::new(&msg)) {
            Ok(u) => except_ok(u),
            Err(e) => except_error(e.into_obj()),
        };
        bind(&c[1], mt_pure(r), c[2].clone())
    })
}

/// The server's address, the URLs and the first message (`_lam_14`).
fn serve_lam_14(prio: Obj, f: Obj, promise: Obj) -> Obj {
    cont(vec![prio, f, promise], |c, x| {
        let Some(server) = except_value(&x) else {
            return mt_pure(x);
        };
        let s = server.ctor().expect("a Server");
        // `server.localAddr`.
        let Some(addr) = s.field(5).ctor().map(|o| o.field(0).clone()) else {
            return mt_pure(except_error(
                lean_calls::init::system::io_error::user_error(LString::new(
                    "trace.profiler.serve: server did not report a bound address",
                ))
                .into_obj(),
            ));
        };
        let (prio, f, promise) = (&c[0], &c[1], &c[2]);
        let k6 = serve_lam_6(s.field(3).clone(), prio.clone(), f.clone());
        let k7 = serve_lam_7(s.field(0).clone(), prio.clone(), k6);
        let k8 = serve_lam_8(prio.clone(), k7);
        let k10 = serve_lam_10(promise.clone(), prio.clone(), k8);
        let profile_url = format!(
            "http://127.0.0.1:{}/profile.json",
            socket_address_port(&addr)
        );
        let encoded = profile_url.replace(':', "%3A").replace('/', "%2F");
        let viewer_url = LString::new(&format!("https://profiler.firefox.com/from-url/{encoded}/"));
        let k12 = serve_lam_12(
            serve_lam_11(viewer_url.clone().into_obj()),
            prio.clone(),
            k10,
        );
        let k13 = serve_lam_13(viewer_url.into_obj(), prio.clone(), k12);
        let r = match eprintln_spec(LString::new(&format!(
            "trace.profiler: serving profile at {profile_url}"
        ))) {
            Ok(u) => except_ok(u),
            Err(e) => except_error(e.into_obj()),
        };
        bind(prio, mt_pure(r), k13)
    })
}

/// `Std.Http.Config` defaults (`{}`), as compiled code builds them.
fn http_config() -> Obj {
    let n = |v: usize| Nat::small(v).into_obj();
    let i = |v: i64| lean_obj::Int::from_i64(v).into_obj();
    let server_name = lean_types::Option::some(LString::new("LeanHTTP/1.1")).into_obj();
    let (k8192, k256, k16) = (n(8192), n(256), n(16));
    Obj::new_ctor(
        0,
        [
            n(1024),
            n(100),
            n(50),
            n(65536),
            i(10000),
            i(12000),
            i(5000),
            k8192.clone(),
            k8192.clone(),
            server_name,
            k8192.clone(),
            k8192.clone(),
            k256.clone(),
            k8192.clone(),
            k16.clone(),
            n(8),
            k256.clone(),
            k256,
            k8192,
            n(8388608),
            n(67108864),
            n(512),
            n(20),
            k16,
        ],
        2,
    )
    .u8(0, 1)
    .u8(1, 1)
    .finish()
}

/// `.v4 (.mk (.ofParts 127 0 0 1) 0)`.
fn local_address() -> Obj {
    let v4 = Obj::new_ctor(0, [ipv4_of_parts(127, 0, 0, 1)], 2)
        .u16(0, 0)
        .finish();
    Obj::new_ctor(0, [v4], 0).finish()
}

/// The handler and the server (`_lam_15`).
fn serve_lam_15(prio: Obj, profile: Obj, f: Obj) -> Obj {
    cont(vec![prio, profile, f], |c, x| {
        let Some(promise) = except_value(&x) else {
            return mt_pure(x);
        };
        let (prio, profile, f) = (&c[0], &c[1], &c[2]);
        let k4 = serve_lam_4(promise.clone(), prio.clone());
        let handler = handler_of_fn(serve_lam_5(profile.clone(), prio.clone(), k4));
        let k14 = serve_lam_14(prio.clone(), f.clone(), promise);
        bind(
            prio,
            server_serve(
                Obj::boxed(0),
                INST_HANDLER_STATELESS_HANDLER.get().clone(),
                local_address(),
                handler,
                http_config(),
                1024,
            ),
            k14,
        )
    })
}

/// `IO.Promise.new` (`_lam_16`).
fn serve_lam_16(prio: Obj, k: Obj) -> Obj {
    Closure::from_fn_with(vec![prio, k], 1, |c, _world| {
        let promise = lean_calls::init::system::promise::new::<Obj>();
        bind(&c[0], mt_pure(except_ok(promise.into_obj())), c[1].clone())
    })
    .into_obj()
}

/// `Lean.Firefox.Profile.serve profile`: the JSON profile served over HTTP on an ephemeral
/// `127.0.0.1` port and opened at `https://profiler.firefox.com`; the server shuts down once the
/// profile was fetched.
pub fn profile_serve(profile: LString) -> Result<(), IoError> {
    let prio = Nat::small(0).into_obj();
    let k15 = serve_lam_15(prio.clone(), profile.into_obj(), serve_lam_1(serve_lam_0()));
    let act = serve_lam_16(prio, k15);
    // `Async.block`: the action as a task, its `MaybeTask` awaited.
    let t = lean_calls::init::system::io::base_io_as_task::<Obj>(act, Nat::small(0));
    let t = task_bind_core(t.into_obj(), serve_lam_2(), 0, 1, 0);
    let r = lean_types::Task::<Obj>::from_obj(t).get().clone();
    match except_value(&r) {
        Some(_) => Ok(()),
        None => Err(IoError::from_obj(
            r.ctor().expect("an Except").field(0).clone(),
        )),
    }
}

/// `IO.eprintln s` (`String`'s, as `serve` specializes it): `IO.eprint (s.push '\n')`, the current
/// standard error stream's `putStr`.
fn eprintln_spec(s: LString) -> Result<Obj, IoError> {
    let mut t = s.as_str().to_string();
    t.push('\n');
    crate::data::stream_io::put_str(
        &lean_calls::init::system::io::get_stderr(),
        LString::new(&t),
    )?;
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    pap fn full_recv(b: Obj) -> Closure = "l_Std_Http_Body_Full_recv___boxed" / 2;
    pap fn full_close(b: Obj) -> Closure = "l_Std_Http_Body_Full_close___boxed" / 2;
    pap fn full_is_closed(b: Obj) -> Closure = "l_Std_Http_Body_Full_isClosed___boxed" / 2;
    fn full_recv_selector(b: Obj) -> Obj = "l_Std_Http_Body_Full_recvSelector";
    pap fn full_try_recv(b: Obj) -> Closure = "l_Std_Http_Body_Full_tryRecv___boxed" / 2;
    pap fn full_get_known_size(b: Obj) -> Closure = "l_Std_Http_Body_Full_getKnownSize___boxed" / 2;
}
// spec 036 FR4: `Std.Http.Body.Full.resetInPlace` was added in v4.34.
slean_version::if_ge_4_34! {
    lean_obj::import! {
        pap fn full_reset_in_place(b: Obj) -> Closure = "l_Std_Http_Body_Full_resetInPlace___boxed" / 2;
    }
}

/// `Body.Any.ofReplayableBody body` at `Body.Full` (`serve`'s specialization): the body's `Full`
/// operations, `setKnownSize` `Full`'s no-op (`fun _ _ => pure ()`, an already resolved task) and
/// `reset? := some (resetInPlace body)`.
fn of_replayable_body(body: Obj) -> Obj {
    let set_known_size = Closure::from_fn_with(vec![], 2, |_, _| {
        Obj::new_ctor(0, [Obj::new_ctor(1, [Obj::boxed(0)], 0).finish()], 0).finish()
    });
    let reset = slean_version::if_else_ge_4_34!({
        Obj::new_ctor(1, [full_reset_in_place(body.clone()).into_obj()], 0).finish()
    } else {
        Obj::boxed(0)
    });
    Obj::new_ctor(
        0,
        [
            full_recv(body.clone()).into_obj(),
            full_close(body.clone()).into_obj(),
            full_is_closed(body.clone()).into_obj(),
            full_recv_selector(body.clone()),
            full_try_recv(body.clone()).into_obj(),
            full_get_known_size(body).into_obj(),
            set_known_size.into_obj(),
            reset,
        ],
        0,
    )
    .finish()
}
