//! libuv's entries over `#[abi(frame)]` (spec 003 FR19): this binary links slean-rt-core alone,
//! initializes its runtime (the event loop starts with the first use) and calls the C entries as
//! compiled Lean code does.
#![cfg(feature = "abi")]

use slean_rt_core::lean::*;
use slean_rt_core::uv::timer::*;

mod frame_stubs;

/// The runtime and its task manager (promises need it) initialized, once, the other tests waiting
/// for them.
fn init() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    // SAFETY: the runtime's initialization and the task manager's start, once per process.
    ONCE.call_once(|| unsafe {
        slean_rt_core::init::lean_initialize_runtime_module();
        slean_rt_core::task::lean_init_task_manager_using(2);
    });
}

/// spec 003 FR19: the task entries over the frame: a pure task's value and state, a promise's
/// result task (running until the promise is resolved, then holding `some` of its value), that
/// task waited for with `IO.wait`, and an `Option` taken apart by `option_get_or_block`.
#[test]
fn tasks_and_promises_answer() {
    use slean_rt_core::task::*;
    init();
    // SAFETY: the entries' Lean signatures: owned values and tasks, borrowed tasks and promises.
    unsafe {
        let t = lean_task_pure(lean_box(5));
        assert_eq!(lean_task_get(t), lean_box(5));
        assert_eq!(lean_io_get_task_state(t), LEAN_TASK_STATE_FINISHED);
        lean_dec(t);
        let p = lean_io_promise_new();
        let r = lean_io_promise_result_opt(p);
        assert_ne!(
            lean_io_get_task_state(r),
            LEAN_TASK_STATE_FINISHED,
            "not resolved yet"
        );
        assert_eq!(lean_io_promise_resolve(lean_box(7), p), lean_box(0));
        lean_inc(r);
        let some = lean_io_wait(r);
        assert_eq!(lean_ptr_tag(some), 1, "`some`");
        assert_eq!(lean_ctor_get(some, 0), lean_box(7));
        assert_eq!(lean_io_get_task_state(r), LEAN_TASK_STATE_FINISHED);
        assert_eq!(lean_option_get_or_block(some), lean_box(7));
        lean_dec(r);
        lean_dec(p);
    }
}

/// The owned `IO` result `r`'s value, retained (and `r` released); panics on an error.
unsafe fn value(r: *mut lean_object) -> *mut lean_object {
    // SAFETY: an owned result.
    unsafe {
        assert!(lean_io_result_is_ok(r));
        let v = lean_io_result_get_value(r);
        lean_inc(v);
        lean_dec(r);
        v
    }
}

/// Whether the promise `p` (borrowed) is resolved within `ms` milliseconds.
fn resolved_within(p: *mut lean_object, ms: u64) -> bool {
    let deadline = std::time::Instant::now() + std::time::Duration::from_millis(ms);
    loop {
        // SAFETY: a live promise's result task, its state read.
        let state = unsafe {
            slean_rt_core::task::lean_io_get_task_state_core(
                (*lean_to_promise(p)).m_result as *mut lean_object,
            )
        };
        if state == LEAN_TASK_STATE_FINISHED {
            return true;
        }
        if std::time::Instant::now() >= deadline {
            return false;
        }
        std::thread::sleep(std::time::Duration::from_millis(1));
    }
}

/// spec 003 FR19: `Std.Internal.UV.Timer`'s entries over the frame: a one-shot timer's promise is
/// resolved and stays its promise; a repeating timer's next tick comes with a new promise; a stopped
/// timer's `next` is never resolved; a canceled one-shot timer drops its promise and starts again.
#[test]
fn timers_tick_stop_and_cancel() {
    init();
    // SAFETY: the entries' Lean signatures: borrowed timers, owned results.
    unsafe {
        let once = value(lean_uv_timer_mk(5, 0));
        let p = value(lean_uv_timer_next(once));
        assert!(resolved_within(p, 5000), "a one-shot tick");
        let again = value(lean_uv_timer_next(once));
        assert_eq!(again, p, "a finished one-shot timer keeps its promise");
        let every = value(lean_uv_timer_mk(1, 1));
        let t1 = value(lean_uv_timer_next(every));
        assert!(resolved_within(t1, 5000), "a first repeating tick");
        let t2 = value(lean_uv_timer_next(every));
        assert_ne!(t2, t1, "the next tick's promise");
        assert!(resolved_within(t2, 5000), "a second repeating tick");
        assert!(lean_io_result_is_ok(lean_uv_timer_stop(every)));
        let stopped = value(lean_uv_timer_next(every));
        assert!(
            !resolved_within(stopped, 50),
            "a stopped timer ticks no more"
        );
        let slow = value(lean_uv_timer_mk(60_000, 0));
        let pending = value(lean_uv_timer_next(slow));
        assert!(lean_io_result_is_ok(lean_uv_timer_reset(slow)));
        assert!(lean_io_result_is_ok(lean_uv_timer_cancel(slow)));
        assert!(!resolved_within(pending, 20), "canceled");
        let fresh = value(lean_uv_timer_next(slow));
        assert_ne!(fresh, pending, "a canceled one-shot timer starts again");
        assert!(lean_io_result_is_ok(lean_uv_timer_stop(slow)));
        for o in [once, p, again, every, t1, t2, stopped, slow, pending, fresh] {
            lean_dec(o);
        }
    }
}

/// spec 010 FR80: a timer runs its whole time from the call that starts it, or starts it over, though the loop hasn't
/// asked the clock for long: its thread is kept here by what waited for another timer. (The clock counts whole
/// milliseconds, one of which may be nearly over.)
#[test]
fn a_timer_never_ends_before_its_time() {
    use std::time::{Duration, Instant};
    static STARTED: std::sync::Mutex<Option<Instant>> = std::sync::Mutex::new(None);
    /// Keeps the loop's thread, then starts `timer`, or starts it over: its promise.
    unsafe extern "C-unwind" fn late(
        timer: *mut lean_object,
        over: *mut lean_object,
        _ticked: *mut lean_object,
    ) -> *mut lean_object {
        assert_eq!(std::thread::current().name(), Some("lean-uv-loop"));
        std::thread::sleep(Duration::from_millis(300));
        *STARTED.lock().unwrap() = Some(Instant::now());
        // SAFETY: an owned timer, borrowed for the entries; owned results.
        unsafe {
            if lean_unbox(over) != 0 {
                assert!(lean_io_result_is_ok(lean_uv_timer_reset(timer)));
            }
            let promise = value(lean_uv_timer_next(timer));
            lean_dec(timer);
            promise
        }
    }
    init();
    for over in [false, true] {
        // SAFETY: the entries' Lean signatures; a closure of arity 3 with its first two arguments, owned; the promise's
        // task is taken with a reference of its own.
        unsafe {
            let timer = value(lean_uv_timer_mk(100, 0));
            if over {
                lean_dec(value(lean_uv_timer_next(timer)));
            }
            let f = lean_alloc_closure(late as *mut std::ffi::c_void, 3, 2);
            lean_closure_set(f, 0, timer);
            lean_closure_set(f, 1, lean_box(over.into()));
            let first = value(lean_uv_timer_mk(5, 0));
            let ticked = value(lean_uv_timer_next(first));
            let ticked = slean_rt_core::task::lean_io_promise_result_opt(ticked);
            let task = slean_rt_core::task::lean_task_map_core(f, ticked, 0, true, false);
            let promise = slean_rt_core::task::lean_task_get(task);
            // (whoever asks the loop something wakes it, and it asks the clock)
            let _ = slean_rt_core::uv::event_loop::lean_uv_event_loop_alive();
            assert!(resolved_within(promise, 5000));
            let took = STARTED.lock().unwrap().unwrap().elapsed();
            assert!(took >= Duration::from_millis(98), "{took:?}, over: {over}");
            lean_dec(task);
            lean_dec(first);
        }
    }
}

/// spec 003 FR19: `Std.Internal.UV.Signal`'s entries over the frame: a one-shot signal's promise is
/// resolved with Lean's signal number when the signal arrives; a canceled repeating signal keeps
/// listening (Lean v4.33.1 drops a signal that comes before the next `next`; v4.36 keeps it); a stopped one's
/// `next` is never resolved.
#[cfg(unix)]
#[test]
fn signals_arrive_cancel_and_stop() {
    use slean_rt_core::uv::signal::*;
    init();
    // Lean's numbers (`Std.Signal`): SIGUSR1 is 10, SIGUSR2 12
    // SAFETY: the entries' Lean signatures: borrowed signals, owned results; `kill` sends this
    // process a signal its handler (installed by `next`) takes.
    unsafe {
        let once = value(lean_uv_signal_mk(10, 0));
        let p = value(lean_uv_signal_next(once));
        assert!(!resolved_within(p, 10), "no signal yet");
        libc::kill(libc::getpid(), libc::SIGUSR1);
        assert!(resolved_within(p, 5000), "SIGUSR1 arrived");
        // the promise's value: `Option Int`'s `some 10`
        let task = (*lean_to_promise(p)).m_result;
        let got = (*task).m_value.load(core::sync::atomic::Ordering::Acquire);
        assert_eq!(lean_unbox(lean_ctor_get(got, 0)), 10);
        let every = value(lean_uv_signal_mk(12, 1));
        let first = value(lean_uv_signal_next(every));
        assert!(lean_io_result_is_ok(lean_uv_signal_cancel(every)));
        libc::kill(libc::getpid(), libc::SIGUSR2);
        std::thread::sleep(std::time::Duration::from_millis(20));
        let second = value(lean_uv_signal_next(every));
        assert!(
            !resolved_within(second, 50),
            "the signal that came while canceled is dropped"
        );
        libc::kill(libc::getpid(), libc::SIGUSR2);
        assert!(resolved_within(second, 5000), "the next signal arrives");
        assert!(lean_io_result_is_ok(lean_uv_signal_stop(every)));
        let stopped = value(lean_uv_signal_next(every));
        assert!(
            !resolved_within(stopped, 20),
            "a stopped signal resolves nothing"
        );
        for o in [once, p, every, first, second, stopped] {
            lean_dec(o);
        }
    }
}

/// spec 003 FR19: the event loop's and DNS entries over the frame: the loop takes its options and
/// answers whether it has work; `localhost` resolves to a loopback address, and a name that is not
/// ASCII, or empty, is an `IO` error at once.
#[test]
fn the_loop_answers_and_names_resolve() {
    use slean_rt_core::uv::dns::*;
    use slean_rt_core::uv::event_loop::*;
    init();
    let s = |t: &str| slean_rt_core::lean::mk_string(t);
    // SAFETY: the entries' Lean signatures: owned options (Lean v4.33.1's `configure`, whose result is the
    // plain unit), borrowed strings, owned results.
    unsafe {
        let opts = lean_alloc_ctor(0, 0, 2);
        lean_ctor_set_uint8(opts, 0, 0);
        lean_ctor_set_uint8(opts, 1, 0);
        assert_eq!(lean_uv_event_loop_configure(opts), lean_box(0));
        // v4.33.1 counts the loop's own wake-up handle as work
        assert_eq!(lean_uv_event_loop_alive(), 1);
        let (host, none) = (s("localhost"), s(""));
        let p = value(lean_uv_dns_get_info(host, none, 1));
        let got = promised(p);
        // `Except.ok` (constructor 1) of a non-empty array of addresses
        assert_eq!(lean_ptr_tag(got), 1, "found");
        assert!(lean_array_size(lean_ctor_get(got, 0)) >= 1);
        let bad = s("l\u{f6}calhost");
        assert!(!lean_io_result_is_ok(lean_uv_dns_get_info(bad, none, 0)));
        assert!(!lean_io_result_is_ok(lean_uv_dns_get_info(none, none, 0)));
        for o in [host, none, p, bad] {
            lean_dec(o);
        }
    }
}

/// `127.0.0.1:port` as a Lean `SocketAddress` (`.v4 { addr, port }`).
unsafe fn loopback(port: u16) -> *mut lean_object {
    // SAFETY: `pton`'s owned `Option IPv4Addr`, its address moved into a fresh `SocketAddressV4`
    // (one object field and the port), held by a fresh `SocketAddress.v4`.
    unsafe {
        let text = slean_rt_core::lean::mk_string("127.0.0.1");
        let some = slean_rt_core::uv::net_addr::lean_uv_pton_v4(text);
        lean_dec(text);
        let ip = lean_ctor_get(some, 0);
        lean_inc(ip);
        lean_dec(some);
        let v4 = lean_alloc_ctor(0, 1, 2);
        lean_ctor_set(v4, 0, ip);
        lean_ctor_set_uint16(v4, 8, port);
        let a = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(a, 0, v4);
        a
    }
}

/// The port of the `SocketAddress` `a` (borrowed).
unsafe fn port_of(a: *mut lean_object) -> u16 {
    // SAFETY: a live `SocketAddress`: its one field, a structure whose port follows its address.
    unsafe { lean_ctor_get_uint16(lean_ctor_get(a, 0), 8) }
}

/// The value the promise `p` (borrowed) was resolved with, waited for.
unsafe fn promised(p: *mut lean_object) -> *mut lean_object {
    assert!(resolved_within(p, 10_000), "resolved");
    // SAFETY: a resolved promise's task holds `some` of its value.
    unsafe {
        let some = (*(*lean_to_promise(p)).m_result)
            .m_value
            .load(core::sync::atomic::Ordering::Acquire);
        assert_eq!(lean_ptr_tag(some), 1, "resolved, not dropped");
        lean_ctor_get(some, 0)
    }
}

/// A fresh `Array ByteArray` of one array of `b`.
unsafe fn chunks(b: &[u8]) -> *mut lean_object {
    // SAFETY: a fresh byte array and a fresh array holding it.
    unsafe {
        let ba = lean_alloc_sarray(1, b.len(), b.len());
        core::ptr::copy_nonoverlapping(b.as_ptr(), lean_sarray_cptr(ba), b.len());
        let arr = lean_alloc_array(1, 1);
        *lean_array_cptr(arr) = ba;
        arr
    }
}

/// The bytes of `Except.ok (some bytes)` (borrowed), or `None` for `Except.ok none`.
unsafe fn received(r: *mut lean_object) -> Option<Vec<u8>> {
    // SAFETY: a live `Except IO.Error (Option ByteArray)`.
    unsafe {
        assert_eq!(lean_ptr_tag(r), 1, "Except.ok");
        let o = lean_ctor_get(r, 0);
        if lean_is_scalar(o) {
            return None;
        }
        let ba = lean_ctor_get(o, 0);
        Some(core::slice::from_raw_parts(lean_sarray_cptr(ba), lean_sarray_size(ba)).to_vec())
    }
}

/// spec 003 FR19: `Std.Internal.UV.TCP.Socket`'s entries over the frame: a listener bound to an
/// ephemeral loopback port accepts a client's connection; bytes the client sends are received; the
/// options are set and the names read; nothing else is pending; after the client's shutdown the
/// next receive is the end of the stream.
#[test]
fn tcp_sockets_connect_send_and_shut_down() {
    use slean_rt_core::uv::tcp::*;
    init();
    // SAFETY: the entries' Lean signatures: borrowed sockets and addresses, owned data and results.
    unsafe {
        let server = value(lean_uv_tcp_new());
        let any = loopback(0);
        assert!(lean_io_result_is_ok(lean_uv_tcp_bind(server, any)));
        assert!(lean_io_result_is_ok(lean_uv_tcp_listen(server, 16)));
        let name = value(lean_uv_tcp_getsockname(server));
        let port = port_of(name);
        assert_ne!(port, 0);
        let none = value(lean_uv_tcp_try_accept(server));
        assert_eq!(lean_ptr_tag(none), 1, "Except.ok");
        assert!(lean_is_scalar(lean_ctor_get(none, 0)), "no connection yet");
        let client = value(lean_uv_tcp_new());
        let there = loopback(port);
        let connected = value(lean_uv_tcp_connect(client, there));
        let accepting = value(lean_uv_tcp_accept(server));
        assert_eq!(lean_ptr_tag(promised(connected)), 1, "connected");
        let acc = promised(accepting);
        assert_eq!(lean_ptr_tag(acc), 1, "accepted");
        let peer = lean_ctor_get(acc, 0);
        assert!(lean_io_result_is_ok(lean_uv_tcp_nodelay(client)));
        assert!(lean_io_result_is_ok(lean_uv_tcp_keepalive(client, 1, 30)));
        let peer_name = value(lean_uv_tcp_getpeername(peer));
        assert_eq!(
            port_of(peer_name),
            port_of(value(lean_uv_tcp_getsockname(client)))
        );
        let sent = value(lean_uv_tcp_send(client, chunks(b"hello")));
        assert_eq!(lean_ptr_tag(promised(sent)), 1, "sent");
        let got = value(lean_uv_tcp_recv(peer, 64));
        assert_eq!(received(promised(got)).as_deref(), Some(&b"hello"[..]));
        let shut = value(lean_uv_tcp_shutdown(client));
        assert_eq!(lean_ptr_tag(promised(shut)), 1, "shut down");
        let end = value(lean_uv_tcp_recv(peer, 64));
        assert_eq!(received(promised(end)), None, "the end of the stream");
        assert!(lean_io_result_is_ok(lean_uv_tcp_cancel_recv(peer)));
        assert!(lean_io_result_is_ok(lean_uv_tcp_cancel_accept(server)));
        for o in [
            server, any, name, none, client, there, connected, accepting, peer_name, sent, got,
            shut, end,
        ] {
            lean_dec(o);
        }
    }
}

/// Two TCP sockets, one connected to the other.
unsafe fn connected_sockets() -> [*mut lean_object; 2] {
    use slean_rt_core::uv::tcp::*;
    // SAFETY: the entries' Lean signatures: borrowed sockets and addresses, owned results.
    unsafe {
        let server = value(lean_uv_tcp_new());
        let any = loopback(0);
        lean_dec(value(lean_uv_tcp_bind(server, any)));
        lean_dec(value(lean_uv_tcp_listen(server, 16)));
        let name = value(lean_uv_tcp_getsockname(server));
        let there = loopback(port_of(name));
        let client = value(lean_uv_tcp_new());
        let accepting = value(lean_uv_tcp_accept(server));
        let connected = value(lean_uv_tcp_connect(client, there));
        assert_eq!(lean_ptr_tag(promised(connected)), 1, "connected");
        let peer = lean_ctor_get(promised(accepting), 0);
        lean_inc(peer);
        for o in [server, any, name, there, accepting, connected] {
            lean_dec(o);
        }
        [client, peer]
    }
}

/// Whether the promise `p` (borrowed) is resolved now.
unsafe fn is_resolved(p: *mut lean_object) -> bool {
    // SAFETY: a live promise.
    unsafe {
        let result = (*lean_to_promise(p)).m_result as *mut lean_object;
        slean_rt_core::task::lean_io_get_task_state(result) == LEAN_TASK_STATE_FINISHED
    }
}

/// spec 010 FR98: what is sent at once is sent when `send` returns, and what is there to read is read when `recv?` returns, or known to be
/// there when `waitReadable` does, the stream's end too, each time. What isn't there yet comes as before.
#[test]
fn what_can_be_done_at_once_is_done_when_the_call_returns() {
    use slean_rt_core::uv::tcp::*;
    init();
    // SAFETY: the entries' Lean signatures: borrowed sockets, owned data and results.
    unsafe {
        let [client, peer] = connected_sockets();
        for _ in 0..200 {
            let waits = value(lean_uv_tcp_wait_readable(peer));
            assert!(!is_resolved(waits), "nothing is there");
            let sent = value(lean_uv_tcp_send(client, chunks(b"hello")));
            assert!(is_resolved(sent));
            assert_eq!(lean_ptr_tag(promised(waits)), 1, "it came");
            let there = value(lean_uv_tcp_wait_readable(peer));
            assert!(is_resolved(there));
            assert_eq!(lean_ctor_get(promised(there), 0), lean_box(1));
            let got = value(lean_uv_tcp_recv(peer, 64));
            assert!(is_resolved(got));
            assert_eq!(received(promised(got)).as_deref(), Some(&b"hello"[..]));
            for o in [waits, sent, there, got] {
                lean_dec(o);
            }
        }
        let waits = value(lean_uv_tcp_recv(peer, 64));
        let shut = value(lean_uv_tcp_shutdown(client));
        assert_eq!(received(promised(waits)), None, "the end of the stream");
        let end = value(lean_uv_tcp_recv(peer, 64));
        assert!(is_resolved(end));
        assert_eq!(
            received(promised(end)),
            None,
            "the end of the stream, again"
        );
        for o in [waits, shut, end, client, peer] {
            lean_dec(o);
        }
    }
}

/// spec 010 FR98: a hundred thousand reads of what is there already, each in a `sync` task that waits for the read before and runs where
/// it's made if that one is done: they don't go ever deeper into the stack, which has room for some thousand of them.
#[test]
fn reads_in_sync_tasks_do_not_fill_the_stack() {
    use core::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};
    use slean_rt_core::uv::tcp::*;
    static LEFT: AtomicUsize = AtomicUsize::new(100_000);
    static SOCKET: AtomicPtr<lean_object> = AtomicPtr::new(core::ptr::null_mut());
    unsafe fn read() {
        // SAFETY: a live socket, which the test keeps; each task and closure is moved or released once.
        unsafe {
            let p = value(lean_uv_tcp_recv(SOCKET.load(Ordering::Acquire), 8));
            let result = slean_rt_core::task::lean_io_promise_result_opt(p);
            let next = lean_alloc_closure(next as *mut core::ffi::c_void, 1, 0);
            lean_dec(slean_rt_core::task::lean_task_map_core(
                next, result, 0, true, true,
            ));
            lean_dec(p);
        }
    }
    extern "C" fn next(x: *mut lean_object) -> *mut lean_object {
        // SAFETY: the owned answer.
        unsafe { lean_dec(x) };
        if LEFT.fetch_sub(1, Ordering::AcqRel) > 1 {
            // SAFETY: as there.
            unsafe { read() };
        }
        lean_box(0)
    }
    init();
    // SAFETY: the entries' Lean signatures: borrowed sockets, owned data and results.
    unsafe {
        let [client, peer] = connected_sockets();
        SOCKET.store(peer, Ordering::Release);
        let sent = value(lean_uv_tcp_send(client, chunks(&vec![7; 800_000])));
        read();
        let since = std::time::Instant::now();
        while LEFT.load(Ordering::Acquire) > 0 {
            assert!(since.elapsed().as_secs() < 60, "{LEFT:?} are left");
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
        for o in [sent, client, peer] {
            lean_dec(o);
        }
    }
}

/// A socket that several threads use.
#[derive(Clone, Copy)]
struct Shared(*mut lean_object);
// SAFETY: a socket that is marked as shared by threads, and that the test keeps while they use it.
unsafe impl Send for Shared {}

/// spec 010 FR99: four threads send on one socket at once, 1,200 messages of up to 200,000 bytes: each arrives whole, and those of
/// one thread in order; and what they sent is there before the end that `shutdown` sends.
#[test]
fn what_several_threads_send_arrives_whole_and_in_order() {
    use slean_rt_core::uv::tcp::*;
    const THREADS: u8 = 4;
    const EACH: u32 = 300;
    init();
    // SAFETY: the entries' Lean signatures: borrowed sockets, owned data and results.
    unsafe {
        let [client, peer] = connected_sockets();
        lean_mark_mt(client);
        let socket = Shared(client);
        let send = move |of: u8| {
            let socket = socket;
            let mut dice = slean_base::random::Random::new(u64::from(of));
            for n in 0..EACH {
                let len = [10, 300, 20_000, 200_000][dice.below(4)] + dice.below(100);
                let mut message = vec![of; 9 + len];
                message[..4].copy_from_slice(&(len as u32).to_le_bytes());
                message[5..9].copy_from_slice(&n.to_le_bytes());
                let sent = value(lean_uv_tcp_send(socket.0, chunks(&message)));
                if n % 7 == 0 {
                    assert_eq!(lean_ptr_tag(promised(sent)), 1, "sent");
                }
                lean_dec(sent);
            }
        };
        let threads: Vec<_> = (0..THREADS)
            .map(|of| slean_base::thread::spawn(move || send(of)))
            .collect();
        let ends = slean_base::thread::spawn(move || {
            let socket = socket;
            threads.into_iter().for_each(|t| t.join().unwrap());
            let shut = value(lean_uv_tcp_shutdown(socket.0));
            assert_eq!(lean_ptr_tag(promised(shut)), 1, "shut down");
            lean_dec(shut);
        });
        let (mut came, mut next) = (Vec::new(), [0u32; THREADS as usize]);
        loop {
            let got = value(lean_uv_tcp_recv(peer, 1 << 20));
            let bytes = received(promised(got));
            lean_dec(got);
            let Some(bytes) = bytes else {
                break;
            };
            came.extend(bytes);
            let mut at = 0;
            while came.len() - at >= 9 {
                let number =
                    |i: usize| u32::from_le_bytes(came[at + i..at + i + 4].try_into().unwrap());
                let (len, of, n) = (number(0) as usize, came[at + 4], number(5));
                if came.len() - at < 9 + len {
                    break;
                }
                assert!(came[at + 9..at + 9 + len].iter().all(|&b| b == of));
                assert_eq!(n, next[of as usize], "of thread {of}");
                next[of as usize] += 1;
                at += 9 + len;
            }
            came.drain(..at);
        }
        ends.join().unwrap();
        assert_eq!((next, came.len()), ([EACH; THREADS as usize], 0));
        for o in [client, peer] {
            lean_dec(o);
        }
    }
}

/// spec 010 FR99: a socket is closed (v4.37's `close`) while another thread sends on it: that one hears that it's closed, and not a byte
/// goes to the next file that gets the socket's number.
#[cfg(unix)]
#[test]
fn a_socket_is_not_closed_in_the_middle_of_a_write() {
    use slean_rt_core::uv::tcp::*;
    init();
    for round in 0..500 {
        // SAFETY: as above; the descriptors are this test's own.
        unsafe {
            let [client, peer] = connected_sockets();
            lean_mark_mt(client);
            let socket = Shared(client);
            let sends = slean_base::thread::spawn(move || {
                let socket = socket;
                loop {
                    let sent = lean_uv_tcp_send(socket.0, chunks(&[7; 100]));
                    let open = lean_io_result_is_ok(sent);
                    lean_dec(sent);
                    if !open {
                        return;
                    }
                }
            });
            for _ in 0..round * 20 {
                core::hint::spin_loop();
            }
            lean_dec(close(client));
            let mut pair = [-1; 2];
            assert_eq!(
                libc::socketpair(libc::AF_UNIX, libc::SOCK_STREAM, 0, pair.as_mut_ptr()),
                0
            );
            sends.join().unwrap();
            let mut b = 0u8;
            let n = libc::recv(pair[1], (&raw mut b).cast(), 1, libc::MSG_DONTWAIT);
            assert_eq!(n, -1, "round {round}: a byte that was meant for the socket");
            pair.iter().for_each(|&fd| assert_eq!(libc::close(fd), 0));
            for o in [client, peer] {
                lean_dec(o);
            }
        }
    }
}

/// spec 010 FR99: a `sync` task that waits for a timer, which the loop's thread runs with its lock held, closes a socket while another
/// thread sends on it: that one closes the descriptor when it's back, and the loop's thread waits for nobody.
#[test]
fn the_loop_s_thread_closes_a_socket_while_another_one_sends() {
    use core::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};
    use slean_rt_core::uv::{tcp::*, timer::*};
    static SOCKET: AtomicPtr<lean_object> = AtomicPtr::new(core::ptr::null_mut());
    static CLOSED: AtomicUsize = AtomicUsize::new(0);
    extern "C" fn closes(timer: *mut lean_object) -> *mut lean_object {
        // SAFETY: an owned value, and the socket that the test keeps.
        unsafe {
            lean_dec(timer);
            lean_dec(close(SOCKET.load(Ordering::Acquire)));
        }
        CLOSED.fetch_add(1, Ordering::AcqRel);
        lean_box(0)
    }
    init();
    for round in 0..50 {
        // SAFETY: as above.
        unsafe {
            let [client, peer] = connected_sockets();
            for o in [client, peer] {
                lean_mark_mt(o);
            }
            SOCKET.store(client, Ordering::Release);
            let timer = value(lean_uv_timer_mk(2, 0));
            let ends = value(lean_uv_timer_next(timer));
            let ended = slean_rt_core::task::lean_io_promise_result_opt(ends);
            let closes = lean_alloc_closure(closes as *mut core::ffi::c_void, 1, 0);
            let task = slean_rt_core::task::lean_task_map_core(closes, ended, 0, true, false);
            let (client, peer) = (Shared(client), Shared(peer));
            let sends = slean_base::thread::spawn(move || {
                let client = client;
                loop {
                    let sent = lean_uv_tcp_send(client.0, chunks(&[7; 20_000]));
                    let open = lean_io_result_is_ok(sent);
                    lean_dec(sent);
                    if !open {
                        return;
                    }
                }
            });
            let reads = slean_base::thread::spawn(move || {
                let peer = peer;
                loop {
                    let got = value(lean_uv_tcp_recv(peer.0, 1 << 20));
                    let more = received(promised(got)).is_some();
                    lean_dec(got);
                    if !more {
                        return;
                    }
                }
            });
            let since = std::time::Instant::now();
            while CLOSED.load(Ordering::Acquire) <= round {
                assert!(since.elapsed().as_secs() < 20, "round {round}: it hangs");
                std::thread::sleep(std::time::Duration::from_millis(1));
            }
            sends.join().unwrap();
            // (which hears of the end once the descriptor is closed)
            reads.join().unwrap();
            for o in [task, ends, timer, client.0, peer.0] {
                lean_dec(o);
            }
        }
    }
}

/// spec 010 FR99: a socket whose connection was refused is connected once more, which is refused too, while another thread sends on it.
#[test]
fn a_connection_is_refused_while_another_thread_sends() {
    use slean_rt_core::uv::tcp::*;
    init();
    let port = std::net::TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port();
    for _ in 0..200 {
        // SAFETY: as above.
        unsafe {
            let socket = value(lean_uv_tcp_new());
            lean_mark_mt(socket);
            let there = loopback(port);
            let refused = value(lean_uv_tcp_connect(socket, there));
            assert_eq!(lean_ptr_tag(promised(refused)), 0, "refused");
            lean_dec(refused);
            let shared = Shared(socket);
            let sends = slean_base::thread::spawn(move || {
                let shared = shared;
                for _ in 0..20 {
                    let sent = lean_uv_tcp_send(shared.0, chunks(&[7; 100]));
                    if lean_io_result_is_ok(sent) {
                        let sent = value(sent);
                        promised(sent);
                        lean_dec(sent);
                    } else {
                        lean_dec(sent);
                    }
                }
            });
            for _ in 0..5 {
                let again = lean_uv_tcp_connect(socket, there);
                if lean_io_result_is_ok(again) {
                    let again = value(again);
                    promised(again);
                    lean_dec(again);
                } else {
                    lean_dec(again);
                }
            }
            sends.join().unwrap();
            for o in [socket, there] {
                lean_dec(o);
            }
        }
    }
}

/// spec 003 FR19: `Std.Internal.UV.UDP.Socket`'s entries over the frame: a datagram sent from one
/// loopback socket to another's name is received with its sender's address; the options are set.
#[test]
fn udp_sockets_send_and_receive() {
    use slean_rt_core::uv::udp::*;
    init();
    // SAFETY: the entries' Lean signatures: borrowed sockets and addresses, owned data and results.
    unsafe {
        let (a, b) = (value(lean_uv_udp_new()), value(lean_uv_udp_new()));
        let any = loopback(0);
        assert!(lean_io_result_is_ok(lean_uv_udp_bind(a, any)));
        assert!(lean_io_result_is_ok(lean_uv_udp_bind(b, any)));
        let b_name = value(lean_uv_udp_getsockname(b));
        assert!(lean_io_result_is_ok(lean_uv_udp_set_broadcast(a, 1)));
        assert!(lean_io_result_is_ok(lean_uv_udp_set_ttl(a, 16)));
        assert!(lean_io_result_is_ok(lean_uv_udp_set_multicast_loop(a, 1)));
        assert!(lean_io_result_is_ok(lean_uv_udp_set_multicast_ttl(a, 2)));
        let got = value(lean_uv_udp_recv(b, 64));
        let to = lean_alloc_ctor(1, 1, 0);
        lean_inc(b_name);
        lean_ctor_set(to, 0, b_name);
        let sent = value(lean_uv_udp_send(a, chunks(b"ping"), to));
        assert_eq!(lean_ptr_tag(promised(sent)), 1, "sent");
        let r = promised(got);
        assert_eq!(lean_ptr_tag(r), 1, "Except.ok");
        // `(ByteArray × Option SocketAddress)`
        let pair = lean_ctor_get(r, 0);
        let ba = lean_ctor_get(pair, 0);
        assert_eq!(
            core::slice::from_raw_parts(lean_sarray_cptr(ba), lean_sarray_size(ba)),
            b"ping"
        );
        assert!(lean_io_result_is_ok(lean_uv_udp_cancel_recv(b)));
        for o in [a, b, any, b_name, got, to, sent] {
            lean_dec(o);
        }
    }
}
