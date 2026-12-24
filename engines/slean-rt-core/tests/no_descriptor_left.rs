//! spec 010 FR90: a server without a free descriptor. Its own process: it lowers the process's limit.
#![cfg(all(feature = "abi", unix))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use slean_rt_core::lean::*;
use slean_rt_core::task::lean_init_task_manager_using;
use slean_rt_core::uv::tcp::*;
use std::io::Read;
use std::net::TcpStream;
use std::time::Duration;

type Object = *mut lean_object;

/// The value of the `IO` result `r`.
fn value(r: Object) -> Object {
    // SAFETY: an owned `IO` result; its value gets a reference of its own.
    unsafe {
        assert!(lean_io_result_is_ok(r));
        let v = lean_io_result_get_value(r);
        lean_inc(v);
        lean_dec(r);
        v
    }
}

/// `SocketAddress.v4 ⟨127.0.0.1, 0⟩`.
fn loopback() -> Object {
    // SAFETY: fresh objects of `Std.Net`'s layouts.
    unsafe {
        let octets = lean_mk_empty_array();
        let octets = [127, 0, 0, 1]
            .into_iter()
            .fold(octets, |a, n| lean_array_push(a, lean_box(n)));
        let addr = lean_alloc_ctor(0, 1, 2);
        lean_ctor_set(addr, 0, octets);
        lean_ctor_set_uint16(addr, 8, 0);
        let v4 = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(v4, 0, addr);
        v4
    }
}

fn processor_time() -> Duration {
    // SAFETY: `t` is written by the call.
    unsafe {
        let mut t: libc::timespec = std::mem::zeroed();
        libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, &mut t);
        Duration::new(t.tv_sec.try_into().unwrap(), t.tv_nsec.try_into().unwrap())
    }
}

/// spec 010 FR90: ten clients want to connect when no descriptor is left. The first is the one that the server took before;
/// each of the others is told that it's over, and the event loop rests. (Red first: they waited, and the loop took a
/// processor. In stock Lean a server with 24 descriptors closes 27 of 40 clients.)
#[test]
fn a_server_without_descriptors_closes_who_connects() {
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    lean_init_task_manager_using(2);
    // SAFETY: owned and borrowed objects as each function takes them.
    let (server, port) = unsafe {
        let server = value(lean_uv_tcp_new());
        let addr = loopback();
        value(lean_uv_tcp_bind(server, addr));
        value(lean_uv_tcp_listen(server, 16));
        let name = value(lean_uv_tcp_getsockname(server));
        (server, lean_ctor_get_uint16(lean_ctor_get(name, 0), 8))
    };
    let mut clients: Vec<TcpStream> = (0..10)
        .map(|_| TcpStream::connect(("127.0.0.1", port)).unwrap())
        .collect();
    // (the loop has taken the first one, and looks no further until somebody accepts it)
    std::thread::sleep(Duration::from_millis(200));
    // SAFETY: reads and lowers this process's limit; a descriptor that is opened and closed.
    unsafe {
        let next = libc::dup(0);
        libc::close(next);
        let mut limit: libc::rlimit = std::mem::zeroed();
        assert_eq!(libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit), 0);
        limit.rlim_cur = next.try_into().unwrap();
        assert_eq!(libc::setrlimit(libc::RLIMIT_NOFILE, &limit), 0);
        assert_eq!(libc::dup(0), -1);
    }
    // SAFETY: a borrowed socket; the task keeps the connection, and its descriptor.
    let accepted = unsafe { value(lean_uv_tcp_accept(server)) };
    let before = processor_time();
    for (i, c) in clients.iter_mut().enumerate().skip(1) {
        c.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        let end = c.read(&mut [0u8; 1]);
        assert!(
            matches!(&end, Ok(0))
                || matches!(&end, Err(e) if e.kind() == std::io::ErrorKind::ConnectionReset),
            "client {i}: {end:?}"
        );
    }
    std::thread::sleep(Duration::from_millis(500));
    let took = processor_time() - before;
    assert!(took < Duration::from_millis(200), "{took:?}");
    // SAFETY: this test's reference.
    unsafe { lean_dec(accepted) };
}
