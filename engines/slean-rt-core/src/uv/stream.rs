//! TCP streams: a Rust port of libuv's `src/unix/stream.c` and `tcp.c` (libuv 1.48.0, MIT
//! license, see `LICENSE-libuv`), restricted to what Lean's bindings use: lazily created
//! non-blocking sockets, bind (with libuv's delayed `EADDRINUSE`), listen/accept (one accepted fd
//! held until `accept`), connect, read start/stop with an allocation callback, queued writes with
//! completion callbacks in the pending phase, shutdown after the write queue drains, and close
//! (pending requests complete with `ECANCELED`).

use super::UV_EINVAL;
use super::ev::{Handle, IN_USE, IoWatcher, Kind, LET_GO, Loop};
use super::event_loop::Guard;
#[cfg(unix)]
use super::net_os::SO_REUSEADDR;
use super::net_os::{
    AF_INET, AF_INET6, AF_UNSPEC, INVALID_SOCK, IPPROTO_IPV6, IPPROTO_TCP, IPV6_V6ONLY, RawSock,
    SO_KEEPALIVE, SOCK_STREAM, SOL_SOCKET, SockAddr, SockAddrStorage, SockLen, TCP_NODELAY,
    bind_raw, close_sock, connect_raw, getsockopt_so_error, is_valid_sock, listen_raw,
    setsockopt_raw, shutdown_wr_raw, sock_errno, sockname_raw, uv_sock_errno,
};
use core::cell::Cell;
use core::ffi::{c_int, c_void};
use core::mem::offset_of;
use core::ptr::null_mut;
use std::collections::VecDeque;

pub const UV_EOF: isize = -4095;
pub const UV_EAGAIN: c_int = -libc::EAGAIN;
pub const UV_EALREADY: c_int = -libc::EALREADY;
pub const UV_ECANCELED: c_int = -libc::ECANCELED;
pub const UV_ENOTCONN: c_int = -libc::ENOTCONN;
pub const UV_EBADF: c_int = -libc::EBADF;
pub const UV_EPIPE: c_int = -libc::EPIPE;
pub const UV_ENOBUFS: isize = -(libc::ENOBUFS as isize);

// stream flags
const READABLE: u32 = 1 << 0;
const WRITABLE: u32 = 1 << 1;
const READING: u32 = 1 << 2;
const READ_EOF: u32 = 1 << 3;
const READ_PARTIAL: u32 = 1 << 4;
const SHUT: u32 = 1 << 5;
const BOUND: u32 = 1 << 6;
const IPV6: u32 = 1 << 7;
const NODELAY: u32 = 1 << 8;
const KEEPALIVE: u32 = 1 << 9;

pub type AllocCb = unsafe fn(*mut Tcp, usize) -> (*mut u8, usize);
pub type ReadCb = unsafe fn(*mut Tcp, isize);
pub type ConnectionCb = unsafe fn(*mut Tcp, c_int);
pub type ConnectCb = unsafe fn(*mut ConnectReq, c_int);
pub type WriteCb = unsafe fn(*mut WriteReq, c_int);
pub type ShutdownCb = unsafe fn(*mut ShutdownReq, c_int);

pub struct ConnectReq {
    pub cb: ConnectCb,
    pub data: *mut c_void,
}

pub struct WriteReq {
    pub cb: WriteCb,
    pub data: *mut c_void,
    bufs: Vec<(*const u8, usize)>,
    index: usize,
    error: c_int,
    done: bool,
}

impl WriteReq {
    pub fn new(cb: WriteCb, data: *mut c_void) -> WriteReq {
        WriteReq {
            cb,
            data,
            bufs: Vec::new(),
            index: 0,
            error: 0,
            done: false,
        }
    }
}

pub struct ShutdownReq {
    pub cb: ShutdownCb,
    pub data: *mut c_void,
}

#[repr(C)]
pub struct Tcp {
    pub handle: Handle,
    pub io: IoWatcher,
    flags: u32,
    read_cb: Option<ReadCb>,
    alloc_cb: Option<AllocCb>,
    connection_cb: Option<ConnectionCb>,
    connect_req: *mut ConnectReq,
    shutdown_req: *mut ShutdownReq,
    accepted_fd: RawSock,
    delayed_error: c_int,
    write_queue: VecDeque<*mut WriteReq>,
    write_completed: VecDeque<*mut WriteReq>,
    write_queue_size: usize,
}

impl Tcp {
    pub fn new() -> Tcp {
        Tcp {
            handle: Handle::new(Kind::Tcp),
            io: IoWatcher::new(stream_io),
            flags: 0,
            read_cb: None,
            alloc_cb: None,
            connection_cb: None,
            connect_req: null_mut(),
            shutdown_req: null_mut(),
            accepted_fd: INVALID_SOCK,
            delayed_error: 0,
            write_queue: VecDeque::new(),
            write_completed: VecDeque::new(),
            write_queue_size: 0,
        }
    }
    pub fn fd(&self) -> RawSock {
        self.io.fd
    }
}

impl Default for Tcp {
    fn default() -> Self {
        Self::new()
    }
}

/// # Safety
/// `w` is the `io` field of a live `Tcp`.
#[inline]
unsafe fn tcp_of(w: *mut IoWatcher) -> *mut Tcp {
    unsafe { (w as *mut u8).sub(offset_of!(Tcp, io)) as *mut Tcp }
}

/// # Safety
/// The caller holds the event-loop lock, and no other borrow of the loop is used while this one is.
unsafe fn lp() -> &'static mut Loop {
    unsafe { &mut *super::event_loop::loop_ptr() }
}

/// `uv__socket`: non-blocking, close-on-exec / non-inheritable. (The caller holds the event-loop lock, and says which handle has it.)
pub fn new_socket_fd(domain: c_int, ty: c_int) -> Result<RawSock, c_int> {
    // spec 044 FR46: a run that's over gets none, as its process would be gone
    if !crate::session::may_have_a_socket() {
        return Err(UV_EBADF);
    }
    // SAFETY: `socket` takes no pointers; on failure a created descriptor is closed once.
    unsafe {
        #[cfg(target_os = "linux")]
        {
            let fd = libc::socket(domain, ty | libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC, 0);
            if fd < 0 {
                return Err(uv_sock_errno());
            }
            Ok(fd)
        }
        #[cfg(target_os = "macos")]
        {
            slean_base::starts::alone(|| {
                let fd = libc::socket(domain, ty, 0);
                if fd < 0 {
                    return Err(uv_sock_errno());
                }
                let e = crate::os::set_cloexec_nonblock(fd, true);
                if e != 0 {
                    libc::close(fd);
                    return Err(e);
                }
                Ok(fd)
            })
        }
        #[cfg(windows)]
        {
            super::net_os::new_socket_nonblock(domain, ty)
        }
    }
}

/// # Safety
/// `fd` is an open socket descriptor.
unsafe fn setsockopt_int(fd: RawSock, level: c_int, name: c_int, v: c_int) -> c_int {
    unsafe { setsockopt_raw(fd, level, name, &v as *const c_int as *const c_void, 4) }
}

/// # Safety
/// `fd` is an open socket descriptor.
unsafe fn tcp_keepalive_fd(fd: RawSock, on: bool, delay: u32) -> c_int {
    unsafe {
        let e = setsockopt_int(fd, SOL_SOCKET, SO_KEEPALIVE, on as c_int);
        if e != 0 {
            return e;
        }
        if !on {
            return 0;
        }
        if delay == 0 {
            // (1.48.0, which Linux's archive has, says no more than that it's wrong; 1.52.1 says why)
            let says_why = slean_base::lean_release::LIBUV >= 0x01_3401;
            return if says_why { UV_EINVAL } else { -1 };
        }
        #[cfg(target_os = "macos")]
        use libc::{TCP_KEEPALIVE as TCP_KEEPIDLE, TCP_KEEPCNT, TCP_KEEPINTVL};
        #[cfg(target_os = "linux")]
        use libc::{TCP_KEEPCNT, TCP_KEEPIDLE, TCP_KEEPINTVL};
        // (as libuv asks a Windows that has them, 10 from version 1709 on; official Lean's programs don't start on an older one)
        #[cfg(windows)]
        use windows_sys::Win32::Networking::WinSock::{TCP_KEEPCNT, TCP_KEEPIDLE, TCP_KEEPINTVL};
        for (name, v) in [
            (TCP_KEEPIDLE, delay as c_int),
            (TCP_KEEPINTVL, 1),
            (TCP_KEEPCNT, 10),
        ] {
            let e = setsockopt_int(fd, IPPROTO_TCP, name, v);
            if e != 0 {
                return e;
            }
        }
        0
    }
}

/// `uv__stream_open`
///
/// # Safety
/// `t` is a live `Tcp`, and `fd` an open socket descriptor it takes over.
unsafe fn stream_open(t: *mut Tcp, fd: RawSock, flags: u32) -> c_int {
    unsafe {
        if !(!is_valid_sock((*t).io.fd) || (*t).io.fd == fd) {
            return -libc::EBUSY;
        }
        (*t).flags |= flags;
        if (*t).flags & NODELAY != 0 {
            let e = setsockopt_int(fd, IPPROTO_TCP, TCP_NODELAY, 1);
            if e != 0 {
                return e;
            }
        }
        if (*t).flags & KEEPALIVE != 0 {
            let e = tcp_keepalive_fd(fd, true, 60);
            if e != 0 {
                return e;
            }
        }
        (*t).io.fd = fd;
        lp().has_a_socket(t as *mut Handle);
        0
    }
}

/// # Safety
/// `t` is a live `Tcp`.
unsafe fn maybe_new_socket(t: *mut Tcp, domain: c_int, flags: u32) -> c_int {
    unsafe {
        if domain == AF_UNSPEC || is_valid_sock((*t).io.fd) {
            (*t).flags |= flags;
            return 0;
        }
        let fd = match new_socket_fd(domain, SOCK_STREAM) {
            Ok(fd) => fd,
            Err(e) => return e,
        };
        let e = stream_open(t, fd, flags);
        if e != 0 {
            close_sock(fd);
            return e;
        }
        0
    }
}

/// Whether the socket of `t` was made for the addresses of `family`.
///
/// # Safety
/// `t` is a live `Tcp` with an open socket.
unsafe fn is_of(t: *mut Tcp, family: super::net_os::SaFamily) -> bool {
    // SAFETY: plain data that may be zero, which the call writes no more of than `len`.
    unsafe {
        let mut own: SockAddrStorage = core::mem::zeroed();
        let mut len = size_of_val(&own) as SockLen;
        // (one that has no name is of the family that it's asked for, as it was made just now)
        sockname_raw((*t).io.fd, false, (&raw mut own).cast(), &mut len) != 0
            || own.ss_family == family
    }
}

/// `uv_tcp_bind` (flags 0)
///
/// # Safety
/// `t` is a live `Tcp` and `addr` a socket address of `len` bytes; the caller holds the event-loop
/// lock.
pub unsafe fn tcp_bind(t: *mut Tcp, addr: *const SockAddr, len: SockLen) -> c_int {
    unsafe {
        let family = (*addr).sa_family as c_int;
        let e = maybe_new_socket(t, family, 0);
        if e != 0 {
            return e;
        }
        let fd = (*t).io.fd;
        #[cfg(unix)]
        {
            let e = setsockopt_int(fd, SOL_SOCKET, SO_REUSEADDR, 1);
            if e != 0 {
                return e;
            }
        }
        if family == AF_INET6 {
            let e = setsockopt_int(fd, IPPROTO_IPV6, IPV6_V6ONLY, 0);
            if e != 0 {
                return e;
            }
        }
        #[cfg(unix)]
        {
            *crate::os::errno_location() = 0;
        }
        let r = bind_raw(fd, addr, len);
        let errno = if r != 0 { sock_errno() } else { 0 };
        if r != 0 && errno != libc::EADDRINUSE {
            if errno == libc::EAFNOSUPPORT {
                return UV_EINVAL;
            }
            return -errno;
        }
        (*t).delayed_error = if r != 0 { -errno } else { 0 };
        (*t).flags |= BOUND;
        if family == AF_INET6 {
            (*t).flags |= IPV6;
        }
        0
    }
}

/// `uv_tcp_connect`
///
/// # Safety
/// `req` stays at its address until its callback ran, `t` is a live `Tcp` at a stable address until
/// closed and `addr` a socket address of `len` bytes; the caller holds the event-loop lock.
pub unsafe fn tcp_connect(
    req: *mut ConnectReq,
    t: *mut Tcp,
    addr: *const SockAddr,
    len: SockLen,
) -> c_int {
    // SAFETY: the function's contract.
    unsafe {
        let l = lp();
        if !(*t).connect_req.is_null() {
            return UV_EALREADY;
        }
        if (*t).delayed_error == 0 {
            // (on Windows it can be read and written once it's connected, and not before)
            let flags = if cfg!(windows) {
                0
            } else {
                READABLE | WRITABLE
            };
            let e = maybe_new_socket(t, (*addr).sa_family as c_int, flags);
            if e != 0 {
                return e;
            }
            #[cfg(windows)]
            let (to, is_here) = super::net_os::to_reach(addr);
            #[cfg(windows)]
            let addr = (&raw const to).cast();
            #[cfg(windows)]
            if is_here {
                super::net_os::asks_once((*t).io.fd);
            }
            let r = loop {
                #[cfg(unix)]
                {
                    *crate::os::errno_location() = 0;
                }
                let r = connect_raw((*t).io.fd, addr, len);
                if !(r != 0 && sock_errno() == libc::EINTR) {
                    break r;
                }
            };
            let errno = if r != 0 { sock_errno() } else { 0 };
            if r != 0 && errno != 0 {
                if errno == libc::EINPROGRESS || (cfg!(windows) && errno == libc::EAGAIN) {
                    // non-blocking connect in progress
                } else if errno == libc::ECONNREFUSED {
                    (*t).delayed_error = -libc::ECONNREFUSED;
                } else if cfg!(windows) && !is_of(t, (*addr).sa_family) {
                    // (`ConnectEx`, which libuv connects with there, takes it and says later that it can't)
                    (*t).delayed_error = -libc::EADDRNOTAVAIL;
                } else {
                    return -errno;
                }
            }
        }
        l.req_register((*t).handle.of);
        (*t).connect_req = req;
        l.io_start(&mut (*t).io, super::ev::POLLOUT);
        if (*t).delayed_error != 0 {
            l.io_feed(&mut (*t).io);
        }
        0
    }
}

/// `uv_listen`
///
/// # Safety
/// `t` is a live `Tcp` at a stable address until closed; the caller holds the event-loop lock.
pub unsafe fn listen(t: *mut Tcp, backlog: c_int, cb: ConnectionCb) -> c_int {
    unsafe {
        if (*t).handle.is_closing() {
            return UV_EINVAL;
        }
        if (*t).delayed_error != 0 {
            return (*t).delayed_error;
        }
        // (Windows listens at no socket that isn't bound: libuv's win/tcp.c binds it to any address)
        #[cfg(windows)]
        if (*t).flags & BOUND == 0 {
            let mut any: super::net_os::SockAddrIn = core::mem::zeroed();
            any.sin_family = AF_INET as super::net_os::SaFamily;
            // fits: the size of an address
            let len = core::mem::size_of_val(&any) as SockLen;
            let e = tcp_bind(t, (&raw const any).cast(), len);
            if e != 0 || (*t).delayed_error != 0 {
                return if e != 0 { e } else { (*t).delayed_error };
            }
        }
        let e = maybe_new_socket(t, AF_INET, 0);
        if e != 0 {
            return e;
        }
        if listen_raw((*t).io.fd, backlog) != 0 {
            return uv_sock_errno();
        }
        (*t).connection_cb = Some(cb);
        (*t).flags |= BOUND;
        (*t).io.cb = server_io;
        let l = lp();
        #[cfg(unix)]
        if l.spare_fd == -1 {
            l.spare_fd = spare_fd();
        }
        l.io_start(&mut (*t).io, super::ev::POLLIN);
        l.handle_start(t as *mut Handle);
        0
    }
}

/// `uv__accept`: who wants to connect to the socket `listener`, or no valid one.
///
/// # Safety
/// `listener` is an open socket.
unsafe fn accept_from(listener: RawSock) -> RawSock {
    // SAFETY: `accept` writes no address where it's given none; a descriptor that can't be used is closed once.
    unsafe {
        #[cfg(target_os = "linux")]
        {
            let flags = libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC;
            libc::accept4(listener, null_mut(), null_mut(), flags)
        }
        // no `accept4` on Darwin: the flags after `accept` (libuv's `uv__accept`)
        #[cfg(target_os = "macos")]
        {
            slean_base::starts::alone(|| {
                let fd = libc::accept(listener, null_mut(), null_mut());
                if fd >= 0 && crate::os::set_cloexec_nonblock(fd, true) != 0 {
                    libc::close(fd);
                    return -1;
                }
                fd
            })
        }
        #[cfg(windows)]
        {
            let fd =
                windows_sys::Win32::Networking::WinSock::accept(listener, null_mut(), null_mut());
            if fd != INVALID_SOCK && super::net_os::set_nonblocking(fd) != 0 {
                close_sock(fd);
                return INVALID_SOCK;
            }
            fd
        }
    }
}

/// What `uv__stream_init` opens for [`shed_load`].
#[cfg(unix)]
fn spare_fd() -> c_int {
    // SAFETY: opens a file by a name that ends with a zero.
    let open = |name: &core::ffi::CStr| unsafe {
        libc::open(name.as_ptr(), libc::O_RDONLY | libc::O_CLOEXEC)
    };
    match open(c"/dev/null") {
        -1 => open(c"/"),
        fd => fd,
    }
}

/// spec 010 FR90: `uv__emfile_trick`: the process has no descriptor left for who wants to connect to `listener`. The
/// spare one is closed, so that each of them can be taken and closed at once, and knows; then it's opened again.
///
/// # Safety
/// `listener` is an open socket that listens; the caller holds the event-loop lock.
#[cfg(unix)]
unsafe fn shed_load(listener: c_int) {
    // SAFETY: the caller's; each descriptor is closed once.
    unsafe {
        let spare = core::mem::replace(&mut lp().spare_fd, -1);
        if spare == -1 {
            return;
        }
        libc::close(spare);
        loop {
            match accept_from(listener) {
                -1 if uv_sock_errno() != -libc::EINTR => break,
                -1 => {}
                fd => {
                    libc::close(fd);
                }
            }
        }
        lp().spare_fd = spare_fd();
    }
}

/// # Safety
/// Called by the loop, with its lock held, for a listening `Tcp`'s watcher.
unsafe fn server_io(w: *mut IoWatcher, _events: u32) {
    unsafe {
        let t = tcp_of(w);
        let fd = accept_from((*t).io.fd);
        if !is_valid_sock(fd) {
            #[cfg(unix)]
            if matches!(-uv_sock_errno(), libc::EMFILE | libc::ENFILE) {
                shed_load((*t).io.fd);
            }
            return;
        }
        (*t).accepted_fd = fd;
        if let Some(cb) = (*t).connection_cb {
            cb(t, 0);
        }
        if is_valid_sock((*t).accepted_fd) {
            // not accepted yet: stop accepting until `accept` takes it
            lp().io_stop(&mut (*t).io, super::ev::POLLIN);
        }
    }
}

/// `uv_accept`
///
/// # Safety
/// `server` and `client` are live `Tcp`s; the caller holds the event-loop lock.
pub unsafe fn accept(server: *mut Tcp, client: *mut Tcp) -> c_int {
    unsafe {
        if !is_valid_sock((*server).accepted_fd) {
            return UV_EAGAIN;
        }
        let err = stream_open(client, (*server).accepted_fd, READABLE | WRITABLE);
        if err != 0 {
            close_sock((*server).accepted_fd);
        } else {
            (*client).flags |= BOUND;
        }
        (*server).accepted_fd = INVALID_SOCK;
        if err == 0 {
            lp().io_start(&mut (*server).io, super::ev::POLLIN);
        }
        err
    }
}

/// `uv_read_start`. What is there to read already is read here and now, where [`at_once`] says so.
///
/// # Safety
/// `t` is a live `Tcp` at a stable address until closed, whose `alloc_cb` returns writable buffers
/// of the length it reports; the caller holds the event-loop lock.
pub unsafe fn read_start(t: *mut Tcp, alloc_cb: AllocCb, read_cb: ReadCb) -> c_int {
    unsafe {
        if (*t).handle.flags & super::ev::CLOSING != 0 {
            return UV_EINVAL;
        }
        if (*t).flags & READING != 0 {
            return UV_EALREADY;
        }
        if (*t).flags & READABLE == 0 {
            return UV_ENOTCONN;
        }
        (*t).flags |= READING;
        (*t).flags &= !READ_EOF;
        (*t).read_cb = Some(read_cb);
        (*t).alloc_cb = Some(alloc_cb);
        let l = lp();
        l.handle_start(t as *mut Handle);
        if at_once() {
            // (which waits for more where there's nothing yet)
            do_read(t, false);
        } else {
            l.io_start(&mut (*t).io, super::ev::POLLIN);
        }
        0
    }
}

/// How much deeper in its stack than where it first did so a thread still does at once what it asks the loop for ([`at_once`]).
const AT_ONCE_WITHIN: usize = 64 << 10;

/// spec 010 FR98: whether the calling thread does what it asks the loop for itself, if that can be done now: reads what is there, or
/// writes what the system takes. The loop's thread would do the same as soon as it has the lock, before this one goes on if it's
/// quick, so a program can't tell.
///
/// Not from any depth: a program may read on and on, each time in a `sync` task that waits for the read before. Such a task runs where
/// it's made if what it waits for is done, so each read would be made within the last until the stack is full. The loop's thread,
/// which would hold up all others meanwhile, leaves it for its next round.
fn at_once() -> bool {
    thread_local!(static FIRST: Cell<usize> = const { Cell::new(0) });
    let at = slean_base::stack::here();
    let first = FIRST.get().max(at);
    FIRST.set(first);
    first - at < AT_ONCE_WITHIN && !super::event_loop::here()
}

/// Whether a read of the socket `fd` finds something now: bytes, their end or an error.
fn is_readable(fd: RawSock) -> bool {
    #[cfg(unix)]
    {
        let mut p = libc::pollfd {
            fd,
            events: libc::POLLIN,
            revents: 0,
        };
        // SAFETY: one descriptor to look at, for no time.
        unsafe { libc::poll(&mut p, 1, 0) > 0 }
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::Networking::WinSock::{POLLRDNORM, WSAPOLLFD, WSAPoll};
        let mut p = WSAPOLLFD {
            fd,
            events: POLLRDNORM,
            revents: 0,
        };
        // SAFETY: one descriptor to look at, for no time.
        unsafe { WSAPoll(&mut p, 1, 0) > 0 }
    }
}

/// `uv_read_stop`
///
/// # Safety
/// `t` is a live `Tcp`; the caller holds the event-loop lock.
pub unsafe fn read_stop(t: *mut Tcp) {
    unsafe {
        if (*t).flags & READING == 0 {
            return;
        }
        (*t).flags &= !READING;
        let l = lp();
        l.io_stop(&mut (*t).io, super::ev::POLLIN);
        l.handle_stop(t as *mut Handle);
        (*t).read_cb = None;
        (*t).alloc_cb = None;
    }
}

/// # Safety
/// `t` is a live `Tcp`; the caller holds the event-loop lock.
unsafe fn stream_eof(t: *mut Tcp) {
    unsafe {
        (*t).flags |= READ_EOF;
        (*t).flags &= !READING;
        let l = lp();
        l.io_stop(&mut (*t).io, super::ev::POLLIN);
        l.handle_stop(t as *mut Handle);
        if let Some(cb) = (*t).read_cb {
            cb(t, UV_EOF);
        }
    }
}

/// Reads what is there: `told` says that the poller has found something.
///
/// # Safety
/// `t` is a live `Tcp` whose `alloc_cb` returns writable buffers of the length it reports; the
/// caller holds the event-loop lock.
unsafe fn do_read(t: *mut Tcp, told: bool) {
    unsafe {
        (*t).flags &= !READ_PARTIAL;
        let mut count = 32;
        while (*t).read_cb.is_some() && (*t).flags & READING != 0 && count > 0 {
            count -= 1;
            let (base, len) = ((*t).alloc_cb.unwrap())(t, 64 * 1024);
            let read_cb = (*t).read_cb.unwrap();
            if base.is_null() || len == 0 {
                // (whoever gives no buffer asks only whether there's something)
                if told || is_readable((*t).io.fd) {
                    read_cb(t, UV_ENOBUFS);
                } else {
                    lp().io_start(&mut (*t).io, super::ev::POLLIN);
                }
                return;
            }
            let n: isize = loop {
                #[cfg(unix)]
                let n = libc::read((*t).io.fd, base as *mut c_void, len);
                #[cfg(windows)]
                let n = windows_sys::Win32::Networking::WinSock::recv(
                    (*t).io.fd,
                    base,
                    len.min(i32::MAX as usize) as c_int,
                    0,
                ) as isize;
                if !(n < 0 && sock_errno() == libc::EINTR) {
                    break n;
                }
            };
            if n < 0 {
                let errno = sock_errno();
                if errno == libc::EAGAIN || errno == libc::EWOULDBLOCK {
                    if (*t).flags & READING != 0 {
                        lp().io_start(&mut (*t).io, super::ev::POLLIN);
                    }
                    read_cb(t, 0);
                } else {
                    (*t).flags &= !(READABLE | WRITABLE);
                    read_cb(t, -(errno as isize));
                    if (*t).flags & READING != 0 {
                        (*t).flags &= !READING;
                        let l = lp();
                        l.io_stop(&mut (*t).io, super::ev::POLLIN);
                        l.handle_stop(t as *mut Handle);
                    }
                }
                return;
            } else if n == 0 {
                stream_eof(t);
                return;
            } else {
                read_cb(t, n);
                if (n as usize) < len {
                    (*t).flags |= READ_PARTIAL;
                    return;
                }
            }
        }
    }
}

/// `uv_write`: `bufs` must stay valid until the callback, which is called here and now if the system takes all of it, or refuses,
/// and [`at_once`] says so.
///
/// spec 010 FR99: `g`, the event-loop lock, is given back while the system is at it: it sends what it takes there and then, and may do
/// the receiver's part as well, which is long for a lock that every socket needs. Meanwhile the handle is [`IN_USE`], and `req` stays the
/// first of the write queue: nobody else writes to the socket or calls `req` back, and nobody closes the descriptor. What others ask
/// for waits behind it, or is left to this thread ([`is_back`]).
///
/// # Safety
/// `req` stays at its address and `bufs` (pointer and length pairs) stay readable until the
/// request's callback ran, and `t` is a live `Tcp` at a stable address until closed.
pub(crate) unsafe fn write(
    g: Guard,
    req: *mut WriteReq,
    t: *mut Tcp,
    bufs: Vec<(*const u8, usize)>,
) -> c_int {
    // SAFETY: the function's contract, with the lock held but for `give`, which gets what stays as it is meanwhile: the
    // descriptor, and the buffers of a request that nobody frees.
    unsafe {
        if cfg!(unix) && !is_valid_sock((*t).io.fd) {
            return UV_EBADF;
        }
        if (*t).flags & WRITABLE == 0 {
            return UV_EPIPE;
        }
        let first = (*t).write_queue.is_empty();
        lp().req_register((*t).handle.of);
        (*t).write_queue_size += bufs.iter().map(|b| b.1).sum::<usize>();
        (*req).bufs = bufs;
        (*req).index = 0;
        (*req).error = 0;
        (*req).done = false;
        (*t).write_queue.push_back(req);
        if !(*t).connect_req.is_null() || (*t).handle.flags & IN_USE != 0 {
            // still connecting, or whoever writes just now goes on with it
        } else if !first {
            lp().io_start(&mut (*t).io, super::ev::POLLOUT);
        } else if at_once() && (*t).write_completed.is_empty() {
            // (none before it is waiting for its callback)
            (*t).handle.flags |= IN_USE;
            let (fd, bufs) = ((*t).io.fd, &(&(*req).bufs)[..]);
            // (a thread that is stopped here would leave the socket so, as one that holds the lock)
            let _held = slean_base::sync::unseen();
            drop(g);
            let took = give(fd, bufs);
            let _g = Guard::new();
            (*t).handle.flags &= !IN_USE;
            is_back(t, req, took);
        } else {
            do_write(t);
        }
        0
    }
}

/// spec 010 FR99: the calling thread gave the system `req`, the first of `t`'s write queue, without the event-loop lock, and has that
/// again: it calls `req` back if it's finished, and goes on with what others left to it.
///
/// # Safety
/// `t` is a live `Tcp` whose requests are live; the caller holds the event-loop lock.
unsafe fn is_back(t: *mut Tcp, req: *mut WriteReq, took: Result<usize, c_int>) {
    unsafe {
        let ended = wrote(t, req, took);
        if (*t).handle.is_closing() {
            // (the loop cancels what is left, and calls all of them back, `destroy`)
            close_descriptors(t);
            lp().make_close_pending(t as *mut Handle);
            return;
        }
        if (*t).handle.flags & LET_GO != 0 {
            // (what's left waits for that)
            close_descriptors(t);
            return;
        }
        if !ended {
            return;
        }
        write_callbacks(t);
        // those that were cancelled meanwhile ([`flush_write_queue`]) are the loop's to call back, or whose connection ends first
        while let Some(&req) = (*t).write_queue.front()
            && (*req).error != 0
        {
            write_req_finish(t, req);
        }
        if !(*t).connect_req.is_null() {
            return;
        }
        // (`shutdown` waits for the queue)
        if !(*t).write_completed.is_empty() || !(*t).shutdown_req.is_null() {
            lp().io_feed(&mut (*t).io);
        }
        if !(*t).write_queue.is_empty() {
            do_write(t);
        }
    }
}

/// Bytes of `req` not written yet.
fn req_remaining(req: &WriteReq) -> usize {
    req.bufs[req.index..].iter().map(|b| b.1).sum()
}

/// # Safety
/// `t` is a live `Tcp` and `req` the head of its write queue; the caller holds the event-loop lock.
unsafe fn write_req_finish(t: *mut Tcp, req: *mut WriteReq) {
    unsafe {
        (*t).write_queue.pop_front();
        if (*req).error == 0 {
            (*req).done = true;
        }
        (*t).write_completed.push_back(req);
    }
}

/// Gives the system the bytes of `left`: how many it took of them, or why it took none (`errno`).
///
/// # Safety
/// `fd` is an open socket, and each of `left` that many readable bytes.
unsafe fn give(fd: RawSock, left: &[(*const u8, usize)]) -> Result<usize, c_int> {
    #[cfg(unix)]
    let n: isize = {
        let iov: Vec<libc::iovec> = left
            .iter()
            .map(|&(p, n)| libc::iovec {
                iov_base: p as *mut c_void,
                iov_len: n,
            })
            .collect();
        let iovcnt = iov.len().min(1024);
        loop {
            // SAFETY: the function's contract.
            let n = unsafe {
                if iovcnt == 1 {
                    libc::write(fd, iov[0].iov_base, iov[0].iov_len)
                } else {
                    libc::writev(fd, iov.as_ptr(), iovcnt as c_int)
                }
            };
            if !(n == -1 && sock_errno() == libc::EINTR) {
                break n;
            }
        }
    };
    #[cfg(windows)]
    let n: isize = {
        use windows_sys::Win32::Networking::WinSock::{WSABUF, WSASend};
        let wbufs: Vec<WSABUF> = left
            .iter()
            .take(1024)
            .map(|&(p, n)| WSABUF {
                len: n.min(u32::MAX as usize) as u32,
                buf: p as *mut u8,
            })
            .collect();
        let mut sent: u32 = 0;
        if wbufs.is_empty() {
            0
        } else {
            // SAFETY: the function's contract.
            let rc = unsafe {
                WSASend(
                    fd,
                    wbufs.as_ptr(),
                    // fits: at most 1,024 buffers (`take` above)
                    wbufs.len() as u32,
                    &mut sent,
                    0,
                    null_mut(),
                    None,
                )
            };
            if rc == 0 { sent as isize } else { -1 }
        }
    };
    usize::try_from(n).map_err(|_| sock_errno())
}

/// The system `took` so many bytes of `req`, the first of `t`'s write queue, or refused it ([`give`]): whether it's finished. If not,
/// the poller says when the system takes more.
///
/// # Safety
/// `t` is a live `Tcp` whose requests are live; the caller holds the event-loop lock.
unsafe fn wrote(t: *mut Tcp, req: *mut WriteReq, took: Result<usize, c_int>) -> bool {
    unsafe {
        let r = &mut *req;
        let ended = match took {
            Ok(mut left) => {
                (*t).write_queue_size -= left;
                while left > 0 {
                    let b = &mut r.bufs[r.index];
                    let k = left.min(b.1);
                    b.0 = b.0.add(k);
                    b.1 -= k;
                    left -= k;
                    if b.1 == 0 {
                        r.index += 1;
                    }
                }
                while r.index < r.bufs.len() && r.bufs[r.index].1 == 0 {
                    r.index += 1;
                }
                (r.index == r.bufs.len()).then_some(0)
            }
            Err(e) if e == libc::EAGAIN || e == libc::EWOULDBLOCK || e == libc::ENOBUFS => None,
            Err(e) => Some(-e),
        };
        // (cancelled while it was with the system, [`flush_write_queue`])
        let ended = ended.or((r.error != 0).then_some(r.error));
        let watched = !(*t).handle.is_closing();
        match ended {
            Some(error) => {
                r.error = error;
                write_req_finish(t, req);
                if error != 0 && watched && (*t).connect_req.is_null() {
                    lp().io_stop(&mut (*t).io, super::ev::POLLOUT);
                }
            }
            None if watched => lp().io_start(&mut (*t).io, super::ev::POLLOUT),
            None => {}
        }
        ended.is_some()
    }
}

/// # Safety
/// `t` is a live `Tcp` whose queued requests are live with readable buffers (see `write`); the
/// caller holds the event-loop lock.
unsafe fn do_write(t: *mut Tcp) {
    unsafe {
        for _ in 0..=32 {
            let Some(&req) = (*t).write_queue.front() else {
                return;
            };
            let took = give((*t).io.fd, &(&(*req).bufs)[(*req).index..]);
            if !wrote(t, req, took) {
                return;
            }
            lp().io_feed(&mut (*t).io);
            if took.is_err() {
                return;
            }
        }
    }
}

/// # Safety
/// `t` is a live `Tcp` whose completed requests are live; the caller holds the event-loop lock.
unsafe fn write_callbacks(t: *mut Tcp) {
    unsafe {
        let done: Vec<*mut WriteReq> = (*t).write_completed.drain(..).collect();
        for req in done {
            lp().req_unregister((*t).handle.of);
            if !(*req).done {
                (*t).write_queue_size -= req_remaining(&*req);
            }
            ((*req).cb)(req, (*req).error);
        }
    }
}

/// Whatever is in the write queue ends with `error`: now, or once the thread is back that gives the first one to the system
/// ([`is_back`]).
///
/// # Safety
/// `t` is a live `Tcp` whose queued requests are live; the caller holds the event-loop lock.
unsafe fn flush_write_queue(t: *mut Tcp, error: c_int) {
    unsafe {
        for &req in &(*t).write_queue {
            (*req).error = error;
        }
        if (*t).handle.flags & IN_USE == 0 {
            (*t).write_completed.extend((*t).write_queue.drain(..));
        }
    }
}

/// # Safety
/// `t` is a live `Tcp` whose shutdown request, if any, is live; the caller holds the event-loop
/// lock.
unsafe fn drain(t: *mut Tcp) {
    unsafe {
        if !(*t).handle.is_closing() {
            lp().io_stop(&mut (*t).io, super::ev::POLLOUT);
        }
        let req = (*t).shutdown_req;
        if req.is_null() {
            return;
        }
        if (*t).handle.flags & super::ev::CLOSING != 0 || (*t).flags & SHUT == 0 {
            (*t).shutdown_req = null_mut();
            lp().req_unregister((*t).handle.of);
            let err = if (*t).handle.flags & super::ev::CLOSING != 0 {
                UV_ECANCELED
            } else if shutdown_wr_raw((*t).io.fd) != 0 {
                uv_sock_errno()
            } else {
                (*t).flags |= SHUT;
                0
            };
            ((*req).cb)(req, err);
        }
    }
}

/// `uv_shutdown`
///
/// # Safety
/// `req` stays at its address until its callback ran, and `t` is a live `Tcp`; the caller holds the
/// event-loop lock.
pub unsafe fn shutdown(req: *mut ShutdownReq, t: *mut Tcp) -> c_int {
    unsafe {
        if (*t).flags & WRITABLE == 0
            || (*t).flags & SHUT != 0
            || !(*t).shutdown_req.is_null()
            || (*t).handle.is_closing()
        {
            return UV_ENOTCONN;
        }
        let l = lp();
        l.req_register((*t).handle.of);
        (*t).shutdown_req = req;
        (*t).flags &= !WRITABLE;
        if (*t).write_queue.is_empty() {
            l.io_feed(&mut (*t).io);
        }
        0
    }
}

/// # Safety
/// `t` is a live `Tcp` with a live pending connect request; the caller holds the event-loop lock.
unsafe fn stream_connect(t: *mut Tcp) {
    unsafe {
        let req = (*t).connect_req;
        let error = if (*t).delayed_error != 0 {
            let e = (*t).delayed_error;
            (*t).delayed_error = 0;
            e
        } else {
            getsockopt_so_error((*t).io.fd)
        };
        if error == -libc::EINPROGRESS {
            return;
        }
        (*t).connect_req = null_mut();
        let l = lp();
        l.req_unregister((*t).handle.of);
        if error < 0 || (*t).write_queue.is_empty() {
            l.io_stop(&mut (*t).io, super::ev::POLLOUT);
        }
        if cfg!(windows) && error == 0 {
            (*t).flags |= READABLE | WRITABLE;
        }
        ((*req).cb)(req, error);
        if !is_valid_sock((*t).io.fd) {
            return;
        }
        if error < 0 {
            flush_write_queue(t, UV_ECANCELED);
        }
        // (those too that a connection before this one cancelled, [`is_back`])
        write_callbacks(t);
    }
}

/// # Safety
/// Called by the loop, with its lock held, for a `Tcp`'s watcher.
unsafe fn stream_io(w: *mut IoWatcher, events: u32) {
    unsafe {
        let t = tcp_of(w);
        if !(*t).connect_req.is_null() {
            stream_connect(t);
            return;
        }
        let (pin, pout, perr, phup) = (
            super::ev::POLLIN,
            super::ev::POLLOUT,
            super::ev::POLLERR,
            super::ev::POLLHUP,
        );
        if events & (pin | perr | phup) != 0 {
            do_read(t, true);
        }
        if !is_valid_sock((*t).io.fd) {
            return;
        }
        if events & phup != 0
            && (*t).flags & READING != 0
            && (*t).flags & READ_PARTIAL != 0
            && (*t).flags & READ_EOF == 0
        {
            stream_eof(t);
        }
        if !is_valid_sock((*t).io.fd) {
            return;
        }
        // (whoever writes just now goes on with what is queued behind)
        if events & (pout | perr | phup) != 0 && (*t).handle.flags & IN_USE == 0 {
            do_write(t);
            write_callbacks(t);
            if (*t).write_queue.is_empty() {
                drain(t);
            }
        }
    }
}

/// The kind-specific part of `uv_close` (`uv__stream_close`), but for what is left to a thread that writes to the socket just now
/// ([`is_back`]).
///
/// # Safety
/// `t` is a live `Tcp` of the loop `l`, whose lock the caller holds.
pub unsafe fn close(l: &mut Loop, t: *mut Tcp) {
    unsafe {
        l.io_close(&mut (*t).io);
        read_stop(t);
        l.handle_stop(t as *mut Handle);
        (*t).flags &= !(READABLE | WRITABLE);
        if (*t).handle.flags & IN_USE == 0 {
            close_descriptors(t);
        }
    }
}

/// # Safety
/// `t` is a live `Tcp` that nobody uses any more; the caller holds the event-loop lock.
unsafe fn close_descriptors(t: *mut Tcp) {
    unsafe {
        if is_valid_sock((*t).io.fd) {
            #[cfg(unix)]
            if (*t).io.fd > 2 {
                close_sock((*t).io.fd);
            }
            #[cfg(windows)]
            close_sock((*t).io.fd);
            (*t).io.fd = INVALID_SOCK;
        }
        if is_valid_sock((*t).accepted_fd) {
            close_sock((*t).accepted_fd);
            (*t).accepted_fd = INVALID_SOCK;
        }
        lp().has_no_socket(t as *mut Handle);
    }
}

/// `uv__stream_destroy`, at the end of closing: pending requests complete with `ECANCELED`.
///
/// # Safety
/// `t` is a closing `Tcp` whose requests are live; the caller holds the event-loop lock.
pub unsafe fn destroy(t: *mut Tcp) {
    unsafe {
        if !(*t).connect_req.is_null() {
            let req = (*t).connect_req;
            (*t).connect_req = null_mut();
            lp().req_unregister((*t).handle.of);
            ((*req).cb)(req, UV_ECANCELED);
        }
        flush_write_queue(t, UV_ECANCELED);
        write_callbacks(t);
        drain(t);
    }
}

/// # Safety
/// `t` is a live `Tcp`.
unsafe fn sockpeername(t: *mut Tcp, peer: bool) -> Result<(SockAddrStorage, SockLen), c_int> {
    unsafe {
        if (*t).delayed_error != 0 {
            return Err((*t).delayed_error);
        }
        if (*t).handle.is_closing() || !is_valid_sock((*t).io.fd) {
            return Err(UV_EBADF);
        }
        let mut ss: SockAddrStorage = core::mem::zeroed();
        let mut len = core::mem::size_of::<SockAddrStorage>() as SockLen;
        let p = &mut ss as *mut _ as *mut SockAddr;
        if sockname_raw((*t).io.fd, peer, p, &mut len) != 0 {
            return Err(uv_sock_errno());
        }
        Ok((ss, len))
    }
}

/// # Safety
/// `t` is a live `Tcp`.
pub unsafe fn getsockname(t: *mut Tcp) -> Result<(SockAddrStorage, SockLen), c_int> {
    unsafe { sockpeername(t, false) }
}

/// # Safety
/// `t` is a live `Tcp`.
pub unsafe fn getpeername(t: *mut Tcp) -> Result<(SockAddrStorage, SockLen), c_int> {
    unsafe { sockpeername(t, true) }
}

/// `uv_tcp_nodelay`
///
/// # Safety
/// `t` is a live `Tcp`.
pub unsafe fn nodelay(t: *mut Tcp, on: bool) -> c_int {
    unsafe {
        if is_valid_sock((*t).io.fd) {
            let e = setsockopt_int((*t).io.fd, IPPROTO_TCP, TCP_NODELAY, on as c_int);
            if e != 0 {
                return e;
            }
        }
        if on {
            (*t).flags |= NODELAY;
        } else {
            (*t).flags &= !NODELAY;
        }
        0
    }
}

/// `uv_tcp_keepalive`
///
/// # Safety
/// `t` is a live `Tcp`.
pub unsafe fn keepalive(t: *mut Tcp, on: bool, delay: u32) -> c_int {
    unsafe {
        if is_valid_sock((*t).io.fd) {
            let e = tcp_keepalive_fd((*t).io.fd, on, delay);
            if e != 0 {
                return e;
            }
        }
        if on {
            (*t).flags |= KEEPALIVE;
        } else {
            (*t).flags &= !KEEPALIVE;
        }
        0
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use core::ptr::without_provenance_mut;
    use slean_base::sync::Mutex;

    /// Who was called back, by the number in `data`, and with what.
    static CALLED: Mutex<Vec<(usize, c_int)>> = Mutex::new(Vec::new());

    unsafe fn write_ends(req: *mut WriteReq, status: c_int) {
        // SAFETY: a live request.
        let who = unsafe { (*req).data }.addr();
        CALLED.lock().unwrap().push((who, status));
    }
    unsafe fn connect_ends(req: *mut ConnectReq, status: c_int) {
        // SAFETY: as above.
        let who = unsafe { (*req).data }.addr();
        CALLED.lock().unwrap().push((who, status));
    }
    unsafe fn is_closed(h: *mut Handle) {
        // SAFETY: a live handle.
        let who = unsafe { (*h).data }.addr();
        CALLED.lock().unwrap().push((who, 0));
    }
    fn called() -> Vec<(usize, c_int)> {
        core::mem::take(&mut CALLED.lock().unwrap())
    }

    /// spec 010 FR99: while a thread gives the system a write, another connection of the socket fails, or the socket is closed: that write
    /// isn't called back and the descriptor stays open until the thread is back, whatever the system said, and what was asked for after
    /// it is called back after it. Here step by step, with the event loop's lock held all along.
    #[test]
    fn a_write_that_is_out_is_left_to_who_writes() {
        const FIRST: usize = 1;
        const SECOND: usize = 2;
        const CONNECTION: usize = 3;
        const SOCKET: usize = 4;
        let bytes = b"abc";
        for closes in [false, true] {
            for (took, told) in [
                (Ok(3), 0),
                (Ok(1), UV_ECANCELED),
                (Err(libc::EAGAIN), UV_ECANCELED),
                (Err(libc::EPIPE), UV_EPIPE),
            ] {
                // SAFETY: the test's own socket, handle and requests, which live to its end; it alone uses the loop meanwhile.
                unsafe {
                    let g = Guard::new();
                    let mut ends = [-1; 2];
                    let pair =
                        libc::socketpair(libc::AF_UNIX, libc::SOCK_STREAM, 0, ends.as_mut_ptr());
                    assert_eq!(pair, 0);
                    let is_open = || libc::fcntl(ends[0], libc::F_GETFD) != -1;
                    let t = Box::into_raw(Box::new(Tcp::new()));
                    assert_eq!(stream_open(t, ends[0], READABLE | WRITABLE), 0);
                    (*t).handle.data = without_provenance_mut(SOCKET);
                    let writes = [FIRST, SECOND].map(|who| {
                        let mut req = WriteReq::new(write_ends, without_provenance_mut(who));
                        req.bufs = vec![(bytes.as_ptr(), bytes.len())];
                        Box::into_raw(Box::new(req))
                    });
                    for req in writes {
                        lp().req_register((*t).handle.of);
                        (*t).write_queue_size += bytes.len();
                        (*t).write_queue.push_back(req);
                    }
                    (*t).handle.flags |= IN_USE;
                    let mut connection = ConnectReq {
                        cb: connect_ends,
                        data: without_provenance_mut(CONNECTION),
                    };
                    if closes {
                        g.lp().close(t.cast(), Some(is_closed), |lp| close(lp, t));
                        assert_eq!(called(), []);
                    } else {
                        lp().req_register((*t).handle.of);
                        (*t).connect_req = &mut connection;
                        (*t).delayed_error = -libc::ECONNREFUSED;
                        stream_connect(t);
                        assert_eq!(called(), [(CONNECTION, -libc::ECONNREFUSED)]);
                    }
                    assert_eq!((*t).write_queue.front(), Some(&writes[0]));
                    assert!(is_open());
                    // the thread is back
                    (*t).handle.flags &= !IN_USE;
                    is_back(t, writes[0], took);
                    if closes {
                        assert!(!is_open());
                        assert_eq!(called(), []);
                    } else {
                        assert!(is_open());
                        assert_eq!(called(), [(FIRST, told)]);
                        g.lp().close(t.cast(), Some(is_closed), |lp| close(lp, t));
                    }
                    drop(g);
                    // and the loop's thread does the rest
                    let mut all = Vec::new();
                    while all.last().is_none_or(|&(who, _)| who != SOCKET) {
                        std::thread::sleep(std::time::Duration::from_millis(1));
                        all.extend(called());
                    }
                    let first = closes.then_some((FIRST, told));
                    let rest = [(SECOND, UV_ECANCELED), (SOCKET, 0)];
                    let rest: Vec<_> = first.into_iter().chain(rest).collect();
                    assert_eq!(all, rest, "closes: {closes}, took {took:?}");
                    assert_eq!((*t).write_queue_size, 0);
                    assert_eq!(libc::close(ends[1]), 0);
                    drop(Box::from_raw(t));
                    writes.iter().for_each(|&req| drop(Box::from_raw(req)));
                }
            }
        }
    }
}
