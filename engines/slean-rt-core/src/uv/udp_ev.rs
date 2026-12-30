//! UDP handles: a Rust port of libuv's `src/unix/udp.c` (libuv 1.48.0, MIT license, see
//! `LICENSE-libuv`), restricted to what Lean's bindings use: lazily created sockets (deferred bind
//! to the wildcard address), bind with address reuse, connect, receive with an allocation callback,
//! queued sends, socket options and close (pending sends complete with `ECANCELED`).

use super::UV_EINVAL;
use super::ev::{Handle, IoWatcher, Kind, Loop};
use super::net_os::{
    AF_INET, AF_INET6, AF_UNSPEC, INVALID_SOCK, IP_ADD_MEMBERSHIP, IP_DROP_MEMBERSHIP,
    IP_MULTICAST_IF, IP_MULTICAST_LOOP, IP_MULTICAST_TTL, IP_TTL, IPPROTO_IP, IPPROTO_IPV6,
    IPV6_MULTICAST_HOPS, IPV6_MULTICAST_IF, IPV6_MULTICAST_LOOP, IPV6_UNICAST_HOPS, IpMreq,
    Ipv6Mreq, RawSock, SO_BROADCAST, SO_REUSEADDR, SOCK_DGRAM, SOL_SOCKET, SaFamily, SockAddr,
    SockAddrIn, SockAddrIn6, SockAddrStorage, SockLen, bind_raw, close_sock, connect_raw,
    is_valid_sock, setsockopt_raw, sock_errno, sockname_raw, uv_sock_errno,
};
use core::ffi::{c_int, c_void};
use core::mem::offset_of;
use std::collections::VecDeque;

const IPV6: u32 = 1 << 0;
const BOUND: u32 = 1 << 1;
const CONNECTED: u32 = 1 << 2;
const PROCESSING: u32 = 1 << 3;

pub const UV_UDP_PARTIAL: u32 = 2;
pub const UV_EISCONN: c_int = -libc::EISCONN;
pub const UV_EDESTADDRREQ: c_int = -libc::EDESTADDRREQ;
pub const UV_EMSGSIZE: c_int = -libc::EMSGSIZE;

pub type AllocCb = unsafe fn(*mut Udp, usize) -> (*mut u8, usize);
/// `(handle, nread, peer address or null, flags)`
pub type RecvCb = unsafe fn(*mut Udp, isize, *const SockAddr, u32);
pub type SendCb = unsafe fn(*mut UdpSend, c_int);

#[cfg(unix)]
type SendBuf = libc::iovec;
#[cfg(windows)]
type SendBuf = windows_sys::Win32::Networking::WinSock::WSABUF;

pub struct UdpSend {
    pub cb: SendCb,
    pub data: *mut c_void,
    addr: SockAddrStorage,
    addrlen: SockLen,
    bufs: Vec<SendBuf>,
    status: isize,
}

impl UdpSend {
    pub fn new(cb: SendCb, data: *mut c_void) -> UdpSend {
        UdpSend {
            cb,
            data,
            addr: crate::os::zeroed(),
            addrlen: 0,
            bufs: Vec::new(),
            status: 0,
        }
    }
}

#[repr(C)]
pub struct Udp {
    pub handle: Handle,
    pub io: IoWatcher,
    flags: u32,
    alloc_cb: Option<AllocCb>,
    recv_cb: Option<RecvCb>,
    write_queue: VecDeque<*mut UdpSend>,
    write_completed: VecDeque<*mut UdpSend>,
    send_queue_count: usize,
}

impl Udp {
    pub fn new() -> Udp {
        Udp {
            handle: Handle::new(Kind::Udp),
            io: IoWatcher::new(udp_io),
            flags: 0,
            alloc_cb: None,
            recv_cb: None,
            write_queue: VecDeque::new(),
            write_completed: VecDeque::new(),
            send_queue_count: 0,
        }
    }
}

impl Default for Udp {
    fn default() -> Self {
        Self::new()
    }
}

/// # Safety
/// `w` is the `io` field of a live `Udp`.
#[inline]
unsafe fn udp_of(w: *mut IoWatcher) -> *mut Udp {
    unsafe { (w as *mut u8).sub(offset_of!(Udp, io)) as *mut Udp }
}

/// # Safety
/// The caller holds the event-loop lock, and no other borrow of the loop is used while this one is.
unsafe fn lp() -> &'static mut Loop {
    unsafe { &mut *super::event_loop::loop_ptr() }
}

fn addr_len(family: c_int) -> Option<SockLen> {
    match family {
        AF_INET => Some(core::mem::size_of::<SockAddrIn>() as SockLen),
        AF_INET6 => Some(core::mem::size_of::<SockAddrIn6>() as SockLen),
        _ => None,
    }
}

/// `uv__udp_bind`; `reuse` is `UV_UDP_REUSEADDR`.
///
/// # Safety
/// `u` is a live `Udp` and `addr` a socket address of `len` bytes.
pub unsafe fn bind(u: *mut Udp, addr: *const SockAddr, len: SockLen, reuse: bool) -> c_int {
    unsafe {
        let family = (*addr).sa_family as c_int;
        if addr_len(family).is_none() {
            return UV_EINVAL;
        }
        // (`uv__udp_maybe_bind` of libuv's win/udp.c)
        if cfg!(windows) && (*u).flags & BOUND != 0 {
            return 0;
        }
        let mut fd = (*u).io.fd;
        if !is_valid_sock(fd) {
            fd = match super::stream::new_socket_fd(family, SOCK_DGRAM) {
                Ok(fd) => fd,
                Err(e) => return e,
            };
            (*u).io.fd = fd;
            lp().has_a_socket(u as *mut Handle);
        }
        if reuse {
            let yes: c_int = 1;
            let e = setsockopt_raw(
                fd,
                SOL_SOCKET,
                SO_REUSEADDR,
                &yes as *const c_int as *const c_void,
                4,
            );
            if e != 0 {
                return e;
            }
        }
        // (what's bound to `::` there has IPv6 alone, unless it's told otherwise)
        #[cfg(windows)]
        if family == AF_INET6 {
            let _ = setsockopt_int(fd, IPPROTO_IPV6, super::net_os::IPV6_V6ONLY, 0);
        }
        if bind_raw(fd, addr, len) != 0 {
            let e = sock_errno();
            return if e == libc::EAFNOSUPPORT {
                UV_EINVAL
            } else {
                -e
            };
        }
        if family == AF_INET6 {
            (*u).flags |= IPV6;
        }
        (*u).flags |= BOUND;
        0
    }
}

/// `uv__udp_maybe_deferred_bind`: an unbound socket is bound to the wildcard address.
///
/// # Safety
/// `u` is a live `Udp`.
unsafe fn maybe_deferred_bind(u: *mut Udp, family: c_int, reuse: bool) -> c_int {
    unsafe {
        if is_valid_sock((*u).io.fd) {
            return 0;
        }
        let mut ss: SockAddrStorage = core::mem::zeroed();
        ss.ss_family = family as SaFamily;
        let len = match addr_len(family) {
            Some(l) => l,
            None => slean_os::abort(),
        };
        bind(u, &ss as *const _ as *const SockAddr, len, reuse)
    }
}

/// `uv_udp_connect` (with an address)
///
/// # Safety
/// `u` is a live `Udp` and `addr` a socket address of its family's size.
pub unsafe fn connect(u: *mut Udp, addr: *const SockAddr) -> c_int {
    unsafe {
        let Some(len) = addr_len((*addr).sa_family as c_int) else {
            return UV_EINVAL;
        };
        if (*u).flags & CONNECTED != 0 {
            return UV_EISCONN;
        }
        let e = maybe_deferred_bind(u, (*addr).sa_family as c_int, false);
        if e != 0 {
            return e;
        }
        let r = loop {
            #[cfg(unix)]
            {
                *crate::os::errno_location() = 0;
            }
            let r = connect_raw((*u).io.fd, addr, len);
            if !(r != 0 && sock_errno() == libc::EINTR) {
                break r;
            }
        };
        if r != 0 {
            return uv_sock_errno();
        }
        (*u).flags |= CONNECTED;
        0
    }
}

/// `uv_udp_send`: `bufs` must stay valid until the callback.
///
/// # Safety
/// `req` stays at its address and `bufs` (pointer and length pairs) stay readable until the
/// request's callback ran, `u` is a live `Udp` at a stable address until closed, and `addr` (if
/// any) is a socket address of its family's size; the caller holds the event-loop lock.
pub unsafe fn send(
    req: *mut UdpSend,
    u: *mut Udp,
    bufs: Vec<(*const u8, usize)>,
    addr: Option<*const SockAddr>,
) -> c_int {
    // SAFETY: the function's contract.
    unsafe {
        let addrlen = match addr {
            Some(a) => {
                if (*u).flags & CONNECTED != 0 {
                    return UV_EISCONN;
                }
                match addr_len((*a).sa_family as c_int) {
                    Some(l) => l,
                    None => return UV_EINVAL,
                }
            }
            None => {
                if (*u).flags & CONNECTED == 0 {
                    return UV_EDESTADDRREQ;
                }
                0
            }
        };
        if let Some(a) = addr {
            let e = maybe_deferred_bind(u, (*a).sa_family as c_int, false);
            if e != 0 {
                return e;
            }
        }
        let empty_queue = (*u).send_queue_count == 0;
        let l = lp();
        l.req_register((*u).handle.of);
        if let Some(a) = addr {
            core::ptr::copy_nonoverlapping(
                a as *const u8,
                &mut (*req).addr as *mut _ as *mut u8,
                addrlen as usize,
            );
        } else {
            (*req).addr.ss_family = AF_UNSPEC as SaFamily;
        }
        (*req).addrlen = addrlen;
        #[cfg(unix)]
        {
            (*req).bufs = bufs
                .iter()
                .map(|&(p, n)| libc::iovec {
                    iov_base: p as *mut c_void,
                    iov_len: n,
                })
                .collect();
        }
        #[cfg(windows)]
        {
            (*req).bufs = bufs
                .iter()
                .map(|&(p, n)| windows_sys::Win32::Networking::WinSock::WSABUF {
                    len: n.min(u32::MAX as usize) as u32,
                    buf: p as *mut u8,
                })
                .collect();
        }
        (*u).send_queue_count += 1;
        (*u).write_queue.push_back(req);
        l.handle_start(u as *mut Handle);
        if empty_queue && (*u).flags & PROCESSING == 0 {
            sendmsg(u);
            // (libuv hands each message to Windows at once. An address that the socket can't have is an error of this call, and nobody is called back; whatever else is
            // wrong with a message comes to whoever waits for it)
            #[cfg(windows)]
            if [libc::EAFNOSUPPORT, libc::EFAULT, libc::EINVAL].contains(&-((*req).status as c_int))
            {
                (*u).write_completed.retain(|r| *r != req);
                (*u).send_queue_count -= 1;
                l.req_unregister((*u).handle.of);
                return (*req).status as c_int;
            }
            if !(*u).write_queue.is_empty() {
                l.io_start(&mut (*u).io, super::ev::POLLOUT);
            }
        } else {
            l.io_start(&mut (*u).io, super::ev::POLLOUT);
        }
        0
    }
}

/// # Safety
/// `u` is a live `Udp` whose queued requests are live with readable buffers; the caller holds the
/// event-loop lock.
unsafe fn sendmsg(u: *mut Udp) {
    unsafe {
        if (*u).write_queue.is_empty() {
            return;
        }
        // (on Windows libuv hands over each message by itself, so what's wrong with one is that one's error)
        const AT_ONCE: usize = if cfg!(windows) { 1 } else { 20 };
        while !(*u).write_queue.is_empty() {
            let batch = (*u).write_queue.iter().take(AT_ONCE);
            let batch: Vec<*mut UdpSend> = batch.copied().collect();
            #[cfg(unix)]
            let n: c_int = {
                #[cfg(target_os = "linux")]
                type Hdr = libc::mmsghdr;
                #[cfg(target_os = "macos")]
                type Hdr = libc::msghdr;
                let mut hdrs: Vec<Hdr> = batch
                    .iter()
                    .map(|&r| {
                        let mut h: Hdr = core::mem::zeroed();
                        #[cfg(target_os = "linux")]
                        let m = &mut h.msg_hdr;
                        #[cfg(target_os = "macos")]
                        let m = &mut h;
                        if (*r).addr.ss_family as c_int != AF_UNSPEC {
                            m.msg_name = &mut (*r).addr as *mut _ as *mut c_void;
                            m.msg_namelen = (*r).addrlen;
                        }
                        m.msg_iov = (*r).bufs.as_mut_ptr();
                        m.msg_iovlen = (*r).bufs.len() as _;
                        h
                    })
                    .collect();
                #[cfg(target_os = "linux")]
                let n = loop {
                    // fits: at most 20 messages (`take` above)
                    let n = libc::sendmmsg((*u).io.fd, hdrs.as_mut_ptr(), hdrs.len() as u32, 0);
                    if !(n == -1 && sock_errno() == libc::EINTR) {
                        break n;
                    }
                };
                #[cfg(target_os = "macos")]
                let n = {
                    let mut sent: c_int = 0;
                    for h in hdrs.iter_mut() {
                        let r = loop {
                            let r = libc::sendmsg((*u).io.fd, h, 0);
                            if !(r == -1 && sock_errno() == libc::EINTR) {
                                break r;
                            }
                        };
                        if r == -1 {
                            break;
                        }
                        sent += 1;
                    }
                    if sent == 0 { -1 } else { sent }
                };
                n
            };
            #[cfg(windows)]
            let n: c_int = {
                use windows_sys::Win32::Networking::WinSock::WSASendTo;
                let mut sent: c_int = 0;
                for &r in &batch {
                    let mut bytes: u32 = 0;
                    let (to, tolen) = if (*r).addr.ss_family as c_int != AF_UNSPEC {
                        (&(*r).addr as *const _ as *const SockAddr, (*r).addrlen)
                    } else {
                        (core::ptr::null(), 0)
                    };
                    let rc = WSASendTo(
                        (*u).io.fd,
                        (*r).bufs.as_ptr(),
                        // fits: the buffers of one datagram
                        (*r).bufs.len() as u32,
                        &mut bytes,
                        0,
                        to,
                        tolen,
                        core::ptr::null_mut(),
                        None,
                    );
                    if rc != 0 {
                        break;
                    }
                    sent += 1;
                }
                if sent == 0 { -1 } else { sent }
            };
            if n < 1 {
                let e = sock_errno();
                // (on Windows a full buffer is the message's own error)
                let its_own = cfg!(windows) && e == libc::ENOBUFS;
                if [libc::EAGAIN, libc::EWOULDBLOCK, libc::ENOBUFS].contains(&e) && !its_own {
                    return;
                }
                for _ in 0..batch.len() {
                    let r = (*u).write_queue.pop_front().unwrap();
                    (*r).status = -(e as isize);
                    (*u).write_completed.push_back(r);
                }
                if cfg!(windows) {
                    continue; // (the others go)
                }
                lp().io_feed(&mut (*u).io);
                return;
            }
            for _ in 0..n {
                let r = (*u).write_queue.pop_front().unwrap();
                #[cfg(unix)]
                let first_len = (*r).bufs.first().map(|b| b.iov_len).unwrap_or(0) as isize;
                #[cfg(windows)]
                let first_len = (*r).bufs.first().map(|b| b.len as usize).unwrap_or(0) as isize;
                (*r).status = first_len;
                (*u).write_completed.push_back(r);
            }
        }
        // every request sent: their callbacks run in the next pending phase (libuv's `feed:`)
        lp().io_feed(&mut (*u).io);
    }
}

/// # Safety
/// `u` is a live `Udp` whose completed requests are live; the caller holds the event-loop lock.
unsafe fn run_completed(u: *mut Udp) {
    unsafe {
        (*u).flags |= PROCESSING;
        while let Some(r) = (*u).write_completed.pop_front() {
            lp().req_unregister((*u).handle.of);
            (*u).send_queue_count -= 1;
            let status = if (*r).status >= 0 {
                0
            } else {
                (*r).status as c_int
            };
            ((*r).cb)(r, status);
        }
        if (*u).write_queue.is_empty() {
            let l = lp();
            l.io_stop(&mut (*u).io, super::ev::POLLOUT);
            if !l.io_active(&(*u).io, super::ev::POLLIN) {
                l.handle_stop(u as *mut Handle);
            }
        }
        (*u).flags &= !PROCESSING;
    }
}

/// # Safety
/// `u` is a live `Udp` whose `alloc_cb` returns writable buffers of the length it reports; the
/// caller holds the event-loop lock.
unsafe fn recvmsg(u: *mut Udp) {
    unsafe {
        let mut count = 32;
        loop {
            let (Some(alloc_cb), Some(recv_cb)) = ((*u).alloc_cb, (*u).recv_cb) else {
                return;
            };
            let (base, len) = alloc_cb(u, 64 * 1024);
            if base.is_null() || len == 0 {
                recv_cb(u, -(libc::ENOBUFS as isize), core::ptr::null(), 0);
                return;
            }
            let mut peer: SockAddrStorage = core::mem::zeroed();
            #[cfg(unix)]
            let (n, flags) = {
                let mut iov = libc::iovec {
                    iov_base: base as *mut c_void,
                    iov_len: len,
                };
                let mut h: libc::msghdr = core::mem::zeroed();
                h.msg_name = &mut peer as *mut _ as *mut c_void;
                h.msg_namelen = core::mem::size_of::<SockAddrStorage>() as SockLen;
                h.msg_iov = &mut iov;
                h.msg_iovlen = 1;
                let n = loop {
                    let n = libc::recvmsg((*u).io.fd, &mut h, 0);
                    if !(n == -1 && sock_errno() == libc::EINTR) {
                        break n;
                    }
                };
                let flags = if h.msg_flags & libc::MSG_TRUNC != 0 {
                    UV_UDP_PARTIAL
                } else {
                    0
                };
                (n, flags)
            };
            #[cfg(windows)]
            let (n, flags) = {
                use windows_sys::Win32::Networking::WinSock::{
                    WSAEMSGSIZE, WSAGetLastError, recvfrom,
                };
                let mut peer_len = core::mem::size_of::<SockAddrStorage>() as SockLen;
                let r = recvfrom(
                    (*u).io.fd,
                    base,
                    len.min(i32::MAX as usize) as c_int,
                    0,
                    &mut peer as *mut _ as *mut SockAddr,
                    &mut peer_len,
                );
                if r < 0 && WSAGetLastError() == WSAEMSGSIZE {
                    (len as isize, UV_UDP_PARTIAL)
                } else {
                    (r as isize, 0)
                }
            };
            if n == -1 {
                let e = sock_errno();
                if e == libc::EAGAIN || e == libc::EWOULDBLOCK {
                    recv_cb(u, 0, core::ptr::null(), 0);
                } else {
                    recv_cb(u, -(e as isize), core::ptr::null(), 0);
                }
            } else {
                recv_cb(u, n, &peer as *const _ as *const SockAddr, flags);
            }
            count -= 1;
            // the callback may pause or close the handle
            if !(n != -1 && count > 0 && is_valid_sock((*u).io.fd) && (*u).recv_cb.is_some()) {
                return;
            }
        }
    }
}

/// # Safety
/// Called by the loop, with its lock held, for a `Udp`'s watcher.
unsafe fn udp_io(w: *mut IoWatcher, events: u32) {
    unsafe {
        let u = udp_of(w);
        if events & (super::ev::POLLIN | super::ev::POLLERR) != 0 && (*u).recv_cb.is_some() {
            recvmsg(u);
        }
        if events & super::ev::POLLOUT != 0 {
            sendmsg(u);
            run_completed(u);
        }
    }
}

/// `uv_udp_recv_start`
///
/// # Safety
/// `u` is a live `Udp` at a stable address until closed, whose `alloc_cb` returns writable buffers
/// of the length it reports; the caller holds the event-loop lock.
pub unsafe fn recv_start(u: *mut Udp, alloc_cb: AllocCb, recv_cb: RecvCb) -> c_int {
    unsafe {
        let l = lp();
        if l.io_active(&(*u).io, super::ev::POLLIN) {
            return super::stream::UV_EALREADY;
        }
        let e = maybe_deferred_bind(u, AF_INET, false);
        if e != 0 {
            return e;
        }
        (*u).alloc_cb = Some(alloc_cb);
        (*u).recv_cb = Some(recv_cb);
        l.io_start(&mut (*u).io, super::ev::POLLIN);
        l.handle_start(u as *mut Handle);
        0
    }
}

/// `uv_udp_recv_stop`
///
/// # Safety
/// `u` is a live `Udp`; the caller holds the event-loop lock.
pub unsafe fn recv_stop(u: *mut Udp) {
    unsafe {
        let l = lp();
        l.io_stop(&mut (*u).io, super::ev::POLLIN);
        if !l.io_active(&(*u).io, super::ev::POLLOUT) {
            l.handle_stop(u as *mut Handle);
        }
        (*u).alloc_cb = None;
        (*u).recv_cb = None;
    }
}

/// The kind-specific part of `uv_close` (`uv__udp_close`).
///
/// # Safety
/// `u` is a live `Udp` of the loop `l`, whose lock the caller holds.
pub unsafe fn close(l: &mut Loop, u: *mut Udp) {
    unsafe {
        l.io_close(&mut (*u).io);
        l.handle_stop(u as *mut Handle);
        if is_valid_sock((*u).io.fd) {
            close_sock((*u).io.fd);
            (*u).io.fd = INVALID_SOCK;
        }
        l.has_no_socket(u as *mut Handle);
    }
}

/// `uv__udp_finish_close`: queued sends complete with `ECANCELED`.
///
/// # Safety
/// `u` is a closing `Udp` whose requests are live; the caller holds the event-loop lock.
pub unsafe fn finish_close(u: *mut Udp) {
    unsafe {
        while let Some(r) = (*u).write_queue.pop_front() {
            (*r).status = super::stream::UV_ECANCELED as isize;
            (*u).write_completed.push_back(r);
        }
        run_completed(u);
        (*u).recv_cb = None;
        (*u).alloc_cb = None;
    }
}

/// # Safety
/// `u` is a live `Udp`.
unsafe fn sockpeername(u: *mut Udp, peer: bool) -> Result<SockAddrStorage, c_int> {
    unsafe {
        if (*u).handle.is_closing() || !is_valid_sock((*u).io.fd) {
            return Err(super::stream::UV_EBADF);
        }
        let mut ss: SockAddrStorage = core::mem::zeroed();
        let mut len = core::mem::size_of::<SockAddrStorage>() as SockLen;
        let p = &mut ss as *mut _ as *mut SockAddr;
        if sockname_raw((*u).io.fd, peer, p, &mut len) != 0 {
            return Err(uv_sock_errno());
        }
        Ok(ss)
    }
}

/// # Safety
/// `u` is a live `Udp`.
pub unsafe fn getsockname(u: *mut Udp) -> Result<SockAddrStorage, c_int> {
    unsafe { sockpeername(u, false) }
}

/// # Safety
/// `u` is a live `Udp`.
pub unsafe fn getpeername(u: *mut Udp) -> Result<SockAddrStorage, c_int> {
    unsafe { sockpeername(u, true) }
}

/// # Safety
/// `fd` is an open socket descriptor.
unsafe fn setsockopt_int(fd: RawSock, level: c_int, name: c_int, v: c_int) -> c_int {
    unsafe { setsockopt_raw(fd, level, name, &v as *const c_int as *const c_void, 4) }
}

/// `uv__setsockopt_maybe_char`: an IPv4 or IPv6 option by the socket's family, 0..=255.
///
/// # Safety
/// `u` is a live `Udp`.
unsafe fn setsockopt_v46(u: *mut Udp, opt4: c_int, opt6: c_int, val: c_int) -> c_int {
    unsafe {
        if !(0..=255).contains(&val) {
            return UV_EINVAL;
        }
        if (*u).flags & IPV6 != 0 {
            setsockopt_int((*u).io.fd, IPPROTO_IPV6, opt6, val)
        } else {
            setsockopt_int((*u).io.fd, IPPROTO_IP, opt4, val)
        }
    }
}

/// # Safety
/// `u` is a live `Udp`.
pub unsafe fn set_broadcast(u: *mut Udp, on: bool) -> c_int {
    unsafe { setsockopt_int((*u).io.fd, SOL_SOCKET, SO_BROADCAST, on as c_int) }
}

/// # Safety
/// `u` is a live `Udp`.
pub unsafe fn set_ttl(u: *mut Udp, ttl: c_int) -> c_int {
    unsafe {
        if !(1..=255).contains(&ttl) {
            return UV_EINVAL;
        }
        setsockopt_v46(u, IP_TTL, IPV6_UNICAST_HOPS, ttl)
    }
}

/// # Safety
/// `u` is a live `Udp`.
pub unsafe fn set_multicast_ttl(u: *mut Udp, ttl: c_int) -> c_int {
    // (`VALIDATE_MULTICAST_TTL` of libuv's win/udp.c takes -1 too, which is the system's own)
    #[cfg(windows)]
    if ttl == -1 {
        // SAFETY: the caller's.
        return unsafe {
            match (*u).flags & IPV6 {
                0 => setsockopt_int((*u).io.fd, IPPROTO_IP, IP_MULTICAST_TTL, ttl),
                _ => setsockopt_int((*u).io.fd, IPPROTO_IPV6, IPV6_MULTICAST_HOPS, ttl),
            }
        };
    }
    unsafe { setsockopt_v46(u, IP_MULTICAST_TTL, IPV6_MULTICAST_HOPS, ttl) }
}

/// # Safety
/// `u` is a live `Udp`.
pub unsafe fn set_multicast_loop(u: *mut Udp, on: c_int) -> c_int {
    unsafe { setsockopt_v46(u, IP_MULTICAST_LOOP, IPV6_MULTICAST_LOOP, on) }
}

/// `uv_ip6_addr`'s scope id of `interface` (`fe80::1%eth0`), 0 without a zone.
fn ip6_scope_id(interface: &[u8]) -> u32 {
    match interface.iter().position(|&c| c == b'%') {
        Some(p) => {
            let zone = std::ffi::CString::new(&interface[p + 1..]).unwrap_or_default();
            #[cfg(unix)]
            // SAFETY: `zone` is NUL-terminated.
            unsafe {
                libc::if_nametoindex(zone.as_ptr())
            }
            #[cfg(windows)]
            // SAFETY: `zone` is NUL-terminated ASCII interface name.
            unsafe {
                windows_sys::Win32::NetworkManagement::IpHelper::if_nametoindex(
                    zone.as_ptr() as *const u8
                )
            }
        }
        None => 0,
    }
}

/// `uv_udp_set_multicast_interface`
///
/// # Safety
/// `u` is a live `Udp`.
pub unsafe fn set_multicast_interface(u: *mut Udp, interface: &[u8]) -> c_int {
    unsafe {
        if let Ok(a4) = super::inet::uv_inet_pton4(interface) {
            setsockopt_raw(
                (*u).io.fd,
                IPPROTO_IP,
                IP_MULTICAST_IF,
                a4.as_ptr() as *const c_void,
                4,
            )
        } else if super::inet::uv_inet_pton6(interface).is_ok() {
            let scope = ip6_scope_id(interface);
            setsockopt_raw(
                (*u).io.fd,
                IPPROTO_IPV6,
                IPV6_MULTICAST_IF,
                &scope as *const u32 as *const c_void,
                4,
            )
        } else {
            UV_EINVAL
        }
    }
}

/// `uv_udp_set_membership` (0 leave, 1 join)
///
/// # Safety
/// `u` is a live `Udp`.
pub unsafe fn set_membership(
    u: *mut Udp,
    multicast: &[u8],
    interface: Option<&[u8]>,
    membership: u8,
) -> c_int {
    unsafe {
        // (a socket of one kind takes no group of the other there; elsewhere the system says what it takes)
        let is_v6 = (*u).flags & IPV6 != 0;
        let is_bound = is_valid_sock((*u).io.fd);
        if let Ok(m4) = super::inet::uv_inet_pton4(multicast) {
            if cfg!(windows) && is_v6 {
                return UV_EINVAL;
            }
            let e = maybe_deferred_bind(u, AF_INET, true);
            if e != 0 {
                return e;
            }
            let mut mreq: IpMreq = core::mem::zeroed();
            let iface_u32 = match interface {
                Some(i) => match super::inet::uv_inet_pton4(i) {
                    Ok(a) => u32::from_ne_bytes(a),
                    Err(e) => return e,
                },
                None => 0,
            };
            #[cfg(unix)]
            {
                mreq.imr_interface.s_addr = iface_u32;
                mreq.imr_multiaddr.s_addr = u32::from_ne_bytes(m4);
            }
            #[cfg(windows)]
            {
                mreq.imr_interface.S_un.S_addr = iface_u32;
                mreq.imr_multiaddr.S_un.S_addr = u32::from_ne_bytes(m4);
            }
            let opt = match membership {
                1 => IP_ADD_MEMBERSHIP,
                0 => IP_DROP_MEMBERSHIP,
                _ => return UV_EINVAL,
            };
            setsockopt_raw(
                (*u).io.fd,
                IPPROTO_IP,
                opt,
                &mreq as *const _ as *const c_void,
                core::mem::size_of::<IpMreq>(),
            )
        } else if let Ok(m6) = super::inet::uv_inet_pton6(multicast) {
            if cfg!(windows) && is_bound && !is_v6 {
                return UV_EINVAL;
            }
            let e = maybe_deferred_bind(u, AF_INET6, true);
            if e != 0 {
                return e;
            }
            let mut mreq: Ipv6Mreq = core::mem::zeroed();
            if let Some(i) = interface {
                if super::inet::uv_inet_pton6(i).is_err() {
                    return UV_EINVAL;
                }
                mreq.ipv6mr_interface = ip6_scope_id(i);
            }
            #[cfg(unix)]
            {
                mreq.ipv6mr_multiaddr.s6_addr = m6;
            }
            #[cfg(windows)]
            {
                mreq.ipv6mr_multiaddr.u.Byte = m6;
            }
            #[cfg(target_os = "linux")]
            let (join, leave) = (libc::IPV6_ADD_MEMBERSHIP, libc::IPV6_DROP_MEMBERSHIP);
            #[cfg(target_os = "macos")]
            let (join, leave) = (libc::IPV6_JOIN_GROUP, libc::IPV6_LEAVE_GROUP);
            #[cfg(windows)]
            let (join, leave) = (
                super::net_os::IPV6_ADD_MEMBERSHIP,
                super::net_os::IPV6_DROP_MEMBERSHIP,
            );
            let opt = match membership {
                1 => join,
                0 => leave,
                _ => return UV_EINVAL,
            };
            setsockopt_raw(
                (*u).io.fd,
                IPPROTO_IPV6,
                opt,
                &mreq as *const _ as *const c_void,
                core::mem::size_of::<Ipv6Mreq>(),
            )
        } else {
            UV_EINVAL
        }
    }
}
