//! UDP handles: a Rust port of libuv's `src/unix/udp.c` (libuv 1.48.0, MIT license, see
//! `LICENSE-libuv`), restricted to what Lean's bindings use: lazily created sockets (deferred bind
//! to the wildcard address), bind with address reuse, connect, `recvmsg`-based receive with an
//! allocation callback, queued sends batched with `sendmmsg` (sent one by one on Darwin), socket
//! options and close (pending sends complete with `ECANCELED`).

use super::ev::{Handle, IoWatcher, Kind, Loop};
use super::{UV_EINVAL, uv_errno};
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
pub type RecvCb = unsafe fn(*mut Udp, isize, *const libc::sockaddr, u32);
pub type SendCb = unsafe fn(*mut UdpSend, c_int);

pub struct UdpSend {
    pub cb: SendCb,
    pub data: *mut c_void,
    addr: libc::sockaddr_storage,
    addrlen: libc::socklen_t,
    bufs: Vec<libc::iovec>,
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

fn addr_len(family: c_int) -> Option<libc::socklen_t> {
    match family {
        libc::AF_INET => Some(core::mem::size_of::<libc::sockaddr_in>() as libc::socklen_t),
        libc::AF_INET6 => Some(core::mem::size_of::<libc::sockaddr_in6>() as libc::socklen_t),
        _ => None,
    }
}

/// `uv__udp_bind`; `reuse` is `UV_UDP_REUSEADDR` (`SO_REUSEADDR` on Linux).
///
/// # Safety
/// `u` is a live `Udp` and `addr` a socket address of `len` bytes.
pub unsafe fn bind(
    u: *mut Udp,
    addr: *const libc::sockaddr,
    len: libc::socklen_t,
    reuse: bool,
) -> c_int {
    unsafe {
        let family = (*addr).sa_family as c_int;
        if addr_len(family).is_none() {
            return UV_EINVAL;
        }
        let mut fd = (*u).io.fd;
        if fd == -1 {
            fd = match super::stream::new_socket_fd(family, libc::SOCK_DGRAM) {
                Ok(fd) => fd,
                Err(e) => return e,
            };
            (*u).io.fd = fd;
        }
        if reuse {
            let yes: c_int = 1;
            if libc::setsockopt(
                fd,
                libc::SOL_SOCKET,
                libc::SO_REUSEADDR,
                &yes as *const c_int as *const c_void,
                4,
            ) != 0
            {
                return uv_errno();
            }
        }
        if libc::bind(fd, addr, len) != 0 {
            let e = crate::io::errno();
            return if e == libc::EAFNOSUPPORT {
                UV_EINVAL
            } else {
                -e
            };
        }
        if family == libc::AF_INET6 {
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
        if (*u).io.fd != -1 {
            return 0;
        }
        let mut ss: libc::sockaddr_storage = core::mem::zeroed();
        ss.ss_family = family as libc::sa_family_t;
        let len = match addr_len(family) {
            Some(l) => l,
            None => std::process::abort(),
        };
        bind(u, &ss as *const _ as *const libc::sockaddr, len, reuse)
    }
}

/// `uv_udp_connect` (with an address)
///
/// # Safety
/// `u` is a live `Udp` and `addr` a socket address of its family's size.
pub unsafe fn connect(u: *mut Udp, addr: *const libc::sockaddr) -> c_int {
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
            *crate::os::errno_location() = 0;
            let r = libc::connect((*u).io.fd, addr, len);
            if !(r == -1 && crate::io::errno() == libc::EINTR) {
                break r;
            }
        };
        if r != 0 {
            return uv_errno();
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
    addr: Option<*const libc::sockaddr>,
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
        l.req_register();
        if let Some(a) = addr {
            core::ptr::copy_nonoverlapping(
                a as *const u8,
                &mut (*req).addr as *mut _ as *mut u8,
                addrlen as usize,
            );
        } else {
            (*req).addr.ss_family = libc::AF_UNSPEC as libc::sa_family_t;
        }
        (*req).addrlen = addrlen;
        (*req).bufs = bufs
            .iter()
            .map(|&(p, n)| libc::iovec {
                iov_base: p as *mut c_void,
                iov_len: n,
            })
            .collect();
        (*u).send_queue_count += 1;
        (*u).write_queue.push_back(req);
        l.handle_start(u as *mut Handle);
        if empty_queue && (*u).flags & PROCESSING == 0 {
            sendmsg(u);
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
        while !(*u).write_queue.is_empty() {
            let batch: Vec<*mut UdpSend> = (*u).write_queue.iter().take(20).copied().collect();
            // one header per send: `mmsghdr`s for `sendmmsg` on Linux, plain `msghdr`s sent one
            // by one on Darwin (libuv's `uv__udp_sendmsg` without `sendmmsg`)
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
                    if (*r).addr.ss_family as c_int != libc::AF_UNSPEC {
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
                let n = libc::sendmmsg((*u).io.fd, hdrs.as_mut_ptr(), hdrs.len() as u32, 0);
                if !(n == -1 && crate::io::errno() == libc::EINTR) {
                    break n;
                }
            };
            // the sends that went out before the first failure, as `sendmmsg` counts them (-1
            // with `errno` when the first fails)
            #[cfg(target_os = "macos")]
            let n = {
                let mut sent: c_int = 0;
                for h in hdrs.iter_mut() {
                    let r = loop {
                        let r = libc::sendmsg((*u).io.fd, h, 0);
                        if !(r == -1 && crate::io::errno() == libc::EINTR) {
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
            if n < 1 {
                let e = crate::io::errno();
                if e == libc::EAGAIN || e == libc::EWOULDBLOCK || e == libc::ENOBUFS {
                    return;
                }
                for _ in 0..batch.len() {
                    let r = (*u).write_queue.pop_front().unwrap();
                    (*r).status = -(e as isize);
                    (*u).write_completed.push_back(r);
                }
                lp().io_feed(&mut (*u).io);
                return;
            }
            for _ in 0..n {
                let r = (*u).write_queue.pop_front().unwrap();
                (*r).status = (*r).bufs.first().map(|b| b.iov_len).unwrap_or(0) as isize;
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
            lp().req_unregister();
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
            let mut peer: libc::sockaddr_storage = core::mem::zeroed();
            let mut iov = libc::iovec {
                iov_base: base as *mut c_void,
                iov_len: len,
            };
            let mut h: libc::msghdr = core::mem::zeroed();
            h.msg_name = &mut peer as *mut _ as *mut c_void;
            h.msg_namelen = core::mem::size_of::<libc::sockaddr_storage>() as libc::socklen_t;
            h.msg_iov = &mut iov;
            h.msg_iovlen = 1;
            let n = loop {
                let n = libc::recvmsg((*u).io.fd, &mut h, 0);
                if !(n == -1 && crate::io::errno() == libc::EINTR) {
                    break n;
                }
            };
            if n == -1 {
                let e = crate::io::errno();
                if e == libc::EAGAIN || e == libc::EWOULDBLOCK {
                    recv_cb(u, 0, core::ptr::null(), 0);
                } else {
                    recv_cb(u, -(e as isize), core::ptr::null(), 0);
                }
            } else {
                let flags = if h.msg_flags & libc::MSG_TRUNC != 0 {
                    UV_UDP_PARTIAL
                } else {
                    0
                };
                recv_cb(u, n, &peer as *const _ as *const libc::sockaddr, flags);
            }
            count -= 1;
            // the callback may pause or close the handle
            if !(n != -1 && count > 0 && (*u).io.fd != -1 && (*u).recv_cb.is_some()) {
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
        let e = maybe_deferred_bind(u, libc::AF_INET, false);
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
        if (*u).io.fd != -1 {
            libc::close((*u).io.fd);
            (*u).io.fd = -1;
        }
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
unsafe fn sockpeername(u: *mut Udp, peer: bool) -> Result<libc::sockaddr_storage, c_int> {
    unsafe {
        if (*u).handle.is_closing() || (*u).io.fd == -1 {
            return Err(super::stream::UV_EBADF);
        }
        let mut ss: libc::sockaddr_storage = core::mem::zeroed();
        let mut len = core::mem::size_of::<libc::sockaddr_storage>() as libc::socklen_t;
        let p = &mut ss as *mut _ as *mut libc::sockaddr;
        let r = if peer {
            libc::getpeername((*u).io.fd, p, &mut len)
        } else {
            libc::getsockname((*u).io.fd, p, &mut len)
        };
        if r != 0 {
            return Err(uv_errno());
        }
        Ok(ss)
    }
}

/// # Safety
/// `u` is a live `Udp`.
pub unsafe fn getsockname(u: *mut Udp) -> Result<libc::sockaddr_storage, c_int> {
    unsafe { sockpeername(u, false) }
}

/// # Safety
/// `u` is a live `Udp`.
pub unsafe fn getpeername(u: *mut Udp) -> Result<libc::sockaddr_storage, c_int> {
    unsafe { sockpeername(u, true) }
}

/// # Safety
/// `fd` is an open socket descriptor.
unsafe fn setsockopt_int(fd: c_int, level: c_int, name: c_int, v: c_int) -> c_int {
    unsafe {
        if libc::setsockopt(fd, level, name, &v as *const c_int as *const c_void, 4) != 0 {
            return uv_errno();
        }
        0
    }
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
            setsockopt_int((*u).io.fd, libc::IPPROTO_IPV6, opt6, val)
        } else {
            setsockopt_int((*u).io.fd, libc::IPPROTO_IP, opt4, val)
        }
    }
}

/// # Safety
/// `u` is a live `Udp`.
pub unsafe fn set_broadcast(u: *mut Udp, on: bool) -> c_int {
    unsafe {
        setsockopt_int(
            (*u).io.fd,
            libc::SOL_SOCKET,
            libc::SO_BROADCAST,
            on as c_int,
        )
    }
}

/// # Safety
/// `u` is a live `Udp`.
pub unsafe fn set_ttl(u: *mut Udp, ttl: c_int) -> c_int {
    unsafe {
        if !(1..=255).contains(&ttl) {
            return UV_EINVAL;
        }
        setsockopt_v46(u, libc::IP_TTL, libc::IPV6_UNICAST_HOPS, ttl)
    }
}

/// # Safety
/// `u` is a live `Udp`.
pub unsafe fn set_multicast_ttl(u: *mut Udp, ttl: c_int) -> c_int {
    unsafe { setsockopt_v46(u, libc::IP_MULTICAST_TTL, libc::IPV6_MULTICAST_HOPS, ttl) }
}

/// # Safety
/// `u` is a live `Udp`.
pub unsafe fn set_multicast_loop(u: *mut Udp, on: c_int) -> c_int {
    unsafe { setsockopt_v46(u, libc::IP_MULTICAST_LOOP, libc::IPV6_MULTICAST_LOOP, on) }
}

/// `uv_ip6_addr`'s scope id of `interface` (`fe80::1%eth0`), 0 without a zone.
fn ip6_scope_id(interface: &[u8]) -> u32 {
    match interface.iter().position(|&c| c == b'%') {
        Some(p) => {
            let zone = std::ffi::CString::new(&interface[p + 1..]).unwrap_or_default();
            // SAFETY: `zone` is NUL-terminated.
            unsafe { libc::if_nametoindex(zone.as_ptr()) }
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
            if libc::setsockopt(
                (*u).io.fd,
                libc::IPPROTO_IP,
                libc::IP_MULTICAST_IF,
                a4.as_ptr() as *const c_void,
                4,
            ) == -1
            {
                return uv_errno();
            }
            0
        } else if super::inet::uv_inet_pton6(interface).is_ok() {
            let scope = ip6_scope_id(interface);
            if libc::setsockopt(
                (*u).io.fd,
                libc::IPPROTO_IPV6,
                libc::IPV6_MULTICAST_IF,
                &scope as *const u32 as *const c_void,
                4,
            ) == -1
            {
                return uv_errno();
            }
            0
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
        if let Ok(m4) = super::inet::uv_inet_pton4(multicast) {
            let e = maybe_deferred_bind(u, libc::AF_INET, true);
            if e != 0 {
                return e;
            }
            let mut mreq: libc::ip_mreq = core::mem::zeroed();
            match interface {
                Some(i) => match super::inet::uv_inet_pton4(i) {
                    Ok(a) => mreq.imr_interface.s_addr = u32::from_ne_bytes(a),
                    Err(e) => return e,
                },
                None => mreq.imr_interface.s_addr = 0,
            }
            mreq.imr_multiaddr.s_addr = u32::from_ne_bytes(m4);
            let opt = match membership {
                1 => libc::IP_ADD_MEMBERSHIP,
                0 => libc::IP_DROP_MEMBERSHIP,
                _ => return UV_EINVAL,
            };
            if libc::setsockopt(
                (*u).io.fd,
                libc::IPPROTO_IP,
                opt,
                &mreq as *const _ as *const c_void,
                core::mem::size_of::<libc::ip_mreq>() as u32,
            ) != 0
            {
                return uv_errno();
            }
            0
        } else if let Ok(m6) = super::inet::uv_inet_pton6(multicast) {
            let e = maybe_deferred_bind(u, libc::AF_INET6, true);
            if e != 0 {
                return e;
            }
            let mut mreq: libc::ipv6_mreq = core::mem::zeroed();
            if let Some(i) = interface {
                if super::inet::uv_inet_pton6(i).is_err() {
                    return UV_EINVAL;
                }
                mreq.ipv6mr_interface = ip6_scope_id(i);
            }
            mreq.ipv6mr_multiaddr.s6_addr = m6;
            // libuv's `uv__udp_set_membership6`: Darwin names them `IPV6_JOIN_GROUP` and
            // `IPV6_LEAVE_GROUP`
            #[cfg(target_os = "linux")]
            let (join, leave) = (libc::IPV6_ADD_MEMBERSHIP, libc::IPV6_DROP_MEMBERSHIP);
            #[cfg(target_os = "macos")]
            let (join, leave) = (libc::IPV6_JOIN_GROUP, libc::IPV6_LEAVE_GROUP);
            let opt = match membership {
                1 => join,
                0 => leave,
                _ => return UV_EINVAL,
            };
            if libc::setsockopt(
                (*u).io.fd,
                libc::IPPROTO_IPV6,
                opt,
                &mreq as *const _ as *const c_void,
                core::mem::size_of::<libc::ipv6_mreq>() as u32,
            ) != 0
            {
                return uv_errno();
            }
            0
        } else {
            UV_EINVAL
        }
    }
}
