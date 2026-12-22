//! `Std.Internal.UV.UDP`: UDP sockets whose operations resolve promises. Ported from
//! `src/runtime/uv/udp.cpp` (Lean 4, Apache 2.0).

use super::event_loop::Guard;
use super::net_addr::{ip_addr_to_bytes, sockaddr_to_socket_address, socket_address_to_sockaddr};
use super::tcp::{fit_read_buffer, recv_size_error};
use super::udp_ev::{self, UV_EMSGSIZE, UV_UDP_PARTIAL, Udp, UdpSend};
use super::{
    io_result_mk_uv_error, mk_except_err, mk_except_ok, mk_mt_promise, mk_option_some,
    promise_resolve, resolve_with_code,
};
use crate::abi;
use crate::frame::{AsObj, Borrowed, Owned};
use crate::lean::*;
use core::ffi::{c_int, c_void};
use core::ptr::null_mut;
use slean_base::sync::OnceLock;

#[repr(C)]
struct UdpObj {
    uv: Udp,
    promise_read: *mut lean_object,
    byte_array: *mut lean_object,
}

static CLASS: OnceLock<usize> = OnceLock::new();

/// # Safety
/// Called by the runtime once, as the external object holding the `UdpObj` `p` dies.
unsafe extern "C-unwind" fn finalize(p: *mut c_void) {
    unsafe {
        let s = p as *mut UdpObj;
        let g = Guard::new();
        (*s).uv.handle.data = s as *mut c_void;
        g.lp()
            .close(s as *mut super::ev::Handle, Some(free_on_close), |lp| {
                udp_ev::close(lp, s as *mut Udp)
            });
    }
}

/// # Safety
/// `h` is a closed UDP handle whose `data` is its boxed `UdpObj` (set by `finalize`), freed here
/// once.
unsafe fn free_on_close(h: *mut super::ev::Handle) {
    unsafe { drop(Box::from_raw((*h).data as *mut UdpObj)) }
}

/// # Safety
/// `p` is a live `UdpObj` and `f` a live closure (borrowed).
unsafe extern "C-unwind" fn foreach(p: *mut c_void, f: b_lean_obj_arg) {
    unsafe {
        let s = p as *mut UdpObj;
        for o in [(*s).promise_read, (*s).byte_array] {
            if !o.is_null() {
                lean_inc(f);
                lean_inc(o);
                lean_dec(lean_apply_1(f, o));
            }
        }
    }
}

fn class() -> *mut lean_external_class {
    *CLASS.get_or_init(|| lean_register_external_class(Some(finalize), Some(foreach)) as usize)
        as *mut lean_external_class
}

/// # Safety
/// `o` is a live UDP socket object (an external object of this module's class).
#[inline]
unsafe fn obj_of(o: b_lean_obj_arg) -> *mut UdpObj {
    unsafe { lean_get_external_data(o) as *mut UdpObj }
}

/// `Std.Internal.UV.UDP.Socket.new : IO Socket`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
unsafe fn udp_new_raw() -> lean_obj_res {
    unsafe {
        let s = Box::into_raw(Box::new(UdpObj {
            uv: Udp::new(),
            promise_read: null_mut(),
            byte_array: null_mut(),
        }));
        let obj = lean_alloc_external(class(), s as *mut c_void);
        lean_mark_mt(obj);
        (*s).uv.handle.data = obj as *mut c_void;
        lean_io_result_mk_ok(obj)
    }
}

/// # Safety
/// The runtime's allocator is set up.
unsafe fn unit_result(r: c_int) -> lean_obj_res {
    unsafe {
        if r < 0 {
            return io_result_mk_uv_error(r);
        }
        lean_io_result_mk_ok(lean_box(0))
    }
}

struct SendData {
    promise: *mut lean_object,
    data: *mut lean_object,
    socket: *mut lean_object,
}

/// # Safety
/// Called once by the loop, with its lock held, for a boxed send request whose `data` is its boxed
/// `SendData`.
unsafe fn on_send(req: *mut UdpSend, status: c_int) {
    unsafe {
        let req = Box::from_raw(req);
        let d = Box::from_raw(req.data as *mut SendData);
        resolve_with_code(status, d.promise);
        lean_dec(d.promise);
        lean_dec(d.socket);
        lean_dec(d.data);
    }
}

/// # Safety
/// Called by the loop, with its lock held, for a receiving socket whose `data` is its live Lean
/// object with a pending buffer.
unsafe fn recv_alloc(u: *mut Udp, _suggested: usize) -> (*mut u8, usize) {
    unsafe {
        let s = obj_of((*u).handle.data as *mut lean_object);
        (
            lean_sarray_cptr((*s).byte_array),
            lean_sarray_capacity((*s).byte_array),
        )
    }
}

/// # Safety
/// Called by the loop, with its lock held, for a receiving socket whose `data` is its live Lean
/// object with a pending buffer and promise; `addr` is null or the sender's socket address.
unsafe fn recv_cb(u: *mut Udp, nread: isize, addr: *const super::net_os::SockAddr, flags: u32) {
    // SAFETY: invoked by the event loop with its lock held and a live UDP handle.
    unsafe {
        if nread == 0 && addr.is_null() {
            return;
        }
        udp_ev::recv_stop(u);
        let obj = (*u).handle.data as *mut lean_object;
        let s = obj_of(obj);
        let promise = (*s).promise_read;
        let arr = (*s).byte_array;
        (*s).promise_read = null_mut();
        (*s).byte_array = null_mut();
        if nread >= 0 && flags & UV_UDP_PARTIAL != 0 {
            lean_dec(arr);
            promise_resolve(
                mk_except_err(crate::io::lean_decode_uv_error(UV_EMSGSIZE, null_mut())),
                promise,
            );
        } else if nread >= 0 {
            let arr = fit_read_buffer(arr, nread as usize);
            let addr_obj = if addr.is_null() {
                lean_box(0)
            } else {
                match sockaddr_to_socket_address(addr) {
                    Some(a) => mk_option_some(a),
                    None => lean_box(0),
                }
            };
            // (Lean builds this pair with constructor tag 1)
            let prod = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(prod, 0, arr);
            lean_ctor_set(prod, 1, addr_obj);
            promise_resolve(mk_except_ok(prod), promise);
        } else {
            lean_dec(arr);
            promise_resolve(
                mk_except_err(crate::io::lean_decode_uv_error(nread as c_int, null_mut())),
                promise,
            );
        }
        lean_dec(promise);
        // the event loop does not own the object anymore
        lean_dec(obj);
    }
}

/// # Safety
/// None (it returns no buffer).
unsafe fn readable_alloc(_u: *mut Udp, _suggested: usize) -> (*mut u8, usize) {
    (null_mut(), 0)
}

/// # Safety
/// Called by the loop, with its lock held, for a socket waiting to be readable, whose `data` is its
/// live Lean object with a pending promise.
unsafe fn readable_cb(
    u: *mut Udp,
    nread: isize,
    addr: *const super::net_os::SockAddr,
    _flags: u32,
) {
    // SAFETY: `readable_cb` is invoked by the event loop with its lock held and a valid UDP handle.
    unsafe {
        if nread == 0 && addr.is_null() {
            return;
        }
        udp_ev::recv_stop(u);
        let obj = (*u).handle.data as *mut lean_object;
        let s = obj_of(obj);
        let promise = (*s).promise_read;
        (*s).promise_read = null_mut();
        if nread < 0 && nread != super::stream::UV_ENOBUFS {
            promise_resolve(
                mk_except_err(crate::io::lean_decode_uv_error(nread as c_int, null_mut())),
                promise,
            );
        } else {
            promise_resolve(mk_except_ok(lean_box(0)), promise);
        }
        lean_dec(promise);
        lean_dec(obj);
    }
}

/// # Safety
/// The runtime's allocator is set up.
unsafe fn addr_result(r: Result<super::net_os::SockAddrStorage, c_int>) -> lean_obj_res {
    unsafe {
        match r {
            Ok(ss) => {
                match sockaddr_to_socket_address(&ss as *const _ as *const super::net_os::SockAddr)
                {
                    Some(a) => lean_io_result_mk_ok(a),
                    None => io_result_mk_uv_error(-libc::EAFNOSUPPORT),
                }
            }
            Err(e) => io_result_mk_uv_error(e),
        }
    }
}

/// The text form of an `IPAddr`, as `lean_ip_addr_ntop`.
///
/// # Safety
/// `ip` is a live `IPAddr` (borrowed).
unsafe fn ip_text(ip: b_lean_obj_arg) -> Vec<u8> {
    unsafe {
        let (family, bytes) = ip_addr_to_bytes(crate::frame::FromC::from_c(ip));
        super::inet::uv_inet_ntop(family, &bytes, 46)
            .unwrap_or_default()
            .into_bytes()
    }
}

/// `Std.Internal.UV.UDP.Socket.setMembership (socket : @& Socket) (multicastAddr : @& IPAddr) (interfaceAddr : @& Option IPAddr) (membership : UInt8) : IO Unit`
///
/// # Safety
/// `socket` is a live UDP socket object, `multicast` a live `IPAddr` and `interface` a live
/// `Option IPAddr` (all borrowed).
unsafe fn udp_set_membership_raw(
    socket: b_lean_obj_arg,
    multicast: b_lean_obj_arg,
    interface: b_lean_obj_arg,
    membership: u8,
) -> lean_obj_res {
    // SAFETY: the function's contract.
    unsafe {
        let m = ip_text(multicast);
        let i = if lean_is_scalar(interface) {
            None
        } else {
            Some(ip_text(lean_ctor_get(interface, 0)))
        };
        let r = {
            let _g = Guard::new();
            udp_ev::set_membership(obj_of(socket) as *mut Udp, &m, i.as_deref(), membership)
        };
        unit_result(r)
    }
}

/// `Std.Internal.UV.UDP.Socket.setMulticastInterface (socket : @& Socket) (interfaceAddr : @& IPAddr) : IO Unit`
///
/// # Safety
/// `socket` is a live UDP socket object and `interface` a live `IPAddr` (both borrowed).
unsafe fn udp_set_multicast_interface_raw(
    socket: b_lean_obj_arg,
    interface: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let i = ip_text(interface);
        let r = {
            let _g = Guard::new();
            udp_ev::set_multicast_interface(obj_of(socket) as *mut Udp, &i)
        };
        unit_result(r)
    }
}

/// spec 003 FR19: a borrowed UDP socket object (an external object of this module's class): its
/// operations, each the audited body it had as a raw entry, over the checked object.
#[derive(Clone, Copy)]
struct SocketRef<'a>(Borrowed<'a>);

impl<'a> SocketRef<'a> {
    /// The socket `obj` names.
    fn of(obj: Borrowed<'a>) -> SocketRef<'a> {
        obj.external_data(class())
            .expect("a Std.Internal.UV.UDP.Socket");
        SocketRef(obj)
    }

    /// [`lean_uv_udp_bind`].
    ///
    /// `Std.Internal.UV.UDP.Socket.bind (socket : @& Socket) (addr : @& SocketAddress) : IO Unit`
    fn bind(self, addr: Borrowed<'_>) -> Owned {
        let socket = self.0.obj();
        let addr = addr.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw({
                let (ss, len) = socket_address_to_sockaddr(addr);
                let r = {
                    let _g = Guard::new();
                    udp_ev::bind(
                        obj_of(socket) as *mut Udp,
                        &ss as *const _ as *const super::net_os::SockAddr,
                        len,
                        true,
                    )
                };
                unit_result(r)
            })
        }
    }

    /// [`lean_uv_udp_connect`].
    ///
    /// `Std.Internal.UV.UDP.Socket.connect (socket : @& Socket) (addr : @& SocketAddress) : IO Unit`
    fn connect(self, addr: Borrowed<'_>) -> Owned {
        let socket = self.0.obj();
        let addr = addr.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw({
                let (ss, _) = socket_address_to_sockaddr(addr);
                let r = {
                    let _g = Guard::new();
                    udp_ev::connect(
                        obj_of(socket) as *mut Udp,
                        &ss as *const _ as *const super::net_os::SockAddr,
                    )
                };
                unit_result(r)
            })
        }
    }

    /// [`lean_uv_udp_send`].
    ///
    /// `Std.Internal.UV.UDP.Socket.send (socket : @& Socket) (data : Array ByteArray) (addr : @& Option SocketAddress) : IO (IO.Promise (Except IO.Error Unit))`
    fn send(self, data: Owned, opt_addr: Borrowed<'_>) -> Owned {
        let socket = self.0.obj();
        let data = data.into_raw();
        let opt_addr = opt_addr.obj();
        // SAFETY: a live socket of this module's class (`of`); the function's contract.
        unsafe {
            Owned::from_raw('raw: {
                let s = obj_of(socket);
                let n = lean_array_size(data);
                if n == 0 {
                    lean_dec(data);
                    let promise = mk_mt_promise();
                    resolve_with_code(0, promise);
                    break 'raw lean_io_result_mk_ok(promise);
                }
                if let Some(e) = super::tcp::send_bufs_error(data) {
                    lean_dec(data);
                    break 'raw e;
                }
                let bufs: Vec<(*const u8, usize)> = (0..n)
                    .map(|i| {
                        let b = lean_array_get_core(data, i);
                        (lean_sarray_cptr(b) as *const u8, lean_sarray_size(b))
                    })
                    .collect();
                let promise = mk_mt_promise();
                // the loop thread releases `data`, so its refcounts have to be atomic
                lean_mark_mt(data);
                let sd = Box::into_raw(Box::new(SendData {
                    promise,
                    data,
                    socket,
                }));
                let req = Box::into_raw(Box::new(UdpSend::new(on_send, sd as *mut c_void)));
                lean_inc(promise);
                lean_inc(socket);
                let addr = if lean_obj_tag(opt_addr) == 1 {
                    Some(socket_address_to_sockaddr(lean_ctor_get(opt_addr, 0)))
                } else {
                    None
                };
                let r = {
                    let _g = Guard::new();
                    udp_ev::send(
                        req,
                        s as *mut Udp,
                        bufs,
                        addr.as_ref()
                            .map(|(ss, _)| ss as *const _ as *const super::net_os::SockAddr),
                    )
                };
                if r < 0 {
                    lean_dec(promise);
                    lean_dec(promise);
                    lean_dec(socket);
                    lean_dec(data);
                    drop(Box::from_raw(sd));
                    drop(Box::from_raw(req));
                    break 'raw io_result_mk_uv_error(r);
                }
                lean_io_result_mk_ok(promise)
            })
        }
    }

    /// [`lean_uv_udp_recv`].
    ///
    /// `Std.Internal.UV.UDP.Socket.recv (socket : @& Socket) (size : UInt64) : IO (IO.Promise (Except IO.Error (ByteArray × Option SocketAddress)))`
    fn recv(self, size: u64) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw('raw: {
                let s = obj_of(socket);
                let (arr, promise, r);
                {
                    let _g = Guard::new();
                    if !(*s).promise_read.is_null() {
                        break 'raw io_result_mk_uv_error(super::stream::UV_EALREADY);
                    }
                    if let Some(e) = recv_size_error(size) {
                        break 'raw e;
                    }
                    arr = lean_alloc_sarray(1, 0, size as usize);
                    promise = mk_mt_promise();
                    (*s).byte_array = arr;
                    (*s).promise_read = promise;
                    lean_inc(promise);
                    lean_inc(socket);
                    r = udp_ev::recv_start(s as *mut Udp, recv_alloc, recv_cb);
                    if r < 0 {
                        (*s).byte_array = null_mut();
                        (*s).promise_read = null_mut();
                    }
                }
                if r < 0 {
                    lean_dec(arr);
                    lean_dec(promise);
                    lean_dec(promise);
                    lean_dec(socket);
                    break 'raw io_result_mk_uv_error(r);
                }
                lean_io_result_mk_ok(promise)
            })
        }
    }

    /// [`lean_uv_udp_wait_readable`].
    ///
    /// `Std.Internal.UV.UDP.Socket.waitReadable (socket : @& Socket) : IO (IO.Promise (Except IO.Error Unit))`
    fn wait_readable(self) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw('raw: {
                let s = obj_of(socket);
                let (promise, r);
                {
                    let _g = Guard::new();
                    if !(*s).promise_read.is_null() {
                        break 'raw io_result_mk_uv_error(super::stream::UV_EALREADY);
                    }
                    promise = mk_mt_promise();
                    (*s).promise_read = promise;
                    lean_inc(promise);
                    lean_inc(socket);
                    r = udp_ev::recv_start(s as *mut Udp, readable_alloc, readable_cb);
                    if r < 0 {
                        (*s).promise_read = null_mut();
                    }
                }
                if r < 0 {
                    lean_dec(promise);
                    lean_dec(promise);
                    lean_dec(socket);
                    break 'raw io_result_mk_uv_error(r);
                }
                lean_io_result_mk_ok(promise)
            })
        }
    }

    /// [`lean_uv_udp_cancel_recv`].
    ///
    /// `Std.Internal.UV.UDP.Socket.cancelRecv (socket : @& Socket) : IO Unit`
    fn cancel_recv(self) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw({
                let s = obj_of(socket);
                let (mut promise, mut arr) = (null_mut(), null_mut());
                {
                    let _g = Guard::new();
                    if !(*s).promise_read.is_null() {
                        udp_ev::recv_stop(s as *mut Udp);
                        promise = (*s).promise_read;
                        arr = (*s).byte_array;
                        (*s).promise_read = null_mut();
                        (*s).byte_array = null_mut();
                    }
                }
                if !promise.is_null() {
                    lean_dec(promise);
                    if !arr.is_null() {
                        lean_dec(arr);
                    }
                    lean_dec(socket);
                }
                lean_io_result_mk_ok(lean_box(0))
            })
        }
    }

    /// [`lean_uv_udp_getpeername`].
    ///
    /// `Std.Internal.UV.UDP.Socket.getPeerName (socket : @& Socket) : IO SocketAddress`
    fn getpeername(self) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw({
                let r = {
                    let _g = Guard::new();
                    udp_ev::getpeername(obj_of(socket) as *mut Udp)
                };
                addr_result(r)
            })
        }
    }

    /// [`lean_uv_udp_getsockname`].
    ///
    /// `Std.Internal.UV.UDP.Socket.getSockName (socket : @& Socket) : IO SocketAddress`
    fn getsockname(self) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw({
                let r = {
                    let _g = Guard::new();
                    udp_ev::getsockname(obj_of(socket) as *mut Udp)
                };
                addr_result(r)
            })
        }
    }

    /// [`lean_uv_udp_set_broadcast`].
    ///
    /// `Std.Internal.UV.UDP.Socket.setBroadcast (socket : @& Socket) (on : Bool) : IO Unit`
    fn set_broadcast(self, enable: u8) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw({
                let r = {
                    let _g = Guard::new();
                    udp_ev::set_broadcast(obj_of(socket) as *mut Udp, enable != 0)
                };
                unit_result(r)
            })
        }
    }

    /// [`lean_uv_udp_set_multicast_loop`].
    ///
    /// `Std.Internal.UV.UDP.Socket.setMulticastLoop (socket : @& Socket) (on : Bool) : IO Unit`
    fn set_multicast_loop(self, enable: u8) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw({
                let r = {
                    let _g = Guard::new();
                    udp_ev::set_multicast_loop(obj_of(socket) as *mut Udp, enable as c_int)
                };
                unit_result(r)
            })
        }
    }

    /// [`lean_uv_udp_set_multicast_ttl`].
    ///
    /// `Std.Internal.UV.UDP.Socket.setMulticastTTL (socket : @& Socket) (ttl : UInt32) : IO Unit`
    fn set_multicast_ttl(self, ttl: u32) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw({
                let r = {
                    let _g = Guard::new();
                    udp_ev::set_multicast_ttl(obj_of(socket) as *mut Udp, ttl as c_int)
                };
                unit_result(r)
            })
        }
    }

    /// [`lean_uv_udp_set_ttl`].
    ///
    /// `Std.Internal.UV.UDP.Socket.setTTL (socket : @& Socket) (ttl : UInt32) : IO Unit`
    fn set_ttl(self, ttl: u32) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw({
                let r = {
                    let _g = Guard::new();
                    udp_ev::set_ttl(obj_of(socket) as *mut Udp, ttl as c_int)
                };
                unit_result(r)
            })
        }
    }

    /// [`lean_uv_udp_set_membership`].
    fn set_membership(
        self,
        multicast: Borrowed<'_>,
        interface: Borrowed<'_>,
        membership: u8,
    ) -> Owned {
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's Lean
        // signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw(udp_set_membership_raw(
                self.0.obj(),
                multicast.obj(),
                interface.obj(),
                membership,
            ))
        }
    }

    /// [`lean_uv_udp_set_multicast_interface`].
    fn set_multicast_interface(self, interface: Borrowed<'_>) -> Owned {
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's Lean
        // signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw(udp_set_multicast_interface_raw(
                self.0.obj(),
                interface.obj(),
            ))
        }
    }
}

/// `Std.Internal.UV.UDP.Socket.new : IO Socket`
#[abi(frame)]
pub fn lean_uv_udp_new() -> Owned {
    crate::observe::outside();
    if let Some(e) = crate::io::effect() {
        return e;
    }
    // SAFETY: the raw entry's contract: none beyond the runtime's (Lean's `IO` ABI).
    unsafe { Owned::from_raw(udp_new_raw()) }
}

/// `Std.Internal.UV.UDP.Socket.bind (socket : @& Socket) (addr : @& SocketAddress) : IO Unit`
#[abi(frame)]
pub fn lean_uv_udp_bind(socket: Borrowed<'_>, addr: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).bind(addr)
}

/// `Std.Internal.UV.UDP.Socket.connect (socket : @& Socket) (addr : @& SocketAddress) : IO Unit`
#[abi(frame)]
pub fn lean_uv_udp_connect(socket: Borrowed<'_>, addr: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).connect(addr)
}

/// `Std.Internal.UV.UDP.Socket.send (socket : @& Socket) (data : Array ByteArray) (addr : @& Option SocketAddress) : IO (IO.Promise (Except IO.Error Unit))`
#[abi(frame)]
pub fn lean_uv_udp_send(socket: Borrowed<'_>, data: Owned, opt_addr: Borrowed<'_>) -> Owned {
    if let Some(e) = crate::io::refused() {
        return e;
    }
    crate::observe::outside();
    SocketRef::of(socket).send(data, opt_addr)
}

/// `Std.Internal.UV.UDP.Socket.recv (socket : @& Socket) (size : UInt64) : IO (IO.Promise (Except IO.Error (ByteArray × Option SocketAddress)))`
#[abi(frame)]
pub fn lean_uv_udp_recv(socket: Borrowed<'_>, size: u64) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).recv(size)
}

/// `Std.Internal.UV.UDP.Socket.waitReadable (socket : @& Socket) : IO (IO.Promise (Except IO.Error Unit))`
#[abi(frame)]
pub fn lean_uv_udp_wait_readable(socket: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).wait_readable()
}

/// `Std.Internal.UV.UDP.Socket.cancelRecv (socket : @& Socket) : IO Unit`
#[abi(frame)]
pub fn lean_uv_udp_cancel_recv(socket: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).cancel_recv()
}

/// `Std.Internal.UV.UDP.Socket.getPeerName (socket : @& Socket) : IO SocketAddress`
#[abi(frame)]
pub fn lean_uv_udp_getpeername(socket: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).getpeername()
}

/// `Std.Internal.UV.UDP.Socket.getSockName (socket : @& Socket) : IO SocketAddress`
#[abi(frame)]
pub fn lean_uv_udp_getsockname(socket: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).getsockname()
}

/// `Std.Internal.UV.UDP.Socket.setBroadcast (socket : @& Socket) (on : Bool) : IO Unit`
#[abi(frame)]
pub fn lean_uv_udp_set_broadcast(socket: Borrowed<'_>, enable: u8) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).set_broadcast(enable)
}

/// `Std.Internal.UV.UDP.Socket.setMulticastLoop (socket : @& Socket) (on : Bool) : IO Unit`
#[abi(frame)]
pub fn lean_uv_udp_set_multicast_loop(socket: Borrowed<'_>, enable: u8) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).set_multicast_loop(enable)
}

/// `Std.Internal.UV.UDP.Socket.setMulticastTTL (socket : @& Socket) (ttl : UInt32) : IO Unit`
#[abi(frame)]
pub fn lean_uv_udp_set_multicast_ttl(socket: Borrowed<'_>, ttl: u32) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).set_multicast_ttl(ttl)
}

/// `Std.Internal.UV.UDP.Socket.setTTL (socket : @& Socket) (ttl : UInt32) : IO Unit`
#[abi(frame)]
pub fn lean_uv_udp_set_ttl(socket: Borrowed<'_>, ttl: u32) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).set_ttl(ttl)
}

/// `Std.Internal.UV.UDP.Socket.setMembership (socket : @& Socket) (multicastAddr : @& IPAddr) (interfaceAddr : @& Option IPAddr) (membership : UInt8) : IO Unit`
#[abi(frame)]
pub fn lean_uv_udp_set_membership(
    socket: Borrowed<'_>,
    multicast: Borrowed<'_>,
    interface: Borrowed<'_>,
    membership: u8,
) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).set_membership(multicast, interface, membership)
}

/// `Std.Internal.UV.UDP.Socket.setMulticastInterface (socket : @& Socket) (interfaceAddr : @& IPAddr) : IO Unit`
#[abi(frame)]
pub fn lean_uv_udp_set_multicast_interface(socket: Borrowed<'_>, interface: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).set_multicast_interface(interface)
}
