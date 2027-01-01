//! `Std.Internal.UV.TCP`: TCP sockets whose operations resolve promises. Ported from
//! `src/runtime/uv/tcp.cpp` (Lean 4, Apache 2.0).

use super::event_loop::Guard;
use super::net_addr::{sockaddr_to_socket_address, socket_address_to_sockaddr};
use super::stream::{
    self, ConnectReq, ShutdownReq, Tcp, UV_EALREADY, UV_ENOBUFS, UV_EOF, WriteReq,
};
use super::{
    io_result_mk_uv_error, mk_except_err, mk_except_ok, mk_mt_promise, mk_option_some,
    promise_resolve, resolve_with_code,
};
use crate::abi;
use crate::frame::{AsObj, Borrowed, Owned, OwnedString};
use crate::lean::*;
use core::ffi::{c_int, c_void};
use core::ptr::null_mut;
use slean_base::sync::OnceLock;

#[repr(C)]
pub(crate) struct TcpObj {
    uv: Tcp,
    promise_accept: *mut lean_object,
    promise_read: *mut lean_object,
    promise_shutdown: *mut lean_object,
    /// The client the next accept fills, or null for `waitAcceptable`.
    client: *mut lean_object,
    /// The buffer of the pending `recv?`.
    byte_array: *mut lean_object,
    shutdown_requested: bool,
    listening: bool,
    /// Connections the listen callback reported that nobody accepted yet.
    pending_connections: u32,
    /// Whether `close` (v4.37) closed the handle: every later operation fails with `EBADF`.
    closed: bool,
}

pub(super) static CLASS: OnceLock<usize> = OnceLock::new();

/// # Safety
/// Called by the runtime once, as the external object holding the `TcpObj` `p` dies.
unsafe extern "C-unwind" fn finalize(p: *mut c_void) {
    unsafe {
        let s = p as *mut TcpObj;
        // `close` held the socket until its close callback, so the handle is already fully closed.
        if (*s).closed {
            drop(Box::from_raw(s));
            return;
        }
        let g = Guard::new();
        // The Lean object is being freed: the close callback gets the struct instead.
        (*s).uv.handle.data = s as *mut c_void;
        g.lp()
            .close(s as *mut super::ev::Handle, Some(free_on_close), |lp| {
                stream::close(lp, s as *mut Tcp)
            });
    }
}

/// # Safety
/// `h` is a closed TCP handle whose `data` is its boxed `TcpObj` (set by `finalize`), freed here
/// once.
unsafe fn free_on_close(h: *mut super::ev::Handle) {
    unsafe { drop(Box::from_raw((*h).data as *mut TcpObj)) }
}

/// # Safety
/// `p` is a live `TcpObj` and `f` a live closure (borrowed).
unsafe extern "C-unwind" fn foreach(p: *mut c_void, f: b_lean_obj_arg) {
    unsafe {
        let s = p as *mut TcpObj;
        for o in [
            (*s).promise_accept,
            (*s).promise_shutdown,
            (*s).promise_read,
            (*s).byte_array,
            (*s).client,
        ] {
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
/// `o` is a live TCP socket object (an external object of this module's class).
#[inline]
unsafe fn obj_of(o: b_lean_obj_arg) -> *mut TcpObj {
    unsafe { lean_get_external_data(o) as *mut TcpObj }
}

/// `nullptr` if `size` is a valid receive buffer size (libuv would report an empty buffer as
/// `UV_ENOBUFS`, which reads as a resource shortage). A size of 4 GiB or more is refused too
/// (uv/buffer.h): libuv takes the length as 32 bits on Windows.
///
/// # Safety
/// The runtime's allocator is set up.
pub(crate) fn recv_size_error(size: u64) -> Option<lean_obj_res> {
    let msg = if size == 0 {
        "receive buffer size must be positive"
    } else if size > u64::from(u32::MAX) {
        "receive buffer size must be smaller than 4 GiB"
    } else {
        return None;
    };
    Some(Owned::io_invalid_argument(msg).into_raw())
}

/// uv/buffer.h's `uv_send_bufs`: libuv takes the lengths of the buffers to send and their count
/// as `unsigned int`, so larger ones are refused rather than truncated.
///
/// # Safety
/// `data` is a live `Array ByteArray` (borrowed).
pub(crate) unsafe fn send_bufs_error(data: b_lean_obj_arg) -> Option<lean_obj_res> {
    // SAFETY: caller guarantees `data` is a valid borrowed Lean `Array ByteArray` object.
    unsafe {
        let n = lean_array_size(data);
        let msg = if n > u32::MAX as usize {
            "too many buffers to send"
        } else if (0..n).any(|i| lean_sarray_size(lean_array_get_core(data, i)) > u32::MAX as usize)
        {
            "buffer to send must be smaller than 4 GiB"
        } else {
            return None;
        };
        Some(Owned::io_invalid_argument(msg).into_raw())
    }
}

/// Sets the size of a receive buffer to the `nread` bytes it received; a read filling less than
/// half of it moves to a buffer of its own size.
///
/// # Safety
/// `arr` is an owned exclusive `ByteArray` whose first `nread` bytes are set.
pub(crate) unsafe fn fit_read_buffer(arr: lean_obj_arg, nread: usize) -> lean_obj_res {
    unsafe {
        if nread * 2 >= lean_sarray_capacity(arr) {
            lean_sarray_set_size(arr, nread);
            return arr;
        }
        let fitted = lean_alloc_sarray(1, nread, nread);
        core::ptr::copy_nonoverlapping(lean_sarray_cptr(arr), lean_sarray_cptr(fitted), nread);
        lean_dec(arr);
        fitted
    }
}

/// # Safety
/// The runtime's allocator is set up.
unsafe fn tcp_new() -> lean_obj_res {
    unsafe {
        let s = Box::into_raw(Box::new(TcpObj {
            uv: Tcp::new(),
            promise_accept: null_mut(),
            promise_read: null_mut(),
            promise_shutdown: null_mut(),
            client: null_mut(),
            byte_array: null_mut(),
            shutdown_requested: false,
            listening: false,
            pending_connections: 0,
            closed: false,
        }));
        let obj = lean_alloc_external(class(), s as *mut c_void);
        lean_mark_mt(obj);
        (*s).uv.handle.data = obj as *mut c_void;
        obj
    }
}

/// `Std.Internal.UV.TCP.Socket.new : IO Socket`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
unsafe fn tcp_new_raw() -> lean_obj_res {
    unsafe { lean_io_result_mk_ok(tcp_new()) }
}

struct ConnectData {
    promise: *mut lean_object,
    socket: *mut lean_object,
}

/// # Safety
/// Called once by the loop, with its lock held, for a boxed connect request whose `data` is its
/// boxed `ConnectData`.
unsafe fn on_connect(req: *mut ConnectReq, status: c_int) {
    unsafe {
        let req = Box::from_raw(req);
        let d = Box::from_raw(req.data as *mut ConnectData);
        resolve_with_code(status, d.promise);
        // the event loop does not own the objects anymore
        lean_dec(d.socket);
        lean_dec(d.promise);
    }
}

struct SendData {
    promise: *mut lean_object,
    data: *mut lean_object,
    socket: *mut lean_object,
}

/// # Safety
/// Called once by the loop, with its lock held, for a boxed write request whose `data` is its boxed
/// `SendData`.
unsafe fn on_write(req: *mut WriteReq, status: c_int) {
    unsafe {
        let req = Box::from_raw(req);
        let d = Box::from_raw(req.data as *mut SendData);
        resolve_with_code(status, d.promise);
        lean_dec(d.promise);
        lean_dec(d.data);
        lean_dec(d.socket);
    }
}

/// # Safety
/// Called by the loop, with its lock held, for a reading socket whose `data` is its live Lean
/// object with a pending buffer.
unsafe fn recv_alloc(t: *mut Tcp, _suggested: usize) -> (*mut u8, usize) {
    unsafe {
        let s = obj_of((*t).handle.data as *mut lean_object);
        (
            lean_sarray_cptr((*s).byte_array),
            lean_sarray_capacity((*s).byte_array),
        )
    }
}

/// # Safety
/// Called by the loop, with its lock held, for a reading socket whose `data` is its live Lean
/// object with a pending buffer and promise.
unsafe fn recv_read(t: *mut Tcp, nread: isize) {
    unsafe {
        if nread == 0 {
            return;
        }
        stream::read_stop(t);
        let obj = (*t).handle.data as *mut lean_object;
        let s = obj_of(obj);
        let promise = (*s).promise_read;
        let arr = (*s).byte_array;
        (*s).promise_read = null_mut();
        (*s).byte_array = null_mut();
        if nread >= 0 {
            let arr = fit_read_buffer(arr, nread as usize);
            promise_resolve(mk_except_ok(mk_option_some(arr)), promise);
        } else if nread == UV_EOF {
            lean_dec(arr);
            promise_resolve(mk_except_ok(lean_box(0)), promise);
        } else {
            lean_dec(arr);
            promise_resolve(mk_except_err(super::uv_error(nread as c_int)), promise);
        }
        lean_dec(promise);
        // the event loop does not own the object anymore
        lean_dec(obj);
    }
}

/// # Safety
/// None (it returns no buffer).
unsafe fn readable_alloc(_t: *mut Tcp, _suggested: usize) -> (*mut u8, usize) {
    // no buffer: the read callback gets `UV_ENOBUFS` and no data is lost
    (null_mut(), 0)
}

/// # Safety
/// Called by the loop, with its lock held, for a socket waiting to be readable, whose `data` is its
/// live Lean object with a pending promise.
unsafe fn readable_read(t: *mut Tcp, nread: isize) {
    unsafe {
        // `nread == 0` is `EAGAIN`: the socket is not actually readable
        if nread == 0 {
            return;
        }
        stream::read_stop(t);
        let obj = (*t).handle.data as *mut lean_object;
        let s = obj_of(obj);
        let promise = (*s).promise_read;
        (*s).promise_read = null_mut();
        if nread == UV_EOF {
            promise_resolve(mk_except_ok(lean_box(0)), promise);
        } else if nread < 0 && nread != UV_ENOBUFS {
            promise_resolve(mk_except_err(super::uv_error(nread as c_int)), promise);
        } else {
            promise_resolve(mk_except_ok(lean_box(1)), promise);
        }
        lean_dec(promise);
        lean_dec(obj);
    }
}

/// # Safety
/// Called by the loop, with its lock held, for a listening socket whose `data` is its live Lean
/// object.
unsafe fn on_connection(t: *mut Tcp, status: c_int) {
    unsafe {
        let socket = (*t).handle.data as *mut lean_object;
        let s = obj_of(socket);
        let promise = (*s).promise_accept;
        let client = (*s).client;
        // a connection is reported once and stays queued until `accept` takes it
        if status >= 0 && client.is_null() {
            (*s).pending_connections += 1;
        }
        if promise.is_null() {
            return;
        }
        let mut result = status;
        if status >= 0 && !client.is_null() {
            result = stream::accept(t, obj_of(client) as *mut Tcp);
        }
        (*s).promise_accept = null_mut();
        (*s).client = null_mut();
        // the accept took a reference, the listen callback releases it
        lean_dec(socket);
        if result < 0 {
            if !client.is_null() {
                lean_dec(client);
            }
            resolve_with_code(result, promise);
        } else {
            promise_resolve(
                mk_except_ok(if client.is_null() {
                    lean_box(0)
                } else {
                    client
                }),
                promise,
            );
        }
        lean_dec(promise);
    }
}

/// An accept on a socket that is not listening would wait for a connection that never arrives.
fn not_listening_error() -> lean_obj_res {
    Owned::io_invalid_argument("socket is not listening").into_raw()
}

/// The error of an `accept` while another is pending.
fn parallel_accept_error() -> lean_obj_res {
    already_error(
        "parallel accept is not allowed! consider binding multiple sockets to the same address and accepting on them instead",
    )
}

/// An `IO` error result of libuv's `EALREADY` with the message `msg`. (On Windows its number is libuv's own, not the C library's.)
fn already_error(msg: &str) -> lean_obj_res {
    #[cfg(windows)]
    let number = crate::win_errors::number_of_uv(libc::EALREADY);
    #[cfg(not(windows))]
    let number = libc::EALREADY;
    Owned::io_error(crate::io::lean_mk_io_error_other_error(
        number as u32,
        OwnedString::new(msg.as_bytes()),
    ))
    .into_raw()
}

/// # Safety
/// Called once by the loop, with its lock held, for a boxed shutdown request whose `data` is its
/// socket's live Lean object with a pending promise.
unsafe fn on_shutdown(req: *mut ShutdownReq, status: c_int) {
    unsafe {
        let req = Box::from_raw(req);
        let socket = req.data as *mut lean_object;
        let s = obj_of(socket);
        if status < 0 {
            resolve_with_code(status, (*s).promise_shutdown);
        } else {
            promise_resolve(mk_except_ok(lean_box(0)), (*s).promise_shutdown);
        }
        lean_dec((*s).promise_shutdown);
        (*s).promise_shutdown = null_mut();
        lean_dec(socket);
    }
}

/// # Safety
/// The runtime's allocator is set up.
unsafe fn addr_result(
    r: Result<(super::net_os::SockAddrStorage, super::net_os::SockLen), c_int>,
) -> lean_obj_res {
    unsafe {
        match r {
            Ok((ss, _)) => {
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

unsafe fn release_on_close(h: *mut super::ev::Handle) {
    // SAFETY: the reference `close` took; until this callback the loop reads `data` as the Lean object.
    unsafe { lean_dec((*h).data as *mut lean_object) }
}

/// `Std.Internal.UV.TCP.Socket.close` (v4.37's tcp.cpp; spec 036 FR3): closes the handle now
/// instead of at finalization. A pending read or accept fails with `ECANCELED`, and so do pending
/// writes, connects and shutdowns, which the loop completes while closing; every later operation
/// fails with `EBADF`, and closing again does nothing. Exported under v4.37 only.
pub unsafe fn close(socket: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: caller guarantees `socket` is a valid borrowed Lean TCP socket external object.
    unsafe {
        let s = obj_of(socket);
        let pending;
        {
            let g = Guard::new();
            if (*s).closed {
                return lean_io_result_mk_ok(lean_box(0));
            }
            (*s).closed = true;
            // Each pending read (`recv?`'s buffer, or none for `waitReadable`) and accept (the
            // client, or none for `waitAcceptable`) holds the loop's reference to the socket, which
            // no callback releases once the handle is closed.
            pending = [
                (
                    core::mem::replace(&mut (*s).promise_read, null_mut()),
                    core::mem::replace(&mut (*s).byte_array, null_mut()),
                ),
                (
                    core::mem::replace(&mut (*s).promise_accept, null_mut()),
                    core::mem::replace(&mut (*s).client, null_mut()),
                ),
            ];
            lean_inc(socket);
            g.lp()
                .close(s as *mut super::ev::Handle, Some(release_on_close), |lp| {
                    stream::close(lp, s as *mut Tcp)
                });
        }
        // Resolved outside the lock, since continuations may re-enter the socket; the socket's
        // references go last.
        let mut loop_refs = 0;
        for (promise, payload) in pending {
            if !promise.is_null() {
                resolve_with_code(stream::UV_ECANCELED, promise);
                lean_dec(promise);
                loop_refs += 1;
            }
            if !payload.is_null() {
                lean_dec(payload);
            }
        }
        for _ in 0..loop_refs {
            lean_dec(socket);
        }
        lean_io_result_mk_ok(lean_box(0))
    }
}

/// spec 003 FR19: a borrowed TCP socket object (an external object of this module's class): its
/// operations, each the audited body it had as a raw entry, over the checked object.
#[derive(Clone, Copy)]
struct SocketRef<'a>(Borrowed<'a>);

impl<'a> SocketRef<'a> {
    /// The socket `obj` names.
    fn of(obj: Borrowed<'a>) -> SocketRef<'a> {
        obj.external_data(class())
            .expect("a Std.Internal.UV.TCP.Socket");
        SocketRef(obj)
    }

    /// [`lean_uv_tcp_connect`].
    ///
    /// `Std.Internal.UV.TCP.Socket.connect (socket : @& Socket) (addr : @& SocketAddress) : IO (IO.Promise (Except IO.Error Unit))`
    fn connect(self, addr: Borrowed<'_>) -> Owned {
        let socket = self.0.obj();
        let addr = addr.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw('raw: {
                let s = obj_of(socket);
                let (ss, len) = socket_address_to_sockaddr(addr);
                let promise = mk_mt_promise();
                let data = Box::into_raw(Box::new(ConnectData { promise, socket }));
                let req = Box::into_raw(Box::new(ConnectReq {
                    cb: on_connect,
                    data: data as *mut c_void,
                }));
                // the event loop owns the socket
                lean_inc(socket);
                lean_inc(promise);
                let r = {
                    let _g = Guard::new();
                    if (*s).closed {
                        stream::UV_EBADF
                    } else {
                        stream::tcp_connect(
                            req,
                            s as *mut Tcp,
                            &ss as *const _ as *const super::net_os::SockAddr,
                            len,
                        )
                    }
                };
                if r < 0 {
                    lean_dec(promise);
                    lean_dec(promise);
                    lean_dec(socket);
                    drop(Box::from_raw(data));
                    drop(Box::from_raw(req));
                    break 'raw io_result_mk_uv_error(r);
                }
                lean_io_result_mk_ok(promise)
            })
        }
    }

    /// [`lean_uv_tcp_send`].
    ///
    /// `Std.Internal.UV.TCP.Socket.send (socket : @& Socket) (data : Array ByteArray) : IO (IO.Promise (Except IO.Error Unit))`
    fn send(self, data: Owned) -> Owned {
        let socket = self.0.obj();
        let data = data.into_raw();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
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
                if let Some(e) = send_bufs_error(data) {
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
                lean_mark_mt(data);
                let sd = Box::into_raw(Box::new(SendData {
                    promise,
                    data,
                    socket,
                }));
                let req = Box::into_raw(Box::new(WriteReq::new(on_write, sd as *mut c_void)));
                // these objects enter the loop, which owns them
                lean_inc(promise);
                lean_inc(socket);
                let r = {
                    let g = Guard::new();
                    if (*s).closed {
                        stream::UV_EBADF
                    } else {
                        stream::write(g, req, s as *mut Tcp, bufs)
                    }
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

    /// [`lean_uv_tcp_recv`].
    ///
    /// `Std.Internal.UV.TCP.Socket.recv? (socket : @& Socket) (size : UInt64) : IO (IO.Promise (Except IO.Error (Option ByteArray)))`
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
                    if (*s).closed {
                        break 'raw io_result_mk_uv_error(stream::UV_EBADF);
                    }
                    if !(*s).promise_read.is_null() {
                        break 'raw io_result_mk_uv_error(UV_EALREADY);
                    }
                    if let Some(e) = recv_size_error(size) {
                        break 'raw e;
                    }
                    arr = lean_alloc_sarray(1, 0, size as usize);
                    (*s).byte_array = arr;
                    promise = mk_mt_promise();
                    (*s).promise_read = promise;
                    // the event loop owns the socket
                    lean_inc(socket);
                    lean_inc(promise);
                    r = stream::read_start(s as *mut Tcp, recv_alloc, recv_read);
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

    /// [`lean_uv_tcp_wait_readable`].
    ///
    /// `Std.Internal.UV.TCP.Socket.waitReadable (socket : @& Socket) : IO (IO.Promise (Except IO.Error Bool))`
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
                    if (*s).closed {
                        break 'raw io_result_mk_uv_error(stream::UV_EBADF);
                    }
                    if !(*s).promise_read.is_null() {
                        break 'raw io_result_mk_uv_error(UV_EALREADY);
                    }
                    promise = mk_mt_promise();
                    (*s).promise_read = promise;
                    lean_inc(socket);
                    lean_inc(promise);
                    r = stream::read_start(s as *mut Tcp, readable_alloc, readable_read);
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

    /// [`lean_uv_tcp_cancel_recv`].
    ///
    /// `Std.Internal.UV.TCP.Socket.cancelRecv (socket : @& Socket) : IO Unit`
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
                        stream::read_stop(s as *mut Tcp);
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

    /// [`lean_uv_tcp_bind`].
    ///
    /// `Std.Internal.UV.TCP.Socket.bind (socket : @& Socket) (addr : @& SocketAddress) : IO Unit`
    fn bind(self, addr: Borrowed<'_>) -> Owned {
        let socket = self.0.obj();
        let addr = addr.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw('raw: {
                let s = obj_of(socket);
                let (ss, len) = socket_address_to_sockaddr(addr);
                let r = {
                    let _g = Guard::new();
                    // on a closed handle, binding would open a new socket
                    if (*s).closed {
                        stream::UV_EBADF
                    } else {
                        stream::tcp_bind(
                            s as *mut Tcp,
                            &ss as *const _ as *const super::net_os::SockAddr,
                            len,
                        )
                    }
                };
                if r < 0 {
                    break 'raw io_result_mk_uv_error(r);
                }
                lean_io_result_mk_ok(lean_box(0))
            })
        }
    }

    /// [`lean_uv_tcp_listen`].
    ///
    /// `Std.Internal.UV.TCP.Socket.listen (socket : @& Socket) (backlog : Int32) : IO Unit`
    fn listen(self, backlog: i32) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw('raw: {
                let s = obj_of(socket);
                let r = {
                    let _g = Guard::new();
                    let r = if (*s).closed {
                        stream::UV_EBADF
                    } else {
                        stream::listen(s as *mut Tcp, backlog, on_connection)
                    };
                    if r == 0 {
                        (*s).listening = true;
                    }
                    r
                };
                if r < 0 {
                    break 'raw io_result_mk_uv_error(r);
                }
                lean_io_result_mk_ok(lean_box(0))
            })
        }
    }

    /// [`lean_uv_tcp_accept`].
    ///
    /// `Std.Internal.UV.TCP.Socket.accept (socket : @& Socket) : IO (IO.Promise (Except IO.Error Socket))`
    fn accept(self) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw('raw: {
                let s = obj_of(socket);
                let (client, promise, r);
                {
                    let _g = Guard::new();
                    if (*s).closed {
                        break 'raw io_result_mk_uv_error(stream::UV_EBADF);
                    }
                    if !(*s).promise_accept.is_null() {
                        break 'raw parallel_accept_error();
                    }
                    if !(*s).listening {
                        break 'raw not_listening_error();
                    }
                    client = tcp_new();
                    promise = mk_mt_promise();
                    r = stream::accept(s as *mut Tcp, obj_of(client) as *mut Tcp);
                    // `accept` takes the queued connection unless there is none, even when it fails
                    if r != stream::UV_EAGAIN && (*s).pending_connections > 0 {
                        (*s).pending_connections -= 1;
                    }
                    if r == stream::UV_EAGAIN {
                        // the event loop owns the objects; the listen callback releases them
                        lean_inc(socket);
                        lean_inc(promise);
                        (*s).promise_accept = promise;
                        (*s).client = client;
                    }
                }
                if r < 0 && r != stream::UV_EAGAIN {
                    lean_dec(client);
                    resolve_with_code(r, promise);
                } else if r >= 0 {
                    promise_resolve(mk_except_ok(client), promise);
                }
                lean_io_result_mk_ok(promise)
            })
        }
    }

    /// [`lean_uv_tcp_try_accept`].
    ///
    /// `Std.Internal.UV.TCP.Socket.tryAccept (socket : @& Socket) : IO (Except IO.Error (Option Socket))`
    fn try_accept(self) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw('raw: {
                let s = obj_of(socket);
                let (client, r);
                {
                    let _g = Guard::new();
                    if (*s).closed {
                        break 'raw io_result_mk_uv_error(stream::UV_EBADF);
                    }
                    if !(*s).promise_accept.is_null() {
                        break 'raw parallel_accept_error();
                    }
                    if !(*s).listening {
                        break 'raw not_listening_error();
                    }
                    client = tcp_new();
                    r = stream::accept(s as *mut Tcp, obj_of(client) as *mut Tcp);
                    if r != stream::UV_EAGAIN && (*s).pending_connections > 0 {
                        (*s).pending_connections -= 1;
                    }
                }
                if r < 0 && r != stream::UV_EAGAIN {
                    lean_dec(client);
                    io_result_mk_uv_error(r)
                } else if r >= 0 {
                    lean_io_result_mk_ok(mk_except_ok(mk_option_some(client)))
                } else {
                    lean_dec(client);
                    lean_io_result_mk_ok(mk_except_ok(lean_box(0)))
                }
            })
        }
    }

    /// [`lean_uv_tcp_wait_acceptable`].
    ///
    /// `Std.Internal.UV.TCP.Socket.waitAcceptable (socket : @& Socket) : IO (IO.Promise (Except IO.Error Unit))`
    fn wait_acceptable(self) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw('raw: {
                let s = obj_of(socket);
                let (promise, ready);
                {
                    let _g = Guard::new();
                    if (*s).closed {
                        break 'raw io_result_mk_uv_error(stream::UV_EBADF);
                    }
                    if !(*s).promise_accept.is_null() {
                        break 'raw io_result_mk_uv_error(UV_EALREADY);
                    }
                    if !(*s).listening {
                        break 'raw not_listening_error();
                    }
                    promise = mk_mt_promise();
                    ready = (*s).pending_connections > 0;
                    if !ready {
                        lean_inc(socket);
                        lean_inc(promise);
                        (*s).promise_accept = promise;
                    }
                }
                if ready {
                    promise_resolve(mk_except_ok(lean_box(0)), promise);
                }
                lean_io_result_mk_ok(promise)
            })
        }
    }

    /// [`lean_uv_tcp_cancel_accept`].
    ///
    /// `Std.Internal.UV.TCP.Socket.cancelAccept (socket : @& Socket) : IO Unit`
    fn cancel_accept(self) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw({
                let s = obj_of(socket);
                let (mut promise, mut client) = (null_mut(), null_mut());
                {
                    let _g = Guard::new();
                    if !(*s).promise_accept.is_null() {
                        promise = (*s).promise_accept;
                        client = (*s).client;
                        (*s).promise_accept = null_mut();
                        (*s).client = null_mut();
                    }
                }
                if !promise.is_null() {
                    lean_dec(promise);
                    if !client.is_null() {
                        lean_dec(client);
                    }
                    lean_dec(socket);
                }
                lean_io_result_mk_ok(lean_box(0))
            })
        }
    }

    /// [`lean_uv_tcp_shutdown`].
    ///
    /// `Std.Internal.UV.TCP.Socket.shutdown (socket : @& Socket) : IO (IO.Promise (Except IO.Error Unit))`
    fn shutdown(self) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw('raw: {
                let s = obj_of(socket);
                let (req, promise, r);
                {
                    let _g = Guard::new();
                    if (*s).closed {
                        break 'raw io_result_mk_uv_error(stream::UV_EBADF);
                    }
                    // a second shutdown would fail with `ENOTCONN`: report a meaningful error instead
                    if (*s).shutdown_requested {
                        break 'raw already_error("shutdown already requested");
                    }
                    req = Box::into_raw(Box::new(ShutdownReq {
                        cb: on_shutdown,
                        data: socket as *mut c_void,
                    }));
                    promise = mk_mt_promise();
                    (*s).promise_shutdown = promise;
                    lean_inc(promise);
                    lean_inc(socket);
                    r = stream::shutdown(req, s as *mut Tcp);
                    if r < 0 {
                        (*s).promise_shutdown = null_mut();
                    } else {
                        (*s).shutdown_requested = true;
                    }
                }
                if r < 0 {
                    drop(Box::from_raw(req));
                    lean_dec(promise);
                    lean_dec(promise);
                    lean_dec(socket);
                    break 'raw io_result_mk_uv_error(r);
                }
                lean_io_result_mk_ok(promise)
            })
        }
    }

    /// [`lean_uv_tcp_getpeername`].
    ///
    /// `Std.Internal.UV.TCP.Socket.getPeerName (socket : @& Socket) : IO SocketAddress`
    fn getpeername(self) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw({
                let r = {
                    let _g = Guard::new();
                    let s = obj_of(socket);
                    if (*s).closed {
                        Err(stream::UV_EBADF)
                    } else {
                        stream::getpeername(s as *mut Tcp)
                    }
                };
                addr_result(r)
            })
        }
    }

    /// [`lean_uv_tcp_getsockname`].
    ///
    /// `Std.Internal.UV.TCP.Socket.getSockName (socket : @& Socket) : IO SocketAddress`
    fn getsockname(self) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw({
                let r = {
                    let _g = Guard::new();
                    let s = obj_of(socket);
                    if (*s).closed {
                        Err(stream::UV_EBADF)
                    } else {
                        stream::getsockname(s as *mut Tcp)
                    }
                };
                addr_result(r)
            })
        }
    }

    /// [`lean_uv_tcp_nodelay`].
    ///
    /// `Std.Internal.UV.TCP.Socket.noDelay (socket : @& Socket) : IO Unit`
    fn nodelay(self) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw('raw: {
                let r = {
                    let _g = Guard::new();
                    let s = obj_of(socket);
                    if (*s).closed {
                        stream::UV_EBADF
                    } else {
                        stream::nodelay(s as *mut Tcp, true)
                    }
                };
                if r < 0 {
                    break 'raw io_result_mk_uv_error(r);
                }
                lean_io_result_mk_ok(lean_box(0))
            })
        }
    }

    /// [`lean_uv_tcp_keepalive`].
    ///
    /// `Std.Internal.UV.TCP.Socket.keepAlive (socket : @& Socket) (enable : Int8) (delay : UInt32) : IO Unit`
    fn keepalive(self, enable: u8, delay: u32) -> Owned {
        let socket = self.0.obj();
        // SAFETY: a live socket of this module's class (`of`); the other objects as the entry's
        // Lean signature declares them (borrowed, or owned and passed on); the result is owned.
        unsafe {
            Owned::from_raw('raw: {
                let r = {
                    let _g = Guard::new();
                    let s = obj_of(socket);
                    if (*s).closed {
                        stream::UV_EBADF
                    } else {
                        stream::keepalive(s as *mut Tcp, enable != 0, delay)
                    }
                };
                if r < 0 {
                    break 'raw io_result_mk_uv_error(r);
                }
                lean_io_result_mk_ok(lean_box(0))
            })
        }
    }
}

/// `Std.Internal.UV.TCP.Socket.new : IO Socket`
#[abi(frame)]
pub fn lean_uv_tcp_new() -> Owned {
    if let Some(e) = crate::io::refused() {
        return e;
    }
    crate::observe::outside();
    crate::runs::effect();
    // SAFETY: the raw entry's contract: none beyond the runtime's (Lean's `IO` ABI).
    unsafe { Owned::from_raw(tcp_new_raw()) }
}

/// `Std.Internal.UV.TCP.Socket.connect (socket : @& Socket) (addr : @& SocketAddress) : IO (IO.Promise (Except IO.Error Unit))`
#[abi(frame)]
pub fn lean_uv_tcp_connect(socket: Borrowed<'_>, addr: Borrowed<'_>) -> Owned {
    if let Some(e) = crate::io::refused() {
        return e;
    }
    crate::observe::looks_outside();
    SocketRef::of(socket).connect(addr)
}

/// `Std.Internal.UV.TCP.Socket.send (socket : @& Socket) (data : Array ByteArray) : IO (IO.Promise (Except IO.Error Unit))`
#[abi(frame)]
pub fn lean_uv_tcp_send(socket: Borrowed<'_>, data: Owned) -> Owned {
    if let Some(e) = crate::io::refused() {
        return e;
    }
    crate::observe::looks_outside();
    SocketRef::of(socket).send(data)
}

/// `Std.Internal.UV.TCP.Socket.recv? (socket : @& Socket) (size : UInt64) : IO (IO.Promise (Except IO.Error (Option ByteArray)))`
#[abi(frame)]
pub fn lean_uv_tcp_recv(socket: Borrowed<'_>, size: u64) -> Owned {
    crate::observe::looks_outside();
    SocketRef::of(socket).recv(size)
}

/// `Std.Internal.UV.TCP.Socket.waitReadable (socket : @& Socket) : IO (IO.Promise (Except IO.Error Bool))`
#[abi(frame)]
pub fn lean_uv_tcp_wait_readable(socket: Borrowed<'_>) -> Owned {
    crate::observe::looks_outside();
    SocketRef::of(socket).wait_readable()
}

/// `Std.Internal.UV.TCP.Socket.cancelRecv (socket : @& Socket) : IO Unit`
#[abi(frame)]
pub fn lean_uv_tcp_cancel_recv(socket: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).cancel_recv()
}

/// `Std.Internal.UV.TCP.Socket.bind (socket : @& Socket) (addr : @& SocketAddress) : IO Unit`
#[abi(frame)]
pub fn lean_uv_tcp_bind(socket: Borrowed<'_>, addr: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).bind(addr)
}

/// `Std.Internal.UV.TCP.Socket.listen (socket : @& Socket) (backlog : Int32) : IO Unit`
#[abi(frame)]
pub fn lean_uv_tcp_listen(socket: Borrowed<'_>, backlog: i32) -> Owned {
    if let Some(e) = crate::io::refused() {
        return e;
    }
    crate::observe::outside();
    SocketRef::of(socket).listen(backlog)
}

/// `Std.Internal.UV.TCP.Socket.accept (socket : @& Socket) : IO (IO.Promise (Except IO.Error Socket))`
#[abi(frame)]
pub fn lean_uv_tcp_accept(socket: Borrowed<'_>) -> Owned {
    crate::observe::looks_outside();
    SocketRef::of(socket).accept()
}

/// `Std.Internal.UV.TCP.Socket.tryAccept (socket : @& Socket) : IO (Except IO.Error (Option Socket))`
#[abi(frame)]
pub fn lean_uv_tcp_try_accept(socket: Borrowed<'_>) -> Owned {
    crate::observe::looks_outside();
    SocketRef::of(socket).try_accept()
}

/// `Std.Internal.UV.TCP.Socket.waitAcceptable (socket : @& Socket) : IO (IO.Promise (Except IO.Error Unit))`
#[abi(frame)]
pub fn lean_uv_tcp_wait_acceptable(socket: Borrowed<'_>) -> Owned {
    crate::observe::looks_outside();
    SocketRef::of(socket).wait_acceptable()
}

/// `Std.Internal.UV.TCP.Socket.cancelAccept (socket : @& Socket) : IO Unit`
#[abi(frame)]
pub fn lean_uv_tcp_cancel_accept(socket: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).cancel_accept()
}

/// `Std.Internal.UV.TCP.Socket.shutdown (socket : @& Socket) : IO (IO.Promise (Except IO.Error Unit))`
#[abi(frame)]
pub fn lean_uv_tcp_shutdown(socket: Borrowed<'_>) -> Owned {
    crate::observe::looks_outside();
    SocketRef::of(socket).shutdown()
}

/// `Std.Internal.UV.TCP.Socket.getPeerName (socket : @& Socket) : IO SocketAddress`
#[abi(frame)]
pub fn lean_uv_tcp_getpeername(socket: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).getpeername()
}

/// `Std.Internal.UV.TCP.Socket.getSockName (socket : @& Socket) : IO SocketAddress`
#[abi(frame)]
pub fn lean_uv_tcp_getsockname(socket: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).getsockname()
}

/// `Std.Internal.UV.TCP.Socket.noDelay (socket : @& Socket) : IO Unit`
#[abi(frame)]
pub fn lean_uv_tcp_nodelay(socket: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).nodelay()
}

/// `Std.Internal.UV.TCP.Socket.keepAlive (socket : @& Socket) (enable : Int8) (delay : UInt32) : IO Unit`
#[abi(frame)]
pub fn lean_uv_tcp_keepalive(socket: Borrowed<'_>, enable: u8, delay: u32) -> Owned {
    crate::observe::outside();
    SocketRef::of(socket).keepalive(enable, delay)
}

/// `Std.Internal.UV.TCP.Socket.close (socket : @& Socket) : IO Unit` (v4.37, spec 036 FR3).
#[abi(frame)]
pub fn lean_uv_tcp_close(socket: Borrowed<'_>) -> Owned {
    crate::observe::outside();
    // SAFETY: `socket` is a valid borrowed TCP socket external object per the frame contract.
    unsafe { Owned::from_raw(close(socket.obj())) }
}
