//! Cross-platform socket ABI helpers for `uv/` (POSIX sockets on Unix, WinSock2 on Windows).

use core::ffi::{c_char, c_int, c_void};

#[cfg(unix)]
pub type RawSock = c_int;
#[cfg(windows)]
pub type RawSock = usize;

#[cfg(unix)]
pub const INVALID_SOCK: RawSock = -1;
#[cfg(windows)]
pub const INVALID_SOCK: RawSock = !0usize;

#[inline]
pub fn is_valid_sock(s: RawSock) -> bool {
    #[cfg(unix)]
    {
        s >= 0
    }
    #[cfg(windows)]
    {
        s != INVALID_SOCK
    }
}

#[cfg(unix)]
pub use libc::{
    AF_INET, AF_INET6, AF_UNSPEC, IP_ADD_MEMBERSHIP, IP_DROP_MEMBERSHIP, IP_MULTICAST_IF,
    IP_MULTICAST_LOOP, IP_MULTICAST_TTL, IP_TTL, IPPROTO_IP, IPPROTO_IPV6, IPPROTO_TCP,
    IPV6_MULTICAST_HOPS, IPV6_MULTICAST_IF, IPV6_MULTICAST_LOOP, IPV6_UNICAST_HOPS, IPV6_V6ONLY,
    SHUT_WR, SO_BROADCAST, SO_ERROR, SO_KEEPALIVE, SO_REUSEADDR, SOCK_DGRAM, SOCK_STREAM,
    SOL_SOCKET, TCP_NODELAY, addrinfo as AddrInfo, ip_mreq as IpMreq, ipv6_mreq as Ipv6Mreq,
    sa_family_t as SaFamily, sockaddr as SockAddr, sockaddr_in as SockAddrIn,
    sockaddr_in6 as SockAddrIn6, sockaddr_storage as SockAddrStorage, socklen_t as SockLen,
};

#[cfg(windows)]
pub use windows_sys::Win32::Networking::WinSock::{
    ADDRINFOA as AddrInfo, IP_MREQ as IpMreq, IPV6_MREQ as Ipv6Mreq, SOCKADDR as SockAddr,
    SOCKADDR_IN as SockAddrIn, SOCKADDR_IN6 as SockAddrIn6, SOCKADDR_STORAGE as SockAddrStorage,
};
#[cfg(windows)]
pub type SockLen = c_int;
#[cfg(windows)]
pub type SaFamily = u16;

#[cfg(windows)]
pub const AF_UNSPEC: c_int = windows_sys::Win32::Networking::WinSock::AF_UNSPEC as c_int;
#[cfg(windows)]
pub const AF_INET: c_int = windows_sys::Win32::Networking::WinSock::AF_INET as c_int;
#[cfg(windows)]
pub const AF_INET6: c_int = windows_sys::Win32::Networking::WinSock::AF_INET6 as c_int;
#[cfg(windows)]
pub const SOCK_STREAM: c_int = windows_sys::Win32::Networking::WinSock::SOCK_STREAM as c_int;
#[cfg(windows)]
pub const SOCK_DGRAM: c_int = windows_sys::Win32::Networking::WinSock::SOCK_DGRAM as c_int;
#[cfg(windows)]
pub const SOL_SOCKET: c_int = windows_sys::Win32::Networking::WinSock::SOL_SOCKET as c_int;
#[cfg(windows)]
pub const SO_REUSEADDR: c_int = windows_sys::Win32::Networking::WinSock::SO_REUSEADDR as c_int;
#[cfg(windows)]
pub const SO_KEEPALIVE: c_int = windows_sys::Win32::Networking::WinSock::SO_KEEPALIVE as c_int;
#[cfg(windows)]
pub const SO_BROADCAST: c_int = windows_sys::Win32::Networking::WinSock::SO_BROADCAST as c_int;
#[cfg(windows)]
pub const SO_ERROR: c_int = windows_sys::Win32::Networking::WinSock::SO_ERROR as c_int;
#[cfg(windows)]
pub const IPPROTO_IP: c_int = windows_sys::Win32::Networking::WinSock::IPPROTO_IP as c_int;
#[cfg(windows)]
pub const IPPROTO_IPV6: c_int = windows_sys::Win32::Networking::WinSock::IPPROTO_IPV6 as c_int;
#[cfg(windows)]
pub const IPPROTO_TCP: c_int = windows_sys::Win32::Networking::WinSock::IPPROTO_TCP as c_int;
#[cfg(windows)]
pub const TCP_NODELAY: c_int = windows_sys::Win32::Networking::WinSock::TCP_NODELAY as c_int;
#[cfg(windows)]
pub const IPV6_V6ONLY: c_int = windows_sys::Win32::Networking::WinSock::IPV6_V6ONLY as c_int;
#[cfg(windows)]
pub const IP_TTL: c_int = windows_sys::Win32::Networking::WinSock::IP_TTL as c_int;
#[cfg(windows)]
pub const IPV6_UNICAST_HOPS: c_int =
    windows_sys::Win32::Networking::WinSock::IPV6_UNICAST_HOPS as c_int;
#[cfg(windows)]
pub const IP_MULTICAST_TTL: c_int =
    windows_sys::Win32::Networking::WinSock::IP_MULTICAST_TTL as c_int;
#[cfg(windows)]
pub const IPV6_MULTICAST_HOPS: c_int =
    windows_sys::Win32::Networking::WinSock::IPV6_MULTICAST_HOPS as c_int;
#[cfg(windows)]
pub const IP_MULTICAST_LOOP: c_int =
    windows_sys::Win32::Networking::WinSock::IP_MULTICAST_LOOP as c_int;
#[cfg(windows)]
pub const IPV6_MULTICAST_LOOP: c_int =
    windows_sys::Win32::Networking::WinSock::IPV6_MULTICAST_LOOP as c_int;
#[cfg(windows)]
pub const IP_MULTICAST_IF: c_int =
    windows_sys::Win32::Networking::WinSock::IP_MULTICAST_IF as c_int;
#[cfg(windows)]
pub const IPV6_MULTICAST_IF: c_int =
    windows_sys::Win32::Networking::WinSock::IPV6_MULTICAST_IF as c_int;
#[cfg(windows)]
pub const IP_ADD_MEMBERSHIP: c_int =
    windows_sys::Win32::Networking::WinSock::IP_ADD_MEMBERSHIP as c_int;
#[cfg(windows)]
pub const IP_DROP_MEMBERSHIP: c_int =
    windows_sys::Win32::Networking::WinSock::IP_DROP_MEMBERSHIP as c_int;
#[cfg(windows)]
pub const IPV6_ADD_MEMBERSHIP: c_int =
    windows_sys::Win32::Networking::WinSock::IPV6_ADD_MEMBERSHIP as c_int;
#[cfg(windows)]
pub const IPV6_DROP_MEMBERSHIP: c_int =
    windows_sys::Win32::Networking::WinSock::IPV6_DROP_MEMBERSHIP as c_int;
#[cfg(windows)]
pub const SHUT_WR: c_int = windows_sys::Win32::Networking::WinSock::SD_SEND as c_int;

#[inline]
pub fn in4_bytes(s: &SockAddrIn) -> [u8; 4] {
    #[cfg(unix)]
    {
        s.sin_addr.s_addr.to_ne_bytes()
    }
    #[cfg(windows)]
    // SAFETY: `S_un.S_addr` is a plain `u32` field of the WinSock `IN_ADDR` union.
    unsafe {
        s.sin_addr.S_un.S_addr.to_ne_bytes()
    }
}

#[inline]
pub fn set_in4_bytes(s: &mut SockAddrIn, b: [u8; 4]) {
    #[cfg(unix)]
    {
        s.sin_addr.s_addr = u32::from_ne_bytes(b);
    }
    #[cfg(windows)]
    {
        s.sin_addr.S_un.S_addr = u32::from_ne_bytes(b);
    }
}

#[inline]
pub fn in6_bytes(s: &SockAddrIn6) -> [u8; 16] {
    #[cfg(unix)]
    {
        s.sin6_addr.s6_addr
    }
    #[cfg(windows)]
    // SAFETY: `u.Byte` is a `[u8; 16]` field of the WinSock `IN6_ADDR` union.
    unsafe {
        s.sin6_addr.u.Byte
    }
}

#[inline]
pub fn set_in6_bytes(s: &mut SockAddrIn6, b: [u8; 16]) {
    #[cfg(unix)]
    {
        s.sin6_addr.s6_addr = b;
    }
    #[cfg(windows)]
    {
        s.sin6_addr.u.Byte = b;
    }
}

/// Ensures WinSock2 is initialized (idempotent; no-op on Unix).
pub fn ensure_winsock() {
    #[cfg(windows)]
    {
        static INIT: slean_base::sync::OnceLock<()> = slean_base::sync::OnceLock::new();
        INIT.get_or_init(|| {
            // SAFETY: initializes WinSock 2.2 once for the process.
            unsafe {
                let mut data: windows_sys::Win32::Networking::WinSock::WSADATA =
                    core::mem::zeroed();
                let _ = windows_sys::Win32::Networking::WinSock::WSAStartup(0x0202, &mut data);
            }
        });
    }
}

/// Translates a WinSock error code (`WSAGetLastError` / `SO_ERROR`) to a POSIX `errno` value.
#[cfg(windows)]
pub fn wsa_to_errno(e: c_int) -> c_int {
    use windows_sys::Win32::Networking::WinSock::*;
    match e {
        0 => 0,
        WSAEINTR => libc::EINTR,
        WSAEBADF => libc::EBADF,
        WSAEACCES => libc::EACCES,
        WSAEFAULT => libc::EFAULT,
        WSAEINVAL => libc::EINVAL,
        WSAEMFILE => libc::EMFILE,
        WSAEWOULDBLOCK => libc::EAGAIN,
        WSAEINPROGRESS => libc::EINPROGRESS,
        WSAEALREADY => libc::EALREADY,
        WSAENOTSOCK => libc::ENOTSOCK,
        WSAEDESTADDRREQ => libc::EDESTADDRREQ,
        WSAEMSGSIZE => libc::EMSGSIZE,
        WSAEPROTOTYPE => libc::EPROTOTYPE,
        WSAENOPROTOOPT => libc::ENOPROTOOPT,
        WSAEPROTONOSUPPORT => libc::EPROTONOSUPPORT,
        WSAESOCKTNOSUPPORT => 4041,
        WSAEOPNOTSUPP => libc::ENOTSUP,
        WSAEAFNOSUPPORT => libc::EAFNOSUPPORT,
        WSAEADDRINUSE => libc::EADDRINUSE,
        WSAEADDRNOTAVAIL => libc::EADDRNOTAVAIL,
        WSAENETDOWN => libc::ENETDOWN,
        WSAENETUNREACH => libc::ENETUNREACH,
        WSAENETRESET => libc::ENETRESET,
        WSAECONNABORTED => libc::ECONNABORTED,
        WSAECONNRESET => libc::ECONNRESET,
        WSAENOBUFS => libc::ENOBUFS,
        WSAEISCONN => libc::EISCONN,
        WSAENOTCONN => libc::ENOTCONN,
        WSAESHUTDOWN => 4042,
        WSAETIMEDOUT => libc::ETIMEDOUT,
        WSAECONNREFUSED => libc::ECONNREFUSED,
        WSAEHOSTDOWN => 4031,
        WSAEHOSTUNREACH => libc::EHOSTUNREACH,
        WSAECANCELLED => libc::ECANCELED,
        _ => libc::EIO,
    }
}

/// Positive POSIX `errno` for the last socket operation.
#[inline]
pub fn sock_errno() -> c_int {
    #[cfg(unix)]
    {
        crate::io::errno()
    }
    #[cfg(windows)]
    // SAFETY: reads thread-local WinSock error.
    unsafe {
        wsa_to_errno(windows_sys::Win32::Networking::WinSock::WSAGetLastError())
    }
}

/// Negative libuv error code for the last socket operation.
#[inline]
pub fn uv_sock_errno() -> c_int {
    -sock_errno()
}

/// # Safety
/// `s` is an open socket handle.
pub unsafe fn close_sock(s: RawSock) {
    #[cfg(unix)]
    // SAFETY: closes the descriptor once.
    unsafe {
        crate::open_files::forget(s);
        libc::close(s);
    }
    #[cfg(windows)]
    // SAFETY: closes the WinSock socket once.
    unsafe {
        windows_sys::Win32::Networking::WinSock::closesocket(s);
    }
}

#[cfg(windows)]
pub unsafe fn set_nonblocking(s: RawSock) -> c_int {
    use windows_sys::Win32::Networking::WinSock::{FIONBIO, ioctlsocket};
    let mut mode: u32 = 1;
    // SAFETY: `s` is an open socket and `mode` is a writable `u32`.
    if unsafe { ioctlsocket(s, FIONBIO, &mut mode) } != 0 {
        uv_sock_errno()
    } else {
        0
    }
}

#[cfg(windows)]
pub unsafe fn new_socket_nonblock(domain: c_int, ty: c_int) -> Result<RawSock, c_int> {
    use windows_sys::Win32::Networking::WinSock::{
        WSA_FLAG_NO_HANDLE_INHERIT, WSA_FLAG_OVERLAPPED, WSASocketW,
    };
    ensure_winsock();
    // SAFETY: creates a non-inheritable WinSock2 socket and puts it into non-blocking mode.
    unsafe {
        let s = WSASocketW(
            domain,
            ty,
            0,
            core::ptr::null(),
            0,
            WSA_FLAG_OVERLAPPED | WSA_FLAG_NO_HANDLE_INHERIT,
        );
        if s == INVALID_SOCK {
            return Err(uv_sock_errno());
        }
        let e = set_nonblocking(s);
        if e != 0 {
            close_sock(s);
            return Err(e);
        }
        Ok(s)
    }
}

/// Creates a connected non-blocking loopback TCP socket pair `(read_end, write_end)` for waking
/// `WSAPoll` on Windows.
#[cfg(windows)]
pub unsafe fn make_wakeup_pair() -> Result<(RawSock, RawSock), c_int> {
    use windows_sys::Win32::Networking::WinSock::{
        WSA_FLAG_NO_HANDLE_INHERIT, WSASocketW, accept, bind, connect, getsockname, listen,
        setsockopt,
    };
    ensure_winsock();
    // SAFETY: ephemeral loopback listener + client + accept, closing the listener before returning.
    unsafe {
        let listener = WSASocketW(
            AF_INET,
            SOCK_STREAM,
            0,
            core::ptr::null(),
            0,
            WSA_FLAG_NO_HANDLE_INHERIT,
        );
        if listener == INVALID_SOCK {
            return Err(uv_sock_errno());
        }
        let mut addr: SockAddrIn = core::mem::zeroed();
        addr.sin_family = AF_INET as u16;
        set_in4_bytes(&mut addr, [127, 0, 0, 1]);
        addr.sin_port = 0;
        let mut len = core::mem::size_of::<SockAddrIn>() as c_int;
        if bind(listener, &addr as *const _ as *const SockAddr, len) != 0
            || listen(listener, 1) != 0
            || getsockname(listener, &mut addr as *mut _ as *mut SockAddr, &mut len) != 0
        {
            let e = uv_sock_errno();
            close_sock(listener);
            return Err(e);
        }
        let wr = WSASocketW(
            AF_INET,
            SOCK_STREAM,
            0,
            core::ptr::null(),
            0,
            WSA_FLAG_NO_HANDLE_INHERIT,
        );
        if wr == INVALID_SOCK {
            let e = uv_sock_errno();
            close_sock(listener);
            return Err(e);
        }
        if connect(wr, &addr as *const _ as *const SockAddr, len) != 0 {
            let e = uv_sock_errno();
            close_sock(wr);
            close_sock(listener);
            return Err(e);
        }
        let rd = accept(listener, core::ptr::null_mut(), core::ptr::null_mut());
        close_sock(listener);
        if rd == INVALID_SOCK {
            let e = uv_sock_errno();
            close_sock(wr);
            return Err(e);
        }
        let one: c_int = 1;
        let _ = setsockopt(
            wr,
            IPPROTO_TCP,
            TCP_NODELAY,
            &one as *const c_int as *const u8,
            4,
        );
        let _ = setsockopt(
            rd,
            IPPROTO_TCP,
            TCP_NODELAY,
            &one as *const c_int as *const u8,
            4,
        );
        if set_nonblocking(rd) != 0 || set_nonblocking(wr) != 0 {
            let e = uv_sock_errno();
            close_sock(rd);
            close_sock(wr);
            return Err(e);
        }
        Ok((rd, wr))
    }
}

/// # Safety
/// `s` is an open socket; `val` points to `len` readable bytes.
pub unsafe fn setsockopt_raw(
    s: RawSock,
    level: c_int,
    name: c_int,
    val: *const c_void,
    len: usize,
) -> c_int {
    #[cfg(unix)]
    // SAFETY: forwards to POSIX `setsockopt`.
    unsafe {
        if libc::setsockopt(s, level, name, val, len as SockLen) != 0 {
            return uv_sock_errno();
        }
        0
    }
    #[cfg(windows)]
    // SAFETY: forwards to WinSock2 `setsockopt`.
    unsafe {
        if windows_sys::Win32::Networking::WinSock::setsockopt(
            s,
            level,
            name,
            val as *const u8,
            // fits: the size of a socket option's value
            len as c_int,
        ) != 0
        {
            return uv_sock_errno();
        }
        0
    }
}

/// # Safety
/// `s` is an open socket. Returns `0` or negative libuv error code.
pub unsafe fn getsockopt_so_error(s: RawSock) -> c_int {
    let mut e: c_int = 0;
    let mut sz: SockLen = 4;
    #[cfg(unix)]
    // SAFETY: reads `SO_ERROR` into `e`.
    unsafe {
        libc::getsockopt(
            s,
            SOL_SOCKET,
            SO_ERROR,
            &mut e as *mut c_int as *mut c_void,
            &mut sz,
        );
        -e
    }
    #[cfg(windows)]
    // SAFETY: reads `SO_ERROR` into `e` and translates WSA error to `-errno`.
    unsafe {
        windows_sys::Win32::Networking::WinSock::getsockopt(
            s,
            SOL_SOCKET,
            SO_ERROR,
            &mut e as *mut c_int as *mut u8,
            &mut sz,
        );
        -wsa_to_errno(e)
    }
}

/// # Safety
/// `s` is an open socket and `addr` points to `len` readable bytes.
pub unsafe fn bind_raw(s: RawSock, addr: *const SockAddr, len: SockLen) -> c_int {
    #[cfg(unix)]
    // SAFETY: forwards to POSIX `bind`.
    unsafe {
        libc::bind(s, addr, len)
    }
    #[cfg(windows)]
    // SAFETY: forwards to WinSock2 `bind`.
    unsafe {
        windows_sys::Win32::Networking::WinSock::bind(s, addr, len)
    }
}

/// # Safety
/// `s` is an open socket and `addr` points to `len` readable bytes.
pub unsafe fn connect_raw(s: RawSock, addr: *const SockAddr, len: SockLen) -> c_int {
    #[cfg(unix)]
    // SAFETY: forwards to POSIX `connect`.
    unsafe {
        libc::connect(s, addr, len)
    }
    #[cfg(windows)]
    // SAFETY: forwards to WinSock2 `connect`.
    unsafe {
        windows_sys::Win32::Networking::WinSock::connect(s, addr, len)
    }
}

/// # Safety
/// `s` is an open socket.
pub unsafe fn listen_raw(s: RawSock, backlog: c_int) -> c_int {
    #[cfg(unix)]
    // SAFETY: forwards to POSIX `listen`.
    unsafe {
        libc::listen(s, backlog)
    }
    #[cfg(windows)]
    // SAFETY: forwards to WinSock2 `listen`.
    unsafe {
        windows_sys::Win32::Networking::WinSock::listen(s, backlog)
    }
}

/// # Safety
/// `s` is an open socket.
pub unsafe fn shutdown_wr_raw(s: RawSock) -> c_int {
    #[cfg(unix)]
    // SAFETY: forwards to POSIX `shutdown`.
    unsafe {
        libc::shutdown(s, SHUT_WR)
    }
    #[cfg(windows)]
    // SAFETY: forwards to WinSock2 `shutdown`.
    unsafe {
        windows_sys::Win32::Networking::WinSock::shutdown(s, SHUT_WR)
    }
}

/// # Safety
/// `s` is an open socket; `addr` and `len` are valid writable out-parameters.
pub unsafe fn sockname_raw(
    s: RawSock,
    peer: bool,
    addr: *mut SockAddr,
    len: *mut SockLen,
) -> c_int {
    #[cfg(unix)]
    // SAFETY: forwards to POSIX `getpeername`/`getsockname`.
    unsafe {
        if peer {
            libc::getpeername(s, addr, len)
        } else {
            libc::getsockname(s, addr, len)
        }
    }
    #[cfg(windows)]
    // SAFETY: forwards to WinSock2 `getpeername`/`getsockname`.
    unsafe {
        if peer {
            windows_sys::Win32::Networking::WinSock::getpeername(s, addr, len)
        } else {
            windows_sys::Win32::Networking::WinSock::getsockname(s, addr, len)
        }
    }
}

/// # Safety
/// `host`, `serv`, `hints`, and `res` satisfy `getaddrinfo`'s contract.
pub unsafe fn getaddrinfo_raw(
    host: *const c_char,
    serv: *const c_char,
    hints: *const AddrInfo,
    res: *mut *mut AddrInfo,
) -> c_int {
    ensure_winsock();
    #[cfg(unix)]
    // SAFETY: forwards to POSIX `getaddrinfo`.
    unsafe {
        libc::getaddrinfo(host, serv, hints, res)
    }
    #[cfg(windows)]
    // SAFETY: forwards to WinSock2 `getaddrinfo`.
    unsafe {
        windows_sys::Win32::Networking::WinSock::getaddrinfo(
            host as *const u8,
            serv as *const u8,
            hints,
            res,
        )
    }
}

/// # Safety
/// `res` was returned by `getaddrinfo_raw` and is freed once.
pub unsafe fn freeaddrinfo_raw(res: *mut AddrInfo) {
    #[cfg(unix)]
    // SAFETY: forwards to POSIX `freeaddrinfo`.
    unsafe {
        libc::freeaddrinfo(res);
    }
    #[cfg(windows)]
    // SAFETY: forwards to WinSock2 `freeaddrinfo`.
    unsafe {
        windows_sys::Win32::Networking::WinSock::freeaddrinfo(res);
    }
}

/// # Safety
/// `sa` has `len` readable bytes; `host`/`serv` have `hostlen`/`servlen` writable bytes.
pub unsafe fn getnameinfo_raw(
    sa: *const SockAddr,
    len: SockLen,
    host: *mut c_char,
    hostlen: u32,
    serv: *mut c_char,
    servlen: u32,
) -> c_int {
    ensure_winsock();
    #[cfg(unix)]
    // SAFETY: forwards to POSIX `getnameinfo`.
    unsafe {
        libc::getnameinfo(sa, len, host, hostlen, serv, servlen, 0)
    }
    #[cfg(windows)]
    // SAFETY: forwards to WinSock2 `getnameinfo`.
    unsafe {
        windows_sys::Win32::Networking::WinSock::getnameinfo(
            sa,
            len,
            host as *mut u8,
            hostlen,
            serv as *mut u8,
            servlen,
            0,
        )
    }
}
