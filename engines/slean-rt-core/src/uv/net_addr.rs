//! `Std.Net` addresses: conversions between Lean's `IPv4Addr` / `IPv6Addr` / `SocketAddress` and
//! socket addresses, text forms, and the network interfaces. Ported from
//! `src/runtime/uv/net_addr.cpp` (Lean 4, Apache 2.0). The entries and the object conversions are
//! safe Rust over `crate::frame` (`#[abi(frame)]`, spec 003 FR19); only the socket-address structs'
//! own reads and writes are unsafe.

use super::inet;
use super::net_os::{
    AF_INET, AF_INET6, SaFamily, SockAddr, SockAddrIn, SockAddrIn6, SockAddrStorage, SockLen,
    in4_bytes, in6_bytes, set_in4_bytes, set_in6_bytes,
};
use super::sys;
use crate::abi;
use crate::frame::{Borrowed, FromC, Owned};
use crate::lean::*;

/// `IPv4Addr` (4 boxed octets) as `in_addr` bytes (network order).
pub(crate) fn ipv4_to_bytes(a: Borrowed<'_>) -> [u8; 4] {
    let items = a.array_items();
    core::array::from_fn(|i| items[i].unbox() as u8)
}

/// `IPv6Addr` (8 boxed segments) as `in6_addr` bytes.
pub(crate) fn ipv6_to_bytes(a: Borrowed<'_>) -> [u8; 16] {
    let items = a.array_items();
    let mut b = [0u8; 16];
    for i in 0..8 {
        let seg = items[i].unbox() as u16;
        b[2 * i..2 * i + 2].copy_from_slice(&seg.to_be_bytes());
    }
    b
}

/// `in_addr` bytes as an `IPv4Addr`.
pub(crate) fn bytes_to_ipv4(b: &[u8]) -> Owned {
    Owned::array(
        b[..4]
            .iter()
            .map(|&x| Owned::boxed(usize::from(x)))
            .collect(),
    )
}

/// `in6_addr` bytes as an `IPv6Addr`.
pub(crate) fn bytes_to_ipv6(b: &[u8]) -> Owned {
    Owned::array(
        (0..8)
            .map(|i| Owned::boxed(usize::from(u16::from_be_bytes([b[2 * i], b[2 * i + 1]]))))
            .collect(),
    )
}

/// `IPAddr` (`v4` tag 0, `v6` tag 1): address family and bytes.
pub(crate) fn ip_addr_to_bytes(ip: Borrowed<'_>) -> (i32, Vec<u8>) {
    let inner = ip.field(0);
    if ip.ctor_tag() == Some(0) {
        (AF_INET, ipv4_to_bytes(inner).to_vec())
    } else {
        (AF_INET6, ipv6_to_bytes(inner).to_vec())
    }
}

/// Address bytes of `family` as an `IPAddr`.
pub(crate) fn bytes_to_ip_addr(family: i32, b: &[u8]) -> Owned {
    if family == AF_INET6 {
        Owned::ctor(1, vec![bytes_to_ipv6(b)], &[])
    } else {
        Owned::ctor(0, vec![bytes_to_ipv4(b)], &[])
    }
}

/// `{ addr, port }` of an `IPv4Addr` or `IPv6Addr`.
pub(crate) fn mk_socketaddress(ip: Owned, port: u16) -> Owned {
    Owned::ctor(0, vec![ip], &port.to_ne_bytes())
}

/// `SocketAddress` (`v4`/`v6` of `{ addr, port }`) as a socket address.
///
/// # Safety
/// `a` is a live `SocketAddress` (borrowed).
pub(crate) unsafe fn socket_address_to_sockaddr(a: b_lean_obj_arg) -> (SockAddrStorage, SockLen) {
    unsafe {
        let mut ss: SockAddrStorage = core::mem::zeroed();
        let sa = lean_ctor_get(a, 0);
        let ip = Borrowed::from_c(lean_ctor_get(sa, 0));
        let port = lean_ctor_get_uint16(sa, 8);
        if lean_ptr_tag(a) == 0 {
            let s = &mut *(&mut ss as *mut _ as *mut SockAddrIn);
            s.sin_family = AF_INET as SaFamily;
            set_in4_bytes(s, ipv4_to_bytes(ip));
            s.sin_port = port.to_be();
            (ss, core::mem::size_of::<SockAddrIn>() as SockLen)
        } else {
            let s = &mut *(&mut ss as *mut _ as *mut SockAddrIn6);
            s.sin6_family = AF_INET6 as SaFamily;
            set_in6_bytes(s, ipv6_to_bytes(ip));
            s.sin6_port = port.to_be();
            (ss, core::mem::size_of::<SockAddrIn6>() as SockLen)
        }
    }
}

/// A socket address as a Lean `SocketAddress`; `None` for families other than IPv4/IPv6.
///
/// # Safety
/// `sa` points to a socket address whose storage matches its family (a `sockaddr_in` or
/// `sockaddr_in6` for those families), and the runtime's allocator is set up.
pub(crate) unsafe fn sockaddr_to_socket_address(sa: *const SockAddr) -> Option<lean_obj_res> {
    // SAFETY: the caller's: `sa`'s family names its storage's struct.
    let (tag, part) = unsafe {
        match (*sa).sa_family as i32 {
            AF_INET => {
                let s = &*(sa as *const SockAddrIn);
                (
                    0,
                    mk_socketaddress(bytes_to_ipv4(&in4_bytes(s)), u16::from_be(s.sin_port)),
                )
            }
            AF_INET6 => {
                let s = &*(sa as *const SockAddrIn6);
                (
                    1,
                    mk_socketaddress(bytes_to_ipv6(&in6_bytes(s)), u16::from_be(s.sin6_port)),
                )
            }
            _ => return None,
        }
    };
    Some(Owned::ctor(tag, vec![part], &[]).into_raw())
}

/// `Std.Net.IPV4Addr.ofString (s : @& String) : Option IPV4Addr`
#[abi(frame)]
pub fn lean_uv_pton_v4(s: Borrowed<'_>) -> Owned {
    match s.c_str().map(|c| inet::uv_inet_pton4(c.to_bytes())) {
        Some(Ok(b)) => Owned::some(bytes_to_ipv4(&b)),
        _ => Owned::none(),
    }
}

/// `Std.Net.IPV4Addr.toString (addr : @& IPV4Addr) : String`
#[abi(frame)]
pub fn lean_uv_ntop_v4(a: Borrowed<'_>) -> Owned {
    let text = inet::uv_inet_ntop(AF_INET, &ipv4_to_bytes(a), 16).unwrap_or_default();
    Owned::string(text.as_bytes())
}

/// `Std.Net.IPV6Addr.ofString (s : @& String) : Option IPV6Addr` ([`ipv6_of_string`]).
#[abi(frame)]
pub fn lean_uv_pton_v6(s: Borrowed<'_>) -> Owned {
    match s.c_str().and_then(|c| ipv6_of_string(c.to_bytes())) {
        Some(a) => Owned::some(bytes_to_ipv6(&a)),
        None => Owned::none(),
    }
}

/// The address `s` writes, none for a string with a zone index (`%eth0`, uv/net_addr.cpp: libuv
/// would drop it and parse the rest).
fn ipv6_of_string(s: &[u8]) -> Option<[u8; 16]> {
    if s.contains(&b'%') {
        return None;
    }
    inet::uv_inet_pton6(s).ok()
}

/// `Std.Net.IPV6Addr.toString (addr : @& IPV6Addr) : String`
#[abi(frame)]
pub fn lean_uv_ntop_v6(a: Borrowed<'_>) -> Owned {
    let text = inet::uv_inet_ntop(AF_INET6, &ipv6_to_bytes(a), 46).unwrap_or_default();
    Owned::string(text.as_bytes())
}

/// `Std.Net.networkInterface : IO (Array InterfaceAddress)`
#[abi(frame)]
pub fn lean_uv_interface_addresses() -> Owned {
    crate::observe::outside();
    let Ok(list) = sys::interface_addresses() else {
        return Owned::io_invalid_argument("failed to get interface addresses");
    };
    let ifaces = list
        .iter()
        .map(|i| {
            let mac = i
                .phys_addr
                .iter()
                .map(|&b| Owned::boxed(usize::from(b)))
                .collect();
            // name, MAC, address, netmask; then whether it is internal
            Owned::ctor(
                0,
                vec![
                    Owned::string(&i.name),
                    Owned::array(mac),
                    bytes_to_ip_addr(i.family, &i.address),
                    bytes_to_ip_addr(i.family, &i.netmask),
                ],
                &[i.is_internal as u8],
            )
        })
        .collect();
    Owned::io_ok(Owned::array(ifaces))
}

#[cfg(test)]
mod tests {
    /// spec 036 FR3: v4.37's `IPv6Addr.ofString` refuses a zone index, which libuv would drop.
    #[test]
    fn ipv6_addresses_with_a_zone_index_are_refused() {
        assert!(super::ipv6_of_string(b"fe80::1").is_some());
        assert!(super::ipv6_of_string(b"fe80::1%eth0").is_none());
        assert!(super::ipv6_of_string(b"fe80::1%").is_none());
    }
}
