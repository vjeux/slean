//! `Std.Net` addresses: conversions between Lean's `IPv4Addr` / `IPv6Addr` / `SocketAddress` and
//! socket addresses, text forms, and the network interfaces. Ported from
//! `src/runtime/uv/net_addr.cpp` (Lean 4, Apache 2.0).

use super::inet;
use super::sys;
use crate::abi;
use crate::lean::*;
use crate::string::{mk_string, mk_string_from_bytes};

/// `IPv4Addr` (4 boxed octets) as `in_addr` bytes (network order).
///
/// # Safety
/// `a` is a live `IPv4Addr` (an array of 4 boxed octets).
pub(crate) unsafe fn ipv4_to_bytes(a: b_lean_obj_arg) -> [u8; 4] {
    let mut b = [0u8; 4];
    for (i, x) in b.iter_mut().enumerate() {
        *x = unsafe { lean_unbox(lean_array_get_core(a, i)) } as u8;
    }
    b
}

/// `IPv6Addr` (8 boxed segments) as `in6_addr` bytes.
///
/// # Safety
/// `a` is a live `IPv6Addr` (an array of 8 boxed segments).
pub(crate) unsafe fn ipv6_to_bytes(a: b_lean_obj_arg) -> [u8; 16] {
    let mut b = [0u8; 16];
    for i in 0..8 {
        let seg = unsafe { lean_unbox(lean_array_get_core(a, i)) } as u16;
        b[2 * i..2 * i + 2].copy_from_slice(&seg.to_be_bytes());
    }
    b
}

/// # Safety
/// The runtime's allocator is set up.
pub(crate) unsafe fn bytes_to_ipv4(b: &[u8]) -> lean_obj_res {
    unsafe {
        let mut r = lean_alloc_array(0, 4);
        for &x in &b[..4] {
            r = lean_array_push(r, lean_box(x as usize));
        }
        r
    }
}

/// # Safety
/// The runtime's allocator is set up.
pub(crate) unsafe fn bytes_to_ipv6(b: &[u8]) -> lean_obj_res {
    unsafe {
        let mut r = lean_alloc_array(0, 8);
        for i in 0..8 {
            r = lean_array_push(
                r,
                lean_box(u16::from_be_bytes([b[2 * i], b[2 * i + 1]]) as usize),
            );
        }
        r
    }
}

/// `IPAddr` (`v4` tag 0, `v6` tag 1): address family and bytes.
///
/// # Safety
/// `ip` is a live `IPAddr` (borrowed).
pub(crate) unsafe fn ip_addr_to_bytes(ip: b_lean_obj_arg) -> (i32, Vec<u8>) {
    unsafe {
        let inner = lean_ctor_get(ip, 0);
        if lean_ptr_tag(ip) == 0 {
            (libc::AF_INET, ipv4_to_bytes(inner).to_vec())
        } else {
            (libc::AF_INET6, ipv6_to_bytes(inner).to_vec())
        }
    }
}

/// # Safety
/// The runtime's allocator is set up.
pub(crate) unsafe fn bytes_to_ip_addr(family: i32, b: &[u8]) -> lean_obj_res {
    unsafe {
        let (tag, part) = if family == libc::AF_INET6 {
            (1, bytes_to_ipv6(b))
        } else {
            (0, bytes_to_ipv4(b))
        };
        let r = lean_alloc_ctor(tag, 1, 0);
        lean_ctor_set(r, 0, part);
        r
    }
}

/// # Safety
/// The runtime's allocator is set up; `ip` is an owned `IPv4Addr` or `IPv6Addr`, which moves into
/// the result.
pub(crate) unsafe fn mk_socketaddress(ip: lean_obj_arg, port: u16) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(0, 1, 2);
        lean_ctor_set(r, 0, ip);
        lean_ctor_set_uint16(r, 8, port);
        r
    }
}

/// `SocketAddress` (`v4`/`v6` of `{ addr, port }`) as a socket address.
///
/// # Safety
/// `a` is a live `SocketAddress` (borrowed).
pub(crate) unsafe fn socket_address_to_sockaddr(
    a: b_lean_obj_arg,
) -> (libc::sockaddr_storage, libc::socklen_t) {
    unsafe {
        let mut ss: libc::sockaddr_storage = core::mem::zeroed();
        let sa = lean_ctor_get(a, 0);
        let ip = lean_ctor_get(sa, 0);
        let port = lean_ctor_get_uint16(sa, 8);
        if lean_ptr_tag(a) == 0 {
            let s = &mut *(&mut ss as *mut _ as *mut libc::sockaddr_in);
            s.sin_family = libc::AF_INET as libc::sa_family_t;
            s.sin_addr.s_addr = u32::from_ne_bytes(ipv4_to_bytes(ip));
            s.sin_port = port.to_be();
            (
                ss,
                core::mem::size_of::<libc::sockaddr_in>() as libc::socklen_t,
            )
        } else {
            let s = &mut *(&mut ss as *mut _ as *mut libc::sockaddr_in6);
            s.sin6_family = libc::AF_INET6 as libc::sa_family_t;
            s.sin6_addr.s6_addr = ipv6_to_bytes(ip);
            s.sin6_port = port.to_be();
            (
                ss,
                core::mem::size_of::<libc::sockaddr_in6>() as libc::socklen_t,
            )
        }
    }
}

/// A socket address as a Lean `SocketAddress`; `None` for families other than IPv4/IPv6.
///
/// # Safety
/// `sa` points to a socket address whose storage matches its family (a `sockaddr_in` or
/// `sockaddr_in6` for those families), and the runtime's allocator is set up.
pub(crate) unsafe fn sockaddr_to_socket_address(sa: *const libc::sockaddr) -> Option<lean_obj_res> {
    unsafe {
        let (tag, part) = match (*sa).sa_family as i32 {
            libc::AF_INET => {
                let s = &*(sa as *const libc::sockaddr_in);
                (
                    0,
                    mk_socketaddress(
                        bytes_to_ipv4(&s.sin_addr.s_addr.to_ne_bytes()),
                        u16::from_be(s.sin_port),
                    ),
                )
            }
            libc::AF_INET6 => {
                let s = &*(sa as *const libc::sockaddr_in6);
                (
                    1,
                    mk_socketaddress(
                        bytes_to_ipv6(&s.sin6_addr.s6_addr),
                        u16::from_be(s.sin6_port),
                    ),
                )
            }
            _ => return None,
        };
        let r = lean_alloc_ctor(tag, 1, 0);
        lean_ctor_set(r, 0, part);
        Some(r)
    }
}

/// `Std.Net.IPV4Addr.ofString (s : @& String) : Option IPV4Addr`
///
/// # Safety
/// `s` is a live string object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_pton_v4(s: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let Some(c) = super::c_str(s) else {
            return lean_box(0);
        };
        match inet::uv_inet_pton4(c.to_bytes()) {
            Ok(b) => super::mk_option_some(bytes_to_ipv4(&b)),
            Err(_) => lean_box(0),
        }
    }
}

/// `Std.Net.IPV4Addr.toString (addr : @& IPV4Addr) : String`
///
/// # Safety
/// `a` is a live `IPv4Addr` (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_ntop_v4(a: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        mk_string(&inet::uv_inet_ntop(libc::AF_INET, &ipv4_to_bytes(a), 16).unwrap_or_default())
    }
}

/// `Std.Net.IPV6Addr.ofString (s : @& String) : Option IPV6Addr`
///
/// # Safety
/// `s` is a live string object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_pton_v6(s: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let Some(c) = super::c_str(s) else {
            return lean_box(0);
        };
        match inet::uv_inet_pton6(c.to_bytes()) {
            Ok(b) => super::mk_option_some(bytes_to_ipv6(&b)),
            Err(_) => lean_box(0),
        }
    }
}

/// `Std.Net.IPV6Addr.toString (addr : @& IPV6Addr) : String`
///
/// # Safety
/// `a` is a live `IPv6Addr` (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_ntop_v6(a: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        mk_string(&inet::uv_inet_ntop(libc::AF_INET6, &ipv6_to_bytes(a), 46).unwrap_or_default())
    }
}

/// `Std.Net.networkInterface : IO (Array InterfaceAddress)`
///
/// # Safety
/// None beyond the runtime's (Lean's `IO` ABI).
#[abi]
pub unsafe extern "C-unwind" fn lean_uv_interface_addresses() -> lean_obj_res {
    unsafe {
        let Ok(list) = sys::interface_addresses() else {
            return lean_io_result_mk_error(crate::io::lean_mk_io_error_invalid_argument(
                libc::EINVAL as u32,
                mk_string("failed to get interface addresses"),
            ));
        };
        let mut arr = lean_alloc_array(0, list.len());
        for i in &list {
            let iface = lean_alloc_ctor(0, 4, 1);
            lean_ctor_set(iface, 0, mk_string_from_bytes(&i.name));
            let mut mac = lean_alloc_array(0, 6);
            for &b in &i.phys_addr {
                mac = lean_array_push(mac, lean_box(b as usize));
            }
            lean_ctor_set(iface, 1, mac);
            lean_ctor_set_uint8(iface, 32, i.is_internal as u8);
            lean_ctor_set(iface, 2, bytes_to_ip_addr(i.family, &i.address));
            lean_ctor_set(iface, 3, bytes_to_ip_addr(i.family, &i.netmask));
            arr = lean_array_push(arr, iface);
        }
        lean_io_result_mk_ok(arr)
    }
}
