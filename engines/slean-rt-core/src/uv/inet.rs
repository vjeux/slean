//! IP address text conversions: libuv's `uv_inet_ntop` / `uv_inet_pton` (`src/inet.c`, from ISC
//! BIND, libuv 1.48.0, MIT license), ported to Rust.

use super::{UV_EAFNOSUPPORT, UV_EINVAL, UV_ENOSPC};
use core::ffi::c_int;

const INET6_ADDRSTRLEN: usize = 46;

fn ntop4(src: &[u8; 4]) -> String {
    format!("{}.{}.{}.{}", src[0], src[1], src[2], src[3])
}

fn ntop6(src: &[u8; 16]) -> String {
    let mut words = [0u32; 8];
    for (i, &b) in src.iter().enumerate() {
        words[i / 2] |= (b as u32) << ((1 - (i % 2)) << 3);
    }
    // the longest run of zero words, for `::` shorthand
    let (mut best_base, mut best_len) = (-1i32, 0i32);
    let (mut cur_base, mut cur_len) = (-1i32, 0i32);
    for (i, &w) in words.iter().enumerate() {
        if w == 0 {
            if cur_base == -1 {
                // fits: one of eight words
                cur_base = i as i32;
                cur_len = 1;
            } else {
                cur_len += 1;
            }
        } else if cur_base != -1 {
            if best_base == -1 || cur_len > best_len {
                best_base = cur_base;
                best_len = cur_len;
            }
            cur_base = -1;
        }
    }
    if cur_base != -1 && (best_base == -1 || cur_len > best_len) {
        best_base = cur_base;
        best_len = cur_len;
    }
    if best_base != -1 && best_len < 2 {
        best_base = -1;
    }
    let mut s = String::new();
    let mut i = 0i32;
    while i < 8 {
        if best_base != -1 && i >= best_base && i < best_base + best_len {
            if i == best_base {
                s.push(':');
            }
            i += 1;
            continue;
        }
        if i != 0 {
            s.push(':');
        }
        // an encapsulated IPv4 address
        if i == 6
            && best_base == 0
            && (best_len == 6
                || (best_len == 7 && words[7] != 0x0001)
                || (best_len == 5 && words[5] == 0xffff))
        {
            s.push_str(&ntop4(src[12..16].try_into().unwrap()));
            return s;
        }
        s.push_str(&format!("{:x}", words[i as usize]));
        i += 1;
    }
    if best_base != -1 && best_base + best_len == 8 {
        s.push(':');
    }
    s
}

/// `uv_inet_ntop` for `AF_INET` (4 bytes) or `AF_INET6` (16 bytes), into a buffer of `size` bytes.
pub fn uv_inet_ntop(af: c_int, src: &[u8], size: usize) -> Result<String, c_int> {
    let s = match af {
        super::net_os::AF_INET => ntop4(src.try_into().map_err(|_| UV_EINVAL)?),
        super::net_os::AF_INET6 => ntop6(src.try_into().map_err(|_| UV_EINVAL)?),
        _ => return Err(UV_EAFNOSUPPORT),
    };
    // the text and its terminator must fit
    if s.len() >= size {
        return Err(UV_ENOSPC);
    }
    Ok(s)
}

fn pton4(src: &[u8]) -> Result<[u8; 4], c_int> {
    let mut tmp = [0u8; 4];
    let (mut saw_digit, mut octets, mut tp) = (false, 0, 0usize);
    for &ch in src {
        if ch.is_ascii_digit() {
            let nw = tmp[tp] as u32 * 10 + (ch - b'0') as u32;
            if saw_digit && tmp[tp] == 0 {
                return Err(UV_EINVAL);
            }
            if nw > 255 {
                return Err(UV_EINVAL);
            }
            tmp[tp] = nw as u8;
            if !saw_digit {
                octets += 1;
                if octets > 4 {
                    return Err(UV_EINVAL);
                }
                saw_digit = true;
            }
        } else if ch == b'.' && saw_digit {
            if octets == 4 {
                return Err(UV_EINVAL);
            }
            tp += 1;
            tmp[tp] = 0;
            saw_digit = false;
        } else {
            return Err(UV_EINVAL);
        }
    }
    if octets < 4 {
        return Err(UV_EINVAL);
    }
    Ok(tmp)
}

fn pton6(src: &[u8]) -> Result<[u8; 16], c_int> {
    let mut tmp = [0u8; 16];
    let (mut tp, endp) = (0usize, 16usize);
    let mut colonp: Option<usize> = None;
    let mut s = 0usize;
    // a leading `::` needs special handling
    if src.first() == Some(&b':') {
        s += 1;
        if src.get(s) != Some(&b':') {
            return Err(UV_EINVAL);
        }
    }
    let mut curtok = s;
    let mut seen_xdigits = 0;
    let mut val: u32 = 0;
    while s < src.len() {
        let ch = src[s];
        s += 1;
        if let Some(d) = (ch as char).to_digit(16) {
            val = (val << 4) | d;
            seen_xdigits += 1;
            if seen_xdigits > 4 {
                return Err(UV_EINVAL);
            }
            continue;
        }
        if ch == b':' {
            curtok = s;
            if seen_xdigits == 0 {
                if colonp.is_some() {
                    return Err(UV_EINVAL);
                }
                colonp = Some(tp);
                continue;
            } else if s == src.len() {
                return Err(UV_EINVAL);
            }
            if tp + 2 > endp {
                return Err(UV_EINVAL);
            }
            tmp[tp] = (val >> 8) as u8;
            tmp[tp + 1] = val as u8;
            tp += 2;
            seen_xdigits = 0;
            val = 0;
            continue;
        }
        if ch == b'.'
            && tp + 4 <= endp
            && let Ok(v4) = pton4(&src[curtok..])
        {
            tmp[tp..tp + 4].copy_from_slice(&v4);
            tp += 4;
            seen_xdigits = 0;
            break;
        }
        return Err(UV_EINVAL);
    }
    if seen_xdigits != 0 {
        if tp + 2 > endp {
            return Err(UV_EINVAL);
        }
        tmp[tp] = (val >> 8) as u8;
        tmp[tp + 1] = val as u8;
        tp += 2;
    }
    if let Some(c) = colonp {
        let n = tp - c;
        if tp == endp {
            return Err(UV_EINVAL);
        }
        for i in 1..=n {
            tmp[endp - i] = tmp[c + n - i];
            tmp[c + n - i] = 0;
        }
        tp = endp;
    }
    if tp != endp {
        return Err(UV_EINVAL);
    }
    Ok(tmp)
}

/// `uv_inet_pton(AF_INET, ..)`
pub fn uv_inet_pton4(src: &[u8]) -> Result<[u8; 4], c_int> {
    pton4(src)
}

/// `uv_inet_pton(AF_INET6, ..)`: a zone index (`%eth0`) is ignored.
pub fn uv_inet_pton6(src: &[u8]) -> Result<[u8; 16], c_int> {
    match src.iter().position(|&c| c == b'%') {
        Some(p) => {
            if p > INET6_ADDRSTRLEN - 1 {
                return Err(UV_EINVAL);
            }
            pton6(&src[..p])
        }
        None => pton6(src),
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    unsafe extern "C" {
        fn inet_pton(af: c_int, src: *const libc::c_char, dst: *mut libc::c_void) -> c_int;
        fn inet_ntop(
            af: c_int,
            src: *const libc::c_void,
            dst: *mut libc::c_char,
            size: libc::socklen_t,
        ) -> *const libc::c_char;
    }

    /// glibc's `inet_pton` / `inet_ntop` (the same ISC algorithm) as the oracle.
    fn glibc_pton(af: c_int, s: &str) -> Option<Vec<u8>> {
        let c = std::ffi::CString::new(s).unwrap();
        let mut buf = [0u8; 16];
        // SAFETY: `c` is NUL-terminated and `buf` has room for an IPv6 address.
        let r = unsafe { inet_pton(af, c.as_ptr(), buf.as_mut_ptr() as *mut libc::c_void) };
        (r == 1).then(|| buf[..if af == libc::AF_INET { 4 } else { 16 }].to_vec())
    }

    fn glibc_ntop(af: c_int, b: &[u8]) -> String {
        let mut out = [0 as libc::c_char; 64];
        // SAFETY: `b` holds an address of family `af` and `out` 64 bytes (more than
        // `INET6_ADDRSTRLEN`), which `inet_ntop` NUL-terminates.
        unsafe {
            inet_ntop(af, b.as_ptr() as *const libc::c_void, out.as_mut_ptr(), 64);
            core::ffi::CStr::from_ptr(out.as_ptr())
                .to_str()
                .unwrap()
                .to_string()
        }
    }

    // glibc's `inet_pton` is the reference (it rejects `01.2.3.4` as libuv does); Darwin's
    // accepts leading zeros, so the comparison holds on Linux only.
    #[cfg(target_os = "linux")]
    #[test]
    fn matches_glibc() {
        for s in [
            "::",
            "::1",
            "1::",
            "2001:db8:0:0:1:0:0:1",
            "2001:db8::1:0:0:1",
            "::ffff:1.2.3.4",
            "::1.2.3.4",
            "1:0:1:0:1:0:1:0",
            "0:0:1::",
            "fe80::abcd:ef01",
            "1:2:3:4:5:6:7:8",
            "1:2:3:4:5:6:7::",
            ":1",
            "1::2::3",
            "12345::",
            "1:2:3:4:5:6:7:8:9",
            "::ffff:1.2.3",
            "ABCD::ef",
            "::0:0:1",
        ] {
            let ours = uv_inet_pton6(s.as_bytes()).ok().map(|b| b.to_vec());
            assert_eq!(ours, glibc_pton(libc::AF_INET6, s), "pton6 {s}");
            if let Some(b) = ours {
                assert_eq!(
                    uv_inet_ntop(libc::AF_INET6, &b, 46).unwrap(),
                    glibc_ntop(libc::AF_INET6, &b),
                    "ntop6 {s}"
                );
            }
        }
        for s in [
            "1.2.3.4",
            "255.255.255.255",
            "0.0.0.0",
            "1.2.3",
            "01.2.3.4",
            "256.1.1.1",
            "1.2.3.4.5",
            "1..2.3",
        ] {
            let ours = uv_inet_pton4(s.as_bytes()).ok().map(|b| b.to_vec());
            assert_eq!(ours, glibc_pton(libc::AF_INET, s), "pton4 {s}");
            if let Some(b) = ours {
                assert_eq!(
                    uv_inet_ntop(libc::AF_INET, &b, 16).unwrap(),
                    glibc_ntop(libc::AF_INET, &b),
                    "ntop4 {s}"
                );
            }
        }
        // libuv ignores a zone index, glibc rejects it
        assert_eq!(
            uv_inet_pton6(b"fe80::1%eth0").unwrap(),
            uv_inet_pton6(b"fe80::1").unwrap()
        );
    }
}
