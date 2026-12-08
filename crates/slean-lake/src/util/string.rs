//! Port of Lake's `Lake.Util.String` (`src/lake/Lake/Util/String.lean`): ASCII padding, hex
//! checks and hex formatting.
//!
//! Lake code never runs under a heartbeat budget, so the port follows the Lean source rather
//! than the compiled code's allocations, and its cross-check compares results and sharing only.

use slean_leanobj::crosscheck::Shape;
use slean_leanobj::port;
use slean_rt::lean::*;

const MODULE: &str = "Lake.Util.String";

type Obj = *mut lean_object;

unsafe extern "C" {
    /// `Nat.repr`'s compiled implementation (`toString` on `Nat`).
    fn l_Nat_reprFast(n: Obj) -> Obj;
}

/// The bytes of a Lean string (without its terminating NUL).
unsafe fn bytes<'a>(s: Obj) -> &'a [u8] {
    unsafe { std::slice::from_raw_parts(lean_string_cstr(s), lean_string_size(s) - 1) }
}

/// `len - s.lengthAssumingAscii` for a `len` that fits a scalar; `None` for a big `len`, whose
/// padding no machine can hold (the original is left to fail on it).
unsafe fn pad_count(s: Obj, len: Obj) -> Option<usize> {
    if !lean_is_scalar(len) {
        return None;
    }
    Some(lean_unbox(len).saturating_sub(unsafe { bytes(s) }.len()))
}

/// `c` as UTF-8.
fn utf8(c: u32) -> Vec<u8> {
    char::from_u32(c)
        .map(|c| c.to_string().into_bytes())
        .unwrap_or_default()
}

/// `lpadAscii s c len := "".pushn c (len - s.lengthAssumingAscii) ++ s`, given the count.
unsafe fn lpad(s: Obj, c: u32, n: usize) -> Obj {
    let c = utf8(c);
    let s = unsafe { bytes(s) };
    let mut out = Vec::with_capacity(c.len() * n + s.len());
    for _ in 0..n {
        out.extend_from_slice(&c);
    }
    out.extend_from_slice(s);
    unsafe { lean_mk_string_from_bytes(out.as_ptr().cast(), out.len()) }
}

/// `Lake.lpadAscii (s : @& String) (c : Char) (len : @& Nat) : String`.
///
/// # Safety
/// Called by Lean with a borrowed `String`, a `Char` and a borrowed `Nat`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_lpadAscii(s: Obj, c: u32, len: Obj) -> Obj {
    type F = unsafe extern "C" fn(Obj, u32, Obj) -> Obj;
    const SYM: &str = "l_Lake_lpadAscii";
    let n = unsafe { pad_count(s, len) };
    if !port::enabled(MODULE) || n.is_none() {
        return unsafe { port::original::<F>(SYM)(s, c, len) };
    }
    port::object(
        MODULE,
        "Lake.lpadAscii",
        Shape::Full,
        &[],
        || unsafe { lpad(s, c, n.unwrap()) },
        || unsafe { port::original::<F>(SYM)(s, c, len) },
    )
}

/// # Safety
/// The boxed calling convention: every argument owned and boxed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_lpadAscii___boxed(s: Obj, c: Obj, len: Obj) -> Obj {
    unsafe {
        let r = l_Lake_lpadAscii(s, lean_unbox(c) as u32, len);
        lean_dec(len);
        lean_dec(s);
        r
    }
}

/// `rpadAscii s c len := s.pushn c (len - s.lengthAssumingAscii)`: pushes onto `s` (in place when
/// it is exclusive), which it consumes.
unsafe fn rpad(s: Obj, c: u32, n: usize) -> Obj {
    let mut s = s;
    for _ in 0..n {
        s = unsafe { lean_string_push(s, c) };
    }
    s
}

/// `Lake.rpadAscii (s : String) (c : Char) (len : @& Nat) : String`.
///
/// # Safety
/// Called by Lean with an owned `String`, a `Char` and a borrowed `Nat`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_rpadAscii(s: Obj, c: u32, len: Obj) -> Obj {
    type F = unsafe extern "C" fn(Obj, u32, Obj) -> Obj;
    const SYM: &str = "l_Lake_rpadAscii";
    let n = unsafe { pad_count(s, len) };
    if !port::enabled(MODULE) || n.is_none() {
        return unsafe { port::original::<F>(SYM)(s, c, len) };
    }
    port::object(
        MODULE,
        "Lake.rpadAscii",
        Shape::Full,
        &[s],
        || unsafe { rpad(s, c, n.unwrap()) },
        || unsafe { port::original::<F>(SYM)(s, c, len) },
    )
}

/// # Safety
/// The boxed calling convention: every argument owned and boxed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_rpadAscii___boxed(s: Obj, c: Obj, len: Obj) -> Obj {
    unsafe {
        let r = l_Lake_rpadAscii(s, lean_unbox(c) as u32, len);
        lean_dec(len);
        r
    }
}

/// `Lake.zpad (n : Nat) (len : @& Nat) : String := lpadAscii (toString n) '0' len`.
///
/// # Safety
/// Called by Lean with an owned `Nat` and a borrowed `Nat`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_zpad(n: Obj, len: Obj) -> Obj {
    type F = unsafe extern "C" fn(Obj, Obj) -> Obj;
    const SYM: &str = "l_Lake_zpad";
    if !port::enabled(MODULE) || !lean_is_scalar(len) {
        return unsafe { port::original::<F>(SYM)(n, len) };
    }
    port::object(
        MODULE,
        "Lake.zpad",
        Shape::Full,
        &[n],
        || unsafe {
            let s = l_Nat_reprFast(n);
            let k = pad_count(s, len).unwrap();
            let r = lpad(s, '0' as u32, k);
            lean_dec(s);
            r
        },
        || unsafe { port::original::<F>(SYM)(n, len) },
    )
}

/// # Safety
/// The boxed calling convention: every argument owned and boxed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_zpad___boxed(n: Obj, len: Obj) -> Obj {
    unsafe {
        let r = l_Lake_zpad(n, len);
        lean_dec(len);
        r
    }
}

/// `isHex`, with Lake's branches as written: a byte up to `'9'` must be a digit, one up to `'f'`
/// a lower-case letter `a`-`f`, and the `'F'` branch after them is unreachable, so upper-case
/// letters are not hex.
pub fn is_hex(s: &[u8]) -> bool {
    s.iter().all(|&c| {
        if c <= 57 {
            48 <= c
        } else if c <= 102 {
            97 <= c
        } else {
            false
        }
    })
}

/// `Lake.isHex (s : @& String) : Bool`.
///
/// # Safety
/// Called by Lean with a borrowed `String`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_isHex(s: Obj) -> u8 {
    type F = unsafe extern "C" fn(Obj) -> u8;
    const SYM: &str = "l_Lake_isHex";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F>(SYM)(s) };
    }
    port::scalar(
        MODULE,
        "Lake.isHex",
        &[],
        || is_hex(unsafe { bytes(s) }) as u8,
        || unsafe { port::original::<F>(SYM)(s) },
    )
}

/// # Safety
/// The boxed calling convention: every argument owned and boxed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_isHex___boxed(s: Obj) -> Obj {
    unsafe {
        let r = l_Lake_isHex(s);
        lean_dec(s);
        lean_box(r as usize)
    }
}

/// `lowerHexUInt64`: the 16 lower-case hex digits of `n`, most significant first.
pub fn lower_hex_u64(n: u64) -> String {
    format!("{n:016x}")
}

/// `Lake.lowerHexUInt64 (n : UInt64) : String`.
///
/// # Safety
/// Called by Lean with a `UInt64`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_lowerHexUInt64(n: u64) -> Obj {
    type F = unsafe extern "C" fn(u64) -> Obj;
    const SYM: &str = "l_Lake_lowerHexUInt64";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F>(SYM)(n) };
    }
    port::object(
        MODULE,
        "Lake.lowerHexUInt64",
        Shape::Full,
        &[],
        || {
            let s = lower_hex_u64(n);
            unsafe { lean_mk_string_from_bytes(s.as_ptr().cast(), s.len()) }
        },
        || unsafe { port::original::<F>(SYM)(n) },
    )
}

/// # Safety
/// The boxed calling convention: every argument owned and boxed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_lowerHexUInt64___boxed(n: Obj) -> Obj {
    unsafe {
        let v = lean_unbox_uint64(n);
        lean_dec(n);
        l_Lake_lowerHexUInt64(v)
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lake_Util_String, meta_initialize_Lake_Util_String, initialize_Lake_Util_String;
    imports: [
        Init_Data_ToString_Basic: runtime_initialize_Init_Data_ToString_Basic, initialize_Init_Data_ToString_Basic,
        Init_Data_UInt_Lemmas: runtime_initialize_Init_Data_UInt_Lemmas, initialize_Init_Data_UInt_Lemmas,
        Init_Data_String_Basic: runtime_initialize_Init_Data_String_Basic, initialize_Init_Data_String_Basic,
        Init_Data_Nat_Fold: runtime_initialize_Init_Data_Nat_Fold, initialize_Init_Data_Nat_Fold,
        Init_Data_String_Length: runtime_initialize_Init_Data_String_Length, initialize_Init_Data_String_Length,
    ];
    globals: [];
    aliases: [];
    runtime: |_| {
        port::without_heartbeat_budget(MODULE);
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lake_lpadAscii as *const (),
        l_Lake_lpadAscii___boxed as *const (),
        l_Lake_rpadAscii as *const (),
        l_Lake_rpadAscii___boxed as *const (),
        l_Lake_zpad as *const (),
        l_Lake_zpad___boxed as *const (),
        l_Lake_isHex as *const (),
        l_Lake_isHex___boxed as *const (),
        l_Lake_lowerHexUInt64 as *const (),
        l_Lake_lowerHexUInt64___boxed as *const (),
        runtime_initialize_Lake_Util_String as *const (),
        meta_initialize_Lake_Util_String as *const (),
        initialize_Lake_Util_String as *const (),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn is_hex_matches_lake() {
        // `Lake.isHex` on these, evaluated by Lean v4.36.0 (upper case is not hex there).
        for (s, expected) in [
            ("0123456789abcdef", true),
            ("", true),
            ("ABC", false),
            ("abcg", false),
            ("12 3", false),
            ("ff00", true),
        ] {
            assert_eq!(is_hex(s.as_bytes()), expected, "{s}");
        }
    }

    #[test]
    fn lower_hex_matches_lake() {
        assert_eq!(lower_hex_u64(0x0123456789abcdef), "0123456789abcdef");
        assert_eq!(lower_hex_u64(0), "0000000000000000");
        assert_eq!(lower_hex_u64(u64::MAX), "ffffffffffffffff");
    }
}
