//! Port of Lake's `Lake.Build.Trace` (`src/lake/Lake/Build/Trace.lean`): hashes, modification
//! times and build traces, and the trace classes' generic combinators.
//!
//! Lake code never runs under a heartbeat budget, so the port follows the Lean source rather
//! than the compiled code's allocations, and its cross-check compares results and sharing only.
//! Results that are closures or monadic actions (the generic combinators and instance builders)
//! are not cross-checked: they are compared by address. Instances that are static objects in
//! Lean are the original's objects (`aliases`), as the porting framework does for every port.

use slean_leanobj::crosscheck::Shape;
use slean_leanobj::port;
use slean_rt::lean::*;

pub(crate) const MODULE: &str = "Lake.Build.Trace";

pub(crate) type Obj = *mut lean_object;

/// `Hash.nil`: 1723, the hash of `Name.anonymous`.
pub const NIL: u64 = 1723;

unsafe extern "C" {
    fn l_IO_FS_readBinFile(file: Obj) -> Obj;
    fn l_IO_FS_readFile(file: Obj) -> Obj;
    fn lean_io_metadata(file: Obj) -> Obj;
    fn l_String_toNat_x3f(s: Obj) -> Obj;
    fn l_Std_Format_bracket(l: Obj, f: Obj, r: Obj) -> Obj;
    fn l_Nat_reprFast(n: Obj) -> Obj;
    fn l_IO_FS_instOrdSystemTime_ord(a: Obj, b: Obj) -> u8;
    fn l_IO_FS_instBEqSystemTime_beq(a: Obj, b: Obj) -> u8;
    fn l_IO_FS_instReprSystemTime_repr(x: Obj, prec: Obj) -> Obj;
    fn l_IO_FS_instReprSystemTime_repr___redArg(x: Obj) -> Obj;
}

pub(crate) type F1 = unsafe extern "C" fn(Obj) -> Obj;

// ---- Lean values -----------------------------------------------------------------------------

pub(crate) unsafe fn bytes<'a>(s: Obj) -> &'a [u8] {
    unsafe { std::slice::from_raw_parts(lean_string_cstr(s), lean_string_size(s) - 1) }
}

pub(crate) unsafe fn mk_str(s: &[u8]) -> Obj {
    unsafe { lean_mk_string_from_bytes(s.as_ptr().cast(), s.len()) }
}

pub(crate) unsafe fn ctor1(tag: u32, a: Obj) -> Obj {
    unsafe {
        let r = lean_alloc_ctor(tag, 1, 0);
        lean_ctor_set(r, 0, a);
        r
    }
}

unsafe fn ctor2(tag: u32, a: Obj, b: Obj) -> Obj {
    unsafe {
        let r = lean_alloc_ctor(tag, 2, 0);
        lean_ctor_set(r, 0, a);
        lean_ctor_set(r, 1, b);
        r
    }
}

/// `some (Hash.mk h)`.
unsafe fn some_hash(h: u64) -> Obj {
    unsafe { ctor1(1, lean_box_uint64(h)) }
}

/// `Except.error (msg : String)`.
unsafe fn except_error(msg: &str) -> Obj {
    unsafe { ctor1(0, mk_str(msg.as_bytes())) }
}

/// `Except.ok (Hash.mk h)`.
unsafe fn except_ok_hash(h: u64) -> Obj {
    unsafe { ctor1(1, lean_box_uint64(h)) }
}

/// `Format.text s`.
pub(crate) unsafe fn text(s: &str) -> Obj {
    unsafe { ctor1(3, mk_str(s.as_bytes())) }
}

/// `Format.append a b`.
pub(crate) unsafe fn append(a: Obj, b: Obj) -> Obj {
    unsafe { ctor2(5, a, b) }
}

/// `(Format.nest n f).group`.
pub(crate) unsafe fn nest_group(n: i64, f: Obj) -> Obj {
    unsafe {
        let nest = ctor2(4, lean_int64_to_int(n), f);
        let g = lean_alloc_ctor(6, 1, 1);
        lean_ctor_set(g, 0, nest);
        *lean_ctor_scalar_cptr(g) = 0; // FlattenBehavior.allOrNone
        g
    }
}

// ---- Hash --------------------------------------------------------------------------------------

/// `Hash.mix`: `mixHash` (the runtime's `lean_uint64_mix_hash`).
pub fn mix(a: u64, b: u64) -> u64 {
    slean_rt::hash::hash(a, b)
}

/// `Hash.ofHex`: digits up to `'9'` count from `'0'`, bytes from `'a'` on from `'a' - 10`, the
/// rest from `'A' - 10`, in wrapping `UInt8`/`UInt64` arithmetic; no validation.
pub fn of_hex(s: &[u8]) -> u64 {
    s.iter().fold(0u64, |n, &c| {
        let d = if c <= 57 {
            c.wrapping_sub(48)
        } else if 97 <= c {
            c.wrapping_sub(87)
        } else {
            c.wrapping_sub(55)
        };
        n.wrapping_mul(16).wrapping_add(d as u64)
    })
}

/// `Hash.ofHex?`: 16 hex digits (as `isHex` counts them) or nothing.
pub fn of_hex_opt(s: &[u8]) -> Option<u64> {
    (s.len() == 16 && crate::util::string::is_hex(s)).then(|| of_hex(s))
}

/// `String.crlfToLf`: every `\r\n` becomes `\n`; `None` when there is none (the string itself).
pub fn crlf_to_lf(s: &[u8]) -> Option<Vec<u8>> {
    if !s.windows(2).any(|w| w == b"\r\n") {
        return None;
    }
    let mut out = Vec::with_capacity(s.len());
    let mut i = 0;
    while i < s.len() {
        if s[i] == b'\r' && s.get(i + 1) == Some(&b'\n') {
            i += 1;
            continue;
        }
        out.push(s[i]);
        i += 1;
    }
    Some(out)
}

/// `Hash.ofString`: `mix nil (hash s)`.
unsafe fn of_string(s: Obj) -> u64 {
    mix(NIL, unsafe { lean_string_hash(s) })
}

/// `Hash.ofText`: `ofString s.crlfToLf`.
unsafe fn of_text(s: Obj) -> u64 {
    unsafe {
        match crlf_to_lf(bytes(s)) {
            None => of_string(s),
            Some(t) => {
                let t = mk_str(&t);
                let h = of_string(t);
                lean_dec(t);
                h
            }
        }
    }
}

macro_rules! hash_fn {
    ($sym:ident, $boxed:ident, $name:literal, |$s:ident| $body:expr) => {
        /// # Safety
        /// Called by Lean with a borrowed argument.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $sym($s: Obj) -> u64 {
            type F = unsafe extern "C" fn(Obj) -> u64;
            if !port::enabled(MODULE) {
                return unsafe { port::original::<F>(stringify!($sym))($s) };
            }
            port::scalar(
                MODULE,
                $name,
                &[],
                || unsafe { $body },
                || unsafe { port::original::<F>(stringify!($sym))($s) },
            )
        }

        /// # Safety
        /// The boxed calling convention.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed($s: Obj) -> Obj {
            unsafe {
                let r = $sym($s);
                lean_dec($s);
                lean_box_uint64(r)
            }
        }
    };
}

hash_fn!(
    l_Lake_Hash_ofHex,
    l_Lake_Hash_ofHex___boxed,
    "Lake.Hash.ofHex",
    |s| of_hex(bytes(s))
);
hash_fn!(
    l_Lake_Hash_ofString,
    l_Lake_Hash_ofString___boxed,
    "Lake.Hash.ofString",
    |s| of_string(s)
);
hash_fn!(
    l_Lake_Hash_ofText,
    l_Lake_Hash_ofText___boxed,
    "Lake.Hash.ofText",
    |s| of_text(s)
);
hash_fn!(
    l_Lake_Hash_ofByteArray,
    l_Lake_Hash_ofByteArray___boxed,
    "Lake.Hash.ofByteArray",
    |b| mix(NIL, lean_byte_array_hash(b))
);
hash_fn!(
    l_Lake_Hash_ofNat,
    l_Lake_Hash_ofNat___boxed,
    "Lake.Hash.ofNat",
    |n| lean_uint64_of_nat(n)
);

/// `Hash.nil` and `instNilTrace` (`uint64_t` globals of the compiled module).
#[unsafe(no_mangle)]
pub static mut l_Lake_Hash_nil: u64 = NIL;
#[unsafe(no_mangle)]
pub static mut l_Lake_Hash_instNilTrace: u64 = NIL;

/// # Safety
/// Called by Lean.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Hash_mix(a: u64, b: u64) -> u64 {
    mix(a, b)
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Hash_mix___boxed(a: Obj, b: Obj) -> Obj {
    unsafe {
        let (x, y) = (lean_unbox_uint64(a), lean_unbox_uint64(b));
        lean_dec(a);
        lean_dec(b);
        lean_box_uint64(mix(x, y))
    }
}

/// `Hash.ofBool` (deprecated): `ofHashable b`, with `hash true = 11`, `hash false = 13`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Hash_ofBool(b: u8) -> u64 {
    mix(NIL, if b != 0 { 11 } else { 13 })
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Hash_ofBool___boxed(b: Obj) -> Obj {
    unsafe { lean_box_uint64(l_Lake_Hash_ofBool(lean_unbox(b) as u8)) }
}

/// `instDecidableEqHash` and its `decEq`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instDecidableEqHash_decEq(a: u64, b: u64) -> u8 {
    (a == b) as u8
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instDecidableEqHash(a: u64, b: u64) -> u8 {
    (a == b) as u8
}

unsafe fn dec_eq_boxed(a: Obj, b: Obj) -> Obj {
    unsafe {
        let r = lean_unbox_uint64(a) == lean_unbox_uint64(b);
        lean_dec(a);
        lean_dec(b);
        lean_box(r as usize)
    }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instDecidableEqHash_decEq___boxed(a: Obj, b: Obj) -> Obj {
    unsafe { dec_eq_boxed(a, b) }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instDecidableEqHash___boxed(a: Obj, b: Obj) -> Obj {
    unsafe { dec_eq_boxed(a, b) }
}

/// `Hash.ofHashable [Hashable α] (a : α)`: `mix nil (hash a)`; consumes the instance and `a`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Hash_ofHashable___redArg(inst: Obj, a: Obj) -> u64 {
    unsafe {
        let h = lean_apply_1(inst, a);
        let v = lean_unbox_uint64(h);
        lean_dec(h);
        mix(NIL, v)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Hash_ofHashable(_ty: Obj, inst: Obj, a: Obj) -> u64 {
    unsafe { l_Lake_Hash_ofHashable___redArg(inst, a) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Hash_ofHashable___redArg___boxed(inst: Obj, a: Obj) -> Obj {
    unsafe { lean_box_uint64(l_Lake_Hash_ofHashable___redArg(inst, a)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Hash_ofHashable___boxed(ty: Obj, inst: Obj, a: Obj) -> Obj {
    unsafe { lean_box_uint64(l_Lake_Hash_ofHashable(ty, inst, a)) }
}

/// `Hash.instHashable := ⟨Hash.val⟩`: the lambda's boxed entry point (other modules call it).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Hash_instHashable___lam__0___boxed(h: Obj) -> Obj {
    unsafe {
        let v = lean_unbox_uint64(h);
        lean_dec(h);
        lean_box_uint64(v)
    }
}

/// `pureHash [ComputeHash α Id] (a : α)`: the instance's hash, in `Id`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_pureHash___redArg(inst: Obj, a: Obj) -> u64 {
    unsafe {
        let h = lean_apply_1(inst, a);
        let v = lean_unbox_uint64(h);
        lean_dec(h);
        v
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_pureHash(_ty: Obj, inst: Obj, a: Obj) -> u64 {
    unsafe { l_Lake_pureHash___redArg(inst, a) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_pureHash___redArg___boxed(inst: Obj, a: Obj) -> Obj {
    unsafe { lean_box_uint64(l_Lake_pureHash___redArg(inst, a)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_pureHash___boxed(ty: Obj, inst: Obj, a: Obj) -> Obj {
    unsafe { lean_box_uint64(l_Lake_pureHash(ty, inst, a)) }
}

// ---- Hash as text and JSON -------------------------------------------------------------------

/// The `Hash → String` functions (`hex`, `toString`: 16 lower-case hex digits).
unsafe fn hex_obj(h: u64) -> Obj {
    unsafe { mk_str(crate::util::string::lower_hex_u64(h).as_bytes()) }
}

macro_rules! hex_fn {
    ($sym:ident, $boxed:ident, $name:literal, |$h:ident| $body:expr) => {
        /// # Safety
        /// Called by Lean.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $sym($h: u64) -> Obj {
            type F = unsafe extern "C" fn(u64) -> Obj;
            if !port::enabled(MODULE) {
                return unsafe { port::original::<F>(stringify!($sym))($h) };
            }
            port::object(
                MODULE,
                $name,
                Shape::Full,
                &[],
                || unsafe { $body },
                || unsafe { port::original::<F>(stringify!($sym))($h) },
            )
        }

        /// # Safety
        /// The boxed calling convention.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(h: Obj) -> Obj {
            unsafe {
                let v = lean_unbox_uint64(h);
                lean_dec(h);
                $sym(v)
            }
        }
    };
}

hex_fn!(
    l_Lake_Hash_hex,
    l_Lake_Hash_hex___boxed,
    "Lake.Hash.hex",
    |h| hex_obj(h)
);
hex_fn!(
    l_Lake_Hash_toString,
    l_Lake_Hash_toString___boxed,
    "Lake.Hash.toString",
    |h| hex_obj(h)
);
// `Hash.toJson`: `Json.str self.hex`.
hex_fn!(
    l_Lake_Hash_toJson,
    l_Lake_Hash_toJson___boxed,
    "Lake.Hash.toJson",
    |h| ctor1(3, hex_obj(h))
);
// The derived `Repr Hash`: `{ val := <decimal> }`.
hex_fn!(
    l_Lake_instReprHash_repr___redArg,
    l_Lake_instReprHash_repr___redArg___boxed,
    "Lake.instReprHash.repr",
    |h| repr_hash(h)
);

/// `Format.bracket "{ " (nil ++ "val" ++ " := " ++ (nest 7 (repr val)).group) " }"`.
unsafe fn repr_hash(h: u64) -> Obj {
    unsafe {
        let val = ctor1(3, l_Nat_reprFast(lean_uint64_to_nat(h)));
        let body = append(
            append(append(lean_box(0), text("val")), text(" := ")),
            nest_group(7, val),
        );
        l_Std_Format_bracket(mk_str(b"{ "), body, mk_str(b" }"))
    }
}

/// # Safety
/// Called by Lean with a borrowed precedence.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instReprHash_repr(h: u64, _prec: Obj) -> Obj {
    unsafe { l_Lake_instReprHash_repr___redArg(h) }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instReprHash_repr___boxed(h: Obj, prec: Obj) -> Obj {
    unsafe {
        let v = lean_unbox_uint64(h);
        lean_dec(h);
        let r = l_Lake_instReprHash_repr(v, prec);
        lean_dec(prec);
        r
    }
}

macro_rules! opt_fn {
    ($sym:ident, $boxed:ident, $name:literal, |$s:ident| $body:expr) => {
        /// # Safety
        /// Called by Lean with a borrowed string.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $sym($s: Obj) -> Obj {
            if !port::enabled(MODULE) {
                return unsafe { port::original::<F1>(stringify!($sym))($s) };
            }
            port::object(
                MODULE,
                $name,
                Shape::Full,
                &[],
                || unsafe { $body },
                || unsafe { port::original::<F1>(stringify!($sym))($s) },
            )
        }

        /// # Safety
        /// The boxed calling convention.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed($s: Obj) -> Obj {
            unsafe {
                let r = $sym($s);
                lean_dec($s);
                r
            }
        }
    };
}

unsafe fn opt_hash(h: Option<u64>) -> Obj {
    unsafe { h.map_or(lean_box(0), |h| some_hash(h)) }
}

opt_fn!(
    l_Lake_Hash_ofHex_x3f,
    l_Lake_Hash_ofHex_x3f___boxed,
    "Lake.Hash.ofHex?",
    |s| opt_hash(of_hex_opt(bytes(s)))
);
opt_fn!(
    l_Lake_Hash_ofString_x3f,
    l_Lake_Hash_ofString_x3f___boxed,
    "Lake.Hash.ofString?",
    |s| opt_hash(of_hex_opt(bytes(s)))
);
opt_fn!(
    l_Lake_Hash_ofJsonNumber_x3f,
    l_Lake_Hash_ofJsonNumber_x3f___boxed,
    "Lake.Hash.ofJsonNumber?",
    |n| of_json_number(n)
);

/// `Hash.ofJsonNumber?` on a borrowed `JsonNumber` (`mantissa : Int`, `exponent : Nat`).
unsafe fn of_json_number(n: Obj) -> Obj {
    unsafe {
        let mantissa = lean_ctor_get(n, 0);
        let exponent = lean_ctor_get(n, 1);
        let natural = lean_is_scalar(exponent)
            && lean_unbox(exponent) == 0
            && lean_int_dec_nonneg(mantissa) != 0;
        if !natural {
            return except_error("number is not a natural");
        }
        let m = lean_int_to_nat_obj(mantissa);
        // `mantissa.toNat < UInt64.size`.
        let fits = lean_is_scalar(m) || {
            let max = lean_uint64_to_nat(u64::MAX);
            let le = lean_nat_dec_le(m, max) != 0;
            lean_dec(max);
            le
        };
        let r = if fits {
            except_ok_hash(lean_uint64_of_nat(m))
        } else {
            except_error("number too big")
        };
        lean_dec(m);
        r
    }
}

/// `Int.toNat` of a non-negative `Int`, as a `Nat` object.
unsafe fn lean_int_to_nat_obj(i: Obj) -> Obj {
    unsafe {
        lean_inc(i);
        // A non-negative `Int` has `Nat`'s representation (scalar or big number).
        i
    }
}

/// `Hash.ofDecimal? (s : String)`: `s.toNat?.map ofNat`; consumes `s`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Hash_ofDecimal_x3f(s: Obj) -> Obj {
    const SYM: &str = "l_Lake_Hash_ofDecimal_x3f";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F1>(SYM)(s) };
    }
    port::object(
        MODULE,
        "Lake.Hash.ofDecimal?",
        Shape::Full,
        &[s],
        || unsafe {
            let n = l_String_toNat_x3f(s);
            if lean_is_scalar(n) {
                return n;
            }
            let v = lean_uint64_of_nat(lean_ctor_get(n, 0));
            lean_dec(n);
            some_hash(v)
        },
        || unsafe { port::original::<F1>(SYM)(s) },
    )
}

/// `Hash.fromJson? (json : Json)`; consumes `json`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Hash_fromJson_x3f(json: Obj) -> Obj {
    const SYM: &str = "l_Lake_Hash_fromJson_x3f";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F1>(SYM)(json) };
    }
    port::object(
        MODULE,
        "Lake.Hash.fromJson?",
        Shape::Full,
        &[json],
        || unsafe {
            let r = from_json(json);
            lean_dec(json);
            r
        },
        || unsafe { port::original::<F1>(SYM)(json) },
    )
}

unsafe fn from_json(json: Obj) -> Obj {
    unsafe {
        if lean_is_scalar(json) {
            return except_error("invalid hash: expected string or number");
        }
        match lean_obj_tag(json) {
            // `.str s`
            3 => {
                let s = bytes(lean_ctor_get(json, 0));
                if !crate::util::string::is_hex(s) {
                    except_error("invalid hash: expected hexadecimal string")
                } else if s.len() != 16 {
                    except_error("invalid hash: expected hexadecimal string of length 16")
                } else {
                    except_ok_hash(of_hex(s))
                }
            }
            // `.num n`: `ofJsonNumber? n |>.mapError (s!"invalid hash: {·}")`
            2 => {
                let r = of_json_number(lean_ctor_get(json, 0));
                if lean_obj_tag(r) == 1 {
                    return r;
                }
                let msg = bytes(lean_ctor_get(r, 0)).to_vec();
                lean_dec(r);
                let mut full = b"invalid hash: ".to_vec();
                full.extend_from_slice(&msg);
                ctor1(0, mk_str(&full))
            }
            _ => except_error("invalid hash: expected string or number"),
        }
    }
}

/// `Hash.load? (hashFile : FilePath) : BaseIO (Option Hash)`: the file's hash, or `none` when it
/// cannot be read or is not 16 hex digits.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Hash_load_x3f(file: Obj) -> Obj {
    checked_read("l_Lake_Hash_load_x3f", "Lake.Hash.load?", file, || unsafe {
        let r = l_IO_FS_readFile(file);
        if lean_obj_tag(r) != 0 {
            lean_dec(r);
            return lean_box(0);
        }
        let s = lean_ctor_get(r, 0);
        let h = opt_hash(of_hex_opt(bytes(s)));
        lean_dec(r);
        h
    })
}

/// # Safety
/// The boxed calling convention (the world is erased).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_Hash_load_x3f___boxed(file: Obj, _w: Obj) -> Obj {
    unsafe {
        let r = l_Lake_Hash_load_x3f(file);
        lean_dec(file);
        r
    }
}

// ---- Files -------------------------------------------------------------------------------------

/// Runs `read` on `file` and maps its contents through `hash` (IO, errors passed on).
unsafe fn file_hash(
    file: Obj,
    read: unsafe extern "C" fn(Obj) -> Obj,
    hash: unsafe fn(Obj) -> u64,
) -> Obj {
    unsafe {
        let r = read(file);
        if lean_obj_tag(r) != 0 {
            return r;
        }
        let h = hash(lean_ctor_get(r, 0));
        lean_dec(r);
        lean_io_result_mk_ok(lean_box_uint64(h))
    }
}

unsafe fn bin_hash(b: Obj) -> u64 {
    mix(NIL, unsafe { lean_byte_array_hash(b) })
}

/// `computeBinFileHash (file : FilePath) : IO Hash`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeBinFileHash(file: Obj) -> Obj {
    checked_read(
        "l_Lake_computeBinFileHash",
        "Lake.computeBinFileHash",
        file,
        || unsafe { file_hash(file, l_IO_FS_readBinFile, bin_hash) },
    )
}

/// `computeTextFileHash (file : FilePath) : IO Hash`: line endings normalized.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeTextFileHash(file: Obj) -> Obj {
    checked_read(
        "l_Lake_computeTextFileHash",
        "Lake.computeTextFileHash",
        file,
        || unsafe { file_hash(file, l_IO_FS_readFile, of_text) },
    )
}

/// A function of a borrowed path that only reads, cross-checked against the original (which
/// reads again).
fn checked_read(sym: &str, name: &str, file: Obj, rust: impl FnOnce() -> Obj) -> Obj {
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F1>(sym)(file) };
    }
    port::object(MODULE, name, Shape::Full, &[], rust, || unsafe {
        port::original::<F1>(sym)(file)
    })
}

/// `computeFileHash (file : FilePath) (text := false) : IO Hash`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeFileHash(file: Obj, text: u8) -> Obj {
    unsafe {
        if text != 0 {
            l_Lake_computeTextFileHash(file)
        } else {
            l_Lake_computeBinFileHash(file)
        }
    }
}

/// # Safety
/// The boxed calling convention (the world is erased).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeBinFileHash___boxed(file: Obj, _w: Obj) -> Obj {
    unsafe {
        let r = l_Lake_computeBinFileHash(file);
        lean_dec(file);
        r
    }
}

/// # Safety
/// The boxed calling convention (the world is erased).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeTextFileHash___boxed(file: Obj, _w: Obj) -> Obj {
    unsafe {
        let r = l_Lake_computeTextFileHash(file);
        lean_dec(file);
        r
    }
}

/// # Safety
/// The boxed calling convention (the world is erased).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_computeFileHash___boxed(file: Obj, text: Obj, _w: Obj) -> Obj {
    unsafe {
        let r = l_Lake_computeFileHash(file, lean_unbox(text) as u8);
        lean_dec(file);
        r
    }
}

/// `getFileMTime (file : FilePath) : IO MTime`: the `modified` time of the file's metadata.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_getFileMTime(file: Obj) -> Obj {
    checked_read(
        "l_Lake_getFileMTime",
        "Lake.getFileMTime",
        file,
        || unsafe {
            let r = lean_io_metadata(file);
            if lean_obj_tag(r) != 0 {
                return r;
            }
            let modified = lean_ctor_get(lean_ctor_get(r, 0), 1);
            lean_inc(modified);
            lean_dec(r);
            lean_io_result_mk_ok(modified)
        },
    )
}

/// # Safety
/// The boxed calling convention (the world is erased).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_getFileMTime___boxed(file: Obj, _w: Obj) -> Obj {
    unsafe {
        let r = l_Lake_getFileMTime(file);
        lean_dec(file);
        r
    }
}

// ---- MTime -------------------------------------------------------------------------------------

/// `MTime`'s `BEq`, `Ord` and `Repr` are `SystemTime`'s (`inferInstanceAs`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MTime_instBEq___aux__1(a: Obj, b: Obj) -> u8 {
    unsafe { l_IO_FS_instBEqSystemTime_beq(a, b) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MTime_instOrd___aux__1(a: Obj, b: Obj) -> u8 {
    unsafe { l_IO_FS_instOrdSystemTime_ord(a, b) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MTime_instRepr___aux__1(x: Obj, prec: Obj) -> Obj {
    unsafe { l_IO_FS_instReprSystemTime_repr(x, prec) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MTime_instRepr___aux__1___redArg(x: Obj) -> Obj {
    unsafe { l_IO_FS_instReprSystemTime_repr___redArg(x) }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MTime_instBEq___aux__1___boxed(a: Obj, b: Obj) -> Obj {
    unsafe {
        let r = l_Lake_MTime_instBEq___aux__1(a, b);
        lean_dec(a);
        lean_dec(b);
        lean_box(r as usize)
    }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MTime_instOrd___aux__1___boxed(a: Obj, b: Obj) -> Obj {
    unsafe {
        let r = l_Lake_MTime_instOrd___aux__1(a, b);
        lean_dec(a);
        lean_dec(b);
        lean_box(r as usize)
    }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MTime_instRepr___aux__1___boxed(x: Obj, prec: Obj) -> Obj {
    unsafe {
        let r = l_Lake_MTime_instRepr___aux__1(x, prec);
        lean_dec(prec);
        lean_dec(x);
        r
    }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MTime_instRepr___aux__1___redArg___boxed(x: Obj) -> Obj {
    unsafe {
        let r = l_Lake_MTime_instRepr___aux__1___redArg(x);
        lean_dec(x);
        r
    }
}

/// `Ordering.lt`, `.eq`, `.gt` as `compare` returns them.
const LT: u8 = 0;
const GT: u8 = 2;

/// `max a b` for `MTime` (`maxOfLe`: `if a ≤ b then b else a`), borrowed; the result is one of them.
pub(crate) unsafe fn max_mtime(a: Obj, b: Obj) -> Obj {
    unsafe {
        if l_IO_FS_instOrdSystemTime_ord(a, b) != GT {
            b
        } else {
            a
        }
    }
}

/// `MTime.checkUpToDate [GetMTime i] (info : i) (self : MTime) : BaseIO Bool`: whether `info` is
/// newer than `self`; `false` when its time cannot be read.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MTime_checkUpToDate___redArg(
    inst: Obj,
    info: Obj,
    this: Obj,
) -> u8 {
    unsafe {
        let r = lean_apply_2(inst, info, lean_box(0));
        if lean_obj_tag(r) != 0 {
            lean_dec(r);
            return 0;
        }
        let newer = l_IO_FS_instOrdSystemTime_ord(this, lean_ctor_get(r, 0)) == LT;
        lean_dec(r);
        newer as u8
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MTime_checkUpToDate(
    _i: Obj,
    inst: Obj,
    info: Obj,
    this: Obj,
) -> u8 {
    unsafe { l_Lake_MTime_checkUpToDate___redArg(inst, info, this) }
}

/// # Safety
/// The boxed calling convention (the world is erased).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MTime_checkUpToDate___redArg___boxed(
    inst: Obj,
    info: Obj,
    this: Obj,
    _w: Obj,
) -> Obj {
    unsafe {
        let r = l_Lake_MTime_checkUpToDate___redArg(inst, info, this);
        lean_dec(this);
        lean_box(r as usize)
    }
}

/// # Safety
/// The boxed calling convention (the world is erased).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MTime_checkUpToDate___boxed(
    i: Obj,
    inst: Obj,
    info: Obj,
    this: Obj,
    _w: Obj,
) -> Obj {
    unsafe {
        let r = l_Lake_MTime_checkUpToDate(i, inst, info, this);
        lean_dec(this);
        lean_box(r as usize)
    }
}

/// This file's entry points (see `trace_generic::entry_points`).
pub(crate) fn entry_points() -> Vec<*const ()> {
    vec![
        &raw const l_Lake_Hash_nil as *const (),
        &raw const l_Lake_Hash_instNilTrace as *const (),
        l_Lake_Hash_ofHex as *const (),
        l_Lake_Hash_ofHex___boxed as *const (),
        l_Lake_Hash_ofString as *const (),
        l_Lake_Hash_ofString___boxed as *const (),
        l_Lake_Hash_ofText as *const (),
        l_Lake_Hash_ofText___boxed as *const (),
        l_Lake_Hash_ofByteArray as *const (),
        l_Lake_Hash_ofByteArray___boxed as *const (),
        l_Lake_Hash_ofNat as *const (),
        l_Lake_Hash_ofNat___boxed as *const (),
        l_Lake_Hash_mix as *const (),
        l_Lake_Hash_mix___boxed as *const (),
        l_Lake_Hash_ofBool as *const (),
        l_Lake_Hash_ofBool___boxed as *const (),
        l_Lake_instDecidableEqHash_decEq as *const (),
        l_Lake_instDecidableEqHash as *const (),
        l_Lake_instDecidableEqHash_decEq___boxed as *const (),
        l_Lake_instDecidableEqHash___boxed as *const (),
        l_Lake_Hash_ofHashable___redArg as *const (),
        l_Lake_Hash_ofHashable as *const (),
        l_Lake_Hash_ofHashable___redArg___boxed as *const (),
        l_Lake_Hash_ofHashable___boxed as *const (),
        l_Lake_pureHash___redArg as *const (),
        l_Lake_Hash_instHashable___lam__0___boxed as *const (),
        l_Lake_pureHash as *const (),
        l_Lake_pureHash___redArg___boxed as *const (),
        l_Lake_pureHash___boxed as *const (),
        l_Lake_Hash_hex as *const (),
        l_Lake_Hash_hex___boxed as *const (),
        l_Lake_Hash_toString as *const (),
        l_Lake_Hash_toString___boxed as *const (),
        l_Lake_Hash_toJson as *const (),
        l_Lake_Hash_toJson___boxed as *const (),
        l_Lake_instReprHash_repr___redArg as *const (),
        l_Lake_instReprHash_repr___redArg___boxed as *const (),
        l_Lake_instReprHash_repr as *const (),
        l_Lake_instReprHash_repr___boxed as *const (),
        l_Lake_Hash_ofHex_x3f as *const (),
        l_Lake_Hash_ofHex_x3f___boxed as *const (),
        l_Lake_Hash_ofString_x3f as *const (),
        l_Lake_Hash_ofString_x3f___boxed as *const (),
        l_Lake_Hash_ofJsonNumber_x3f as *const (),
        l_Lake_Hash_ofJsonNumber_x3f___boxed as *const (),
        l_Lake_Hash_ofDecimal_x3f as *const (),
        l_Lake_Hash_fromJson_x3f as *const (),
        l_Lake_Hash_load_x3f as *const (),
        l_Lake_Hash_load_x3f___boxed as *const (),
        l_Lake_computeBinFileHash as *const (),
        l_Lake_computeBinFileHash___boxed as *const (),
        l_Lake_computeTextFileHash as *const (),
        l_Lake_computeTextFileHash___boxed as *const (),
        l_Lake_computeFileHash as *const (),
        l_Lake_computeFileHash___boxed as *const (),
        l_Lake_getFileMTime as *const (),
        l_Lake_getFileMTime___boxed as *const (),
        l_Lake_MTime_instBEq___aux__1 as *const (),
        l_Lake_MTime_instBEq___aux__1___boxed as *const (),
        l_Lake_MTime_instOrd___aux__1 as *const (),
        l_Lake_MTime_instOrd___aux__1___boxed as *const (),
        l_Lake_MTime_instRepr___aux__1 as *const (),
        l_Lake_MTime_instRepr___aux__1___boxed as *const (),
        l_Lake_MTime_instRepr___aux__1___redArg as *const (),
        l_Lake_MTime_instRepr___aux__1___redArg___boxed as *const (),
        l_Lake_MTime_checkUpToDate___redArg as *const (),
        l_Lake_MTime_checkUpToDate as *const (),
        l_Lake_MTime_checkUpToDate___redArg___boxed as *const (),
        l_Lake_MTime_checkUpToDate___boxed as *const (),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn of_hex_matches_lake() {
        // `Lake.Hash.ofHex` on these, evaluated by Lean v4.36.0.
        assert_eq!(of_hex(b"0123456789"), 0x0123456789);
        assert_eq!(of_hex(b"abcdeF"), 0xabcdef);
        assert_eq!(of_hex(b"ABCDEF"), 0xABCDEF);
        assert_eq!(of_hex(b"zz"), 595);
        assert_eq!(of_hex(b"!"), 241);
        assert_eq!(of_hex_opt(b"0123456789abcdef"), Some(81985529216486895));
        assert_eq!(of_hex_opt(b"0123456789ABCDEF"), None);
        assert_eq!(of_hex_opt(b"0123"), None);
        assert_eq!(unsafe { l_Lake_Hash_ofBool(1) }, 8507242618548079515);
    }

    #[test]
    fn crlf_matches_lean() {
        assert_eq!(crlf_to_lf(b"a\r\nb\rc\n"), Some(b"a\nb\rc\n".to_vec()));
        assert_eq!(crlf_to_lf(b"abc"), None);
        assert_eq!(crlf_to_lf(b"\r\n\r\n"), Some(b"\n\n".to_vec()));
    }
}
