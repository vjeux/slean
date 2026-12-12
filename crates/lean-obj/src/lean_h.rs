//! lean.h's `static inline` primitives that compiled Lean calls with no symbol to link against, as
//! Rust functions with lean.h's exact semantics, for code generated from Lean's IR (spec 016 FR53:
//! lean-abi-gen's `prim_more` writes calls of them).

use crate::{LArray, Nat, Obj, Value as _};

// lean.h's `size_t` is 64-bit on every target slean builds for: `UInt64.toUSize` is the identity.
const _: () = assert!(
    usize::BITS == 64,
    "slean assumes a 64-bit usize (lean.h's size_t)"
);

/// `lean_uint64_to_usize`: `(size_t)a`, the identity on a 64-bit target.
#[inline]
pub fn uint64_to_usize(a: u64) -> usize {
    a as usize
}

/// `lean_uint64_shift_right`: `a >> (b % 64)` (the amount taken modulo the width, as Lean's
/// `UInt64.shiftRight` is specified; Rust's `>>` would overflow on 64 and above).
#[inline]
pub fn uint64_shift_right(a: u64, b: u64) -> u64 {
    a >> (b % 64)
}

/// `lean_usize_dec_lt`: `a < b` as a `Bool` (`UInt8`).
#[inline]
pub fn usize_dec_lt(a: usize, b: usize) -> u8 {
    u8::from(a < b)
}

/// `lean_usize_dec_le`: `a ≤ b` as a `Bool` (`UInt8`).
#[inline]
pub fn usize_dec_le(a: usize, b: usize) -> u8 {
    u8::from(a <= b)
}

/// `lean_usize_land`: the bitwise and.
#[inline]
pub fn usize_land(a: usize, b: usize) -> usize {
    a & b
}

/// `lean_array_fget` (`Array.getInternal`, and `lean_array_fget_borrowed`): `a[i]`, the index in
/// bounds by the caller's proof (lean.h reads the slot unchecked; a violation panics here).
#[inline]
pub fn array_fget(a: &LArray<Obj>, i: &Nat) -> Obj {
    let i = i
        .to_u64()
        .and_then(|i| usize::try_from(i).ok())
        .expect("Array.getInternal: an index in bounds is a small Nat");
    a.get(i)
        .expect("Array.getInternal: the index is in bounds")
        .clone()
}

crate::import! {
    /// `lean_panic_fn` (Lean's `panicCore`): prints the message, returns the default.
    fn panic_fn(default: Obj, msg: crate::LString) -> Obj = "lean_panic_fn";
    /// `lean_panic_fn_borrowed` (`panicCore`'s extern: the default borrowed, the message owned).
    pub fn panic_fn_borrowed(default: &Obj, msg: crate::LString) -> Obj = "lean_panic_fn_borrowed";
    /// `lean_st_ref_take` (`ST.Prim.Ref.take`): the cell's value, moved out (the cell holds none
    /// until the caller puts one back, as `ST.Ref.modify` does).
    pub fn st_ref_take(r: &Obj) -> Obj = "lean_st_ref_take";
    /// `lean_string_utf8_extract` (`String.Pos.Raw.extract`): the bytes from `b` to `e`.
    pub fn string_utf8_extract(s: &Obj, b: &Obj, e: &Obj) -> Obj = "lean_string_utf8_extract";
    /// `lean_string_utf8_next_fast_cold`: the position after the character whose (non-ASCII)
    /// lead byte `c` is at `i`.
    fn string_utf8_next_fast_cold(i: usize, c: u8) -> Obj = "lean_string_utf8_next_fast_cold";
}

/// `lean_string_utf8_next_fast` (`String.Pos.next`, the position valid and not the end by the
/// caller's proof): one past an ASCII byte (the byte at the end being the terminating NUL), else
/// the runtime's cold path.
pub fn string_utf8_next_fast(s: &crate::LString, i: &Nat) -> Obj {
    let i = small_index(i).expect("String.Pos.next: a valid position is a small Nat");
    let c = s.as_str().as_bytes().get(i).copied().unwrap_or(0);
    if c & 0x80 == 0 {
        return Obj::boxed(i + 1);
    }
    string_utf8_next_fast_cold(i, c)
}

/// `lean_string_utf8_get_fast` (`String.decodeChar`, the position valid by the caller's proof):
/// the byte at `i` when it is ASCII, else the runtime's cold path
/// (`lean_string_utf8_get_fast_cold`): the UTF-8 sequence starting there, its continuation bytes
/// read within the string's size counted with its terminating NUL, an overlong, surrogate or
/// out-of-range sequence being the default character `'A'` (65).
pub fn string_utf8_get_fast(s: &crate::LString, i: &Nat) -> u32 {
    let b = s.as_str().as_bytes();
    // lean.h unboxes the index: a valid position is a small `Nat`.
    let i = small_index(i).expect("String.decodeChar: a valid position is a small Nat");
    // The bytes as lean.h reads them: the string's, then its NUL (`lean_string_size`).
    let size = b.len() + 1;
    let at = |k: usize| u32::from(b.get(k).copied().unwrap_or(0));
    let c = at(i);
    if c & 0x80 == 0 {
        return c;
    }
    if c & 0xe0 == 0xc0 && i + 1 < size {
        let r = ((c & 0x1f) << 6) | (at(i + 1) & 0x3f);
        if r >= 0x80 {
            return r;
        }
    }
    if c & 0xf0 == 0xe0 && i + 2 < size {
        let r = ((c & 0x0f) << 12) | ((at(i + 1) & 0x3f) << 6) | (at(i + 2) & 0x3f);
        if r >= 0x800 && !(0xD800..=0xDFFF).contains(&r) {
            return r;
        }
    }
    if c & 0xf8 == 0xf0 && i + 3 < size {
        let r = ((c & 0x07) << 18)
            | ((at(i + 1) & 0x3f) << 12)
            | ((at(i + 2) & 0x3f) << 6)
            | (at(i + 3) & 0x3f);
        if (0x10000..=0x10FFFF).contains(&r) {
            return r;
        }
    }
    'A' as u32
}

fn small_index(i: &Nat) -> Option<usize> {
    i.to_u64().and_then(|i| usize::try_from(i).ok())
}

/// `lean_nat_add`: the runtime's addition (a sum past the small range becomes a big `Nat`).
#[inline]
pub fn nat_add(a: &Nat, b: &Nat) -> Nat {
    a.add(b)
}

/// `lean_nat_mul`: the runtime's multiplication (a product past the small range becomes a big `Nat`).
#[inline]
pub fn nat_mul(a: &Nat, b: &Nat) -> Nat {
    a.mul(b)
}

/// `lean_nat_div`: the runtime's division (division by zero is zero; big operands take the
/// big-number path).
#[inline]
pub fn nat_div(a: &Nat, b: &Nat) -> Nat {
    a.div(b)
}

/// `lean_nat_mod`: the runtime's remainder (`a % 0 = a`; big operands take the big-number path).
#[inline]
pub fn nat_mod(a: &Nat, b: &Nat) -> Nat {
    a.modulo(b)
}

/// `lean_nat_shiftr`: the runtime's right shift (`a / 2^b`, no width).
#[inline]
pub fn nat_shiftr(a: &Nat, b: &Nat) -> Nat {
    a.shiftr(b)
}

/// `lean_nat_to_int` (`Int.ofNat`): the runtime's conversion (a big `Nat` becomes a big `Int`).
#[inline]
pub fn nat_to_int(a: &Nat) -> crate::Int {
    a.to_int()
}

/// `lean_string_utf8_byte_size` (`String.utf8ByteSize`): the string's size in UTF-8 bytes.
#[inline]
pub fn string_utf8_byte_size(s: &crate::LString) -> Nat {
    Nat::from_u64(s.as_str().len() as u64)
}

/// `lean_uint64_xor`.
#[inline]
pub fn uint64_xor(a: u64, b: u64) -> u64 {
    a ^ b
}

/// `lean_usize_shift_right`: `a >> (b % 64)` (`b % (sizeof(size_t) * 8)`).
#[inline]
pub fn usize_shift_right(a: usize, b: usize) -> usize {
    a >> (b % 64)
}

/// `lean_array_uget` and `lean_array_uget_borrowed` (`Array.uget`): `a[i]`, in bounds by the
/// caller's proof.
#[inline]
pub fn array_uget(a: &LArray<Obj>, i: usize) -> Obj {
    a.get(i)
        .expect("Array.uget: the index is in bounds")
        .clone()
}

/// `lean_array_fset` (`Array.set`): `a` with `a[i] := v`, in place when `a` is exclusive and a copy
/// otherwise (lean-obj's `LArray::set`); the index in bounds by the caller's proof.
pub fn array_fset(a: Obj, i: &Nat, v: Obj) -> Obj {
    let i = small_index(i).expect("Array.set: an index in bounds is a small Nat");
    LArray::<Obj>::from_obj(a).set(i, v).into_obj()
}

/// `lean_array_uset` (`Array.uset`): `a` with `a[i] := v`, in place when `a` is exclusive and a copy
/// otherwise; the index in bounds by the caller's proof.
pub fn array_uset(a: Obj, i: usize, v: Obj) -> Obj {
    LArray::<Obj>::from_obj(a).set(i, v).into_obj()
}

/// `lean_array_fswap` (`Array.swap`): `a` with `a[i]` and `a[j]` exchanged, in place when `a` is
/// exclusive and a copy otherwise; both indices in bounds by the caller's proofs.
pub fn array_fswap(a: Obj, i: &Nat, j: &Nat) -> Obj {
    let i = small_index(i).expect("Array.swap: an index in bounds is a small Nat");
    let j = small_index(j).expect("Array.swap: an index in bounds is a small Nat");
    let a = LArray::<Obj>::from_obj(a);
    let (vi, vj) = (
        a.get(i).expect("Array.swap: in bounds").clone(),
        a.get(j).expect("Array.swap: in bounds").clone(),
    );
    a.set(i, vj).set(j, vi).into_obj()
}

/// `lean_array_propagate_mark` (`Array.propagateMark xs ys`, which is `ys` in the logic): `ys`, given
/// `xs`'s linear mark (in place when `ys` is exclusive, else on a copy) when `xs` carries one.
pub fn array_propagate_mark(src: &Obj, dst: Obj) -> Obj {
    if LArray::<Obj>::cast_ref(src).is_marked_linear() {
        LArray::<Obj>::from_obj(dst).mark_linear().into_obj()
    } else {
        dst
    }
}

#[cfg(test)]
mod propagate_mark_tests {
    use super::*;
    use slean_rt_full as _;

    fn marked(a: &Obj) -> bool {
        LArray::<Obj>::cast_ref(a).is_marked_linear()
    }

    fn array(v: usize) -> Obj {
        LArray::<Obj>::from_vec(vec![Obj::boxed(v)]).into_obj()
    }

    /// spec 016 FR53: `Array.propagateMark xs ys` is `ys` itself when `xs` has no linear mark.
    #[test]
    fn propagate_mark_from_an_unmarked_source_is_the_destination() {
        let ys = array(2);
        let p = ys.as_raw();
        let r = array_propagate_mark(&array(1), ys);
        assert_eq!(r.as_raw(), p);
        assert!(!marked(&r));
    }

    /// spec 016 FR53: from a marked source, an exclusive destination is marked in place and a
    /// shared one on a copy, the other references keeping the unmarked original.
    #[test]
    fn propagate_mark_marks_an_exclusive_destination_in_place_and_a_shared_one_on_a_copy() {
        let xs = LArray::<Obj>::from_vec(vec![Obj::boxed(1)])
            .mark_linear()
            .into_obj();
        assert!(marked(&xs));
        let ys = array(2);
        let p = ys.as_raw();
        let r = array_propagate_mark(&xs, ys);
        assert_eq!(r.as_raw(), p);
        assert!(marked(&r));
        let zs = array(3);
        let shared = zs.clone();
        let r = array_propagate_mark(&xs, zs);
        assert_ne!(r.as_raw(), shared.as_raw());
        assert!(marked(&r));
        assert!(!marked(&shared));
        assert_eq!(
            LArray::<Obj>::cast_ref(&r).get(0).and_then(|o| o.unbox()),
            Some(3)
        );
    }
}

/// `lean_array_set` (`Array.set!`): `array_fset` in bounds, else `lean_array_set_panic`: Lean's
/// panic `Error: index out of bounds` and `a` unchanged.
pub fn array_set(a: Obj, i: &Nat, v: Obj) -> Obj {
    match small_index(i) {
        Some(j) if j < LArray::<Obj>::cast_ref(&a).len() => array_fset(a, i, v),
        _ => panic_fn(a, crate::LString::new("Error: index out of bounds")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR53: `UInt64.shiftRight` takes the amount modulo 64 (`lean_uint64_shift_right`).
    #[test]
    fn shift_right_takes_the_amount_mod_64() {
        assert_eq!(
            uint64_shift_right(0x8000_0000_0000_0000, 0),
            0x8000_0000_0000_0000
        );
        assert_eq!(uint64_shift_right(0x8000_0000_0000_0000, 63), 1);
        assert_eq!(
            uint64_shift_right(0x8000_0000_0000_0000, 64),
            0x8000_0000_0000_0000
        );
        assert_eq!(
            uint64_shift_right(0x8000_0000_0000_0000, 65),
            0x4000_0000_0000_0000
        );
        assert_eq!(uint64_shift_right(u64::MAX, u64::MAX), 1);
        assert_eq!(uint64_shift_right(u64::MAX, 128), u64::MAX);
    }

    /// spec 016 FR53: `UInt64.toUSize` is the identity on a 64-bit target (`lean_uint64_to_usize`),
    /// the top values included.
    #[test]
    fn to_usize_is_the_identity_on_64_bits() {
        assert_eq!(uint64_to_usize(0), 0);
        assert_eq!(uint64_to_usize(u64::MAX), usize::MAX);
        assert_eq!(uint64_to_usize(1 << 63), 1usize << 63);
    }

    /// spec 016 FR53: `USize.decLt`/`decLe` and `USize.land` on edge values.
    #[test]
    fn usize_comparisons_and_land() {
        assert_eq!(usize_dec_lt(0, 0), 0);
        assert_eq!(usize_dec_lt(0, usize::MAX), 1);
        assert_eq!(usize_dec_lt(usize::MAX, 0), 0);
        assert_eq!(usize_dec_le(usize::MAX, usize::MAX), 1);
        assert_eq!(usize_dec_le(1, 0), 0);
        assert_eq!(usize_land(usize::MAX, 0x1f), 0x1f);
        assert_eq!(usize_land(0b1010, 0b0110), 0b0010);
        assert_eq!(usize_land(usize::MAX, usize::MAX), usize::MAX);
    }
}

#[cfg(test)]
mod object_tests {
    use super::*;
    // The runtime's big-number entries the inline arithmetic calls.
    use slean_rt_full as _;

    /// spec 016 FR53: `Nat.add` promotes past the small range exactly as `lean_nat_add` does
    /// (2^63 − 1 + 1 and 2^64 − 1 + 1 on a 64-bit target).
    #[test]
    fn nat_add_promotes_past_the_small_range() {
        let max_small = Nat::from_u64((1u64 << 63) - 1);
        let one = Nat::from_u64(1);
        assert_eq!(nat_add(&max_small, &one).to_u64(), Some(1u64 << 63));
        let top = Nat::from_u64(u64::MAX);
        let s = nat_add(&top, &one);
        assert_eq!(s.to_u64(), None);
        assert_eq!(nat_add(&s, &Nat::from_u64(0)).to_u64(), None);
        assert_eq!(
            nat_add(&Nat::from_u64(2), &Nat::from_u64(3)).to_u64(),
            Some(5)
        );
    }

    /// spec 016 FR53: `UInt64.xor` and `USize.shiftRight` (the amount mod 64) on edge values.
    #[test]
    fn xor_and_usize_shift_right() {
        assert_eq!(uint64_xor(u64::MAX, 0x0f), u64::MAX ^ 0x0f);
        assert_eq!(usize_shift_right(1usize << 63, 63), 1);
        assert_eq!(usize_shift_right(1usize << 63, 64), 1usize << 63);
        assert_eq!(usize_shift_right(usize::MAX, 65), usize::MAX >> 1);
    }

    /// spec 016 FR53: `Array.set` updates an exclusive array in place and copies a shared one,
    /// leaving the shared original as it was; `Array.uget` and `Array.getInternal` read in bounds.
    #[test]
    fn array_set_copies_a_shared_array_and_gets_read() {
        let a = LArray::<Obj>::from_vec(vec![Obj::boxed(1), Obj::boxed(2)]).into_obj();
        let shared = a.clone();
        let b = array_fset(a, &Nat::from_u64(0), Obj::boxed(7));
        let b = LArray::<Obj>::from_obj(b);
        let shared = LArray::<Obj>::from_obj(shared);
        assert_eq!(b.get(0).and_then(|o| o.unbox()), Some(7));
        assert_eq!(shared.get(0).and_then(|o| o.unbox()), Some(1));
        assert_eq!(array_uget(&b, 1).unbox(), Some(2));
        assert_eq!(array_fget(&shared, &Nat::from_u64(1)).unbox(), Some(2));
        let u = array_uset(shared.clone().into_obj(), 1, Obj::boxed(5));
        assert_eq!(
            LArray::<Obj>::cast_ref(&u).get(1).and_then(|o| o.unbox()),
            Some(5)
        );
        assert_eq!(shared.get(1).and_then(|o| o.unbox()), Some(2));
        let c = array_set(b.into_obj(), &Nat::from_u64(1), Obj::boxed(9));
        assert_eq!(
            LArray::<Obj>::cast_ref(&c).get(1).and_then(|o| o.unbox()),
            Some(9)
        );
    }
}

#[cfg(test)]
mod more_object_tests {
    use super::*;
    // The runtime's big-number entries the inline arithmetic calls.
    use slean_rt_full as _;

    /// spec 016 FR53: `Nat.mul` and `Nat.shiftRight` past the small range, and `Int.ofNat` of a
    /// small and a big `Nat`, as the runtime computes them.
    #[test]
    fn nat_mul_shiftr_and_to_int_past_the_small_range() {
        let two32 = Nat::from_u64(1 << 32);
        let p = nat_mul(&two32, &two32);
        assert_eq!(p.to_u64(), None);
        assert_eq!(p.to_string(), "18446744073709551616");
        assert_eq!(nat_shiftr(&p, &Nat::from_u64(32)).to_u64(), Some(1 << 32));
        assert_eq!(nat_shiftr(&p, &Nat::from_u64(200)).to_u64(), Some(0));
        assert_eq!(
            nat_mul(&Nat::from_u64(6), &Nat::from_u64(7)).to_u64(),
            Some(42)
        );
        assert_eq!(nat_to_int(&Nat::from_u64(5)).to_i64(), Some(5));
        assert_eq!(nat_to_int(&p).to_i64(), None);
    }

    /// spec 016 FR53: `Nat.div` by zero is zero, `Nat.mod` by zero the dividend, and an operand at or past 2^64 takes the
    /// big-number path.
    #[test]
    fn nat_div_and_mod_by_zero_and_past_2_64() {
        assert_eq!(
            nat_div(&Nat::from_u64(7), &Nat::from_u64(0)).to_u64(),
            Some(0)
        );
        let two64 = nat_mul(&Nat::from_u64(1 << 32), &Nat::from_u64(1 << 32));
        assert_eq!(nat_div(&two64, &Nat::from_u64(0)).to_u64(), Some(0));
        assert_eq!(
            nat_div(&two64, &Nat::from_u64(1 << 32)).to_u64(),
            Some(1 << 32)
        );
        assert_eq!(nat_div(&Nat::from_u64(5), &two64).to_u64(), Some(0));
        assert_eq!(nat_div(&two64, &two64).to_u64(), Some(1));
        assert_eq!(
            nat_div(&Nat::from_u64(17), &Nat::from_u64(5)).to_u64(),
            Some(3)
        );
        assert_eq!(
            nat_mod(&Nat::from_u64(7), &Nat::from_u64(0)).to_u64(),
            Some(7)
        );
        assert_eq!(
            nat_mod(&Nat::from_u64(17), &Nat::from_u64(5)).to_u64(),
            Some(2)
        );
        assert_eq!(
            nat_mod(&two64, &Nat::from_u64(0)).to_string(),
            "18446744073709551616"
        );
        assert_eq!(nat_mod(&two64, &Nat::from_u64(3)).to_u64(), Some(1));
        assert_eq!(nat_mod(&Nat::from_u64(5), &two64).to_u64(), Some(5));
    }

    /// spec 016 FR53: `String.utf8ByteSize` counts bytes, not characters.
    #[test]
    fn utf8_byte_size_counts_bytes() {
        assert_eq!(
            string_utf8_byte_size(&crate::LString::new("")).to_u64(),
            Some(0)
        );
        assert_eq!(
            string_utf8_byte_size(&crate::LString::new("aé∀")).to_u64(),
            Some(6)
        );
    }
}

#[cfg(test)]
mod runtime_entry_tests {
    use super::*;
    // The runtime's string and reference entries.
    use slean_rt_full as _;

    crate::import! {
        /// `lean_string_utf8_get`: the checked read, the reference for the fast one.
        fn utf8_get(s: &Obj, i: &Obj) -> u32 = "lean_string_utf8_get";
        /// `lean_string_utf8_next`: the checked step, the reference for the fast one.
        fn utf8_next(s: &Obj, i: &Obj) -> Obj = "lean_string_utf8_next";
        /// `lean_st_ref_put` (`ST.Prim.Ref.set`), which takes an emptied cell.
        fn st_ref_put(r: &Obj, v: Obj) -> Obj = "lean_st_ref_put";
    }

    /// `String.decodeChar` (`lean_string_utf8_get_fast`) reads one-, two-, three- and four-byte
    /// characters, the terminating NUL at the end position, and the default `'A'` inside a
    /// sequence, as the runtime's checked read does at every byte position.
    #[test]
    fn decode_char_reads_as_the_runtime_at_every_byte() {
        let s = crate::LString::new("aé∀𝔸z");
        let at = |i: u64| string_utf8_get_fast(&s, &Nat::from_u64(i));
        assert_eq!(at(0), 'a' as u32);
        assert_eq!(at(1), 'é' as u32);
        assert_eq!(at(3), '∀' as u32);
        assert_eq!(at(6), '𝔸' as u32);
        assert_eq!(at(10), 'z' as u32);
        // Inside a sequence: a continuation byte leads nothing.
        assert_eq!(at(2), 'A' as u32);
        assert_eq!(at(7), 'A' as u32);
        // The end position reads the NUL.
        assert_eq!(at(11), 0);
        let so = s.clone().into_obj();
        for i in 0..11u64 {
            let n = Nat::from_u64(i);
            assert_eq!(at(i), utf8_get(&so, n.as_obj()), "byte {i}");
        }
    }

    /// `String.Pos.next` (`lean_string_utf8_next_fast`) steps over one-, two-, three- and
    /// four-byte characters as the runtime's checked step does, at every character boundary but
    /// the end.
    #[test]
    fn pos_next_steps_as_the_runtime() {
        let s = crate::LString::new("aé∀𝔸z");
        let so = s.clone().into_obj();
        for (i, n) in [(0u64, 1usize), (1, 3), (3, 6), (6, 10), (10, 11)] {
            let p = Nat::from_u64(i);
            assert_eq!(string_utf8_next_fast(&s, &p).unbox(), Some(n), "at {i}");
            assert_eq!(
                utf8_next(&so, p.as_obj()).unbox(),
                Some(n),
                "the runtime at {i}"
            );
        }
    }

    /// `ST.Prim.Ref.take` moves the cell's value out (its reference count unchanged: the cell
    /// gave its own), and the cell takes the next value put back.
    #[test]
    fn st_ref_take_moves_the_value_out() {
        let r = crate::monad::LeanRef::<crate::LString>::alloc(crate::LString::new("v"));
        let v = st_ref_take(r.as_obj());
        assert!(v.is_exclusive(), "the cell's own reference, moved out");
        assert_eq!(crate::LString::cast_ref(&v).as_str(), "v");
        st_ref_put(r.as_obj(), crate::LString::new("w").into_obj());
        assert_eq!(r.get().as_str(), "w");
    }

    /// `String.Pos.Raw.extract`: the bytes between two character positions, nothing when the
    /// start is not before the end, the rest when the end is past it.
    #[test]
    fn utf8_extract_between_positions() {
        let s = crate::LString::new("héllo").into_obj();
        let ex = |b: u64, e: u64| {
            let r = string_utf8_extract(&s, Nat::from_u64(b).as_obj(), Nat::from_u64(e).as_obj());
            crate::LString::cast_ref(&r).as_str().to_string()
        };
        assert_eq!(ex(0, 1), "h");
        assert_eq!(ex(1, 3), "é");
        assert_eq!(ex(3, 6), "llo");
        assert_eq!(ex(3, 100), "llo");
        assert_eq!(ex(3, 3), "");
        assert_eq!(ex(4, 2), "");
    }

    /// `panicCore` (`lean_panic_fn_borrowed`) returns the default, which stays the caller's.
    #[test]
    fn panic_returns_the_borrowed_default() {
        let d = crate::LString::new("default").into_obj();
        let r = panic_fn_borrowed(&d, crate::LString::new("lean_h test panic (expected)"));
        assert_eq!(crate::LString::cast_ref(&r).as_str(), "default");
        assert_eq!(crate::LString::cast_ref(&d).as_str(), "default");
    }
}
