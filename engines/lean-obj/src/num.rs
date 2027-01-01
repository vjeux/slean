//! Lean's numbers: [`Nat`] arithmetic and [`Int`], over the runtime's `lean_nat_*` and
//! `lean_int_*` (small numbers inline, big numbers through GMP-free bignums); every operation
//! takes its arguments borrowed and returns a new value, as Lean's do.

use crate::obj::{Obj, Value, sealed};
use slean_base::mag::{bit_length, decimal_room, from_decimal_into, to_decimal, word_from_decimal};
use slean_base::number::{Cut, Integer, NatForm, Natural};
use slean_rt::lean::*;
use slean_rt::nat::Room;
use std::cmp::Ordering;

pub use crate::containers::Nat;

macro_rules! binop {
    ($ty:ident: $($name:ident => $f:ident),* $(,)?) => {$(
        #[inline]
        pub fn $name(&self, other: &$ty) -> $ty {
            // SAFETY: the runtime function borrows both numbers and returns an owned one.
            $ty::from_obj(unsafe { Obj::from_raw($f(self.as_obj().as_raw(), other.as_obj().as_raw())) })
        }
    )*};
}

impl Nat {
    #[inline]
    pub fn from_u64(n: u64) -> Nat {
        // SAFETY: returns an owned number (boxed when small).
        Nat::from_obj(unsafe { Obj::from_raw(lean_uint64_to_nat(n)) })
    }

    /// The value when it fits a `u64`. A number below 0 has none: unsafe code can cast an `Int` to `Nat`, and the low
    /// word of `-(2^64 - 1)` is 1's ([`Nat::low_u64`]).
    #[inline]
    pub fn to_u64(&self) -> Option<u64> {
        if let Some(n) = self.as_obj().unbox() {
            return Some(n as u64);
        }
        match Int::cast_ref(self.as_obj()).parts() {
            Some((false, limbs)) if limbs.len() < 2 => Some(limbs.first().copied().unwrap_or(0)),
            _ => None,
        }
    }

    /// Whether the number is below 0: an `Int` that unsafe code cast.
    pub fn is_below_zero(&self) -> bool {
        matches!(Int::cast_ref(self.as_obj()).parts(), Some((true, _)))
    }

    /// Whether it's the number that its digits say to Lean, too.
    #[inline]
    pub fn form(&self) -> NatForm {
        let of = |(below_zero, limbs): (bool, &[u64])| NatForm::of(below_zero, limbs);
        self.parts().map_or(NatForm::Leans, of)
    }

    /// The number that `digits` say in decimal: `None` if there is none, or another byte than a digit.
    #[inline]
    pub fn from_decimal(digits: &[u8]) -> Option<Nat> {
        match word_from_decimal(digits) {
            Some(n) => Some(Nat::from_u64(n)),
            None => {
                let n = decimal_room(digits)?;
                Some(Nat::written(n, |out| from_decimal_into(digits, out)))
            }
        }
    }

    /// The number modulo `2^64` (`UInt64.ofNat`).
    #[inline]
    pub fn low_u64(&self) -> u64 {
        // SAFETY: the runtime reads the number borrowed.
        unsafe { lean_uint64_of_nat(self.as_obj().as_raw()) }
    }

    /// How many bits the number has, from its highest set one down; 0 has none.
    pub fn bits(&self) -> u64 {
        match self.limbs() {
            Some(limbs) => bit_length(limbs) as u64,
            None => (u64::BITS - self.low_u64().leading_zeros()).into(),
        }
    }

    /// `Nat.testBit`
    pub fn bit(&self, i: usize) -> bool {
        match self.limbs() {
            Some(limbs) => slean_base::mag::bit(limbs, i),
            None => slean_base::mag::bit(&[self.low_u64()], i),
        }
    }

    /// How many of its bits are set.
    pub fn count_ones(&self) -> u64 {
        match self.limbs() {
            Some(limbs) => limbs.iter().map(|l| u64::from(l.count_ones())).sum(),
            None => self.low_u64().count_ones().into(),
        }
    }

    /// `Nat.log2 n`: the index of the highest set bit, 0 for 0.
    pub fn log2(&self) -> Nat {
        // SAFETY: the runtime function borrows the number and returns an owned one.
        Nat::from_obj(unsafe { Obj::from_raw(lean_nat_log2(self.as_obj().as_raw())) })
    }

    /// The number for what only compares it with counts of what is in memory.
    #[inline]
    pub fn cut(&self) -> Cut {
        Cut::new(self.to_small())
    }

    /// The number, or the largest `u64` for one that does not fit: a limit no count reaches.
    #[inline]
    pub fn saturating_u64(&self) -> u64 {
        let n = self.to_u64();
        n.unwrap_or(u64::MAX)
    }

    /// The number, or the largest `u32` for one that does not fit (`UInt32.ofNatClamp`).
    #[inline]
    pub fn saturating_u32(&self) -> u32 {
        let n = self.to_u64().and_then(|n| u32::try_from(n).ok());
        n.unwrap_or(u32::MAX)
    }

    binop!(Nat: add => lean_nat_add, sub => lean_nat_sub, mul => lean_nat_mul, div => lean_nat_div, modulo => lean_nat_mod, gcd => lean_nat_gcd, land => lean_nat_land, lor => lean_nat_lor, lxor => lean_nat_lxor, shiftl => lean_nat_shiftl, shiftr => lean_nat_shiftr, pow => lean_nat_pow);

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.as_obj().unbox() == Some(0)
    }

    #[inline]
    pub fn to_int(&self) -> Int {
        // SAFETY: lean_nat_to_int consumes its argument (`lean_obj_arg`; a big number comes back
        // as the same object), so it gets an owned reference of its own; returns an owned integer.
        Int::from_obj(unsafe { Obj::from_raw(lean_nat_to_int(self.clone().into_obj().into_raw())) })
    }
}

impl PartialEq for Nat {
    #[inline]
    fn eq(&self, other: &Nat) -> bool {
        // SAFETY: borrows both numbers.
        unsafe { lean_nat_dec_eq(self.as_obj().as_raw(), other.as_obj().as_raw()) != 0 }
    }
}
impl Eq for Nat {}

/// (Two that are equal have one hash. It's none of Lean's.)
impl std::hash::Hash for Nat {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.to_u64().hash(state);
    }
}

impl PartialOrd for Nat {
    #[inline]
    fn partial_cmp(&self, other: &Nat) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Nat {
    #[inline]
    fn cmp(&self, other: &Nat) -> Ordering {
        // SAFETY: borrows both numbers.
        let (lt, eq) = unsafe {
            (
                lean_nat_dec_lt(self.as_obj().as_raw(), other.as_obj().as_raw()) != 0,
                lean_nat_dec_eq(self.as_obj().as_raw(), other.as_obj().as_raw()) != 0,
            )
        };
        if lt {
            Ordering::Less
        } else if eq {
            Ordering::Equal
        } else {
            Ordering::Greater
        }
    }
}

/// A Lean `Int`: a boxed small integer or a big integer object.
#[repr(transparent)]
#[derive(Clone)]
pub struct Int {
    obj: Obj,
}

impl sealed::Sealed for Int {}
impl Value for Int {
    fn from_obj(o: Obj) -> Self {
        Int { obj: o }
    }
    fn as_obj(&self) -> &Obj {
        &self.obj
    }
    fn into_obj(self) -> Obj {
        self.obj
    }
}

impl Int {
    #[inline]
    pub fn from_i64(n: i64) -> Int {
        // SAFETY: returns an owned integer (boxed when small).
        Int::from_obj(unsafe { Obj::from_raw(lean_int64_to_int(n)) })
    }

    #[inline]
    pub fn of_nat(n: &Nat) -> Int {
        n.to_int()
    }

    /// The value of a small (boxed) integer, `None` for a big one. It calls no arithmetic, so the
    /// runtime's big-integer entries (slean-rt-std) can use it.
    #[inline]
    pub fn to_small(&self) -> Option<i64> {
        self.obj.is_scalar().then(|| {
            // SAFETY: a small integer, read from its boxed form.
            unsafe { lean_scalar_to_int64(self.obj.as_raw()) }
        })
    }

    /// The value when it fits an `i64`.
    pub fn to_i64(&self) -> Option<i64> {
        if let Some(v) = self.to_small() {
            return Some(v);
        }
        // A big integer (past Lean's 32-bit small range) read off its limbs, allocating nothing:
        // within i64's range when its magnitude is one limb up to 2^63 - 1, or 2^63 negated.
        let (neg, mag) = self.parts()?;
        let [m] = mag else {
            return None;
        };
        let v = if neg {
            0i128 - i128::from(*m)
        } else {
            i128::from(*m)
        };
        i64::try_from(v).ok()
    }

    #[inline]
    pub fn neg(&self) -> Int {
        // SAFETY: borrows the integer, returns an owned one.
        Int::from_obj(unsafe { Obj::from_raw(lean_int_neg(self.obj.as_raw())) })
    }

    binop!(Int: add => lean_int_add, sub => lean_int_sub, mul => lean_int_mul, div => lean_int_div, modulo => lean_int_mod, ediv => lean_int_ediv, emod => lean_int_emod);

    /// `Int.natAbs`.
    #[inline]
    pub fn nat_abs(&self) -> Nat {
        // SAFETY: borrows the integer, returns an owned natural number.
        Nat::from_obj(unsafe { Obj::from_raw(lean_nat_abs(self.obj.as_raw())) })
    }

    /// `Int.toNat` (0 for negative integers).
    #[inline]
    pub fn to_nat(&self) -> Nat {
        if self.cmp(&Int::from_i64(0)) == Ordering::Less {
            return Nat::small(0);
        }
        // SAFETY: a non-negative integer (lean_int_to_nat's precondition); lean_int_to_nat consumes
        // its argument (`lean_obj_arg`), so it gets an owned reference of its own; returns an owned
        // natural number.
        Nat::from_obj(unsafe { Obj::from_raw(lean_int_to_nat(self.clone().into_obj().into_raw())) })
    }

    /// `Int.gcd` (a natural number).
    #[inline]
    pub fn gcd(&self, other: &Int) -> Nat {
        self.nat_abs().gcd(&other.nat_abs())
    }
}

impl PartialEq for Int {
    fn eq(&self, other: &Int) -> bool {
        // SAFETY: borrows both integers.
        unsafe { lean_int_dec_eq(self.obj.as_raw(), other.obj.as_raw()) != 0 }
    }
}
impl Eq for Int {}

impl PartialOrd for Int {
    fn partial_cmp(&self, other: &Int) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Int {
    fn cmp(&self, other: &Int) -> Ordering {
        // SAFETY: borrows both integers.
        let (lt, eq) = unsafe {
            (
                lean_int_dec_lt(self.obj.as_raw(), other.obj.as_raw()) != 0,
                lean_int_dec_eq(self.obj.as_raw(), other.obj.as_raw()) != 0,
            )
        };
        if lt {
            Ordering::Less
        } else if eq {
            Ordering::Equal
        } else {
            Ordering::Greater
        }
    }
}

impl std::fmt::Debug for Nat {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.to_u64() {
            Some(n) => write!(f, "{n}"),
            None => write!(f, "Nat(big, {:?})", self.as_obj()),
        }
    }
}

impl std::fmt::Debug for Int {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.to_i64() {
            Some(n) => write!(f, "{n}"),
            None => write!(f, "Int(big, {:?})", self.as_obj()),
        }
    }
}

impl std::fmt::Display for Nat {
    /// Decimal digits (`Nat.repr`), big numbers included. (Of a number below zero, which `unsafe` code makes, that's the low
    /// word without its sign: `Nat.reprFast` takes what is less than `USize.size` for a `USize`.)
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.limbs() {
            Some(limbs) if self.is_below_zero() => write!(f, "{}", limbs[0]),
            Some(limbs) => f.write_str(&to_decimal(limbs)),
            None => write!(f, "{}", self.low_u64()),
        }
    }
}

/// spec 010 FR87: the digits of a number below zero, as `Nat.toDigits` has them: each `n % base` that isn't 0 is below zero
/// too, for which there's no digit but `*`.
fn no_digits(digits: &str) -> String {
    digits
        .chars()
        .map(|d| if d == '0' { d } else { '*' })
        .collect()
}

impl Nat {
    /// `Nat.toDigits 10`: the decimal digits, with a `*` for each that isn't 0 in a number below zero.
    pub fn to_digits(&self) -> String {
        match self.limbs() {
            Some(limbs) if self.is_below_zero() => no_digits(&to_decimal(limbs)),
            _ => self.to_string(),
        }
    }
}

impl std::fmt::LowerHex for Nat {
    /// Hexadecimal digits (`Nat.toDigits 16`), big numbers included.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Some([low @ .., top]) = self.limbs() else {
            return write!(f, "{:x}", self.low_u64());
        };
        let digits = low.iter().rev().map(|l| format!("{l:016x}"));
        let digits = std::iter::once(format!("{top:x}")).chain(digits);
        let below = self.is_below_zero();
        digits.into_iter().try_for_each(|d| match below {
            true => f.write_str(&no_digits(&d)),
            false => f.write_str(&d),
        })
    }
}

impl std::fmt::Display for Int {
    /// Decimal digits with a leading `-` for negatives (`Int.repr`).
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.cmp(&Int::from_i64(0)) == Ordering::Less {
            write!(f, "-")?;
        }
        write!(f, "{}", self.nat_abs())
    }
}

/// A big number's object (`mpz_object`, Lean v4.36.0's layout): the header, the limb count
/// allocated, the signed limb count, and the limbs (inline after the object on the heap, in the
/// region for compacted ones).
#[repr(C)]
struct MpzObject {
    header: lean_object,
    alloc: i32,
    size: i32,
    digits: *mut u64,
}

#[cold]
#[inline(never)]
fn not_a_number(o: &Obj) -> ! {
    panic!("a number is asked for, and this is none: {o:?}")
}

impl Nat {
    /// The little-endian 64-bit limbs of a big number (no leading zeros); `None` for a small
    /// (boxed) one.
    #[inline(always)]
    pub fn limbs(&self) -> Option<&[u64]> {
        parts(self.as_obj()).map(|(_, limbs)| limbs)
    }

    /// [`Nat::limbs`], and whether the number is below zero (spec 010 FR87).
    #[inline(always)]
    pub fn parts(&self) -> Option<(bool, &[u64])> {
        parts(self.as_obj())
    }

    /// The number with these little-endian limbs: boxed when it is small, as Lean requires.
    pub fn from_limbs(limbs: &[u64]) -> Nat {
        Nat::of_limbs(limbs, alloc_mpz)
    }

    /// [`Nat::from_limbs`] of a number that an import makes (spec 010 FR40): one that's no scalar says the size in its header that it has in a
    /// module's file, so that `ShareCommon.shareCommon'` never takes it for one that was worked out, as in Lean.
    pub fn imported(limbs: &[u64]) -> Nat {
        Nat::of_limbs(limbs, alloc_imported_mpz)
    }

    /// The number of at most `n` limbs that `write` puts, little-endian, into the room it's given, which has only zeros, and of which it says how many
    /// limbs it takes (the last one not 0).
    #[inline(always)]
    pub fn written(n: usize, write: impl FnOnce(&mut [u64]) -> usize) -> Nat {
        if n <= 2 {
            // (mostly a small one: no object to make and give back)
            let mut word = [0; 2];
            let k = write(&mut word[..n]);
            return Nat::from_limbs(&word[..k]);
        }
        let mut room = Room::new(n);
        let k = write(room.limbs());
        match room.limbs()[..k] {
            [] => Nat::small(0),
            [l] if l <= LEAN_MAX_SMALL_NAT as u64 => Nat::small(l as usize),
            _ => Nat::from_obj(finished(false, room, k, n)),
        }
    }

    /// [`Nat::written`] for what's an object in Lean's runtime however small it is ([`Nat::object_of`]).
    #[inline(always)]
    pub fn object_written(n: usize, write: impl FnOnce(&mut [u64]) -> usize) -> Nat {
        let mut room = Room::new(n);
        let k = write(room.limbs());
        Nat::from_obj(finished(false, room, k, n))
    }

    fn of_limbs(limbs: &[u64], alloc: fn(bool, &[u64]) -> Obj) -> Nat {
        let n = limbs.iter().rposition(|l| *l != 0).map_or(0, |i| i + 1);
        let limbs = &limbs[..n];
        match limbs {
            [] => return Nat::small(0),
            [l] if (*l as usize) <= LEAN_MAX_SMALL_NAT => return Nat::small(*l as usize),
            _ => {}
        }
        Nat::from_obj(alloc(false, limbs))
    }
}

impl Nat {
    /// spec 010 FR87: the number `i` where a `Nat` is asked for: one below zero is an object with that sign, as in Lean's
    /// runtime, which `unsafe` code makes of an `Int` and which goes on through the arithmetic there.
    pub fn with_sign(i: &Integer) -> Nat {
        match i.is_below_zero() {
            true => Nat::object_of(i),
            false => i.magnitude().into(),
        }
    }

    /// The number `i` as an object, however small it is: what a sum with a number below zero is in Lean's runtime
    /// (`mpz_to_nat_core`), where only numbers of 2^63 and more are objects otherwise.
    pub fn object_of(i: &Integer) -> Nat {
        Nat::object_with(i.is_below_zero(), i.magnitude().limbs())
    }

    /// The object that has just these limbs and this sign, as `unsafe` code or a module's file can have it, in whatever form ([`NatForm`]).
    pub fn object_with(below_zero: bool, limbs: &[u64]) -> Nat {
        // SAFETY: a new object, owned.
        Nat::from_obj(unsafe { Obj::from_raw(slean_rt::nat::alloc_mpz(below_zero, limbs)) })
    }

    /// spec 017 FR54: [`Nat::object_of`] of a number that a module's file has as an object, as an import finds it ([`Nat::imported`]). The file
    /// doesn't say whether it's a `Nat` or an `Int`, and an `Int` is an object from 2^31 on, where a `Nat` is a scalar up to 2^63.
    pub fn imported_object(i: &Integer) -> Nat {
        let n = Nat::object_of(i);
        // SAFETY: a new number, which only this has.
        unsafe { slean_rt::nat::mark_mpz_imported(n.as_obj().as_raw()) };
        n
    }
}

/// Whether the number that the object `o` is lies below zero, and its limbs; `None` for a boxed one.
#[inline(always)]
fn parts(o: &Obj) -> Option<(bool, &[u64])> {
    if o.is_scalar() {
        return None;
    }
    // SAFETY: the header's tag is read from a heap object; an MPZ object then has the mpz_object
    // layout, whose `digits` point at `|size|` limbs living as long as the object, which `o`
    // keeps alive; the sign is the size's.
    unsafe {
        let p = o.as_raw();
        if !lean_is_mpz(p) {
            not_a_number(o);
        }
        let m = p as *const MpzObject;
        let size = (*m).size;
        let limbs = std::slice::from_raw_parts((*m).digits, size.unsigned_abs() as usize);
        Some((size < 0, limbs))
    }
}

/// The object of the number that `write` puts into a room of `n` limbs, which has only zeros, and of which it says how many limbs it takes: computed where it
/// stays. (One that takes much less of its room gets an object of its own length.)
#[inline(always)]
fn finished(neg: bool, room: Room, k: usize, n: usize) -> Obj {
    if k + k / 4 + 1 < n {
        return shorter(neg, room, k);
    }
    // SAFETY: a new object, owned.
    unsafe { Obj::from_raw(room.number(neg, k)) }
}

#[cold]
#[inline(never)]
fn shorter(neg: bool, mut room: Room, k: usize) -> Obj {
    // SAFETY: a new object, owned.
    unsafe { Obj::from_raw(slean_rt::nat::alloc_mpz(neg, &room.limbs()[..k])) }
}

/// A heap MPZ object for nonzero trimmed limbs `mag`, negative when `neg`.
fn alloc_mpz(neg: bool, mag: &[u64]) -> Obj {
    assert!(
        mag.last().is_some_and(|&top| top != 0),
        "alloc_mpz: limbs must be trimmed and nonzero"
    );
    // SAFETY: a new object, owned.
    unsafe { Obj::from_raw(slean_rt::nat::alloc_mpz(neg, mag)) }
}

/// [`alloc_mpz`], with a compacted object's size in the header.
fn alloc_imported_mpz(neg: bool, mag: &[u64]) -> Obj {
    let o = alloc_mpz(neg, mag);
    // SAFETY: a new number, which only this has.
    unsafe { slean_rt::nat::mark_mpz_imported(o.as_raw()) };
    o
}

impl From<&Nat> for Natural {
    fn from(n: &Nat) -> Natural {
        match n.to_small() {
            Some(v) => v.into(),
            None => Natural::from_limbs(n.limbs().expect("a big number").to_vec()),
        }
    }
}

impl From<&Natural> for Nat {
    fn from(n: &Natural) -> Nat {
        Nat::from_limbs(n.limbs())
    }
}

impl From<&Int> for Integer {
    fn from(i: &Int) -> Integer {
        match i.to_small() {
            Some(v) => v.into(),
            None => {
                let (below_zero, limbs) = i.parts().expect("a big number");
                Integer::new(below_zero, Natural::from_limbs(limbs.to_vec()))
            }
        }
    }
}

impl From<&Integer> for Int {
    fn from(i: &Integer) -> Int {
        Int::from_parts(i.is_below_zero(), i.magnitude().limbs())
    }
}

impl Int {
    /// The sign and little-endian magnitude limbs of a big integer; `None` for a small (boxed)
    /// one.
    #[inline(always)]
    pub fn parts(&self) -> Option<(bool, &[u64])> {
        parts(self.as_obj())
    }

    /// The integer with this sign and magnitude: trimmed, boxed in Lean's small range, zero
    /// without a sign (as the runtime's `int_of_limbs`).
    pub fn from_parts(neg: bool, mag: &[u64]) -> Int {
        Int::of_parts(neg, mag, alloc_mpz)
    }

    /// The integer with this sign and the magnitude that `write` puts into its room ([`Nat::written`]).
    #[inline(always)]
    pub fn written(neg: bool, n: usize, write: impl FnOnce(&mut [u64]) -> usize) -> Int {
        let mut room = Room::new(n);
        let k = write(room.limbs());
        match room.limbs()[..k] {
            ref m @ ([] | [_]) if m.first().is_none_or(|&l| l <= 1 << 31) => {
                Int::from_parts(neg, m)
            }
            _ => Int::from_obj(finished(neg, room, k, n)),
        }
    }

    /// [`Int::from_parts`] of an integer that an import makes ([`Nat::imported`]).
    pub fn imported(neg: bool, mag: &[u64]) -> Int {
        Int::of_parts(neg, mag, alloc_imported_mpz)
    }

    fn of_parts(neg: bool, mag: &[u64], alloc: fn(bool, &[u64]) -> Obj) -> Int {
        let n = mag.iter().rposition(|l| *l != 0).map_or(0, |i| i + 1);
        let mag = &mag[..n];
        if n <= 1 {
            let m = mag.first().copied().unwrap_or(0) as i128;
            let v = if neg { -m } else { m };
            if LEAN_MIN_SMALL_INT as i128 <= v && v <= LEAN_MAX_SMALL_INT as i128 {
                return Int::from_i64(v as i64);
            }
        }
        Int::from_obj(alloc(neg, mag))
    }
}
