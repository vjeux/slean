//! Lean's numbers: [`Nat`] arithmetic and [`Int`], over the runtime's `lean_nat_*` and
//! `lean_int_*` (small numbers inline, big numbers through GMP-free bignums); every operation
//! takes its arguments borrowed and returns a new value, as Lean's do.

use crate::obj::{Obj, Value, sealed};
use slean_rt::lean::*;
use std::cmp::Ordering;

pub use crate::containers::Nat;

macro_rules! binop {
    ($ty:ident: $($name:ident => $f:ident),* $(,)?) => {$(
        pub fn $name(&self, other: &$ty) -> $ty {
            // SAFETY: the runtime function borrows both numbers and returns an owned one.
            $ty::from_obj(unsafe { Obj::from_raw($f(self.as_obj().as_raw(), other.as_obj().as_raw())) })
        }
    )*};
}

impl Nat {
    pub fn from_u64(n: u64) -> Nat {
        // SAFETY: returns an owned number (boxed when small).
        Nat::from_obj(unsafe { Obj::from_raw(lean_uint64_to_nat(n)) })
    }

    /// The value when it fits a `u64`.
    pub fn to_u64(&self) -> Option<u64> {
        if let Some(n) = self.as_obj().unbox() {
            return Some(n as u64);
        }
        (self.cmp(&Nat::from_u64(u64::MAX)) != Ordering::Greater).then(|| {
            // SAFETY: a number not above u64::MAX; the runtime reads it borrowed.
            unsafe { lean_uint64_of_nat(self.as_obj().as_raw()) }
        })
    }

    binop!(Nat: add => lean_nat_add, sub => lean_nat_sub, mul => lean_nat_mul, div => lean_nat_div, modulo => lean_nat_mod, gcd => lean_nat_gcd, land => lean_nat_land, lor => lean_nat_lor, lxor => lean_nat_lxor, shiftl => lean_nat_shiftl, shiftr => lean_nat_shiftr, pow => lean_nat_pow);

    pub fn is_zero(&self) -> bool {
        self.as_obj().unbox() == Some(0)
    }

    pub fn to_int(&self) -> Int {
        // SAFETY: lean_nat_to_int consumes its argument (`lean_obj_arg`; a big number comes back
        // as the same object), so it gets an owned reference of its own; returns an owned integer.
        Int::from_obj(unsafe { Obj::from_raw(lean_nat_to_int(self.clone().into_obj().into_raw())) })
    }
}

impl PartialEq for Nat {
    fn eq(&self, other: &Nat) -> bool {
        // SAFETY: borrows both numbers.
        unsafe { lean_nat_dec_eq(self.as_obj().as_raw(), other.as_obj().as_raw()) != 0 }
    }
}
impl Eq for Nat {}

impl PartialOrd for Nat {
    fn partial_cmp(&self, other: &Nat) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Nat {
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
    pub fn from_i64(n: i64) -> Int {
        // SAFETY: returns an owned integer (boxed when small).
        Int::from_obj(unsafe { Obj::from_raw(lean_int64_to_int(n)) })
    }

    pub fn of_nat(n: &Nat) -> Int {
        n.to_int()
    }

    /// The value of a small (boxed) integer, `None` for a big one. It calls no arithmetic, so the
    /// runtime's big-integer entries (slean-rt-std) can use it.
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

    pub fn neg(&self) -> Int {
        // SAFETY: borrows the integer, returns an owned one.
        Int::from_obj(unsafe { Obj::from_raw(lean_int_neg(self.obj.as_raw())) })
    }

    binop!(Int: add => lean_int_add, sub => lean_int_sub, mul => lean_int_mul, div => lean_int_div, modulo => lean_int_mod, ediv => lean_int_ediv, emod => lean_int_emod);

    /// `Int.natAbs`.
    pub fn nat_abs(&self) -> Nat {
        // SAFETY: borrows the integer, returns an owned natural number.
        Nat::from_obj(unsafe { Obj::from_raw(lean_nat_abs(self.obj.as_raw())) })
    }

    /// `Int.toNat` (0 for negative integers).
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
    /// Decimal digits (`Nat.repr`), big numbers included.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(n) = self.to_u64() {
            return write!(f, "{n}");
        }
        // Base 10^18 limbs, least significant first.
        let base = Nat::from_u64(1_000_000_000_000_000_000);
        let mut limbs = Vec::new();
        let mut n = self.clone();
        while n.to_u64().is_none() {
            limbs.push(n.modulo(&base).to_u64().unwrap_or_default());
            n = n.div(&base);
        }
        write!(f, "{}", n.to_u64().unwrap_or_default())?;
        for l in limbs.iter().rev() {
            write!(f, "{l:018}")?;
        }
        Ok(())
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

impl Nat {
    /// The little-endian 64-bit limbs of a big number (no leading zeros); `None` for a small
    /// (boxed) one.
    pub fn limbs(&self) -> Option<&[u64]> {
        let o = self.as_obj();
        if o.is_scalar() {
            return None;
        }
        // SAFETY: Lean v4.38 represents big numbers as `LeanScalarArray` (`elem_size == 1`,
        // 8-byte aligned payload of little-endian 64-bit limbs) living as long as `&self`.
        unsafe {
            let p = o.as_raw();
            assert!(
                lean_is_sarray(p) && lean_sarray_elem_size(p) == 1,
                "Nat: not a number: {o:?}"
            );
            let n = lean_sarray_size(p) / 8;
            Some(std::slice::from_raw_parts(
                lean_sarray_cptr(p) as *const u64,
                n,
            ))
        }
    }

    /// The number with these little-endian limbs: boxed when it is small, as Lean requires.
    pub fn from_limbs(limbs: &[u64]) -> Nat {
        let n = limbs.iter().rposition(|l| *l != 0).map_or(0, |i| i + 1);
        let limbs = &limbs[..n];
        match limbs {
            [] => return Nat::small(0),
            [l] if (*l as usize) <= LEAN_MAX_SMALL_NAT => return Nat::small(*l as usize),
            _ => {}
        }
        Nat::from_obj(alloc_mpz(false, limbs))
    }
}

/// A Lean v4.38 big-number scalar array (`elem_size = 1`, `8 * mag.len()` bytes plus one trailing
/// `1` byte when negative).
fn alloc_mpz(neg: bool, mag: &[u64]) -> Obj {
    let n = mag.len();
    assert!(
        n > 0 && mag[n - 1] != 0,
        "alloc_mpz: limbs must be trimmed and nonzero"
    );
    let sz = 8 * n + usize::from(neg);
    // SAFETY: a fresh `LeanScalarArray` of `sz` bytes (`elem_size = 1`), completely initialized
    // before it is wrapped in `Obj`.
    unsafe {
        let o = lean_alloc_sarray(1, sz, sz);
        let dst = lean_sarray_cptr(o);
        std::ptr::copy_nonoverlapping(mag.as_ptr() as *const u8, dst, 8 * n);
        if neg {
            *dst.add(8 * n) = 1;
        }
        Obj::from_raw(o)
    }
}

impl Int {
    /// The sign and little-endian magnitude limbs of a big integer; `None` for a small (boxed)
    /// one.
    pub fn parts(&self) -> Option<(bool, &[u64])> {
        let o = self.as_obj();
        if o.is_scalar() {
            return None;
        }
        // SAFETY: Lean v4.38 represents big `Int`s as `LeanScalarArray` (`elem_size == 1`):
        // `8 * nlimbs` little-endian bytes, plus a trailing `1` byte when negative (`size & 7 == 1`).
        unsafe {
            let p = o.as_raw();
            assert!(
                lean_is_sarray(p) && lean_sarray_elem_size(p) == 1,
                "Int: not a number: {o:?}"
            );
            let sz = lean_sarray_size(p);
            Some((
                (sz & 7) == 1,
                std::slice::from_raw_parts(lean_sarray_cptr(p) as *const u64, sz / 8),
            ))
        }
    }

    /// The integer with this sign and magnitude: trimmed, boxed in Lean's small range, zero
    /// without a sign (as the runtime's `int_of_limbs`).
    pub fn from_parts(neg: bool, mag: &[u64]) -> Int {
        let n = mag.iter().rposition(|l| *l != 0).map_or(0, |i| i + 1);
        let mag = &mag[..n];
        if n <= 1 {
            let m = mag.first().copied().unwrap_or(0) as i128;
            let v = if neg { -m } else { m };
            if LEAN_MIN_SMALL_INT as i128 <= v && v <= LEAN_MAX_SMALL_INT as i128 {
                return Int::from_i64(v as i64);
            }
        }
        Int::from_obj(alloc_mpz(neg, mag))
    }
}
