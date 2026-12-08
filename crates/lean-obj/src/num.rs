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

    binop!(Nat: add => lean_nat_add, sub => lean_nat_sub, mul => lean_nat_mul, div => lean_nat_div, modulo => lean_nat_mod, gcd => lean_nat_gcd);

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

    /// The value when it fits an `i64`.
    pub fn to_i64(&self) -> Option<i64> {
        let min = Int::from_i64(i64::MIN);
        let max = Int::from_i64(i64::MAX);
        if self.cmp(&min) == Ordering::Less || self.cmp(&max) == Ordering::Greater {
            return None;
        }
        if self.obj.is_scalar() {
            // SAFETY: a small integer, read from its boxed form.
            return Some(unsafe { lean_scalar_to_int64(self.obj.as_raw()) });
        }
        // A big integer within i64's range: through its absolute value and sign.
        let abs = self.nat_abs().to_u64()? as i128;
        Some(if self.cmp(&Int::from_i64(0)) == Ordering::Less {
            -abs
        } else {
            abs
        } as i64)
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
