//! `Nat` objects (C++ `nat`, `util/nat.h`): small values are boxed scalars, big ones are
//! runtime `mpz` objects. All arithmetic goes through the runtime's `lean_nat_*` functions,
//! like the C++ kernel's.

use crate::obj::Obj;
use slean_rt::lean::*;

/// A borrowed view of a `Nat` object.
#[derive(Clone, Copy)]
pub struct Nat<'a>(&'a Obj);

impl<'a> Nat<'a> {
    /// Views `o` as a `Nat`.
    pub fn view(o: &'a Obj) -> Nat<'a> {
        Nat(o)
    }

    /// `is_small`.
    pub fn is_small(self) -> bool {
        self.0.is_scalar()
    }

    /// `get_small_value` (the low 64 bits are not meaningful for big values).
    pub fn get_small_value(self) -> usize {
        lean_unbox(self.0.raw())
    }

    /// `is_zero`.
    pub fn is_zero(self) -> bool {
        self.is_small() && self.get_small_value() == 0
    }

    /// `n <= v`.
    pub fn le_u64(self, v: u64) -> bool {
        self.is_small() && (self.get_small_value() as u64) <= v
    }

    /// `lean_nat_size_in_bytes`.
    pub fn size_in_bytes(self) -> usize {
        unsafe { lean_nat_size_in_bytes(self.0.raw()) }
    }
}

impl std::fmt::Display for Nat<'_> {
    /// `to_std_string`: decimal.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.is_small() {
            return write!(f, "{}", self.get_small_value());
        }
        // Peel 18 decimal digits at a time.
        let chunk = Nat::from_u64(1_000_000_000_000_000_000);
        let mut parts: Vec<u64> = Vec::new();
        let mut n = self.0.clone();
        while !n.is_scalar() {
            let r = Nat::modulo(&n, &chunk);
            parts.push(lean_unbox(r.raw()) as u64);
            n = Nat::div(&n, &chunk);
        }
        write!(f, "{}", lean_unbox(n.raw()))?;
        for p in parts.iter().rev() {
            write!(f, "{p:018}")?;
        }
        Ok(())
    }
}

macro_rules! binop {
    ($name:ident, $f:ident) => {
        /// The runtime operation of the same name (borrowed arguments, owned result).
        pub fn $name(a: &Obj, b: &Obj) -> Obj {
            unsafe { Obj::from_owned($f(a.raw(), b.raw())) }
        }
    };
}

impl Nat<'_> {
    /// `nat(v)` (`lean_uint64_to_nat`).
    pub fn from_u64(v: u64) -> Obj {
        unsafe { Obj::from_owned(lean_uint64_to_nat(v)) }
    }

    binop!(add, lean_nat_add);
    binop!(sub, lean_nat_sub);
    binop!(mul, lean_nat_mul);
    binop!(div, lean_nat_div);
    binop!(modulo, lean_nat_mod);
    binop!(gcd, lean_nat_gcd);
    binop!(land, lean_nat_land);
    binop!(lor, lean_nat_lor);
    binop!(lxor, lean_nat_lxor);
    binop!(shiftl, lean_nat_shiftl);
    binop!(shiftr, lean_nat_shiftr);
    binop!(pow, lean_nat_pow);

    /// `nat_eq`.
    pub fn eq(a: &Obj, b: &Obj) -> bool {
        unsafe { lean_nat_eq(a.raw(), b.raw()) }
    }

    /// `nat_le`.
    pub fn le(a: &Obj, b: &Obj) -> bool {
        unsafe { lean_nat_le(a.raw(), b.raw()) }
    }

    /// `a > b`.
    pub fn gt(a: &Obj, b: &Obj) -> bool {
        unsafe { lean_nat_lt(b.raw(), a.raw()) }
    }
}
