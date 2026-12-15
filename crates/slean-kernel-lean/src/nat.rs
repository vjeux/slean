//! `Nat` objects (C++ `nat`, `util/nat.h`): small values are boxed scalars, big ones are
//! runtime `mpz` objects. All arithmetic goes through the runtime's `lean_nat_*` functions,
//! like the C++ kernel's (lean-obj's [`lean_obj::Nat`] calls them).

use crate::obj::Obj;
use lean_obj::Value;

lean_obj::import! {
    fn lean_nat_size_in_bytes(a: &lean_obj::Nat) -> usize = "lean_nat_size_in_bytes";
}

/// A borrowed view of a `Nat` object.
#[derive(Clone, Copy)]
pub struct Nat<'a>(&'a Obj);

impl<'a> Nat<'a> {
    /// Views `o` as a `Nat`.
    pub fn view(o: &'a Obj) -> Nat<'a> {
        Nat(o)
    }

    fn nat(self) -> &'a lean_obj::Nat {
        lean_obj::Nat::cast_ref(self.0)
    }

    /// `is_small`.
    pub fn is_small(self) -> bool {
        self.0.is_scalar()
    }

    /// `get_small_value` (the low 64 bits are not meaningful for big values).
    pub fn get_small_value(self) -> usize {
        self.0.unbox().unwrap_or(0)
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
        lean_nat_size_in_bytes(self.nat())
    }

    /// The little-endian 64-bit limbs of a big number (no leading zeros); `None` for a small one.
    pub fn limbs(self) -> Option<&'a [u64]> {
        self.nat().limbs()
    }

    /// Whether this is a big number object holding a negative number (an `Int` cast to `Nat`:
    /// no natural number, which the runtime's operations still compute with by its sign).
    pub fn is_negative(self) -> bool {
        lean_obj::Int::cast_ref(self.0)
            .parts()
            .is_some_and(|(neg, _)| neg)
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
            parts.push(r.unbox().unwrap_or(0) as u64);
            n = Nat::div(&n, &chunk);
        }
        write!(f, "{}", n.unbox().unwrap_or(0))?;
        for p in parts.iter().rev() {
            write!(f, "{p:018}")?;
        }
        Ok(())
    }
}

macro_rules! binop {
    ($name:ident) => {
        /// The runtime operation of the same name (borrowed arguments, owned result).
        pub fn $name(a: &Obj, b: &Obj) -> Obj {
            lean_obj::Nat::cast_ref(a)
                .$name(lean_obj::Nat::cast_ref(b))
                .into_obj()
        }
    };
}

impl Nat<'_> {
    /// `nat(v)` (`lean_uint64_to_nat`).
    pub fn from_u64(v: u64) -> Obj {
        lean_obj::Nat::from_u64(v).into_obj()
    }

    binop!(add);
    binop!(sub);
    binop!(mul);
    binop!(div);
    binop!(modulo);
    binop!(gcd);
    binop!(land);
    binop!(lor);
    binop!(lxor);
    binop!(shiftl);
    binop!(shiftr);
    binop!(pow);

    /// `nat_eq`.
    pub fn eq(a: &Obj, b: &Obj) -> bool {
        lean_obj::Nat::cast_ref(a) == lean_obj::Nat::cast_ref(b)
    }

    /// `nat_le`.
    pub fn le(a: &Obj, b: &Obj) -> bool {
        lean_obj::Nat::cast_ref(a) <= lean_obj::Nat::cast_ref(b)
    }

    /// `a > b`.
    pub fn gt(a: &Obj, b: &Obj) -> bool {
        lean_obj::Nat::cast_ref(a) > lean_obj::Nat::cast_ref(b)
    }
}
