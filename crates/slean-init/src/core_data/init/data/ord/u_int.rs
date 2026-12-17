//! Init/Data/Ord/UInt.lean (Lean 4, Apache 2.0) (spec 002 FR28): `compareOfLessAndEq` for the
//! unsigned fixed-width integers, their `Ord` instances' compiled lambdas.

/// `compareOfLessAndEq x y` (`Ordering`'s index).
fn compare<T: Ord>(x: T, y: T) -> u8 {
    match x.cmp(&y) {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}

/// `UInt8.instOrd`'s `compare` (`_lam_0`).
#[lean_obj::lean_export("UInt8.instOrd._lam_0", boxed)]
pub fn uint8_inst_ord_lam(x: u8, y: u8) -> u8 {
    compare(x, y)
}

/// `UInt16.instOrd`'s `compare` (`_lam_0`).
#[lean_obj::lean_export("UInt16.instOrd._lam_0", boxed)]
pub fn uint16_inst_ord_lam(x: u16, y: u16) -> u8 {
    compare(x, y)
}

/// `UInt32.instOrd`'s `compare` (`_lam_0`).
#[lean_obj::lean_export("UInt32.instOrd._lam_0", boxed)]
pub fn uint32_inst_ord_lam(x: u32, y: u32) -> u8 {
    compare(x, y)
}

/// `UInt64.instOrd`'s `compare` (`_lam_0`).
#[lean_obj::lean_export("UInt64.instOrd._lam_0", boxed)]
pub fn uint64_inst_ord_lam(x: u64, y: u64) -> u8 {
    compare(x, y)
}

/// `USize.instOrd`'s `compare` (`_lam_0`).
#[lean_obj::lean_export("USize.instOrd._lam_0", boxed)]
pub fn usize_inst_ord_lam(x: usize, y: usize) -> u8 {
    compare(x, y)
}
