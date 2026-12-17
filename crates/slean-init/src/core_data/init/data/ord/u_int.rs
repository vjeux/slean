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

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_uint16_instord_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_UInt16_instOrd___lam__0___boxed" / 2;
        pap fn p_l_uint32_instord_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_UInt32_instOrd___lam__0___boxed" / 2;
        pap fn p_l_uint64_instord_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_instOrd___lam__0___boxed" / 2;
        pap fn p_l_uint8_instord_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_UInt8_instOrd___lam__0___boxed" / 2;
        pap fn p_l_usize_instord_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_USize_instOrd___lam__0___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("UInt16.instOrd", module = "Init.Data.Ord.UInt")] pub c_l_uint16_instord "UInt16.instOrd" = { obj(p_l_uint16_instord_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("UInt32.instOrd", module = "Init.Data.Ord.UInt")] pub c_l_uint32_instord "UInt32.instOrd" = { obj(p_l_uint32_instord_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("UInt64.instOrd", module = "Init.Data.Ord.UInt")] pub c_l_uint64_instord "UInt64.instOrd" = { obj(p_l_uint64_instord_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("UInt8.instOrd", module = "Init.Data.Ord.UInt")] pub c_l_uint8_instord "UInt8.instOrd" = { obj(p_l_uint8_instord_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("USize.instOrd", module = "Init.Data.Ord.UInt")] pub c_l_usize_instord "USize.instOrd" = { obj(p_l_usize_instord_lam_0_boxed_0()) } }
}
