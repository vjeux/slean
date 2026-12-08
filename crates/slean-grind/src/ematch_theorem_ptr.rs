//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/EMatchTheoremPtr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): E-matching theorems keyed by pointer, for
//! hash maps and sets of theorems (`EMatchTheoremPtr`, a structure of one field, is the theorem
//! itself at run time).

use crate::entry::boxed_u8;
use slean_leanobj::compiled::O;
use slean_leanobj::statics::{StaticClosure, SyncPtr};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.Meta.Tactic.Grind.EMatchTheoremPtr";

/// `hashEMatchTheoremPtr thm`: `ptrAddrUnsafe thm >>> 3` (borrowed).
fn hash(thm: O) -> u64 {
    (thm as usize >> 3) as u64
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.isSameEMatchTheoremPtr",
    fn l_Lean_Meta_Grind_isSameEMatchTheoremPtr(a: O, b: O) -> u8, owned [], u8::from(a == b));
boxed_u8!(l_Lean_Meta_Grind_isSameEMatchTheoremPtr___boxed, l_Lean_Meta_Grind_isSameEMatchTheoremPtr, (a, b), dec: [b, a]);

/// The `UInt64` functions and their `_boxed` forms (which release the argument and box the hash).
macro_rules! hash_fns {
    ($($name:ident, $boxed:ident;)*) => {$(
        #[unsafe(no_mangle)]
        pub extern "C" fn $name(thm: O) -> u64 {
            hash(thm)
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(thm: O) -> O {
            unsafe {
                let h = hash(thm);
                lean_dec_ref(thm);
                lean_box_uint64(h)
            }
        }
    )*};
}
hash_fns! {
    l_Lean_Meta_Grind_hashEMatchTheoremPtr, l_Lean_Meta_Grind_hashEMatchTheoremPtr___boxed;
    l_Lean_Meta_Grind_hashEMatchTheoremPtr_unsafe__1, l_Lean_Meta_Grind_hashEMatchTheoremPtr_unsafe__1___boxed;
    l_Lean_Meta_Grind_instHashableEMatchTheoremPtr___lam__0, l_Lean_Meta_Grind_instHashableEMatchTheoremPtr___lam__0___boxed;
}

/// `isSameEMatchTheoremPtr`'s `unsafe ptrEq a b`, a private declaration that interpreted code reaches by
/// inlining `isSameEMatchTheoremPtr`.
#[unsafe(no_mangle)]
pub extern "C" fn l___private_Lean_Meta_Tactic_Grind_EMatchTheoremPtr_0__Lean_Meta_Grind_isSameEMatchTheoremPtr_unsafe__1(
    a: O,
    b: O,
) -> u8 {
    u8::from(a == b)
}
boxed_u8!(
    l___private_Lean_Meta_Tactic_Grind_EMatchTheoremPtr_0__Lean_Meta_Grind_isSameEMatchTheoremPtr_unsafe__1___boxed,
    l___private_Lean_Meta_Tactic_Grind_EMatchTheoremPtr_0__Lean_Meta_Grind_isSameEMatchTheoremPtr_unsafe__1,
    (a, b),
    dec: [b, a]
);

#[unsafe(no_mangle)]
pub extern "C" fn l_Lean_Meta_Grind_instBEqEMatchTheoremPtr___lam__0(a: O, b: O) -> u8 {
    u8::from(a == b)
}
boxed_u8!(
    l_Lean_Meta_Grind_instBEqEMatchTheoremPtr___lam__0___boxed,
    l_Lean_Meta_Grind_instBEqEMatchTheoremPtr___lam__0,
    (a, b),
    dec: [b, a]
);

static HASHABLE: StaticClosure = StaticClosure::new(
    l_Lean_Meta_Grind_instHashableEMatchTheoremPtr___lam__0___boxed as *const c_void,
    1,
);
static BEQ: StaticClosure = StaticClosure::new(
    l_Lean_Meta_Grind_instBEqEMatchTheoremPtr___lam__0___boxed as *const c_void,
    2,
);

#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_instHashableEMatchTheoremPtr: SyncPtr = SyncPtr::of(&HASHABLE);
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_instBEqEMatchTheoremPtr: SyncPtr = SyncPtr::of(&BEQ);

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_EMatchTheoremPtr, meta_initialize_Lean_Meta_Tactic_Grind_EMatchTheoremPtr, initialize_Lean_Meta_Tactic_Grind_EMatchTheoremPtr;
    imports: [
        Lean_Meta_Tactic_Grind_EMatchTheorem: runtime_initialize_Lean_Meta_Tactic_Grind_EMatchTheorem, initialize_Lean_Meta_Tactic_Grind_EMatchTheorem,
    ];
    globals: [];
    aliases: [l_Lean_Meta_Grind_instHashableEMatchTheoremPtr, l_Lean_Meta_Grind_instBEqEMatchTheoremPtr];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Grind_isSameEMatchTheoremPtr as *const (),
        l_Lean_Meta_Grind_isSameEMatchTheoremPtr___boxed as *const (),
        l___private_Lean_Meta_Tactic_Grind_EMatchTheoremPtr_0__Lean_Meta_Grind_isSameEMatchTheoremPtr_unsafe__1 as *const (),
        l___private_Lean_Meta_Tactic_Grind_EMatchTheoremPtr_0__Lean_Meta_Grind_isSameEMatchTheoremPtr_unsafe__1___boxed as *const (),
        l_Lean_Meta_Grind_hashEMatchTheoremPtr as *const (),
        l_Lean_Meta_Grind_hashEMatchTheoremPtr___boxed as *const (),
        l_Lean_Meta_Grind_hashEMatchTheoremPtr_unsafe__1 as *const (),
        l_Lean_Meta_Grind_hashEMatchTheoremPtr_unsafe__1___boxed as *const (),
        l_Lean_Meta_Grind_instHashableEMatchTheoremPtr___lam__0 as *const (),
        l_Lean_Meta_Grind_instHashableEMatchTheoremPtr___lam__0___boxed as *const (),
        l_Lean_Meta_Grind_instBEqEMatchTheoremPtr___lam__0 as *const (),
        l_Lean_Meta_Grind_instBEqEMatchTheoremPtr___lam__0___boxed as *const (),
        &raw const l_Lean_Meta_Grind_instHashableEMatchTheoremPtr as *const (),
        &raw const l_Lean_Meta_Grind_instBEqEMatchTheoremPtr as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_EMatchTheoremPtr as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_EMatchTheoremPtr as *const (),
        initialize_Lean_Meta_Tactic_Grind_EMatchTheoremPtr as *const (),
    ]
}
