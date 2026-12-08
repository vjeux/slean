//! What slean-meta's ports use beyond slean-leanobj's porting framework (`port`, `statics`,
//! `module_init!`): a per-call-site cache of the renamed originals, and their function types.

use slean_rt::lean::*;

/// The compiled original of a ported entry point, `slean_lean_<symbol>`, resolved once per call
/// site (in an `unsafe` context): `original!(FnType, "l_...")`. `port::original` looks the
/// symbol up on every call, which a disabled or checked hot entry point cannot afford.
#[macro_export]
macro_rules! original {
    ($ty:ty, $sym:expr) => {{
        static F: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
        $crate::lean::original_cached::<$ty>(&F, $sym)
    }};
}

/// [`original!`]'s lookup: `cell` caches the address of `slean_lean_<sym>`.
///
/// # Safety
/// `F` is the `extern "C"` function pointer type of the symbol.
pub unsafe fn original_cached<F: Copy>(cell: &std::sync::OnceLock<usize>, sym: &str) -> F {
    assert_eq!(size_of::<F>(), size_of::<usize>());
    let p = *cell.get_or_init(|| {
        let f: F = unsafe { slean_leanobj::port::original::<F>(sym) };
        unsafe { std::mem::transmute_copy::<F, usize>(&f) }
    });
    unsafe { std::mem::transmute_copy::<usize, F>(&p) }
}

pub type Obj = *mut lean_object;
pub type Fn1 = unsafe extern "C" fn(Obj) -> Obj;
pub type Fn2 = unsafe extern "C" fn(Obj, Obj) -> Obj;
pub type Fn3 = unsafe extern "C" fn(Obj, Obj, Obj) -> Obj;
pub type Fn4 = unsafe extern "C" fn(Obj, Obj, Obj, Obj) -> Obj;
pub type Fn5 = unsafe extern "C" fn(Obj, Obj, Obj, Obj, Obj) -> Obj;
pub type Fn6 = unsafe extern "C" fn(Obj, Obj, Obj, Obj, Obj, Obj) -> Obj;
