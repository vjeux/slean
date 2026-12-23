//! The call of a closure's code, and the types it has: `curry` in Lean's `src/runtime/apply.cpp` (Lean 4, Apache 2.0).
//! Up to 16 arguments go one by one, more of them as one array.
//!
//! This is in every build of the crate, the heap alone included (`default-features = false`): slean-ir calls the
//! native code of the functions that it interprets with it, and has no runtime of its own.

use core::ffi::c_void;

/// The types of a closure's code (arity up to 16: one parameter per argument; above, one array).
/// spec 010 FR60: in builds that abort on a panic (the release profile: slean's static runtime, and
/// a release toolchain's shared library), the code is called as a function that does not unwind
/// (`extern "C"`), as Lean's `apply.cpp` calls it. A call that may unwind (`extern "C-unwind"`)
/// from code that aborts on a panic gets a landing pad that aborts, which keeps the call out of
/// tail position: an exact application then stayed on the stack for as long as the closure ran,
/// and a loop of closures calling each other through `lean_apply_2` (`Async`'s `for`,
/// continuation-passing code) grew the stack by ~190 bytes an iteration until it overflowed, where
/// Lean's tail calls run in constant space. Nothing unwinds through Lean code in such a build (a
/// panic aborts where it happens, spec 010 DEC-3); builds that unwind keep `extern "C-unwind"`,
/// whose calls have no landing pad there.
macro_rules! code_types {
    ($abi:literal) => {
        pub type F1<O> = unsafe extern $abi fn(O) -> O;
        pub type F2<O> = unsafe extern $abi fn(O, O) -> O;
        pub type F3<O> = unsafe extern $abi fn(O, O, O) -> O;
        pub type F4<O> = unsafe extern $abi fn(O, O, O, O) -> O;
        pub type F5<O> = unsafe extern $abi fn(O, O, O, O, O) -> O;
        pub type F6<O> = unsafe extern $abi fn(O, O, O, O, O, O) -> O;
        pub type F7<O> = unsafe extern $abi fn(O, O, O, O, O, O, O) -> O;
        pub type F8<O> = unsafe extern $abi fn(O, O, O, O, O, O, O, O) -> O;
        pub type F9<O> = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O) -> O;
        pub type F10<O> = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O, O) -> O;
        pub type F11<O> = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O, O, O) -> O;
        pub type F12<O> = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O, O, O, O) -> O;
        pub type F13<O> = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O, O, O, O, O) -> O;
        pub type F14<O> = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O, O, O, O, O, O) -> O;
        pub type F15<O> = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O, O, O, O, O, O, O) -> O;
        pub type F16<O> = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O, O, O, O, O, O, O, O) -> O;
        pub type FN<O> = unsafe extern $abi fn(*const O) -> O;
    };
}
#[cfg(panic = "abort")]
code_types!("C");
#[cfg(not(panic = "abort"))]
code_types!("C-unwind");

/// Calls `f`, the code of a closure of `args.len()` arguments (at least one), with them.
///
/// # Safety
/// `f` is such code, and the arguments are objects of its types, which it takes over.
#[inline(always)]
pub unsafe fn curry<O: Copy>(f: *mut c_void, args: &[O]) -> O {
    use core::mem::transmute as t;
    let a = args;
    // SAFETY: `f` is a closure's code pointer of arity `args.len()` (the caller's contract): Lean
    // compiles code of arity up to 16 to take its arguments separately, and above 16 as one array
    // pointer; each owned argument passes on to it.
    unsafe {
        match a.len() {
            1 => t::<*mut c_void, F1<O>>(f)(a[0]),
            2 => t::<*mut c_void, F2<O>>(f)(a[0], a[1]),
            3 => t::<*mut c_void, F3<O>>(f)(a[0], a[1], a[2]),
            4 => t::<*mut c_void, F4<O>>(f)(a[0], a[1], a[2], a[3]),
            5 => t::<*mut c_void, F5<O>>(f)(a[0], a[1], a[2], a[3], a[4]),
            6 => t::<*mut c_void, F6<O>>(f)(a[0], a[1], a[2], a[3], a[4], a[5]),
            7 => t::<*mut c_void, F7<O>>(f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6]),
            8 => t::<*mut c_void, F8<O>>(f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]),
            9 => t::<*mut c_void, F9<O>>(f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8]),
            10 => t::<*mut c_void, F10<O>>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9],
            ),
            11 => t::<*mut c_void, F11<O>>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10],
            ),
            12 => t::<*mut c_void, F12<O>>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11],
            ),
            13 => t::<*mut c_void, F13<O>>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12],
            ),
            14 => t::<*mut c_void, F14<O>>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12],
                a[13],
            ),
            15 => t::<*mut c_void, F15<O>>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12],
                a[13], a[14],
            ),
            16 => t::<*mut c_void, F16<O>>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12],
                a[13], a[14], a[15],
            ),
            0 => unreachable!("a function without parameters is a constant"),
            _ => t::<*mut c_void, FN<O>>(f)(a.as_ptr()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The arguments in their order.
    fn weigh(args: &[usize]) -> usize {
        args.iter()
            .fold(0, |s, x| s.wrapping_mul(31).wrapping_add(*x))
    }

    macro_rules! code {
        ($name:ident $($a:ident)*) => {
            #[allow(clippy::too_many_arguments)]
            extern "C-unwind" fn $name($($a: usize),*) -> usize {
                weigh(&[$($a),*])
            }
        };
    }
    code!(code1 a);
    code!(code2 a b);
    code!(code3 a b c);
    code!(code4 a b c d);
    code!(code5 a b c d e);
    code!(code6 a b c d e f);
    code!(code7 a b c d e f g);
    code!(code8 a b c d e f g h);
    code!(code9 a b c d e f g h i);
    code!(code10 a b c d e f g h i j);
    code!(code11 a b c d e f g h i j k);
    code!(code12 a b c d e f g h i j k l);
    code!(code13 a b c d e f g h i j k l m);
    code!(code14 a b c d e f g h i j k l m n);
    code!(code15 a b c d e f g h i j k l m n o);
    code!(code16 a b c d e f g h i j k l m n o p);

    extern "C-unwind" fn code_of_an_array<const N: usize>(args: *const usize) -> usize {
        // SAFETY: `curry` passes an array of the `N` arguments that the test gives it.
        weigh(unsafe { std::slice::from_raw_parts(args, N) })
    }

    /// spec 010 FR60: each argument is in its place, one by one up to 16 of them and in an array above.
    #[test]
    fn a_closures_code_gets_its_arguments_in_order() {
        let mut codes: Vec<(usize, *mut c_void)> = vec![
            (1, code1 as *const () as _),
            (2, code2 as *const () as _),
            (3, code3 as *const () as _),
            (4, code4 as *const () as _),
            (5, code5 as *const () as _),
            (6, code6 as *const () as _),
            (7, code7 as *const () as _),
            (8, code8 as *const () as _),
            (9, code9 as *const () as _),
            (10, code10 as *const () as _),
            (11, code11 as *const () as _),
            (12, code12 as *const () as _),
            (13, code13 as *const () as _),
            (14, code14 as *const () as _),
            (15, code15 as *const () as _),
            (16, code16 as *const () as _),
        ];
        codes.push((17, code_of_an_array::<17> as *const () as _));
        codes.push((40, code_of_an_array::<40> as *const () as _));
        for (n, code) in codes {
            let args: Vec<usize> = (1..=n).map(|i| i * i + 3).collect();
            // SAFETY: `code` takes `n` numbers.
            assert_eq!(unsafe { curry(code, &args) }, weigh(&args), "{n} arguments");
        }
    }
}
