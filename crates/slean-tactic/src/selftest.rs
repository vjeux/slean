//! Differential tests' entry points (`cargo xtask tactic-selftest`,
//! crates/slean-tactic/tests/lean/*.lean): `@[extern]` declarations of `namespace SleanTactic`
//! reach a port's generic symbol and, side by side, the original compiled code it replaced
//! (`slean_lean_<symbol>`, renamed by `cargo xtask slean` and found at run time). Generic symbols
//! need this: Lean code calling `Lean.Meta.repeat'` directly gets a specialized copy at its call
//! site, never the generic code (the specializer copies any callee given a higher-order argument).
//!
//! spec 022 FR10: generic code through dictionaries (crates/slean-tactic/tests/lean/repeat.lean).

use slean_rt::lean::lean_object;

type O = *mut lean_object;

unsafe extern "C" {
    fn l_Lean_Meta_repeat_x27Core(
        m: O,
        e: O,
        s: O,
        monad: O,
        except: O,
        backtrack: O,
        mctx: O,
        f: O,
        goals: O,
        max_iters: O,
    ) -> O;
    fn l_Lean_Meta_repeat_x27(
        m: O,
        e: O,
        s: O,
        monad: O,
        except: O,
        backtrack: O,
        mctx: O,
        f: O,
        goals: O,
        max_iters: O,
    ) -> O;
    fn l_Lean_Meta_repeat1_x27(
        m: O,
        e: O,
        s: O,
        monad: O,
        error: O,
        except: O,
        backtrack: O,
        mctx: O,
        f: O,
        goals: O,
        max_iters: O,
    ) -> O;
}

macro_rules! pair {
    ($port:ident, $orig:ident, $target:ident, ($($a:ident),*)) => {
        /// The port's generic symbol (the original's when the port is disabled).
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $port($($a: O),*) -> O {
            unsafe { $target($($a),*) }
        }
        /// Lean's compiled generic code.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $orig($($a: O),*) -> O {
            static ORIGINAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            type F = unsafe extern "C" fn($($crate::selftest::__o!($a)),*) -> O;
            unsafe {
                slean_leanobj::port::original_cached::<F>(&ORIGINAL, stringify!($target))($($a),*)
            }
        }
    };
}

macro_rules! __o {
    ($a:ident) => {
        O
    };
}
pub(crate) use __o;

pair!(
    l_SleanTactic_repeatCore,
    l_SleanTactic_repeatCoreOrig,
    l_Lean_Meta_repeat_x27Core,
    (m, e, s, monad, except, backtrack, mctx, f, goals, max_iters)
);
pair!(
    l_SleanTactic_repeat,
    l_SleanTactic_repeatOrig,
    l_Lean_Meta_repeat_x27,
    (m, e, s, monad, except, backtrack, mctx, f, goals, max_iters)
);
pair!(
    l_SleanTactic_repeat1,
    l_SleanTactic_repeat1Orig,
    l_Lean_Meta_repeat1_x27,
    (
        m, e, s, monad, error, except, backtrack, mctx, f, goals, max_iters
    )
);

/// The entry points, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_SleanTactic_repeatCore as *const (),
        l_SleanTactic_repeatCoreOrig as *const (),
        l_SleanTactic_repeat as *const (),
        l_SleanTactic_repeatOrig as *const (),
        l_SleanTactic_repeat1 as *const (),
        l_SleanTactic_repeat1Orig as *const (),
    ]
}
