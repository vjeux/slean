//! Shared shape of the solvers' `VarRename` modules (`AC.VarRename`, `Arith.Cutsat.VarRename`,
//! `Arith.Linear.VarRename`): each defines `renameVars` and `collectVars` on its expression and
//! polynomial types, with the same calling conventions.

/// The entry points of a solver's `renameVars (e : T) (f : VarRename) : T` (`e` owned, `f`
/// borrowed) and its boxed form, cross-checked under `SLEAN_RUST_CHECK`.
macro_rules! rename_vars_entry {
    ($module:expr, $name:ident, $boxed:ident, $lean:literal, $body:path) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(
            e: *mut slean_rt::lean::lean_object,
            f: *mut slean_rt::lean::lean_object,
        ) -> *mut slean_rt::lean::lean_object {
            type F = unsafe extern "C" fn(
                *mut slean_rt::lean::lean_object,
                *mut slean_rt::lean::lean_object,
            ) -> *mut slean_rt::lean::lean_object;
            if !slean_leanobj::port::enabled($module) {
                return unsafe { slean_leanobj::port::original::<F>(stringify!($name))(e, f) };
            }
            slean_leanobj::port::object(
                $module,
                $lean,
                slean_leanobj::crosscheck::Shape::Full,
                &[e],
                || unsafe { $body(e, f) },
                || unsafe { slean_leanobj::port::original::<F>(stringify!($name))(e, f) },
            )
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(
            e: *mut slean_rt::lean::lean_object,
            f: *mut slean_rt::lean::lean_object,
        ) -> *mut slean_rt::lean::lean_object {
            unsafe {
                let r = $name(e, f);
                slean_rt::lean::lean_dec_ref(f);
                r
            }
        }
    };
}

/// The entry point of a solver's `collectVars (e : T) : VarCollector` (`e` and the collected set
/// owned), cross-checked under `SLEAN_RUST_CHECK`.
macro_rules! collect_vars_entry {
    ($module:expr, $name:ident, $lean:literal, $body:path) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(
            e: *mut slean_rt::lean::lean_object,
            acc: *mut slean_rt::lean::lean_object,
        ) -> *mut slean_rt::lean::lean_object {
            type F = unsafe extern "C" fn(
                *mut slean_rt::lean::lean_object,
                *mut slean_rt::lean::lean_object,
            ) -> *mut slean_rt::lean::lean_object;
            if !slean_leanobj::port::enabled($module) {
                return unsafe { slean_leanobj::port::original::<F>(stringify!($name))(e, acc) };
            }
            slean_leanobj::port::object(
                $module,
                $lean,
                slean_leanobj::crosscheck::Shape::Full,
                &[e, acc],
                || unsafe { $body(e, acc) },
                || unsafe { slean_leanobj::port::original::<F>(stringify!($name))(e, acc) },
            )
        }
    };
}

pub(crate) use collect_vars_entry;
pub(crate) use rename_vars_entry;
