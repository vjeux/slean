//! Entry-point boilerplate shared by the ports: the `SLEAN_RUST` switch (a disabled port calls
//! the compiled original) and the `SLEAN_RUST_CHECK` cross-check (`port::object`/`port::scalar`:
//! each run gets its own references to the owned arguments).

/// A ported entry point returning an object:
/// `entry!(obj "Lean.decl"; fn l_sym(a: *mut lean_object, b: u8) owned [a] { body })`.
macro_rules! entry {
    (obj $decl:literal; fn $name:ident($($a:ident : $t:ty),* $(,)?) owned [$($o:ident),*] $body:block) => {
        entry!(shape slean_leanobj::crosscheck::Shape::Full, $decl; fn $name($($a : $t),*) owned [$($o),*] $body);
    };
    // `diff` when `$guard` holds; otherwise the original runs alone (the port would only call it).
    (diff_if $decl:literal, $base:ident, $guard:block; fn $name:ident($($a:ident : $t:ty),* $(,)?) owned [$($o:ident),*] $body:block) => {
        #[unsafe(no_mangle)]
        #[allow(unused_unsafe)]
        pub unsafe extern "C" fn $name($($a: $t),*) -> *mut slean_rt::lean::lean_object {
            type F = unsafe extern "C" fn($($t),*) -> *mut slean_rt::lean::lean_object;
            if !slean_leanobj::port::enabled(MODULE) || !unsafe { $guard } {
                return unsafe { slean_leanobj::original!(F, stringify!($name))($($a),*) };
            }
            slean_leanobj::port::object(
                MODULE,
                $decl,
                slean_leanobj::crosscheck::Shape::DiffFrom($base),
                &[$($o),*],
                || unsafe { $body },
                || unsafe { slean_leanobj::original!(F, stringify!($name))($($a),*) },
            )
        }
    };
    // A result that mostly shares the owned argument `$base` (a structure update): compared by its
    // differences from it, which the caller's reference keeps alive during both runs.
    (diff $decl:literal, $base:ident; fn $name:ident($($a:ident : $t:ty),* $(,)?) owned [$($o:ident),*] $body:block) => {
        entry!(shape slean_leanobj::crosscheck::Shape::DiffFrom($base), $decl; fn $name($($a : $t),*) owned [$($o),*] $body);
    };
    // An `Option` of an existing object (a lookup): compared by the address of its value.
    (opt_addr $decl:literal; fn $name:ident($($a:ident : $t:ty),* $(,)?) owned [$($o:ident),*] $body:block) => {
        entry!(shape slean_leanobj::crosscheck::Shape::OptionByAddress, $decl; fn $name($($a : $t),*) owned [$($o),*] $body);
    };
    (shape $shape:expr, $decl:literal; fn $name:ident($($a:ident : $t:ty),* $(,)?) owned [$($o:ident),*] $body:block) => {
        #[unsafe(no_mangle)]
        #[allow(unused_unsafe)]
        pub unsafe extern "C" fn $name($($a: $t),*) -> *mut slean_rt::lean::lean_object {
            type F = unsafe extern "C" fn($($t),*) -> *mut slean_rt::lean::lean_object;
            if !slean_leanobj::port::enabled(MODULE) {
                return unsafe { slean_leanobj::original!(F, stringify!($name))($($a),*) };
            }
            slean_leanobj::port::object(
                MODULE,
                $decl,
                $shape,
                &[$($o),*],
                || unsafe { $body },
                || unsafe { slean_leanobj::original!(F, stringify!($name))($($a),*) },
            )
        }
    };
    (scalar $decl:literal; fn $name:ident($($a:ident : $t:ty),* $(,)?) -> $r:ty; owned [$($o:ident),*] $body:block) => {
        #[unsafe(no_mangle)]
        #[allow(unused_unsafe)]
        pub unsafe extern "C" fn $name($($a: $t),*) -> $r {
            type F = unsafe extern "C" fn($($t),*) -> $r;
            if !slean_leanobj::port::enabled(MODULE) {
                return unsafe { slean_leanobj::original!(F, stringify!($name))($($a),*) };
            }
            slean_leanobj::port::scalar(
                MODULE,
                $decl,
                &[$($o),*],
                || unsafe { $body },
                || unsafe { slean_leanobj::original!(F, stringify!($name))($($a),*) },
            )
        }
    };
    // A getter returning an existing object: under `SLEAN_RUST_CHECK` the port's result and the
    // original's are compared by address (serializing an environment's constants would take
    // minutes).
    (addr $decl:literal; fn $name:ident($($a:ident : $t:ty),* $(,)?) owned [$($o:ident),*] $body:block) => {
        #[unsafe(no_mangle)]
        #[allow(unused_unsafe)]
        pub unsafe extern "C" fn $name($($a: $t),*) -> *mut slean_rt::lean::lean_object {
            type F = unsafe extern "C" fn($($t),*) -> *mut slean_rt::lean::lean_object;
            if !slean_leanobj::port::enabled(MODULE) {
                return unsafe { slean_leanobj::original!(F, stringify!($name))($($a),*) };
            }
            // Empty arrays compare equal: each implementation returns its own persistent `#[]`.
            let by_address = |r: *mut slean_rt::lean::lean_object, out: &mut Vec<u64>, _: &mut _| unsafe {
                let empty = !slean_rt::lean::lean_is_scalar(r)
                    && slean_rt::lean::lean_is_array(r)
                    && slean_rt::lean::lean_array_size(r) == 0;
                out.push(if empty { u64::MAX } else { r as u64 })
            };
            slean_leanobj::port::object(
                MODULE,
                $decl,
                slean_leanobj::crosscheck::Shape::Custom(&by_address),
                &[$($o),*],
                || unsafe { $body },
                || unsafe { slean_leanobj::original!(F, stringify!($name))($($a),*) },
            )
        }
    };
}
