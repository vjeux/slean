//! spec 035 FR51: the addresses of the runtime's functions that slean-ir calls, and that the code which it compiles calls. slean-ir is linked with
//! no runtime (its tests run on stock Lean's); this crate is, so nobody has to look them up in a program that has no names. They're those of
//! slean-ir's own list, from which it has the names that it can call, too ([`slean_ir::of_the_runtime!`]).

use slean_ir::abi::Given;

macro_rules! given {
    ($($(#[$on:meta])* $name:ident,)*) => {
        // (each has its own type; none is called from here)
        #[allow(clashing_extern_declarations, non_snake_case)]
        unsafe extern "C-unwind" {
            $($(#[$on])* fn $name();)*
        }

        /// The runtime's functions.
        pub(crate) static RUNTIME: &[Given] = &[$($(#[$on])* Given(stringify!($name), $name as *const ()),)*];
    };
}

slean_ir::of_the_runtime!(given);
