//! spec 035 FR51: the addresses of the runtime's functions that slean-ir calls, and that the code which it compiles calls. slean-ir is linked with
//! no runtime (its tests run on stock Lean's); this crate is, so nobody has to look them up in a program that has no names. They're those of
//! slean-ir's own list, from which it has the names that it can call, too ([`slean_ir::of_the_runtime!`]).

use slean_ir::abi::Given;

macro_rules! given {
    (own { $($own:ident,)* } others { $($(#[$on:meta])* $other:ident,)* }) => {
        // (each has its own type; none is called from here)
        #[allow(clashing_extern_declarations, non_snake_case)]
        unsafe extern "C-unwind" {
            // (by the name of slean's own that it has: `slean_base::symbol::of_sleans_own`)
            $(#[link_name = concat!(stringify!($own), "$slean")] fn $own();)*
            $($(#[$on])* fn $other();)*
        }

        /// The runtime's functions.
        pub(crate) static RUNTIME: &[Given] = &[
            $(Given(stringify!($own), $own as *const ()),)*
            $($(#[$on])* Given(stringify!($other), $other as *const ()),)*
        ];
    };
}

slean_ir::of_the_runtime!(given);
