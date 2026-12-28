//! The C entries of slean-lean's ports, in place of the code that Lean's compiler makes of the declarations (spec 016 FR8). `build.rs`
//! writes them from the functions' `#[lean_export]` attributes with lean-abi, as the attribute itself does in every other crate. Whoever
//! links slean-lean into a program links this crate, too (slean-frontend); nothing else has to wait for it.

#![allow(non_snake_case, non_upper_case_globals, unused_variables)]
#![allow(clippy::missing_safety_doc, clippy::too_many_arguments)]

include!(concat!(env!("OUT_DIR"), "/entries.rs"));
