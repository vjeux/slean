//! Lean's intermediate representation (λRC, `src/Lean/Compiler/IR/Basic.lean`): loading it from
//! `.ir` files and `.olean` extensions, interpreting it, and compiling it to native code.
//!
//! Targets Lean v4.36.0. Ported Lean code names its source file in each module.

pub mod abi;
pub mod c_fn;
pub mod c_types;
pub mod code;
pub mod conv;
pub mod decode;
pub mod field_reads;
pub mod fileenv;
pub mod fixed;
pub mod format;
pub mod ground;
pub mod init_order;
pub mod initialized;
pub mod interp;
pub mod jit;
pub mod late_modules;
pub mod library;
pub mod load;
pub mod meant;
#[cfg(feature = "memcheck")]
pub(crate) use slean_rt_core::memcheck;
pub mod name;
pub mod native;
pub mod numbers;
pub mod on_values;
pub mod opt;
mod own;
pub mod packobj;
pub mod parts;
pub mod places;
pub mod precompile;
pub mod probe;
mod rename;
// spec 035 FR10: links of programs compiled by Lean's compiler on slean's toolchain.
pub mod exe_link;
pub mod exe_object;
pub mod leanc;
pub mod types;

pub use name::Name;

pub use types::*;
