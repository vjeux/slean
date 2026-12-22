//! Lean's intermediate representation (λRC, `src/Lean/Compiler/IR/Basic.lean`): loading it from
//! `.ir` files and `.olean` extensions, interpreting it, and compiling it to native code.
//!
//! Targets Lean v4.36.0. Ported Lean code names its source file in each module.

pub mod abi;
pub mod boxed;
pub mod c_types;
pub mod code;
pub mod conv;
pub mod decode;
pub mod facts;
pub mod field_reads;
pub mod fileenv;
pub mod format;
pub mod harness;
pub mod init_order;
pub mod interp;
pub mod jit;
pub mod library;
pub mod load;
pub mod name;
mod open_cache;
pub mod opt;
pub mod packobj;
pub mod precompile;
pub mod probe;
// spec 035 FR10: links of programs compiled by Lean's compiler on slean's toolchain.
pub mod exe_link;
pub mod exe_object;
pub mod leanc;
pub mod types;

pub use name::Name;
pub use precompile::{custom_externs, custom_externs_in_source, exports, exports_in_source};
pub use types::*;
