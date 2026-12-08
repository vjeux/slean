//! Rust replacements of Lean v4.36.0's C++ functions (`src/kernel`, `src/library`, `src/util`),
//! exported under the same C symbols; `EXTERNS.md` lists which ones remain. `cargo xtask slean`
//! renames each replaced C++ definition to `slean_cpp_<symbol>` in its copies of Lean's
//! archives, so the Rust one is linked while the C++ original stays callable for
//! cross-checking (`SLEAN_CROSSCHECK=1`, see [`crosscheck`]).
//!
//! Safety contract of every exported function: it is called by Lean code with the ABI of its
//! Lean declaration (valid Lean objects; arguments borrowed or owned as declared there), which
//! is what the per-function `# Safety` sections would all repeat.
#![allow(clippy::missing_safety_doc)]

pub mod abstract_;
pub mod crosscheck;
pub mod expr;
pub mod expr_eq;
pub mod expr_lt;
pub mod for_each;
pub mod instantiate;
pub mod level;
pub mod loose_bvars;
pub mod obj;
pub mod replace;
