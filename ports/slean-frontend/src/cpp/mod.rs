//! Rust replacements of Lean v4.37.0's C++ functions (`src/kernel`, `src/library`, `src/util`),
//! exported under the same C symbols; `EXTERNS.md` lists which ones remain. The ports of the
//! expression utilities live in slean-leanobj (shared with the kernel port); this module holds
//! their C exports (export!'s native form over the safe ports, spec 003 DEC-4) and the
//! frontend's own ports. The finders, `replaceImpl`, `dbgToString` and the shell's option entries
//! are exported by slean-lean, which calls them; `Lean.Dynlib` (`dlopen`) by slean-ir-capi.
//!
//! Safety contract of every exported function: it is called by Lean code with the ABI of its
//! Lean declaration (valid Lean objects; arguments borrowed or owned as declared there), which
//! is what the per-function `# Safety` sections would all repeat.
#![allow(clippy::missing_safety_doc)]

pub mod abstract_;
pub mod config;
pub mod const_cache;
pub mod expr;
pub mod expr_lt;
pub mod instantiate;
pub mod instantiate_mvars;
pub mod level;
pub mod loose_bvars;
