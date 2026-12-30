//! Lean's `leanchecker` tool in Rust: a port of lean4 `src/LeanChecker.lean` (v4.36.0;
//! Copyright (c) 2023 Kim Morrison, Apache 2.0), the executable's driver. The `leanchecker`
//! binary (engines/slean-driver/src/tools/leanchecker.rs) initializes the Lean modules as Lean's generated C
//! `main` does and runs [`driver::main`].

#![forbid(unsafe_code)]

pub mod driver;
pub mod fast;
mod lists;
mod pack;
mod words;
