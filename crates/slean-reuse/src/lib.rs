//! Declaration-level reuse inside a file (spec 030 FR18, FR22, INCREMENTAL.md section 12): an
//! edit whose later commands read nothing it changed is answered with those commands' results
//! from an earlier run. [`fast`] holds the decisions that need no Lean objects (where the edit
//! is, whether a recorded read sees a change), [`lean`] the Lean side (a processed file's
//! commands, what the edited commands changed, the report of a spliced run). The daemon
//! (slean-driver) and the language server's file worker (slean-server) share them.
#![forbid(unsafe_code)]

pub mod fast;
pub mod lean;
