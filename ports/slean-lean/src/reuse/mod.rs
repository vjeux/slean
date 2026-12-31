//! Declaration-level reuse inside a file (spec 031 FR99): an
//! edit whose later commands read nothing it changed is answered with those commands' results
//! from an earlier run. [`fast`] holds the decisions that need no Lean objects (where the edit
//! is, whether a recorded read sees a change), [`lean`] the Lean side (a processed file's
//! commands, what the edited commands changed, the report of a spliced run), [`left`] every field
//! that a command hands on, for the language
//! server's file worker, and [`batch`] what asks for the cut-off (spec 043), which is a crate of its own: `slean-reuse`.
#![forbid(unsafe_code)]

pub mod batch;
pub mod beside;
pub mod commands;
pub mod kept;
pub mod lints;
pub mod shift;
