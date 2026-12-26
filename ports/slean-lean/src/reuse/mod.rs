//! Declaration-level reuse inside a file (spec 031 FR99): an
//! edit whose later commands read nothing it changed is answered with those commands' results
//! from an earlier run. [`fast`] holds the decisions that need no Lean objects (where the edit
//! is, whether a recorded read sees a change), [`lean`] the Lean side (a processed file's
//! commands, what the edited commands changed, the report of a spliced run), [`left`] every field
//! that a command hands on, for the language
//! server's file worker (slean-server), [`batch`] the same cut-off for a batch run loading a
//! snapshot (`--incr-load`, spec 043) and for the language server (spec 043 FR12), whose spliced
//! commands [`rebase`] moves onto the new text.
#![forbid(unsafe_code)]

pub mod batch;
pub mod fast;
pub mod kept;
pub mod lean;
pub mod left;
pub mod rebase;
pub mod shift;
