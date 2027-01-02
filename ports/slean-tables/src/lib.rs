//! The table of copies of functions that an import has, made when somebody reads it (spec 017 FR101). (Lean 4.37's own tables of `simp` lemmas and instances are lazy, so slean's shared ones
//! of spec 012 FR5 aren't in this version.)

#![forbid(unsafe_code)]

pub mod copies;
