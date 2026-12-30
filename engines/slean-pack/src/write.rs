//! What a module's own file has beside what its official files say ([`crate::adapter::module_pack`]).

/// A part of a module's own file that isn't of its official files.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Section {
    /// Its `.ilean`, as `lean` wrote it (spec 017 FR62, [`crate::ilean`]).
    Ilean(Vec<u8>),
    /// The C of its code (spec 017 FR69, [`crate::c_text`]).
    CText(Vec<u8>),
    /// The proofs that its run keeps for later ones, each with its key (spec 017 FR48, [`crate::records`]).
    Proofs(Vec<([u8; 32], Vec<u8>)>),
}
