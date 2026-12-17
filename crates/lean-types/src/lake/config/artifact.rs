//! Lean module `Lake.Config.Artifact`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.Artifact")]
#[derive(LeanInhabited, LeanRepr)]
#[lean(default = <Artifact as ArtifactApi>::mk(<ArtifactDescr as crate::derive::Inhabited>::default_value(), <crate::init::system::file_path::FilePath as crate::derive::Inhabited>::default_value(), lean_obj::LString::new(""), <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)))]
pub struct Artifact {
    descr: ArtifactDescr,
    path: crate::init::system::file_path::FilePath,
    name: lean_obj::LString,
    mtime: crate::init::system::io::SystemTime,
}

#[lean_obj::lean_struct("Lake.ArtifactDescr")]
#[derive(LeanInhabited, LeanRepr)]
#[lean(default = <ArtifactDescr as ArtifactDescrApi>::mk(1723u64, lean_obj::LString::new("art")))]
#[lean(reprfield = "hash", get = hash, via = crate::lake::build::trace::HashRepr)]
#[lean(reprfield = "ext", get = ext)]
pub struct ArtifactDescr {
    hash: u64,
    ext: lean_obj::LString,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Artifact;
    pub struct ArtifactDescr;
}
