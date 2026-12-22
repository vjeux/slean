//! The one Lean release this branch implements (spec 036 FR1: one exact release tag per branch;
//! DEC-4: no version parameters). A release branch sets this file; the tools that compare slean with
//! stock Lean (the oracle, `xtask corpus`) take the toolchain, its commit and Mathlib from here, and
//! refuse to compare what is not of this release (spec 040 FR96).

/// The release's version, as `lean --version` prints it (`Lean (version 4.34.1, …)`).
pub const VERSION: &str = "4.34.1";
/// The release's tag in the lean4 repository, and Mathlib's for it.
pub const TAG: &str = "v4.34.1";
/// The release's commit in the lean4 repository: `lean --githash`, `Lean.githash`.
pub const GITHASH: &str = "5045d0056413266e57c625dcd7c365b10e377c52";
/// The stock toolchain of the release, as elan and a project's `lean-toolchain` name it.
pub const TOOLCHAIN: &str = "leanprover/lean4:v4.34.1";
/// Mathlib's commit at its tag [`TAG`], whose `lean-toolchain` names [`TOOLCHAIN`].
pub const MATHLIB: &str = "d13f23b723b8a846827a245b89c10fc7d3f11612";

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 036 FR1, spec 040 FR96: the constants name one release. (That the commits are the release's
    /// is checked where they are used: the stock toolchain's `lean --version`, and Mathlib's own
    /// `lean-toolchain`.)
    #[test]
    fn the_constants_name_one_release() {
        assert_eq!(TAG, format!("v{VERSION}"));
        assert_eq!(TOOLCHAIN, format!("leanprover/lean4:{TAG}"));
        for commit in [GITHASH, MATHLIB] {
            assert!(commit.len() == 40 && commit.bytes().all(|b| b.is_ascii_hexdigit()));
        }
    }
}
