//! The one Lean release this branch implements (spec 036 FR1: one exact release tag per branch;
//! DEC-4: no version parameters). The crates that name the release (the oracle's reference
//! toolchain and the suites it runs, `xtask corpus`, the `.olean` and export headers slean writes,
//! the CDN's channel, the release packages, the runtime's `Lean.githash` and version numbers) take
//! it from here, and refuse to compare what is not of this release (spec 040 FR96).

/// The release's version, as `lean --version` prints it (`Lean (version 4.37.0, …)`).
pub const VERSION: &str = "4.37.0";
/// [`VERSION`]'s major number.
pub const MAJOR: usize = 4;
/// [`VERSION`]'s minor number.
pub const MINOR: usize = 37;
/// [`VERSION`]'s patch number.
pub const PATCH: usize = 0;
/// The release's tag in the lean4 repository, and Mathlib's for it.
pub const TAG: &str = "v4.37.0";
/// The release's commit in the lean4 repository: `lean --githash`, `Lean.githash`.
pub const GITHASH: &str = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d";
/// The stock toolchain of the release, as elan and a project's `lean-toolchain` name it.
pub const TOOLCHAIN: &str = "leanprover/lean4:v4.37.0";
/// Mathlib's commit at its tag [`TAG`], whose `lean-toolchain` names [`TOOLCHAIN`].
pub const MATHLIB: &str = "b19a33db3379b26e9dd8e640ee93c4f0548fca0a";
/// The release's reference manual (`LEAN_MANUAL_ROOT`), which Lean's messages link to.
pub const MANUAL_ROOT: &str = "https://lean-lang.org/doc/reference/4.37.0/";

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 036 FR1, spec 040 FR96: the constants name one release. (That the commits are the release's
    /// is checked where they are used: the stock toolchain's `lean --version`, and Mathlib's own
    /// `lean-toolchain`.)
    #[test]
    fn the_constants_name_one_release() {
        assert_eq!(VERSION, format!("{MAJOR}.{MINOR}.{PATCH}"));
        assert_eq!(TAG, format!("v{VERSION}"));
        assert_eq!(TOOLCHAIN, format!("leanprover/lean4:{TAG}"));
        assert_eq!(
            MANUAL_ROOT,
            format!("https://lean-lang.org/doc/reference/{VERSION}/")
        );
        for commit in [GITHASH, MATHLIB] {
            assert!(commit.len() == 40 && commit.bytes().all(|b| b.is_ascii_hexdigit()));
        }
    }
}
