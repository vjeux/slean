//! The one Lean release this branch implements (spec 036 FR1: one exact release tag per branch;
//! DEC-4: no version parameters). A release branch sets this file, and nothing else says the version: what
//! slean says of itself and writes into files, the toolchain that every check and every test compares it
//! with, the workspaces they write, the corpora's lists and the release's archives take it from here. A
//! check refuses to compare what is not of this release (spec 040 FR96).

/// The release's version, as `lean --version` prints it (`Lean (version 4.35.0, …)`).
pub const VERSION: &str = "4.35.0";
/// [`VERSION`]'s three numbers.
pub const MAJOR: usize = 4;
pub const MINOR: usize = 35;
pub const PATCH: usize = 0;
/// The release's tag in the lean4 repository, and Mathlib's for it.
pub const TAG: &str = "v4.35.0";
/// The release's commit in the lean4 repository: `lean --githash`, `Lean.githash`.
pub const GITHASH: &str = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc";
/// The stock toolchain of the release, as elan and a project's `lean-toolchain` name it. (Not
/// `Lean.toolchain`, which has no `v` in this version: `leanprover/lean4:4.35.0`.)
pub const TOOLCHAIN: &str = "leanprover/lean4:v4.35.0";
/// What the `lean-toolchain` file of a project made for the release says.
pub const TOOLCHAIN_FILE: &str = "leanprover/lean4:v4.35.0\n";
/// The release's reference manual, to which Lean's messages link (`LEAN_MANUAL_ROOT`).
pub const MANUAL_ROOT: &str = "https://lean-lang.org/doc/reference/4.35.0/";
/// Mathlib's commit at its tag [`TAG`], whose `lean-toolchain` names [`TOOLCHAIN`].
pub const MATHLIB: &str = "56a005855ea17e0b0958f73ec801ae140b0a1679";
/// The version of CaDiCaL that the release links and has as `bin/cadical` (`cadical --version`).
pub const CADICAL: &str = "2.1.2";
/// The OpenSSL that the release bundles, as `Lean.openSSLVersion` says it: 3.6.0 on Linux, 3.6.3 on Windows, 3.6.1 on macOS.
pub const OPENSSL: u32 = match (cfg!(windows), cfg!(target_os = "macos")) {
    (true, _) => 0x3060_0030,
    (_, true) => 0x3060_0010,
    _ => 0x3060_0000,
};
/// The libuv that the release bundles, as `Lean.libuvVersion` says it: 1.48.0 on Linux, 1.52.1 on Windows and macOS.
pub const LIBUV: u32 = match (cfg!(windows), cfg!(target_os = "macos")) {
    (true, _) => 0x01_3401,
    (_, true) => 0x01_3401,
    _ => 0x01_3000,
};
/// What the release says that its archive for a Mac with an ARM processor was built for (`LEAN_PLATFORM_TARGET`; `lean --version`, `System.Platform.target`): with the number of the system that it was built on.
pub const MAC_TARGET: &str = "arm64-apple-darwin24.6.0";
/// The version whose answers this release has: its own, or, for a patch release of the same Lean sources, the one before. What is written
/// down of that one's answers, and its lists of known differences, stand for both (spec 036 FR15).
pub const ANSWERS_AS: &str = VERSION;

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
        assert_eq!(TOOLCHAIN_FILE, format!("{TOOLCHAIN}\n"));
        let manual = format!("https://lean-lang.org/doc/reference/{VERSION}/");
        assert_eq!(MANUAL_ROOT, manual);
        let minor = |v: &str| v.rsplit_once('.').map(|(minor, _)| minor.to_string());
        assert_eq!(minor(ANSWERS_AS), minor(VERSION));
        for commit in [GITHASH, MATHLIB] {
            assert!(commit.len() == 40 && commit.bytes().all(|b| b.is_ascii_hexdigit()));
        }
    }
}
