//! The one Lean release this branch implements (spec 036 FR1: one exact release tag per branch;
//! DEC-4: no version parameters). The crates that name the release (the oracle's reference
//! toolchain and the suites it runs, the `.olean` and export headers slean writes, the CDN's
//! channel, the release packages, the runtime's `Lean.githash` and version numbers) take it from
//! here, and a test holds it to the stock toolchain's `lean --version` and `lean --githash`.

/// The release's version, as `lean --version` prints it (`Lean (version 4.38.0-rc2, …)`).
pub const VERSION: &str = "4.38.0-rc2";
/// [`VERSION`]'s major number.
pub const MAJOR: usize = 4;
/// [`VERSION`]'s minor number.
pub const MINOR: usize = 38;
/// [`VERSION`]'s patch number.
pub const PATCH: usize = 0;
/// [`VERSION`]'s special description (`LEAN_SPECIAL_VERSION_DESC`, e.g. `"rc2"` or `""`).
pub const SPECIAL_DESC: &str = "rc2";
/// The release's commit in the lean4 repository: `lean --githash`, `Lean.githash`.
pub const GITHASH: &str = "f0762daa887268d43a6198ba4c4eed7f8e3ad59b";
/// The release's tag in the lean4 repository.
pub const TAG: &str = "v4.38.0-rc2";
/// The stock toolchain of the release, as elan names it (`elan toolchain install …`).
pub const TOOLCHAIN: &str = "leanprover/lean4:v4.38.0-rc2";
/// The release's reference manual (`LEAN_MANUAL_ROOT`), which Lean's messages link to.
pub const MANUAL_ROOT: &str = "https://lean-lang.org/doc/reference/4.38.0-rc2/";

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;
    use std::process::Command;

    /// The stock `lean` of [`TOOLCHAIN`]: elan's copy, else `$LEAN_SYSROOT/bin/lean`.
    fn stock_lean() -> Option<PathBuf> {
        let elan = std::env::var_os("ELAN_HOME")
            .map(PathBuf::from)
            .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")))
            .map(|e| {
                e.join("toolchains")
                    .join(TOOLCHAIN.replace('/', "--").replace(':', "---"))
                    .join("bin/lean")
            });
        let sysroot = std::env::var_os("LEAN_SYSROOT").map(|s| PathBuf::from(s).join("bin/lean"));
        elan.into_iter().chain(sysroot).find(|p| p.is_file())
    }

    fn output(lean: &PathBuf, flag: &str) -> String {
        let out = Command::new(lean)
            .arg(flag)
            .output()
            .unwrap_or_else(|e| panic!("{} {flag}: {e}", lean.display()));
        assert!(out.status.success(), "{} {flag} failed", lean.display());
        String::from_utf8(out.stdout).expect("UTF-8 output")
    }

    /// spec 036 FR1: the constants name one release, and it is the stock toolchain's: the version
    /// and the commit that its `lean --version` and `lean --githash` print (the toolchain from
    /// elan, or `LEAN_SYSROOT`'s; skipped, saying so, with neither).
    #[test]
    fn the_release_is_the_stock_toolchains() {
        let expected_version = if SPECIAL_DESC.is_empty() {
            format!("{MAJOR}.{MINOR}.{PATCH}")
        } else {
            format!("{MAJOR}.{MINOR}.{PATCH}-{SPECIAL_DESC}")
        };
        assert_eq!(VERSION, expected_version);
        assert_eq!(TAG, format!("v{VERSION}"));
        assert_eq!(TOOLCHAIN, format!("leanprover/lean4:{TAG}"));
        assert_eq!(
            MANUAL_ROOT,
            format!("https://lean-lang.org/doc/reference/{VERSION}/")
        );
        assert!(GITHASH.len() == 40 && GITHASH.bytes().all(|b| b.is_ascii_hexdigit()));
        let Some(lean) = stock_lean() else {
            eprintln!("skipped: no stock {TOOLCHAIN} (install it with elan, or set LEAN_SYSROOT)");
            return;
        };
        let version = output(&lean, "--version");
        assert!(
            version.starts_with(&format!("Lean (version {VERSION}, "))
                && version.contains(&format!(", commit {GITHASH}, ")),
            "{}: `{}` is not Lean {VERSION} at {GITHASH}",
            lean.display(),
            version.trim_end()
        );
        assert_eq!(output(&lean, "--githash").trim_end(), GITHASH);
    }
}
