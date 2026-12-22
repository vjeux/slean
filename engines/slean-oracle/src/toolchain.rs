//! The reference Lean: the official release this branch implements (`slean_base::lean_release`),
//! installed with elan.

use crate::process::{self, Spec};
use std::ffi::OsString;
use std::path::{Path, PathBuf};

pub use slean_base::lean_release::{GITHASH, TAG, TOOLCHAIN};
<<<<<<< branch
/// The toolchain slean is compared against: the stock toolchain of the branch's release.
pub const TOOLCHAIN: &str = slean_base::lean_release::TOOLCHAIN;
||||||| base
/// The toolchain slean is compared against.
pub const TOOLCHAIN: &str = "leanprover/lean4:v4.36.0";
=======
>>>>>>> main
<<<<<<< branch
/// Its commit (`Lean.githash`), checked so that a different build is never used by accident.
pub const GITHASH: &str = slean_base::lean_release::GITHASH;
||||||| base
/// Its commit (`Lean.githash`), checked so that a different build is never used by accident.
pub const GITHASH: &str = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9";
=======
>>>>>>> main

/// Variables of the oracle's environment that would change what a Lean tool does; they are
/// removed from every command that runs the reference or slean.
pub const LEAN_VARS: &[&str] = &[
    "LEAN_PATH",
    "LEAN_SRC_PATH",
    "LEAN_SYSROOT",
    "LEAN",
    "LEAN_GITHASH",
    "LEAN_CC",
    "LEAN_AR",
    "LEAN_CXX",
    "LEAN_OPTS",
    "LEAN_NUM_THREADS",
    "LEAN_ABORT_ON_PANIC",
    "LEAN_BACKTRACE",
    "LEAN_STACK_SIZE_KB",
    "LAKE",
    "LAKE_HOME",
    "LAKE_OVERRIDE_LEAN",
    "LAKE_ARTIFACT_CACHE",
    "LAKE_NO_CACHE",
    "LAKE_PKG_URL_MAP",
    "ELAN_TOOLCHAIN",
];

/// Whether `var` of the caller's environment would change what a Lean tool does (a name of
/// [`LEAN_VARS`], any other `LEAN_*` or `LAKE_*`, a switch of slean's, or `CI`).
pub fn steers_lean(var: &str) -> bool {
    LEAN_VARS.contains(&var)
        || var == "CI"
        || ["LEAN_", "LAKE_", "SLEAN_"]
            .iter()
            .any(|p| var.starts_with(p))
}

/// `program`, a tool of a toolchain, as a user starts it: with this process's environment but for
/// what steers Lean's tools ([`steers_lean`]).
pub fn users_command(program: impl AsRef<std::ffi::OsStr>) -> std::process::Command {
    let mut c = std::process::Command::new(program);
    for (k, _) in std::env::vars_os() {
        if k.to_str().is_some_and(steers_lean) {
            c.env_remove(k);
        }
    }
    c
}

#[derive(Clone, Debug)]
pub struct Reference {
    /// The toolchain directory (holding `bin/lean`, `lib/lean`, …).
    pub dir: PathBuf,
    /// The first line of `lean --version`.
    pub version: String,
    pub githash: String,
}

pub fn elan_home() -> PathBuf {
    match std::env::var_os("ELAN_HOME") {
        Some(h) => PathBuf::from(h),
        None => PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".elan"),
    }
}

/// elan's directory name for a toolchain: `leanprover/lean4:v4.37.0` →
/// `leanprover--lean4---v4.37.0`.
pub fn elan_dir_name(toolchain: &str) -> String {
    toolchain.replace('/', "--").replace(':', "---")
}

impl Reference {
    /// The toolchain in `explicit`, or elan's copy of [`TOOLCHAIN`] (installed with elan if
    /// missing). Fails if its commit is not [`GITHASH`], unless `allow_other` is set.
    pub fn locate(
        explicit: Option<&Path>,
        allow_other: bool,
        logs: &Path,
    ) -> Result<Reference, String> {
        let dir = match explicit {
            Some(d) => d.to_path_buf(),
            None => {
                let d = elan_home()
                    .join("toolchains")
                    .join(elan_dir_name(TOOLCHAIN));
                if !d.join("bin").join("lean").is_file() {
                    eprintln!("oracle: installing {TOOLCHAIN} with elan");
                    std::fs::create_dir_all(logs).map_err(|e| e.to_string())?;
                    process::run_checked(
                        &Spec::new("elan", ".").args(["toolchain", "install", TOOLCHAIN]),
                        &logs.join("elan-install.log"),
                        "elan toolchain install",
                    )?;
                }
                d
            }
        };
        let lean = dir.join("bin").join("lean");
        let out = std::process::Command::new(&lean)
            .arg("--version")
            .output()
            .map_err(|e| format!("{}: {e}", lean.display()))?;
        if !out.status.success() {
            return Err(format!("{} --version failed", lean.display()));
        }
        let version = String::from_utf8_lossy(&out.stdout).trim().to_string();
        let githash = version
            .split("commit ")
            .nth(1)
            .and_then(|s| s.split([',', ')']).next())
            .unwrap_or("")
            .trim()
            .to_string();
        if githash != GITHASH && !allow_other {
            return Err(format!(
<<<<<<< branch
                "{} is not Lean {} ({version}); pass --allow-other-reference to use it anyway",
                dir.display(),
                slean_base::lean_release::TAG
||||||| base
                "{} is not Lean v4.36.0 ({version}); pass --allow-other-reference to use it anyway",
                dir.display()
=======
                "{} is not Lean {TAG} ({version}); pass --allow-other-reference to use it anyway",
                dir.display()
>>>>>>> main
            ));
        }
        Ok(Reference {
            dir,
            version,
            githash,
        })
    }

    /// The toolchain as elan and a project's `lean-toolchain` name it (`leanprover/lean4:v4.37.0-rc2`,
    /// from `Lean (version 4.37.0-rc2, …)`); [`TOOLCHAIN`] when its version cannot be read.
    pub fn name(&self) -> String {
        self.version
            .split("version ")
            .nth(1)
            .and_then(|r| r.split([',', ')']).next())
            .map(|v| format!("leanprover/lean4:v{}", v.trim()))
            .unwrap_or_else(|| TOOLCHAIN.to_string())
    }

    /// spec 040 FR96: an error when the Lake project `dir` is made for another Lean than this one (its
    /// `lean-toolchain` says which): stock Lean's result on it would be no reference.
    pub fn check_project(&self, dir: &Path) -> Result<(), String> {
        let file = dir.join("lean-toolchain");
        let text =
            std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        let theirs = match text.trim() {
            t if t.contains(':') => t.to_string(),
            t => format!("leanprover/lean4:{t}"),
        };
        let ours = self.name();
        if theirs == ours {
            return Ok(());
        }
        Err(format!(
            "{} is made for {theirs}, and the stock Lean to compare with is {ours}: nothing was compared (engines/slean-base/src/lean_release.rs names the branch's Lean and its Mathlib)",
            dir.display()
        ))
    }

    pub fn bin(&self, tool: &str) -> PathBuf {
        self.dir.join("bin").join(tool)
    }

    /// `PATH` with the toolchain's `bin` first.
    pub fn path_var(&self) -> OsString {
        let mut path = OsString::from(self.dir.join("bin"));
        if let Some(p) = std::env::var_os("PATH") {
            path.push(":");
            path.push(p);
        }
        path
    }

    /// Runs a tool of the toolchain with a clean Lean environment and the toolchain first on
    /// `PATH`.
    pub fn spec(&self, tool: &str, cwd: impl Into<PathBuf>) -> Spec {
        clean_env(Spec::new(self.bin(tool), cwd)).env("PATH", self.path_var())
    }
}

/// Removes the Lean-related variables of the oracle's environment from a command, and `CI`,
/// which Mathlib's `says` tactic reads (with it set, `X says Y` re-runs `X`; Mathlib's cache
/// is built with `CI=1`): corpora that need it set it. When the oracle runs behind a proxy (for
/// downloads), loopback addresses are exempted from it, so that tests that talk to a local
/// server reach it directly, as on a machine without a proxy.
pub fn clean_env(mut spec: Spec) -> Spec {
    for v in LEAN_VARS {
        spec = spec.env_remove(*v);
    }
    spec = spec.env_remove("CI");
    // slean's switches reach slean only explicitly (`Slean::env`, part of its results' key),
    // and no LEAN_* or LAKE_* variable of the oracle's environment reaches any tool.
    for (k, _) in std::env::vars() {
        if steers_lean(&k) {
            spec = spec.env_remove(k);
        }
    }
    let proxied = ["http_proxy", "https_proxy", "HTTP_PROXY", "HTTPS_PROXY"]
        .iter()
        .any(|v| std::env::var_os(v).is_some_and(|x| !x.is_empty()));
    if proxied {
        let mut no_proxy = std::env::var("no_proxy")
            .or_else(|_| std::env::var("NO_PROXY"))
            .unwrap_or_default();
        for host in ["localhost", "127.0.0.1", "::1"] {
            if !no_proxy.split(',').any(|h| h.trim() == host) {
                if !no_proxy.is_empty() {
                    no_proxy.push(',');
                }
                no_proxy.push_str(host);
            }
        }
        spec = spec.env("no_proxy", &no_proxy).env("NO_PROXY", &no_proxy);
    }
    spec
}

#[cfg(test)]
mod reference_tests {
    use super::{Reference, TOOLCHAIN};

    /// spec 004 FR53: every variable that points Lean's tools at another toolchain, or sets one of
    /// slean's switches, is kept from a tool run as a user's; the user's own are passed on
    /// (positive controls).
    #[test]
    fn what_steers_lean_is_not_passed_on() {
        for v in [
            "LEAN_SYSROOT",
            "LEAN_PATH",
            "LAKE_HOME",
            "LEAN_ANYTHING",
            "SLEAN_PACK",
            "CI",
            "ELAN_TOOLCHAIN",
        ] {
            assert!(super::steers_lean(v), "{v}");
        }
        for v in ["PATH", "HOME", "XDG_CACHE_HOME", "https_proxy", "ELAN_HOME"] {
            assert!(!super::steers_lean(v), "{v}");
        }
        // Cargo gives a test what it asks of slean's build; whatever is set, no tool gets it.
        let kept = super::users_command("true");
        let passed = |k: &std::ffi::OsStr| !kept.get_envs().any(|(n, v)| n == k && v.is_none());
        for (k, _) in std::env::vars_os() {
            assert_eq!(
                passed(&k),
                !k.to_str().is_some_and(super::steers_lean),
                "{k:?}"
            );
        }
    }

    fn reference(version: &str) -> Reference {
        Reference {
            dir: "/t".into(),
            version: version.into(),
            githash: String::new(),
        }
    }

    /// spec 040 FR80: a run's Lean version is its reference's, as its `lean --version` says it (what
    /// `lean-toolchain` files are set to and held to).
    #[test]
    fn runs_take_the_reference_toolchain_version() {
        let rc = "Lean (version 4.37.0-rc2, x86_64-unknown-linux-gnu, commit abc, Release)";
        assert_eq!(reference(rc).name(), "leanprover/lean4:v4.37.0-rc2");
        assert_eq!(reference("garbage").name(), TOOLCHAIN);
    }

    /// spec 040 FR96: a Lake project made for another Lean than the stock one it would be compared on is
    /// refused, naming both, and so is one that does not say; its own Lean's, however it writes the
    /// name, is accepted (positive control).
    #[test]
    fn a_project_for_another_lean_is_refused() {
        let dir = std::env::temp_dir().join(format!("slean-project-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let on = |version: &str| {
            reference(&format!(
                "Lean (version {version}, x86_64-unknown-linux-gnu)"
            ))
            .check_project(&dir)
        };
        assert!(on("4.36.0").is_err(), "no lean-toolchain");
        for name in ["leanprover/lean4:v4.36.0\n", "v4.36.0"] {
            std::fs::write(dir.join("lean-toolchain"), name).unwrap();
            assert_eq!(on("4.36.0"), Ok(()));
            let e = on("4.33.1").unwrap_err();
            assert!(
                e.contains("lean4:v4.36.0") && e.contains("lean4:v4.33.1"),
                "{e}"
            );
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
