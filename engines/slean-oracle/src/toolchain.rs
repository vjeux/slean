//! The reference Lean: the official release this branch implements (`slean_base::lean_release`),
//! installed with elan.

use crate::process::{self, Spec};
use std::ffi::OsString;
use std::path::{Path, PathBuf};

/// The toolchain slean is compared against: the stock toolchain of the branch's release.
pub const TOOLCHAIN: &str = slean_base::lean_release::TOOLCHAIN;
/// Its commit (`Lean.githash`), checked so that a different build is never used by accident.
pub const GITHASH: &str = slean_base::lean_release::GITHASH;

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
                "{} is not Lean {} ({version}); pass --allow-other-reference to use it anyway",
                dir.display(),
                slean_base::lean_release::TAG
            ));
        }
        Ok(Reference {
            dir,
            version,
            githash,
        })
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
        if k.starts_with("SLEAN_") || k.starts_with("LEAN_") || k.starts_with("LAKE_") {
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
