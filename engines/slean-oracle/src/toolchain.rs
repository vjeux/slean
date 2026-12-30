//! The reference Lean: the official release this branch implements (`slean_base::lean_release`),
//! installed with elan.

use crate::process::{self, Spec};
use std::ffi::OsString;
use std::path::{Path, PathBuf};

pub use slean_base::lean_release::{GITHASH, TAG, TOOLCHAIN};
pub use slean_test_env::tools::{CRASHES, LEAN_VARS, steers_lean, users_command};

#[derive(Clone, Debug)]
pub struct Reference {
    /// The toolchain directory (holding `bin/lean`, `lib/lean`, …).
    pub dir: PathBuf,
    /// The first line of `lean --version`.
    pub version: String,
    pub githash: String,
}

/// The directories of `lean_path` but for `library`, whatever it's called there.
fn packages(lean_path: &str, library: &Path) -> Vec<PathBuf> {
    let real = |p: &Path| p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
    let own = real(library);
    let all = std::env::split_paths(lean_path);
    all.filter(|p| !p.as_os_str().is_empty() && real(p) != own)
        .collect()
}

pub fn elan_home() -> PathBuf {
    match std::env::var_os("ELAN_HOME") {
        Some(h) => PathBuf::from(h),
        None => PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".elan"),
    }
}

/// elan's directory name for a toolchain: `leanprover/lean4:v4.36.0` →
/// `leanprover--lean4---v4.36.0`.
pub fn elan_dir_name(toolchain: &str) -> String {
    toolchain.replace('/', "--").replace(':', "---")
}

impl Reference {
    /// The toolchain in `explicit`, or elan's copy of [`TOOLCHAIN`] (installed with elan if
    /// missing). Fails if its commit is not [`GITHASH`] or it is slean's (spec 004 FR71), unless
    /// `allow_other` is set.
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
                "{} is not Lean {TAG} ({version}); pass --allow-other-reference to use it anyway",
                dir.display()
            ));
        }
        if !allow_other {
            slean_test_env::refuse_slean(&dir)?;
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

    /// Where the modules of the Lake project `dir` and of its packages lie, as this toolchain's `lake env` says: `LEAN_PATH` without the toolchain's own
    /// library, which `lake env` puts last. Each side has its own: a slean that's given stock Lean's reads that one's core.
    pub fn packages_of(&self, dir: &Path) -> Result<Vec<PathBuf>, String> {
        let out = std::process::Command::new(self.bin("lake"))
            .args(["env", "printenv", "LEAN_PATH"])
            .current_dir(dir)
            .env("PATH", self.path_var())
            .env_remove("LEAN_PATH")
            .output()
            .map_err(|e| format!("lake env: {e}"))?;
        if !out.status.success() {
            return Err(format!(
                "lake env printenv LEAN_PATH failed: {}",
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        let all = String::from_utf8_lossy(&out.stdout).trim().to_string();
        match packages(&all, &self.dir.join("lib/lean")) {
            of if of.is_empty() => Err("lake env printed a LEAN_PATH without a package".into()),
            of => Ok(of),
        }
    }

    /// `PATH` with the toolchain's `bin` first.
    pub fn path_var(&self) -> OsString {
        path_with(&self.dir.join("bin"))
    }

    /// Runs a tool of the toolchain with a clean Lean environment and the toolchain first on
    /// `PATH`.
    pub fn spec(&self, tool: &str, cwd: impl Into<PathBuf>) -> Spec {
        clean_env(Spec::new(self.bin(tool), cwd)).env("PATH", self.path_var())
    }
}

/// `PATH` with the directory `bin` first.
pub fn path_with(bin: &Path) -> OsString {
    path_from([bin.to_path_buf()])
}

/// `PATH` with the directories `first` before those that it has.
pub fn path_from(first: impl IntoIterator<Item = PathBuf>) -> OsString {
    let has = std::env::var_os("PATH").filter(|p| !p.is_empty());
    let has = has.iter().flat_map(std::env::split_paths);
    std::env::join_paths(first.into_iter().chain(has))
        .expect("no directory in PATH has its separator in its name")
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
    use super::{Reference, TOOLCHAIN, packages};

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

    /// spec 040 FR132: each side reads its own library. What `lake env` says of a project is given on without the toolchain's, whatever path names it there.
    #[test]
    fn the_toolchains_library_is_no_package_of_a_project() {
        let dir = std::env::temp_dir().join(format!("slean-packages-{}", std::process::id()));
        let (library, package) = (dir.join("t/lib/lean"), dir.join("p/.lake/build/lib/lean"));
        for d in [&library, &package] {
            std::fs::create_dir_all(d).unwrap();
        }
        let link = dir.join("link");
        crate::fetch::symlink_any(&dir.join("t"), &link).unwrap();
        for own in [&library, &link.join("lib/lean")] {
            let all = std::env::join_paths([&package, own]).unwrap();
            let all = all.into_string().unwrap();
            assert_eq!(packages(&all, &library), [package.clone()]);
        }
        let none = library.to_string_lossy();
        assert!(packages(&none, &library).is_empty() && packages("", &library).is_empty());
        let _ = std::fs::remove_dir_all(&dir);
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
