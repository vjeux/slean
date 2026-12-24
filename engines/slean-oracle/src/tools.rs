//! Tools that Lean's test suite expects from the machine, supplied when the machine's own do
//! not behave like those of Lean's CI. Each one is decided by a check, not by the machine's
//! name, and the report says which were supplied and why.
//!
//! - `python3`: some tests stop a Python server by killing the process they started; where
//!   `python3` on `PATH` is a launcher that runs the interpreter as a child, the interpreter
//!   survives and keeps its port (Lake's `samply` test). Tests get the interpreter itself.
//! - `curl`: Lake parses curl's `--write-out '%{json}'`, which older curls (7.76) print as
//!   invalid JSON (`"http_code":000`). Tests get curl 8.23.0, built from source.

use crate::corpus::Ctx;
use crate::process::{self, Spec};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::time::Duration;

const CURL_VERSION: &str = "8.23.0";
const CURL_SHA256: &str = "8dadd7d2536a314f982ad05a651b713f426bf7d02cc2c76cffb9796f2218e6c5";

pub struct TestTools {
    /// Directory to put on `PATH` after the toolchain's.
    pub bin: PathBuf,
    /// Directory to put before [`TestTools::bin`] on slean's side alone: its `diff`
    /// ([`crate::diff_shim`]).
    pub slean_bin: PathBuf,
    /// What was supplied, and why.
    pub notes: Vec<String>,
}

/// The first `name` on `PATH`, resolved.
fn which(name: &str) -> Option<PathBuf> {
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path)
        .map(|d| d.join(name))
        .find(|p| p.is_file())
        .and_then(|p| p.canonicalize().ok())
}

fn link(target: &Path, at: &Path) -> Result<(), String> {
    crate::fetch::remove_tree(at)?;
    crate::fetch::symlink_any(target, at).map_err(|e| format!("{}: {e}", at.display()))
}

fn python(bin: &Path, notes: &mut Vec<String>) -> Result<(), String> {
    let Some(launcher) = which("python3") else {
        return Ok(());
    };
    let out = std::process::Command::new(&launcher)
        .args(["-c", "import sys; print(sys.executable)"])
        .output()
        .map_err(|e| format!("python3: {e}"))?;
    let exe = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
    let exe = exe.canonicalize().unwrap_or(exe);
    if out.status.success() && exe.is_file() && exe != launcher {
        link(&exe, &bin.join("python3"))?;
        link(&exe, &bin.join("python"))?;
        notes.push(format!(
            "python3 on PATH ({}) runs the interpreter as a child process; tests get the interpreter itself ({})",
            launcher.display(),
            exe.display()
        ));
    }
    Ok(())
}

/// Whether the machine's curl prints `--write-out '%{json}'` as valid JSON.
fn curl_json_ok() -> bool {
    let Ok(out) = std::process::Command::new("curl")
        .args(["-s", "-w", "%{json}", "-o", "/dev/null", "file:///dev/null"])
        .output()
    else {
        return false;
    };
    serde_json::from_slice::<serde_json::Value>(&out.stdout).is_ok()
}

fn curl(ctx: &Ctx, dir: &Path, bin: &Path, notes: &mut Vec<String>) -> Result<(), String> {
    if curl_json_ok() {
        return Ok(());
    }
    let prefix = dir.join(format!("curl-{CURL_VERSION}"));
    let exe = prefix.join("bin").join("curl");
    if !exe.is_file() {
        eprintln!("oracle: building curl {CURL_VERSION} for Lean's tests");
        let logs = ctx.logs.join("tools");
        std::fs::create_dir_all(&logs).map_err(|e| e.to_string())?;
        let build = dir.join("build");
        crate::fetch::remove_tree(&build)?;
        std::fs::create_dir_all(&build).map_err(|e| e.to_string())?;
        let tarball = build.join(format!("curl-{CURL_VERSION}.tar.xz"));
        let url = format!("https://curl.se/download/curl-{CURL_VERSION}.tar.xz");
        let long = Duration::from_secs(1800);
        process::run_checked(
            &Spec::new("curl", &build)
                .args(["-sSfL", "-o"])
                .arg(&tarball)
                .arg(&url)
                .timeout(long),
            &logs.join("curl-download.log"),
            &format!("downloading {url}"),
        )?;
        let bytes = std::fs::read(&tarball).map_err(|e| e.to_string())?;
        let sum = format!("{:x}", Sha256::digest(&bytes));
        if sum != CURL_SHA256 {
            return Err(format!("{url}: SHA-256 {sum}, expected {CURL_SHA256}"));
        }
        process::run_checked(
            &Spec::new("tar", &build)
                .arg("xf")
                .arg(&tarball)
                .timeout(long),
            &logs.join("curl-tar.log"),
            "tar",
        )?;
        let src = build.join(format!("curl-{CURL_VERSION}"));
        let mut configure = Spec::new(src.join("configure"), &src)
            .arg(format!("--prefix={}", prefix.display()))
            .timeout(long);
        for flag in [
            "--with-openssl",
            "--disable-shared",
            "--disable-ldap",
            "--disable-docs",
            "--disable-manual",
            "--without-libpsl",
            "--without-brotli",
            "--without-zstd",
            "--without-nghttp2",
            "--without-libidn2",
            "--without-libssh",
            "--without-libssh2",
        ] {
            configure = configure.arg(flag);
        }
        process::run_checked(
            &configure,
            &logs.join("curl-configure.log"),
            "configuring curl",
        )?;
        let room = crate::room::take(256 * crate::room::MIB, usize::MAX);
        process::run_checked(
            &Spec::new("make", &src)
                .arg(format!("-j{}", room.at_once))
                .timeout(long),
            &logs.join("curl-make.log"),
            "building curl",
        )?;
        process::run_checked(
            &Spec::new("make", &src).arg("install").timeout(long),
            &logs.join("curl-install.log"),
            "installing curl",
        )?;
        crate::fetch::remove_tree(&build)?;
    }
    link(&exe, &bin.join("curl"))?;
    notes.push(format!(
        "the machine's curl prints `--write-out '%{{json}}'` as invalid JSON (Lake parses it); tests get curl {CURL_VERSION}, built from source"
    ));
    Ok(())
}

/// Prepares the tools directory (once per work directory and machine).
pub fn prepare(ctx: &Ctx) -> Result<TestTools, String> {
    let dir = ctx.work.join("tools");
    let bin = dir.join("bin");
    std::fs::create_dir_all(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
    let mut notes = vec![];
    python(&bin, &mut notes)?;
    curl(ctx, &dir, &bin, &mut notes)?;
    let slean_bin = dir.join("slean-bin");
    std::fs::create_dir_all(&slean_bin).map_err(|e| format!("{}: {e}", slean_bin.display()))?;
    let exe = process::self_exe().map_err(|e| format!("the oracle's executable: {e}"))?;
    link(&exe, &slean_bin.join(crate::diff_shim::NAME))?;
    Ok(TestTools {
        bin,
        slean_bin,
        notes,
    })
}
