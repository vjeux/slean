//! Tools that Lean's test suite expects from the machine, supplied when the machine's own do
//! not behave like those of Lean's CI. Each one is decided by a check, not by the machine's
//! name, and the report says which were supplied and why.
//!
//! - `python3`: some tests stop a Python server by killing the process they started; where
//!   `python3` on `PATH` is a launcher that runs the interpreter as a child, the interpreter
//!   survives and keeps its port (Lake's `samply` test). Tests get the interpreter itself.
//! - `curl`: Lake parses curl's `--write-out '%{json}'`, which older curls (7.76) print as
//!   invalid JSON (`"http_code":000`). Tests get curl 8.23.0, built from source.
//! - `jq`: Lake's tests match their JSON with `jq -e -- FILTER FILE`, and jq before 1.7 does not
//!   take `--` (it prints its usage). Tests get jq 1.7.1, the version of Lean's CI runners,
//!   built from source.

use crate::corpus::Ctx;
use crate::process::{self, Spec};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::time::Duration;

const CURL_VERSION: &str = "8.23.0";
const CURL_SHA256: &str = "8dadd7d2536a314f982ad05a651b713f426bf7d02cc2c76cffb9796f2218e6c5";
const JQ_VERSION: &str = "1.7.1";
const JQ_SHA256: &str = "478c9ca129fd2e3443fe27314b455e211e0d8c60bc8ff7df703873deeee580c2";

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

/// A tool built from its release tarball (`<name>-<version>/` inside, an autoconf `configure`)
/// under `<dir>/<name>-<version>` once, its SHA-256 checked: the installed executable.
struct Source<'a> {
    name: &'a str,
    version: &'a str,
    url: String,
    sha256: &'a str,
    configure: &'a [&'a str],
}

fn build_from_source(ctx: &Ctx, dir: &Path, s: &Source) -> Result<PathBuf, String> {
    let (name, version) = (s.name, s.version);
    let prefix = dir.join(format!("{name}-{version}"));
    let exe = prefix.join("bin").join(name);
    if exe.is_file() {
        return Ok(exe);
    }
    eprintln!("oracle: building {name} {version} for Lean's tests");
    let logs = ctx.logs.join("tools");
    std::fs::create_dir_all(&logs).map_err(|e| e.to_string())?;
    let build = dir.join("build");
    crate::fetch::remove_tree(&build)?;
    std::fs::create_dir_all(&build).map_err(|e| e.to_string())?;
    let file = s.url.rsplit('/').next().unwrap_or(name);
    let tarball = build.join(file);
    let long = Duration::from_secs(1800);
    process::run_checked(
        &Spec::new("curl", &build)
            .args(["-sSfL", "-o"])
            .arg(&tarball)
            .arg(&s.url)
            .timeout(long),
        &logs.join(format!("{name}-download.log")),
        &format!("downloading {}", s.url),
    )?;
    let bytes = std::fs::read(&tarball).map_err(|e| e.to_string())?;
    let sum = format!("{:x}", Sha256::digest(&bytes));
    if sum != s.sha256 {
        return Err(format!("{}: SHA-256 {sum}, expected {}", s.url, s.sha256));
    }
    process::run_checked(
        &Spec::new("tar", &build)
            .arg("xf")
            .arg(&tarball)
            .timeout(long),
        &logs.join(format!("{name}-tar.log")),
        "tar",
    )?;
    let src = build.join(format!("{name}-{version}"));
    let configure = Spec::new(src.join("configure"), &src)
        .arg(format!("--prefix={}", prefix.display()))
        .args(s.configure.iter().copied())
        .timeout(long);
    process::run_checked(
        &configure,
        &logs.join(format!("{name}-configure.log")),
        &format!("configuring {name}"),
    )?;
    let room = crate::room::take(256 * crate::room::MIB, usize::MAX);
    process::run_checked(
        &Spec::new("make", &src)
            .arg(format!("-j{}", room.at_once))
            .timeout(long),
        &logs.join(format!("{name}-make.log")),
        &format!("building {name}"),
    )?;
    process::run_checked(
        &Spec::new("make", &src).arg("install").timeout(long),
        &logs.join(format!("{name}-install.log")),
        &format!("installing {name}"),
    )?;
    crate::fetch::remove_tree(&build)?;
    Ok(exe)
}

fn curl(ctx: &Ctx, dir: &Path, bin: &Path, notes: &mut Vec<String>) -> Result<(), String> {
    if curl_json_ok() {
        return Ok(());
    }
    let exe = build_from_source(
        ctx,
        dir,
        &Source {
            name: "curl",
            version: CURL_VERSION,
            url: format!("https://curl.se/download/curl-{CURL_VERSION}.tar.xz"),
            sha256: CURL_SHA256,
            configure: &[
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
            ],
        },
    )?;
    link(&exe, &bin.join("curl"))?;
    notes.push(format!(
        "the machine's curl prints `--write-out '%{{json}}'` as invalid JSON (Lake parses it); tests get curl {CURL_VERSION}, built from source"
    ));
    Ok(())
}

/// Whether the machine's jq takes `--` before its filter (`jq -e -- . FILE`), as jq 1.7 does.
fn jq_end_of_options_ok() -> bool {
    use std::io::Write;
    let Ok(mut child) = std::process::Command::new("jq")
        .args(["-e", "--", "."])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
    else {
        return false;
    };
    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(b"true");
    }
    child.wait().is_ok_and(|s| s.success())
}

fn jq(ctx: &Ctx, dir: &Path, bin: &Path, notes: &mut Vec<String>) -> Result<(), String> {
    if jq_end_of_options_ok() {
        return Ok(());
    }
    let exe = build_from_source(
        ctx,
        dir,
        &Source {
            name: "jq",
            version: JQ_VERSION,
            url: format!(
                "https://github.com/jqlang/jq/releases/download/jq-{JQ_VERSION}/jq-{JQ_VERSION}.tar.gz"
            ),
            sha256: JQ_SHA256,
            configure: &[
                "--with-oniguruma=builtin",
                "--disable-docs",
                "--disable-maintainer-mode",
                "--disable-shared",
            ],
        },
    )?;
    link(&exe, &bin.join("jq"))?;
    notes.push(format!(
        "the machine's jq does not take `--` before its filter (Lake's tests pass it); tests get jq {JQ_VERSION}, built from source"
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
    jq(ctx, &dir, &bin, &mut notes)?;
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
