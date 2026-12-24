//! git, as xtask runs it: in a directory, through the relay where this machine doesn't reach GitHub itself ([`crate::relay`]).

use std::path::Path;
use std::process::Command;

/// Runs git in `dir`: whether it succeeded, and what it said.
pub(crate) fn run(dir: &Path, args: &[&str]) -> Result<(bool, String), String> {
    if let Some(r) = crate::relay::intercept(dir, args) {
        let (ok, out, err) = r?;
        return Ok((ok, out + &err));
    }
    let o = Command::new("git")
        .args(both_names(args))
        .current_dir(dir)
        .output()
        .map_err(|e| format!("git {}: {e}", crate::relay::shown(args)))?;
    Ok((
        o.status.success(),
        String::from_utf8_lossy(&o.stdout).to_string() + &String::from_utf8_lossy(&o.stderr),
    ))
}

pub(crate) fn out(dir: &Path, args: &[&str]) -> Result<String, String> {
    if let Some(r) = crate::relay::intercept(dir, args) {
        let (ok, out, err) = r?;
        if !ok {
            return Err(format!("git {}: {}", crate::relay::shown(args), err.trim()));
        }
        return Ok(out.trim().to_string());
    }
    let o = Command::new("git")
        .args(both_names(args))
        .current_dir(dir)
        .output()
        .map_err(|e| format!("git {}: {e}", crate::relay::shown(args)))?;
    if !o.status.success() {
        return Err(format!(
            "git {}: {}",
            crate::relay::shown(args),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
}

/// `args` for git, a `diff` or `log` naming a renamed file by both its names (spec 004 FR1), code moved
/// to a documentation name being code taken out, and each name as it is, not quoted: a letter beyond
/// ASCII would hide how it ends.
pub(crate) fn both_names<'a>(args: &[&'a str]) -> Vec<&'a str> {
    let mut args = args.to_vec();
    if matches!(args.first(), Some(&"diff" | &"log")) {
        args.insert(1, "--no-renames");
        args.splice(0..0, ["-c", "core.quotePath=false"]);
    }
    args
}

/// The `-c` options that authenticate a push with the GitHub CLI's token, when `gh` has one
/// (otherwise git's own credentials are used).
pub(crate) fn auth_options() -> Vec<String> {
    let Ok(o) = Command::new("gh").args(["auth", "token"]).output() else {
        return vec![];
    };
    let token = String::from_utf8_lossy(&o.stdout).trim().to_string();
    if !o.status.success() || token.is_empty() {
        return vec![];
    }
    let basic = base64(format!("x-access-token:{token}").as_bytes());
    vec![
        "-c".into(),
        "credential.helper=".into(),
        "-c".into(),
        format!("http.extraHeader=Authorization: Basic {basic}"),
        // A stalled transfer (under 1 KB/s for a minute) fails instead of hanging the caller.
        "-c".into(),
        "http.lowSpeedLimit=1000".into(),
        "-c".into(),
        "http.lowSpeedTime=60".into(),
    ]
}

fn base64(bytes: &[u8]) -> String {
    const T: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::new();
    for chunk in bytes.chunks(3) {
        let b = [
            chunk[0],
            *chunk.get(1).unwrap_or(&0),
            *chunk.get(2).unwrap_or(&0),
        ];
        let n = (b[0] as u32) << 16 | (b[1] as u32) << 8 | b[2] as u32;
        for i in 0..4 {
            if i <= chunk.len() {
                out.push(T[(n >> (18 - 6 * i) & 63) as usize] as char);
            } else {
                out.push('=');
            }
        }
    }
    out
}
