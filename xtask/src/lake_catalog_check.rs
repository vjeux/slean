//! `cargo xtask lake-catalog-check`: slean's native `lakefile.toml` reading and workspace loading
//! (spec 031 FR113) against stock Lake v4.36.0 (FR114), in three phases:
//! - TOML: the 605 files of ports/slean-lake/tests/data/toml-golden.tsv, each read by slean's
//!   `lake script run golden` (tests/data/toml-golden-lakefile.lean, whose script calls
//!   `Lake.Toml.loadToml`: in `lake`, slean's native reader), must print the line stock Lake
//!   printed: the same table or the same messages;
//! - lakefile: each `lakefile.toml` of tests/data/lakefile-toml-golden.tsv, in a workspace of its
//!   own, must give slean's `lake env true` stock Lake's exit code, output and errors;
//! - catalog: each workspace is loaded both ways in one process (`SLEAN_DEBUG=lake-catalog-check`:
//!   the native load, then Lake's own, their catalogs and logs compared), and must match, or fall
//!   back for a reason the native load gives (a `lakefile.lean`, ...). Workspaces: every one under
//!   `--lean-tests DIR` (Lean v4.36.0's tests/lake/tests: each directory with a Lake
//!   configuration) and each `--workspace DIR`, copied to a scratch directory first (a root
//!   configured by `lakefile.lean` with its top-level files alone, which decide its fallback),
//!   its Git dependencies cloned from `--packages-from DIR` (repositories by package name) at its
//!   manifest's revisions, with its manifest's URLs as `origin`.
//!
//! The goldens came from stock Lake v4.36.0 (tests/data's files say how); the check runs slean's
//! toolchain alone.

use crate::util::{Args, repo_root};
use slean_oracle::toolchain::users_command;
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const USAGE: &str = "  lake-catalog-check [--slean DIR] [--lean-tests DIR] [--workspace DIR]...
             [--packages-from DIR] [--phase toml|lakefile|catalog]...
      Checks slean's native lakefile.toml reading and workspace loading (spec 031 FR113,
      FR114): the TOML golden's 605 files through `lake script run` (tables and messages equal to
      stock Lake's), the lakefile golden's 81 lakefile.toml files through `lake env true`
      (stock Lake's exit codes and output), and each workspace under --lean-tests DIR (Lean
      its tests/lake/tests) and each --workspace DIR loaded both ways in one process
      (`SLEAN_DEBUG=lake-catalog-check`): it must match Lake's load or fall back. Workspaces are
      copied first, their Git dependencies cloned from --packages-from DIR (a directory of
      repositories by package name) at their manifest's revisions. DIR (--slean) is a slean
      toolchain (default target/slean-toolchain). Fails on any difference.
";

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(
        args,
        &["slean", "lean-tests", "workspace", "packages-from", "phase"],
    )?;
    args.check(&["slean", "lean-tests", "workspace", "packages-from", "phase"])?;
    let toolchain = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target/slean-toolchain"));
    let lake = toolchain.join("bin/lake");
    if !lake.is_file() {
        return Err(format!(
            "{}: no lake (build it with `cargo xtask slean`)",
            lake.display()
        ));
    }
    let phases: Vec<&str> = args
        .flags
        .iter()
        .filter(|(k, _)| k == "phase")
        .filter_map(|(_, v)| v.as_deref())
        .collect();
    let wants = |p: &str| phases.is_empty() || phases.contains(&p);
    let scratch = std::env::temp_dir().join(format!("slean-lake-catalog-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&scratch);
    std::fs::create_dir_all(&scratch).map_err(|e| format!("{}: {e}", scratch.display()))?;
    let (mut failures, mut looked_at) = (Vec::new(), Vec::new());
    if wants("toml") {
        let (n, wrong) = toml_phase(&lake, &scratch.join("toml"))?;
        looked_at.push(format!("{n} TOML files"));
        failures.extend(wrong);
    }
    if wants("lakefile") {
        let (n, wrong) = lakefile_phase(&lake, &scratch.join("lakefile"))?;
        looked_at.push(format!("{n} lakefile.toml files"));
        failures.extend(wrong);
    }
    if wants("catalog") {
        // Each workspace with the directory copied for it: a test's whole directory (its
        // workspaces' path dependencies on one another resolve), a `--workspace` itself.
        let mut workspaces: Vec<(PathBuf, PathBuf)> = Vec::new();
        if let Some(t) = args.value("lean-tests") {
            let mut found = Vec::new();
            collect_workspaces(Path::new(t), 0, &mut found);
            for ws in found {
                let rel = ws.strip_prefix(t).unwrap_or(&ws).to_path_buf();
                let top = rel.components().next().map(|c| Path::new(t).join(c));
                workspaces.push((top.unwrap_or_else(|| ws.clone()), ws));
            }
        }
        workspaces.extend(
            args.flags
                .iter()
                .filter(|(k, _)| k == "workspace")
                .filter_map(|(_, v)| v.as_deref().map(|w| (PathBuf::from(w), PathBuf::from(w)))),
        );
        if workspaces.is_empty() {
            return Err("the catalog phase has no workspace: --lean-tests DIR or --workspace DIR names them, --phase leaves it out".into());
        }
        looked_at.push(format!("{} workspaces", workspaces.len()));
        let packages_from = args.value("packages-from").map(PathBuf::from);
        failures.extend(catalog_phase(
            &lake,
            &scratch.join("ws"),
            &workspaces,
            packages_from.as_deref(),
        )?);
    }
    let _ = std::fs::remove_dir_all(&scratch);
    if failures.is_empty() {
        println!("lake-catalog-check: OK: {}", looked_at.join(", "));
        Ok(())
    } else {
        Err(format!(
            "lake-catalog-check: {} failure(s):\n{}",
            failures.len(),
            failures.join("\n")
        ))
    }
}

/// The golden files' escapes undone: `\\`, `\t`, `\n`, `\r`, `\xHH`.
fn unesc(s: &str) -> Vec<u8> {
    let (b, mut out, mut i) = (s.as_bytes(), Vec::new(), 0);
    while i < b.len() {
        if b[i] == b'\\' && i + 1 < b.len() {
            match b[i + 1] {
                b'\\' => out.push(b'\\'),
                b't' => out.push(b'\t'),
                b'n' => out.push(b'\n'),
                b'r' => out.push(b'\r'),
                b'x' if i + 3 < b.len() => {
                    let h = std::str::from_utf8(&b[i + 2..i + 4]).unwrap_or("00");
                    out.push(u8::from_str_radix(h, 16).unwrap_or(0));
                    i += 4;
                    continue;
                }
                c => {
                    out.push(b'\\');
                    out.push(c);
                }
            }
            i += 2;
        } else {
            out.push(b[i]);
            i += 1;
        }
    }
    out
}

fn data(name: &str) -> Result<String, String> {
    let p = repo_root().join("ports/slean-lake/tests/data").join(name);
    std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))
}

/// `lake ARGS` in `dir` (no CDN, no other slean diagnostics): its exit code, stdout and stderr.
fn lake_in(
    lake: &Path,
    dir: &Path,
    args: &[&str],
    env: &[(&str, &str)],
) -> Result<(i32, String, String), String> {
    let mut c = users_command(lake);
    c.args(args)
        .current_dir(dir)
        .env("SLEAN_CDN", "0")
        .env("GIT_TERMINAL_PROMPT", "0")
        .stdin(Stdio::null());
    for (k, v) in env {
        c.env(k, v);
    }
    let o = c.output().map_err(|e| format!("{}: {e}", lake.display()))?;
    Ok((
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).into_owned(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
    ))
}

fn toml_phase(lake: &Path, dir: &Path) -> Result<(usize, Vec<String>), String> {
    let golden = data("toml-golden.tsv")?;
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    std::fs::write(
        dir.join("lakefile.lean"),
        data("toml-golden-lakefile.lean")?,
    )
    .map_err(|e| e.to_string())?;
    let mut names = Vec::new();
    for line in golden.lines() {
        let mut cols = line.splitn(3, '\t');
        let (name, bytes) = (cols.next().unwrap_or(""), cols.next().unwrap_or(""));
        let p = dir.join(name);
        std::fs::create_dir_all(p.parent().unwrap()).map_err(|e| e.to_string())?;
        std::fs::write(&p, unesc(bytes)).map_err(|e| format!("{}: {e}", p.display()))?;
        names.push(name.to_string());
    }
    let mut args = vec!["script", "run", "golden"];
    args.extend(names.iter().map(String::as_str));
    let (code, out, err) = lake_in(lake, dir, &args, &[])?;
    if code != 0 {
        let wrong = format!("toml: `lake script run golden` exited with {code}:\n{err}");
        return Ok((names.len(), vec![wrong]));
    }
    let (want, got): (Vec<&str>, Vec<&str>) = (golden.lines().collect(), out.lines().collect());
    let mut failures = Vec::new();
    for i in 0..want.len().max(got.len()) {
        let (w, g) = (want.get(i).copied(), got.get(i).copied());
        if w != g {
            failures.push(format!(
                "toml: line {}:\n  lake:  {}\n  slean: {}",
                i + 1,
                w.unwrap_or("(none)"),
                g.unwrap_or("(none)")
            ));
        }
    }
    println!(
        "toml: {} of {} files read as stock Lake reads them",
        want.len() - failures.len().min(want.len()),
        want.len()
    );
    Ok((want.len(), failures))
}

fn lakefile_phase(lake: &Path, dir: &Path) -> Result<(usize, Vec<String>), String> {
    let golden = data("lakefile-toml-golden.tsv")?;
    let mut failures = Vec::new();
    let mut n = 0;
    for (i, line) in golden.lines().enumerate() {
        let cols: Vec<&str> = line.splitn(4, '\t').collect();
        let [bytes, code, out, err] = cols[..] else {
            return Err(format!(
                "lakefile-toml-golden.tsv line {}: not 4 columns",
                i + 1
            ));
        };
        let d = dir.join(format!("{i:03}"));
        std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
        std::fs::write(d.join("lakefile.toml"), unesc(bytes)).map_err(|e| e.to_string())?;
        let (c, o, e) = lake_in(lake, &d, &["env", "true"], &[])?;
        let trim = |s: &str| s.trim_end_matches('\n').to_string();
        let want = (
            code.to_string(),
            trim(&String::from_utf8_lossy(&unesc(out))),
            trim(&String::from_utf8_lossy(&unesc(err))),
        );
        let got = (c.to_string(), trim(&o), trim(&e));
        n += 1;
        if want != got {
            failures.push(format!(
                "lakefile: {bytes}\n  lake:  {want:?}\n  slean: {got:?}"
            ));
        }
        let _ = std::fs::remove_dir_all(&d);
    }
    println!(
        "lakefile: {} of {n} lakefile.toml files give stock Lake's exit code and output",
        n - failures.len()
    );
    Ok((n, failures))
}

/// Every directory under `dir` (to depth 3, `.lake` and `.git` aside) with a Lake configuration.
fn collect_workspaces(dir: &Path, depth: usize, out: &mut Vec<PathBuf>) {
    if dir.join("lakefile.toml").is_file() || dir.join("lakefile.lean").is_file() {
        out.push(dir.to_path_buf());
    }
    if depth >= 3 {
        return;
    }
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    let mut subs: Vec<PathBuf> = rd
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.is_dir() && !p.ends_with(".lake") && !p.ends_with(".git"))
        .collect();
    subs.sort();
    for s in subs {
        collect_workspaces(&s, depth + 1, out);
    }
}

/// Copies `src` to `dst`: every file and symbolic link, `.lake` and `.git` aside; only the
/// top-level files when `top_only`.
fn copy_tree(src: &Path, dst: &Path, top_only: bool) -> Result<(), String> {
    std::fs::create_dir_all(dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    for e in std::fs::read_dir(src).map_err(|e| format!("{}: {e}", src.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        let (from, to) = (e.path(), dst.join(e.file_name()));
        let ty = e.file_type().map_err(|e| e.to_string())?;
        if ty.is_symlink() {
            let target = std::fs::read_link(&from).map_err(|e| e.to_string())?;
            crate::util::symlink_any(&target, &to).map_err(|e| e.to_string())?;
        } else if ty.is_dir() {
            if !top_only && e.file_name() != ".lake" && e.file_name() != ".git" {
                copy_tree(&from, &to, false)?;
            }
        } else {
            std::fs::copy(&from, &to).map_err(|e| format!("{}: {e}", from.display()))?;
        }
    }
    Ok(())
}

/// `git ARGS` in `dir`, its output when it succeeds.
fn git(dir: &Path, args: &[&str]) -> Result<String, String> {
    let o = Command::new("git")
        .args(args)
        .current_dir(dir)
        .stdin(Stdio::null())
        .output()
        .map_err(|e| format!("git: {e}"))?;
    if o.status.success() {
        Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
    } else {
        Err(format!(
            "git {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ))
    }
}

/// The Git dependencies of `ws`'s manifest, cloned from `from` (a repository by package name)
/// into `ws`'s packages directory at the manifest's revision, `origin` at the manifest's URL;
/// recursively, for the dependencies' manifests' entries the workspace's lacks (none, in a
/// manifest Lake wrote, which lists them all).
fn clone_git_deps(ws: &Path, from: &Path) -> Result<(), String> {
    let Ok(text) = std::fs::read_to_string(ws.join("lake-manifest.json")) else {
        return Ok(());
    };
    let m: serde_json::Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
    let pkgs_dir = m["packagesDir"].as_str().unwrap_or(".lake/packages");
    for p in m["packages"].as_array().into_iter().flatten() {
        if p["type"] != "git" {
            continue;
        }
        let (name, url, rev) = (
            p["name"].as_str().unwrap_or(""),
            p["url"].as_str().unwrap_or(""),
            p["rev"].as_str().unwrap_or(""),
        );
        let src = from.join(name);
        let dst = ws.join(pkgs_dir).join(name);
        if !src.join(".git").exists() || dst.exists() {
            continue;
        }
        std::fs::create_dir_all(dst.parent().unwrap()).map_err(|e| e.to_string())?;
        let dst_s = dst.to_string_lossy().to_string();
        git(
            ws,
            &[
                "clone",
                "-q",
                "--no-checkout",
                &src.to_string_lossy(),
                &dst_s,
            ],
        )?;
        git(
            &dst,
            &["-c", "advice.detachedHead=false", "checkout", "-q", rev],
        )?;
        git(&dst, &["remote", "set-url", "origin", url])?;
    }
    Ok(())
}

/// The verdict line of `lake env true` under `SLEAN_DEBUG=lake-catalog-check` in `dir`: read as it
/// comes; a fallback's process is stopped there (what follows is Lake's own load).
fn verdict(lake: &Path, dir: &Path) -> Result<String, String> {
    let mut child = users_command(lake)
        .args(["env", "true"])
        .current_dir(dir)
        .env("SLEAN_CDN", "0")
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("SLEAN_DEBUG", "lake-catalog-check")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("{}: {e}", lake.display()))?;
    let stderr = child.stderr.take().expect("piped");
    let start = Instant::now();
    let mut found = None;
    let mut tail = Vec::new();
    for line in BufReader::new(stderr).lines() {
        let Ok(line) = line else { break };
        if let Some(v) = line.strip_prefix("slean lake-catalog-check: ") {
            let mut v = v.to_string();
            if v.starts_with("differs") {
                // The difference's detail lines follow.
                tail.push(v.clone());
                found = Some(v);
                continue;
            }
            if v.starts_with("fell back") {
                let _ = child.kill();
            }
            v.truncate(400);
            found = Some(v);
            if !found.as_deref().unwrap_or("").starts_with("differs") {
                break;
            }
        } else if found.is_some() && tail.len() < 8 {
            tail.push(line);
        }
        if start.elapsed() > Duration::from_secs(600) {
            let _ = child.kill();
            break;
        }
    }
    let _ = child.wait();
    match found {
        Some(v) if v.starts_with("differs") => Ok(tail.join("\n")),
        Some(v) => Ok(v),
        None => Err("no verdict (the load ended before the check)".into()),
    }
}

fn catalog_phase(
    lake: &Path,
    dir: &Path,
    workspaces: &[(PathBuf, PathBuf)],
    packages_from: Option<&Path>,
) -> Result<Vec<String>, String> {
    let mut failures = Vec::new();
    let mut matched = 0;
    let mut fell_back: BTreeMap<String, usize> = BTreeMap::new();
    for (i, (top, ws)) in workspaces.iter().enumerate() {
        let copy = dir.join(format!("{i:03}"));
        let lean_root = ws.join("lakefile.lean").is_file();
        // A `lakefile.lean` root decides its fallback alone: its top-level files are enough.
        copy_tree(top, &copy, lean_root && top == ws)?;
        let d = copy.join(ws.strip_prefix(top).unwrap_or(Path::new("")));
        if let Some(from) = packages_from {
            if let Err(e) = clone_git_deps(&d, from) {
                failures.push(format!(
                    "catalog: {}: cloning its dependencies: {e}",
                    ws.display()
                ));
                continue;
            }
        }
        if !lean_root {
            // The first load writes the manifest when there is none (Lake's own load).
            let _ = lake_in(lake, &d, &["env", "true"], &[])?;
        }
        let v = match verdict(lake, &d) {
            Ok(v) => v,
            Err(e) => format!("error: {e}"),
        };
        println!("catalog: {}: {v}", ws.display());
        if v.starts_with("matched") {
            matched += 1;
        } else if let Some(rest) = v.strip_prefix("fell back (") {
            let kind = rest.split(')').next().unwrap_or("").to_string();
            *fell_back.entry(kind).or_default() += 1;
        } else {
            failures.push(format!("catalog: {}: {v}", ws.display()));
        }
        let _ = std::fs::remove_dir_all(&copy);
    }
    let fb: Vec<String> = fell_back.iter().map(|(k, n)| format!("{k}: {n}")).collect();
    println!(
        "catalog: {} workspaces: {matched} matched, {} fell back ({}), {} failed",
        workspaces.len(),
        fell_back.values().sum::<usize>(),
        fb.join(", "),
        failures.len()
    );
    Ok(failures)
}
