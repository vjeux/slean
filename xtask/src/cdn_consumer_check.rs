//! `cargo xtask cdn-consumer-check`: a fresh project requiring Mathlib builds against the CDN's
//! channel of its Lean version, a second build of it builds nothing, and it imports Mathlib
//! (spec 035 FR30). It is what a user's first `lake build` does with a published toolchain and the
//! live channel, the combination v4.34.1-slean.1.7.0 shipped broken (Dec 20: its replays wanted
//! the C the CDN does not install, and every second build crashed).

use crate::util::Args;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str =
    "  cdn-consumer-check --lean 4.36.0 --lake BIN [--cdn URL] [--cache DIR] [--work DIR]
      spec 035 FR30: makes a fresh project requiring Mathlib at its tag v<lean> (its packages at
      the commits of Mathlib's own lake-manifest.json there, each fetched with `git fetch --depth
      1`, kept in DIR/packages for the next run), builds it with BIN (a slean toolchain's lake,
      e.g. a release archive's) and the CDN on, as a user's first `lake build` does, then builds
      it again and elaborates a file importing Mathlib. It passes when the first build exits 0
      with no failed job, the second exits 0 and builds nothing, and the file prints `true`.
      DIR (default target/cdn-consumer) also holds the CDN cache (XDG_CACHE_HOME); WORK (default
      DIR/work-<lean>) is made afresh. --cdn URL fetches the channel from a mirror (SLEAN_CDN's
      value) instead of the official CDN. Network: git and the CDN's downloads only, through
      https_proxy when it is set.
";

/// The file the project elaborates: an import of Mathlib and a value printed.
const PROBE: &str = "import Mathlib.Data.Nat.Prime.Basic\n#eval (7 : Nat).Prime\n";

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["lean", "lake", "cache", "work", "cdn"])?;
    args.check(&["lean", "lake", "cache", "work", "cdn"])?;
    let lean = args
        .value("lean")
        .ok_or("cdn-consumer-check: --lean 4.36.0")?
        .to_string();
    let lake = PathBuf::from(
        args.value("lake")
            .ok_or("cdn-consumer-check: --lake BIN (a slean toolchain's lake)")?,
    );
    let cache = args
        .value("cache")
        .map(PathBuf::from)
        .unwrap_or_else(|| crate::util::repo_root().join("target/cdn-consumer"));
    let work = args
        .value("work")
        .map(PathBuf::from)
        .unwrap_or_else(|| cache.join(format!("work-{lean}")));
    run(&lean, &lake, &cache, &work, args.value("cdn"))
}

fn run(
    lean: &str,
    lake: &Path,
    cache: &Path,
    work: &Path,
    cdn: Option<&str>,
) -> Result<(), String> {
    let t0 = std::time::Instant::now();
    let mathlib = "https://github.com/leanprover-community/mathlib4";
    let tag = format!("v{lean}");
    let rev = ls_remote_tag(mathlib, &tag)?;
    let _ = std::fs::remove_dir_all(work);
    let packages = work.join(".lake/packages");
    std::fs::create_dir_all(&packages).map_err(|e| format!("{}: {e}", packages.display()))?;
    let store = cache.join("packages");
    let ml_dir = package_at(&store, &packages, "mathlib", mathlib, &rev)?;
    let ml_manifest = std::fs::read_to_string(ml_dir.join("lake-manifest.json"))
        .map_err(|e| format!("Mathlib {tag}'s lake-manifest.json: {e}"))?;
    let manifest = consumer_manifest(&ml_manifest, mathlib, &rev, &tag)?;
    for (name, url, rev) in manifest_packages(&manifest)? {
        if name != "mathlib" {
            package_at(&store, &packages, &name, &url, &rev)?;
        }
    }
    let files = [
        ("lakefile.toml", lakefile(&tag)),
        ("lean-toolchain", format!("leanprover/lean4:{tag}\n")),
        ("lake-manifest.json", manifest),
        ("Probe.lean", PROBE.to_string()),
    ];
    for (name, text) in files {
        std::fs::write(work.join(name), text).map_err(|e| format!("{name}: {e}"))?;
    }
    let xdg = cache.join("xdg");
    let lake_run = |args: &[&str]| -> Result<(bool, String), String> {
        let mut c = Command::new(lake);
        c.args(args)
            .current_dir(work)
            // The CDN on (its default) and the official channel, what a user's build fetches, or
            // the mirror named.
            .env_remove("SLEAN_CDN")
            .env_remove("SLEAN_PACK")
            .env_remove("LEAN_SYSROOT")
            .env("XDG_CACHE_HOME", &xdg);
        if let Some(url) = cdn {
            c.env("SLEAN_CDN", url);
        }
        let o = c.output().map_err(|e| format!("{}: {e}", lake.display()))?;
        let mut out = String::from_utf8_lossy(&o.stdout).into_owned();
        out.push_str(&String::from_utf8_lossy(&o.stderr));
        Ok((o.status.success(), out))
    };
    let first = lake_run(&["build"])?;
    let second = lake_run(&["build"])?;
    let probe = lake_run(&["env", "lean", "Probe.lean"])?;
    let verdict = judge(&first, &second, &probe);
    println!(
        "cdn-consumer-check: Mathlib {tag} with {} in {:.0} s: {}",
        lake.display(),
        t0.elapsed().as_secs_f64(),
        match &verdict {
            Ok(()) => "ok".to_string(),
            Err(e) => e.clone(),
        }
    );
    verdict
}

/// spec 035 FR30: the verdict on the first build, the second and the probe (each: whether it
/// exited 0, and its output): a failed job (`✖`) or a nonzero exit fails a build; the second must
/// build nothing (no `Built` line), and the probe must print `true`.
pub fn judge(
    first: &(bool, String),
    second: &(bool, String),
    probe: &(bool, String),
) -> Result<(), String> {
    let failed = |o: &str| {
        o.lines()
            .filter(|l| l.contains('✖'))
            .take(3)
            .collect::<Vec<_>>()
            .join("; ")
    };
    // A dependency the first build compiled is one the channel did not serve: the check is of the
    // CDN's replay, so a build that compiled Mathlib instead (slean falls back to building when the
    // CDN cannot be reached, FR5) fails here, whatever became of it.
    let deps: Vec<&str> = first
        .1
        .lines()
        .filter_map(built_module)
        .filter(|m| *m != "Probe")
        .collect();
    if let Some(m) = deps.first() {
        return Err(format!(
            "the CDN served nothing: the first lake build compiled {} dependency module(s), {m} first{}",
            deps.len(),
            if first.0 { "" } else { ", and failed" }
        ));
    }
    if !first.0 || first.1.contains('✖') {
        return Err(format!("the first lake build failed: {}", failed(&first.1)));
    }
    if !second.0 || second.1.contains('✖') {
        return Err(format!(
            "the second lake build failed: {}",
            failed(&second.1)
        ));
    }
    if let Some(l) = second.1.lines().find(|l| l.contains(" Built ")) {
        return Err(format!("the second lake build built again: {l}"));
    }
    if !probe.0 || !probe.1.lines().any(|l| l.trim() == "true") {
        let tail: Vec<&str> = probe.1.lines().rev().take(3).collect();
        return Err(format!(
            "the probe did not print true: {}",
            tail.join(" / ")
        ));
    }
    Ok(())
}

/// The module a Lake progress line says was built (`✔ [3/9] Built Mathlib.Order.Basic (1.2s)`).
fn built_module(line: &str) -> Option<&str> {
    let rest = line.split_once("] Built ")?.1;
    Some(rest.split_once(" (").map_or(rest, |(m, _)| m).trim())
}

/// The project's lakefile: Mathlib at `tag`, and the probe's library.
fn lakefile(tag: &str) -> String {
    format!(
        "name = \"Probe\"\ndefaultTargets = [\"Probe\"]\n\n[[require]]\nname = \"mathlib\"\ngit = \"https://github.com/leanprover-community/mathlib4\"\nrev = \"{tag}\"\n\n[[lean_lib]]\nname = \"Probe\"\n"
    )
}

/// spec 035 FR30: the project's lake-manifest.json: Mathlib at `rev` (its tag `tag`), then every
/// package of Mathlib's own manifest `mathlib_manifest`, inherited, at Mathlib's commits.
pub fn consumer_manifest(
    mathlib_manifest: &str,
    url: &str,
    rev: &str,
    tag: &str,
) -> Result<String, String> {
    let m: serde_json::Value =
        serde_json::from_str(mathlib_manifest).map_err(|e| format!("Mathlib's manifest: {e}"))?;
    let mut packages = vec![serde_json::json!({
        "url": url, "type": "git", "subDir": null, "scope": "", "rev": rev,
        "name": "mathlib", "manifestFile": "lake-manifest.json", "inputRev": tag,
        "inherited": false, "configFile": "lakefile.lean"
    })];
    for p in m["packages"]
        .as_array()
        .ok_or("Mathlib's manifest has no packages")?
    {
        let mut p = p.clone();
        p["inherited"] = serde_json::Value::Bool(true);
        packages.push(p);
    }
    let out = serde_json::json!({
        "version": m["version"].clone(),
        "packagesDir": ".lake/packages",
        "packages": packages,
        "name": "Probe",
        "lakeDir": ".lake",
    });
    serde_json::to_string_pretty(&out).map_err(|e| e.to_string())
}

/// A manifest's git packages: (name, url, commit).
fn manifest_packages(manifest: &str) -> Result<Vec<(String, String, String)>, String> {
    let m: serde_json::Value = serde_json::from_str(manifest).map_err(|e| e.to_string())?;
    let mut out = Vec::new();
    for p in m["packages"].as_array().ok_or("no packages")? {
        let s = |k: &str| p[k].as_str().map(str::to_string);
        match (s("name"), s("url"), s("rev")) {
            (Some(n), Some(u), Some(r)) => out.push((n, u, r)),
            _ => return Err(format!("a package without name, url or rev: {p}")),
        }
    }
    Ok(out)
}

/// The commit of `tag` in the repository at `url`.
fn ls_remote_tag(url: &str, tag: &str) -> Result<String, String> {
    let o = git(None, &["ls-remote", url, &format!("refs/tags/{tag}")])?;
    o.split_whitespace()
        .next()
        .map(str::to_string)
        .ok_or_else(|| format!("{url} has no tag {tag}"))
}

/// Package `name` at commit `rev` in `packages/<name>`: a checkout kept in `store/<name>-<rev>`
/// (fetched alone, `--depth 1`, the first time) copied in.
fn package_at(
    store: &Path,
    packages: &Path,
    name: &str,
    url: &str,
    rev: &str,
) -> Result<PathBuf, String> {
    let kept = store.join(format!("{name}-{rev}"));
    if !kept.join(".git").is_dir() {
        let tmp = store.join(format!(".{name}-{rev}.tmp"));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).map_err(|e| format!("{}: {e}", tmp.display()))?;
        git(Some(&tmp), &["init", "-q"])?;
        git(Some(&tmp), &["fetch", "-q", "--depth", "1", url, rev])?;
        git(Some(&tmp), &["checkout", "-q", "FETCH_HEAD"])?;
        std::fs::rename(&tmp, &kept).map_err(|e| format!("{}: {e}", kept.display()))?;
    }
    let dst = packages.join(name);
    copy_tree(&kept, &dst)?;
    Ok(dst)
}

fn git(dir: Option<&Path>, args: &[&str]) -> Result<String, String> {
    let mut c = Command::new("git");
    c.args(args);
    if let Some(d) = dir {
        c.current_dir(d);
    }
    let o = c.output().map_err(|e| format!("git: {e}"))?;
    if !o.status.success() {
        return Err(format!(
            "git {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&o.stdout).into_owned())
}

/// `from` copied to `to` (files, directories and symbolic links).
fn copy_tree(from: &Path, to: &Path) -> Result<(), String> {
    std::fs::create_dir_all(to).map_err(|e| format!("{}: {e}", to.display()))?;
    for e in std::fs::read_dir(from).map_err(|e| format!("{}: {e}", from.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        let (src, dst) = (e.path(), to.join(e.file_name()));
        let t = e.file_type().map_err(|e| e.to_string())?;
        if t.is_dir() {
            copy_tree(&src, &dst)?;
        } else if t.is_symlink() {
            let target = std::fs::read_link(&src).map_err(|e| e.to_string())?;
            #[cfg(unix)]
            std::os::unix::fs::symlink(&target, &dst)
                .map_err(|e| format!("{}: {e}", dst.display()))?;
            #[cfg(not(unix))]
            std::fs::copy(&src, &dst)
                .map_err(|e| format!("{}: {e}", dst.display()))
                .map(|_| ())?;
            let _ = target;
        } else {
            std::fs::copy(&src, &dst).map_err(|e| format!("{}: {e}", dst.display()))?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR30: the consumer's manifest requires Mathlib at its tag's commit and inherits
    /// every package of Mathlib's own manifest at its commit.
    #[test]
    fn a_consumer_requires_mathlib_and_inherits_its_packages() {
        let ml = r#"{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [
            {"url": "https://github.com/leanprover-community/batteries", "type": "git",
             "subDir": null, "scope": "leanprover-community", "rev": "f2effa3",
             "name": "batteries", "manifestFile": "lake-manifest.json", "inputRev": "main",
             "inherited": false, "configFile": "lakefile.toml"}], "name": "mathlib"}"#;
        let out =
            consumer_manifest(ml, "https://example.org/mathlib4", "d13f23b", "v4.34.1").unwrap();
        let pk = manifest_packages(&out).unwrap();
        assert_eq!(
            pk,
            vec![
                (
                    "mathlib".into(),
                    "https://example.org/mathlib4".into(),
                    "d13f23b".into()
                ),
                (
                    "batteries".into(),
                    "https://github.com/leanprover-community/batteries".into(),
                    "f2effa3".into()
                ),
            ]
        );
        let v: serde_json::Value = serde_json::from_str(&out).unwrap();
        assert_eq!(v["packages"][0]["inputRev"], "v4.34.1");
        assert_eq!(v["packages"][1]["inherited"], true);
        assert_eq!(v["version"], "1.3.0");
    }

    /// spec 035 FR30: the verdict: a failed job or exit fails a build (v4.34.1-slean.1.7.0's
    /// replays: `✖ … Replaying`), a second build must build nothing and exit 0 (its crash), and
    /// the probe must print `true`.
    #[test]
    fn the_check_fails_a_replay_failure_a_second_build_s_crash_and_a_wrong_probe() {
        let ok = |s: &str| (true, s.to_string());
        let built = ok("✔ [622/623] Built Probe (965ms)\nBuild completed successfully (623 jobs).");
        let noop = ok("Build completed successfully (623 jobs).");
        let yes = ok("true\n");
        assert!(judge(&built, &noop, &yes).is_ok());
        let replay = (
            false,
            "✖ [4/623] Replaying Batteries.Tactic.Lint.Basic\nerror: no such file".to_string(),
        );
        assert!(
            judge(&replay, &noop, &yes)
                .unwrap_err()
                .contains("first lake build failed")
        );
        let crash = (false, String::new());
        assert!(
            judge(&built, &crash, &yes)
                .unwrap_err()
                .contains("second lake build failed")
        );
        assert!(
            judge(&built, &built, &yes)
                .unwrap_err()
                .contains("built again")
        );
        assert!(
            judge(&built, &noop, &ok("false\n"))
                .unwrap_err()
                .contains("did not print true")
        );
    }

    /// spec 035 FR30: a first build that compiled a dependency fails the check, as the channel
    /// served nothing (v4.37.0 on a box where the channel was not installed: Mathlib built from
    /// source, then aborted on a linter's `_boxed`), whether that build then passed or failed.
    #[test]
    fn a_first_build_that_compiles_a_dependency_fails_the_check() {
        let ok = |s: &str| (true, s.to_string());
        let noop = ok("Build completed successfully (1309 jobs).");
        let yes = ok("true\n");
        let from_source = ok(
            "✔ [479/1309] Built Batteries.Tactic.Trans (1.2s)\n✔ [481/1309] Built Mathlib.Tactic.Eqns (421ms)\n⚠ [1307/1309] Built Probe (840ms)\nBuild completed successfully (1309 jobs).",
        );
        let e = judge(&from_source, &noop, &yes).unwrap_err();
        assert!(
            e.contains("the CDN served nothing")
                && e.contains("2 dependency module(s), Batteries.Tactic.Trans first"),
            "{e}"
        );
        let aborted = (
            false,
            "✔ [871/1309] Built Batteries.Tactic.Exact (92ms)\nterminate called".to_string(),
        );
        assert!(
            judge(&aborted, &noop, &yes)
                .unwrap_err()
                .ends_with("and failed")
        );
        let replayed =
            ok("⚠ [1307/1309] Built Probe (840ms)\nBuild completed successfully (1309 jobs).");
        assert!(judge(&replayed, &noop, &yes).is_ok());
    }
}
