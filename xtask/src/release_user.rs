//! `xtask release user-check` (spec 035 FR38): a user who may make no symbolic link, as a standard
//! Windows user is, can install a Windows archive and run its tools. The machines that build and
//! verify releases may make links, so there an archive full of them passes (issue #29).

use crate::release::{DEFAULT_REPO, bootstrapper_name, parse_archive_name};
use crate::util::Args;
use slean_base::lean_release::CADICAL;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  release user-check ARCHIVE [--published TAG]
      Windows, as a user who may make no symbolic link (refused where one can be made): unpacks
      ARCHIVE as elan does, installs it with the bootstrapper beside it, installs TAG's published
      release with that bootstrapper too, and starts every tool of each (spec 035 FR38). Works in
      the current directory.
";

/// Each tool of a toolchain, what it is asked and what its answer holds. `leanir` has only its usage
/// to give, with exit code 1; `leanmake` runs the machine's `make`.
const TOOLS: [(&str, &[&str], i32, &str); 10] = [
    ("lean", &["--version"], 0, "Lean (version "),
    ("lake", &["--version"], 0, "Lake version "),
    ("leanc", &["--version"], 0, "clang version "),
    ("leanchecker", &["Init.Prelude"], 0, ""),
    ("leanexport", &["Init.Prelude"], 0, "lean4export"),
    ("leantar", &["--version"], 0, "leantar "),
    ("cadical", &["--version"], 0, CADICAL),
    ("repl", &["--help"], 0, ""),
    ("leanir", &[], 1, "usage: leanir "),
    ("leanmake", &["--version"], 0, "GNU Make"),
];

pub fn run(args: &Args) -> Result<(), String> {
    let archive = args.positional.first().ok_or(USAGE)?;
    let archive = std::fs::canonicalize(archive).map_err(|e| format!("{archive}: {e}"))?;
    let name = archive.file_name().unwrap_or_default().to_string_lossy();
    let (tag, platform) =
        parse_archive_name(&name).ok_or_else(|| format!("{name}: not an archive's name"))?;
    let work = std::env::current_dir().map_err(|e| e.to_string())?;
    makes_no_link(&work)?;
    println!("ok: this user may make no symbolic link");

    let elans = work.join("as-elan");
    let unpacked = std::fs::File::open(&archive)
        .and_then(zstd::stream::read::Decoder::new)
        .map_err(|e| format!("{name}: {e}"))
        .and_then(|z| slean_install::unpack_like_elan(z, &elans, &tag.stem(platform)))?;
    println!("ok: {name} unpacks as elan does: {} files", unpacked.files);
    tools_run(&elans, &work)?;

    let assets = work.join("assets");
    std::fs::create_dir_all(&assets).map_err(|e| e.to_string())?;
    std::fs::copy(&archive, assets.join(&*name)).map_err(|e| format!("{name}: {e}"))?;
    let sums = format!("{}  {name}\n", slean_install::sha256_file(&archive)?);
    std::fs::write(assets.join("SHA256SUMS"), sums).map_err(|e| e.to_string())?;
    let boot = archive.with_file_name(bootstrapper_name(platform));
    let ours = tag.name();
    let from = format!("file://{}", assets.display());
    installs(&boot, &ours, Some(&from), &work)?;
    if let Some(published) = args.value("published") {
        installs(&boot, published, None, &work)?;
    }
    Ok(())
}

/// Refuses a user who may make a symbolic link: whatever holds for them says nothing about one who
/// may not.
fn makes_no_link(work: &Path) -> Result<(), String> {
    let link = work.join("link");
    std::fs::write(work.join("file"), "").map_err(|e| format!("{}: {e}", work.display()))?;
    #[cfg(windows)]
    let made = std::os::windows::fs::symlink_file("file", &link);
    #[cfg(not(windows))]
    let made = std::os::unix::fs::symlink("file", &link);
    if made.is_ok() {
        let _ = std::fs::remove_file(&link);
        return Err("release user-check: this user may make symbolic links, so it would show nothing: run it as a standard Windows user, with Developer Mode off".into());
    }
    Ok(())
}

/// The bootstrapper `boot` installs `tag`'s release, from `from` when given, and its tools run.
fn installs(boot: &Path, tag: &str, from: Option<&str>, work: &Path) -> Result<(), String> {
    let elan = work.join(format!("elan-{tag}"));
    let mut c = Command::new(boot);
    c.args(["--tag", tag]).arg("--elan-home").arg(&elan);
    c.args(from.iter().flat_map(|f| ["--from", *f]));
    let out = c.output().map_err(|e| format!("{}: {e}", boot.display()))?;
    if !out.status.success() {
        let e = String::from_utf8_lossy(&out.stderr);
        return Err(format!("slean-install --tag {tag}: {}", e.trim()));
    }
    println!("ok: slean-install installs {tag}");
    let dir = slean_install::toolchain_dir_name(DEFAULT_REPO, tag);
    tools_run(&elan.join("toolchains").join(dir), work)
}

/// Every tool of the toolchain at `dir` starts, as itself. Its caches go to `work`: the user's own
/// folders may be another user's, whose environment started this one.
fn tools_run(dir: &Path, work: &Path) -> Result<(), String> {
    let home = work.join("home");
    std::fs::create_dir_all(&home).map_err(|e| e.to_string())?;
    let mut failed = Vec::new();
    for (tool, args, code, says) in TOOLS {
        let exe: PathBuf = dir
            .join("bin")
            .join(format!("{tool}{}", std::env::consts::EXE_SUFFIX));
        let mut c = Command::new(&exe);
        c.args(args).current_dir(work);
        for v in ["HOME", "USERPROFILE", "LOCALAPPDATA", "TEMP", "TMP"] {
            c.env(v, &home);
        }
        let out = c.output().map_err(|e| format!("{}: {e}", exe.display()))?;
        let (o, e) = (
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        if out.status.code() != Some(code) || !(o.contains(says) || e.contains(says)) {
            failed.push(format!("{tool} {args:?}: {}: {o}{e}", out.status));
        }
    }
    if !failed.is_empty() {
        return Err(format!("{}:\n{}", dir.display(), failed.join("\n")));
    }
    println!("ok: its {} tools run", TOOLS.len());
    Ok(())
}

#[cfg(test)]
mod tests {
    /// spec 035 FR38: the check covers every tool a toolchain has, and shows nothing for a user who
    /// may make links, so it refuses one.
    #[cfg(unix)]
    #[test]
    fn the_user_check_needs_a_user_who_may_make_no_link() {
        let d = std::env::temp_dir().join(format!("slean-user-check-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let e = super::makes_no_link(&d).unwrap_err();
        assert!(e.contains("may make symbolic links"), "{e}");
        let _ = std::fs::remove_dir_all(d);
        let mut checked = super::TOOLS.map(|t| t.0).to_vec();
        let mut tools = crate::stdlib::MULTICALL_TOOLS.to_vec();
        tools.push("lean");
        checked.sort_unstable();
        tools.sort_unstable();
        assert_eq!(checked, tools);
    }

    /// spec 035 FR38, spec 040 FR96: `cadical` is expected to say what the Lean release's own says.
    #[test]
    fn cadical_is_the_lean_release_s() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let mut cadical = std::process::Command::new(stock.join("bin/cadical"));
        let says = cadical.arg("--version").output().unwrap().stdout;
        assert_eq!(String::from_utf8_lossy(&says).trim(), super::CADICAL);
    }
}
