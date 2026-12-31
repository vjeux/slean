//! `xtask release user-check` (spec 035 FR38): a user who may make no symbolic link, as a standard
//! Windows user is, can install a Windows archive and run its tools. The machines that build and
//! verify releases may make links, so there an archive full of them passes (issue #29).

use crate::release::{DEFAULT_REPO, Tag, bootstrapper_name, parse_archive_name};
use crate::util::Args;
use slean_base::lean_release::{CADICAL, VERSION};
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  release user-check ARCHIVE [--published TAG] [--starter-test EXE]
      Windows, as a user who may make no symbolic link (refused where one can be made): unpacks
      ARCHIVE as elan does, installs it with the bootstrapper beside it, installs TAG's published
      release with that bootstrapper too, and starts every tool of each (spec 035 FR38), whatever was
      wrong before. Works in the current directory. --starter-test: the test of slean-start, compiled on another machine
      (FR42), of the archive's own starter.
";

/// Each tool of a toolchain, what it is asked and what its answer holds. `leanir` has only its usage
/// to give, with exit code 1; `leanmake` runs the machine's `make`.
const TOOLS: [(&str, &[&str], i32, &str); 11] = [
    ("lean", &["--version"], 0, "Lean (version "),
    ("slean", &["check", "--help"], 0, "usage: slean check "),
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
    let mut wrong: Vec<String> = tools_run(&elans, &tag, &work).err().into_iter().collect();
    if let Some(test) = args.value("starter-test") {
        wrong.extend(starts_as_lean(&elans, Path::new(test)).err());
    }

    let assets = work.join("assets");
    std::fs::create_dir_all(&assets).map_err(|e| e.to_string())?;
    std::fs::copy(&archive, assets.join(&*name)).map_err(|e| format!("{name}: {e}"))?;
    let sums = format!("{}  {name}\n", slean_install::sha256_file(&archive)?);
    std::fs::write(assets.join("SHA256SUMS"), sums).map_err(|e| e.to_string())?;
    let boot = archive.with_file_name(bootstrapper_name(platform));
    let from = format!("file://{}", assets.display());
    // (what is wrong of one says nothing of the next: Lean 4.37.0's archives stopped here twice over a version that the
    // check had wrong, and nobody saw them installed)
    wrong.extend(installs(&boot, &tag, Some(&from), &work).err());
    if let Some(published) = args.value("published") {
        wrong.extend(installs(&boot, &Tag::parse(published)?, None, &work).err());
    }
    match wrong.is_empty() {
        true => Ok(()),
        false => Err(wrong.join("\n")),
    }
}

/// The starter of the toolchain at `dir` is to its caller what its `lean.exe` would be: `test`, slean-start's own, says so.
fn starts_as_lean(dir: &Path, test: &Path) -> Result<(), String> {
    let starter = dir
        .join("bin")
        .join(format!("lake{}", std::env::consts::EXE_SUFFIX));
    let ran = Command::new(test).env("START_TEST_OF", &starter).output();
    let ran = ran.map_err(|e| format!("{}: {e}", test.display()))?;
    let (said, wrong) = (
        String::from_utf8_lossy(&ran.stdout),
        String::from_utf8_lossy(&ran.stderr),
    );
    if !ran.status.success() || !said.contains("test result: ok") {
        return Err(format!(
            "{} of {}: {}: {said}{wrong}",
            test.display(),
            starter.display(),
            ran.status
        ));
    }
    println!("ok: its starter does what slean-start's tests want");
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
fn installs(boot: &Path, tag: &Tag, from: Option<&str>, work: &Path) -> Result<(), String> {
    let name = tag.name();
    let elan = work.join(format!("elan-{name}"));
    let mut c = Command::new(boot);
    c.args(["--tag", &name]).arg("--elan-home").arg(&elan);
    c.args(from.iter().flat_map(|f| ["--from", *f]));
    let out = c.output().map_err(|e| format!("{}: {e}", boot.display()))?;
    if !out.status.success() {
        let e = String::from_utf8_lossy(&out.stderr);
        return Err(format!("slean-install --tag {name}: {}", e.trim()));
    }
    println!("ok: slean-install installs {name}");
    let dir = slean_install::toolchain_dir_name(DEFAULT_REPO, &name);
    tools_run(&elan.join("toolchains").join(dir), tag, work)
}

/// Whether the tool said what it's to say, in a toolchain of `lean`: the CaDiCaL of another Lean is another one.
fn says_so(tool: &str, says: &str, said: &str, lean: &str) -> bool {
    said.contains(says) || (tool == "cadical" && lean != VERSION && !said.trim().is_empty())
}

/// Whether the toolchain of `tag` has the tool: `slean` came with 1.30.0.
fn has(tag: &Tag, tool: &str) -> bool {
    tool != "slean" || tag.version >= [1, 30, 0]
}

/// Every tool of the toolchain at `dir`, `tag`'s, starts, as itself. Its caches go to `work`: the user's own
/// folders may be another user's, whose environment started this one.
fn tools_run(dir: &Path, tag: &Tag, work: &Path) -> Result<(), String> {
    let home = work.join("home");
    std::fs::create_dir_all(&home).map_err(|e| e.to_string())?;
    let mut failed = Vec::new();
    let tools = TOOLS.into_iter().filter(|(tool, ..)| has(tag, tool));
    for (tool, args, code, says) in tools.clone() {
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
        if out.status.code() != Some(code) || !says_so(tool, says, &format!("{o}{e}"), &tag.lean) {
            failed.push(format!("{tool} {args:?}: {}: {o}{e}", out.status));
        }
    }
    if !failed.is_empty() {
        return Err(format!("{}:\n{}", dir.display(), failed.join("\n")));
    }
    println!("ok: its {} tools run", tools.count());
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
    }

    /// spec 035 FR38: the published release that the check installs is of one Lean whatever this branch is for: its CaDiCaL
    /// may be another, and ours may not.
    #[test]
    fn another_leans_release_has_its_own_cadical() {
        let says = |said: &str, lean: &str| super::says_so("cadical", super::CADICAL, said, lean);
        assert!(says(super::CADICAL, super::VERSION) && says("0.0.7\n", "4.0.0"));
        assert!(!says("0.0.7\n", super::VERSION) && !says("", "4.0.0"));
        assert!(!super::says_so("lake", "Lake version ", "0.0.7", "4.0.0"));
        let has = |tag, tool| super::has(&super::Tag::parse(tag).unwrap(), tool);
        assert!(has("v4.36.0-slean.1.9.0", "lake") && !has("v4.36.0-slean.1.29.0", "slean"));
        assert!(has("v4.37.1-slean.1.30.0", "slean") && has("v4.36.0-slean.2.0.0", "slean"));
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
