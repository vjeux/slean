//! spec 004 FR21: the training of a build with profile-guided optimization: which files the instrumented `lean` runs on, and what a
//! merged profile says of its counts and of the sources that it was trained on.

use std::io::{Read as _, Seek as _, Write as _};
use std::path::{Path, PathBuf};

/// The PGO training directory under `root`: `target/lean4/tests/elab` when present, else
/// `target/lean4-<major>.<minor>/tests/elab` (for workflows that clone non-default versions there),
/// else `tests/lean/run` under either checkout (older Lean layouts; spec 035 FR1, spec 036 FR5).
pub(crate) fn tests_dir(root: &Path, lean_version: &str) -> PathBuf {
    let minor = lean_version
        .rsplit_once('.')
        .map(|(m, _)| m)
        .unwrap_or(lean_version);
    let versioned = format!("target/lean4-{minor}");
    let candidates = [
        root.join("target/lean4/tests/elab"),
        root.join(&versioned).join("tests/elab"),
        root.join("target/lean4/tests/lean/run"),
        root.join(&versioned).join("tests/lean/run"),
    ];
    candidates
        .iter()
        .find(|p| p.is_dir())
        .cloned()
        .unwrap_or_else(|| root.join("target/lean4/tests/elab"))
}

/// The training files of `--pgo`: every eighth `.lean` file of `tests` (lean4's `tests/elab`) by
/// name, skipping any with a `.init.sh`/`.before.sh` hook. Keeping all ~424 files (fanned out
/// across all cores) avoids the up to +4.0% instructions:u regressions a 66-file subset showed on
/// same-commit lean-bench A/B (spec 035 DEC-7).
pub(crate) fn files(tests: &Path) -> Result<Vec<String>, String> {
    let mut names: Vec<String> = std::fs::read_dir(tests)
        .map_err(|e| {
            format!(
                "{}: {e} (clone Lean's sources at the version's tag there)",
                tests.display()
            )
        })?
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.ends_with(".lean"))
        .filter(|n| {
            !tests.join(format!("{n}.init.sh")).exists()
                && !tests.join(format!("{n}.before.sh")).exists()
        })
        .collect();
    names.sort();
    Ok(names.into_iter().step_by(8).collect())
}

/// spec 004 FR21: the counts in a merged profile, from what `llvm-profdata show` prints of it.
/// Refused when they are too few for `files` training files, about a billion each: then a process
/// whose counts were lost did the work, and the build would be optimized for next to nothing.
pub(crate) fn trained_counts(shown: &str, files: usize) -> Result<u64, String> {
    const OF_A_FILE: u64 = 100_000_000;
    let counts: u64 = shown
        .lines()
        .find_map(|l| l.strip_prefix("Total count: "))
        .and_then(|n| n.trim().parse().ok())
        .ok_or("pgo: `llvm-profdata show` gives no total count of the merged profile")?;
    if counts < OF_A_FILE * files as u64 {
        return Err(format!(
            "pgo: the profile holds {counts} counts from {files} files, about a billion each when \
             training counts: `lean` must do its work in the process that is started, whose counts \
             are written when it ends (spec 004 FR21)"
        ));
    }
    Ok(counts)
}

/// What stands behind a merged profile's own bytes, before the key of the sources it was trained on ([`util::source_key`]).
/// (In the file itself, so that it goes wherever that goes. LLVM reads a profile by the places that its head names, and
/// nothing behind them.)
const TRAINED_ON: &[u8] = b"slean trained on ";

/// How long that key is.
const KEY: usize = 16;

/// Writes behind the profile `file` that it was trained on the sources of the key `sources`.
pub(crate) fn say_sources(file: &Path, sources: &str) -> Result<(), String> {
    let profile = std::fs::OpenOptions::new().append(true).open(file);
    profile
        .and_then(|mut f| f.write_all(&[TRAINED_ON, sources.as_bytes()].concat()))
        .map_err(|e| format!("{}: {e}", file.display()))
}

/// The key of the sources that the profile `file` was trained on, if it says so.
pub(crate) fn trained_on(file: &Path) -> Result<Option<String>, String> {
    let read = || {
        let mut profile = std::fs::File::open(file)?;
        let len = profile.metadata()?.len();
        let said = (TRAINED_ON.len() + KEY) as u64;
        profile.seek(std::io::SeekFrom::Start(len.saturating_sub(said)))?;
        let mut end = Vec::new();
        profile.read_to_end(&mut end)?;
        Ok::<_, std::io::Error>(end)
    };
    let end = read().map_err(|e| format!("{}: {e}", file.display()))?;
    let key = end.strip_prefix(TRAINED_ON);
    Ok(key.map(|key| String::from_utf8_lossy(key).into_owned()))
}

/// spec 004 FR21: refuses the profile `file` unless it was trained on the sources of the key `sources`.
pub(crate) fn of_these_sources(file: &Path, sources: &str) -> Result<(), String> {
    let of = trained_on(file)?;
    if of.as_deref() == Some(sources) {
        return Ok(());
    }
    let of = of.map_or("sources that it doesn't name".into(), |of| {
        format!("the sources {of}")
    });
    Err(format!(
        "{} was trained on {of}, and these are {sources}: a build with it is slower than it could be. Train one of these \
         (--pgo), or say that it's meant (--pgo-of-other-sources)",
        file.display()
    ))
}

#[cfg(test)]
mod tests {
    /// spec 035 FR1, spec 036 FR5: PGO training locates Lean's `tests/elab` under `target/lean4`
    /// first, falling back to `target/lean4-<minor>/tests/elab` and `tests/lean/run`.
    #[test]
    fn pgo_tests_dir_finds_target_lean4_and_versioned_fallback() {
        let base = std::env::temp_dir().join(format!("slean-pgo-tests-dir-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let versioned = base.join("target/lean4-4.33/tests/elab");
        std::fs::create_dir_all(&versioned).unwrap();
        assert_eq!(super::tests_dir(&base, "4.33.1"), versioned);
        let primary = base.join("target/lean4/tests/elab");
        std::fs::create_dir_all(&primary).unwrap();
        assert_eq!(super::tests_dir(&base, "4.33.1"), primary);
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 004 FR21: a merged profile with too few counts for its training files is refused, and
    /// so is one whose total isn't known.
    #[test]
    fn a_profile_of_next_to_no_training_is_refused() {
        let shown = |n: u64| {
            format!(
                "Instrumentation level: IR  entry_first = 0\nTotal functions: 276836\nTotal count: {n}\n"
            )
        };
        // Linux and macOS profiles whose training counted, and two of 1.9.0's Linux archives', from
        // the same number of files.
        for n in [377_167_720_345, 427_253_444_460] {
            assert_eq!(super::trained_counts(&shown(n), 425), Ok(n));
        }
        for n in [2_707_186_619, 1_968_763_833, 0] {
            assert!(super::trained_counts(&shown(n), 425).is_err());
        }
        assert!(super::trained_counts("Total functions: 3\n", 1).is_err());
    }

    /// spec 004 FR21: a profile that says no sources, or others than the tree's, is refused; what one says is behind its
    /// own bytes, which stay.
    #[test]
    fn a_profile_says_which_sources_it_was_trained_on() {
        let file = std::env::temp_dir().join(format!("slean-trained-{}", std::process::id()));
        let (ours, others) = ("0123456789abcdef", "fedcba9876543210");
        for profile in [&b""[..], b"short", &[0xff; 100]] {
            std::fs::write(&file, profile).unwrap();
            let why = super::of_these_sources(&file, ours).unwrap_err();
            assert!(why.contains("sources that it doesn't name"), "{why}");
            super::say_sources(&file, ours).unwrap();
            assert_eq!(super::of_these_sources(&file, ours), Ok(()));
            let why = super::of_these_sources(&file, others).unwrap_err();
            assert!(why.contains(&format!("the sources {ours}, and these are {others}")));
            assert!(std::fs::read(&file).unwrap().starts_with(profile));
        }
        let _ = std::fs::remove_file(file);
    }
}
