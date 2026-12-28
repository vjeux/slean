//! spec 031 FR145: a project whose Lean is another one after `lake update`, since a package that it requires is made for that. Stock Lake writes official Lean's
//! name into the project's `lean-toolchain` and starts itself again with that Lean. Whoever runs slean's goes on with slean: here is what the file says then, what
//! Lake goes on with, and what the user is told.

#![forbid(unsafe_code)]

use slean_base::lean_release;
use slean_base::releases::{LEANS, REPO, Release};
use std::path::Path;

/// How such a project goes on.
#[derive(Debug, PartialEq)]
pub(super) struct Next {
    /// What its `lean-toolchain` says.
    pub(super) file: String,
    /// The toolchain that Lake goes on with, as elan has it; `None` where that's this program.
    pub(super) runs: Option<String>,
    /// What the user is told where that isn't slean.
    pub(super) says: Option<String>,
}

impl Next {
    /// `named`: what the project's `lean-toolchain` said, if it has one. `to`: its toolchain from now on, by stock Lake's rules and as those write it. `number`: this
    /// slean's, where it's a release. A build of a checkout has none, and goes by the project's.
    pub(super) fn of(named: Option<&str>, to: &str, number: Option<&str>) -> Next {
        let was = named.and_then(Release::of_toolchain);
        let is_this = to == lean_release::TOOLCHAIN;
        let Some(number) = number.or(was.map(|release| release.number)) else {
            return Next {
                file: to.to_string(),
                runs: (!is_this).then(|| to.to_string()),
                says: None,
            };
        };
        let lean = to.strip_prefix("leanprover/lean4:v");
        let Some(lean) = lean.filter(|lean| LEANS.contains(lean)) else {
            let (lean, goes_on) = match lean {
                Some(lean) => (format!("Lean {lean}"), "official Lean"),
                None => (format!("`{to}`"), "that"),
            };
            return Next {
                file: to.to_string(),
                runs: Some(to.to_string()),
                says: Some(format!(
                    "slean {number} isn't made for {lean}: this project goes on with {goes_on}; https://github.com/{REPO}/releases has newer ones"
                )),
            };
        };
        let slean = Release { lean, number }.toolchain();
        Next {
            file: was.map_or(to.to_string(), |_| slean.clone()),
            runs: (!is_this).then_some(slean),
            says: None,
        }
    }
}

/// What the user is told in the end, where this slean was named by something else than the project's `lean-toolchain`, which said `named`: that names it still, and
/// it's of another Lean than the project, which is `now`'s. That's elan's override for the project's directory `dir`, as `elan override list` has it in `overrides`,
/// or what the user has said for this command alone, `started_as`.
pub(super) fn still_named(
    dir: &Path,
    overrides: &str,
    named: Option<&str>,
    started_as: &str,
    now: &str,
) -> Option<String> {
    let real = |dir: &Path| dir.canonicalize().ok();
    // (a directory and its toolchain in each line, with a tab between them)
    let is_here = |at: &str| real(Path::new(at)).is_some_and(|at| real(dir) == Some(at));
    let mut lines = overrides.lines().filter_map(|line| line.rsplit_once('\t'));
    let here = lines.find(|(at, _)| is_here(at.trim_end()));
    let is_an_old_slean = |name: &&str| *name != now && Release::of_toolchain(name).is_some();
    if let Some((_, old)) = here {
        let old = Some(old.trim()).filter(is_an_old_slean)?;
        let instead = match Release::of_toolchain(now) {
            Some(_) => format!("elan override set {now}"),
            None => "elan override unset".to_string(),
        };
        return Some(format!(
            "this directory's override is still `{old}`, which isn't made for the project's Lean any more; `{instead}`"
        ));
    }
    let old = Some(started_as).filter(is_an_old_slean)?;
    (named != Some(old)).then(|| {
        format!(
            "`{old}`, which this command was started with, isn't made for the project's Lean any more; `{now}` is"
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::releases::official;

    const NUMBER: Option<&str> = Some("1.28.0");

    fn slean(lean: &str, number: &str) -> String {
        Release { lean, number }.toolchain()
    }

    /// Another Lean than this one that slean's releases are for.
    fn another() -> &'static str {
        LEANS
            .into_iter()
            .find(|lean| *lean != lean_release::VERSION)
            .unwrap()
    }

    /// spec 031 FR145: a project whose file names slean, by whatever number, has this slean's name for the other Lean, one whose file names official Lean, or that has
    /// no file, official Lean's; and either goes on with this slean's release for it, with this very program where that's the one.
    #[test]
    fn whoever_runs_slean_goes_on_with_slean() {
        let (this, other) = (lean_release::VERSION, another());
        for lean in [this, other] {
            let runs = (lean == other).then(|| slean(lean, "1.28.0"));
            for (named, file) in [
                (Some(slean("4.32.0", "1.3.0")), slean(lean, "1.28.0")),
                (Some(official("4.32.0")), official(lean)),
                (None, official(lean)),
            ] {
                let next = Next::of(named.as_deref(), &official(lean), NUMBER);
                let right = Next {
                    file,
                    runs: runs.clone(),
                    says: None,
                };
                assert_eq!(next, right, "{named:?} to {lean}");
            }
        }
    }

    /// spec 031 FR145: where slean has no release for the Lean, it's official Lean, and the user is told.
    #[test]
    fn a_lean_without_slean_is_official() {
        for named in [slean("4.36.0", "1.28.0"), official("4.36.0")] {
            for (to, why) in [
                (
                    official("4.99.0"),
                    "slean 1.28.0 isn't made for Lean 4.99.0: this project goes on with official Lean; https://github.com/vjeux/slean/releases has newer ones",
                ),
                (
                    "leanprover/lean4:nightly-2026-12-01".to_string(),
                    "slean 1.28.0 isn't made for `leanprover/lean4:nightly-2026-12-01`: this project goes on with that; https://github.com/vjeux/slean/releases has newer ones",
                ),
            ] {
                let next = Next::of(Some(&named), &to, NUMBER);
                let right = Next {
                    file: to.clone(),
                    runs: Some(to),
                    says: Some(why.to_string()),
                };
                assert_eq!(next, right);
            }
        }
    }

    /// spec 031 FR145: a build of a checkout goes by the number in the project's file, and without one it does what stock Lake does.
    #[test]
    fn a_build_of_a_checkout_has_no_number() {
        let other = another();
        let next = Next::of(Some(&slean("4.32.0", "1.3.0")), &official(other), None);
        let right = Next {
            file: slean(other, "1.3.0"),
            runs: Some(slean(other, "1.3.0")),
            says: None,
        };
        assert_eq!(next, right);
        for (lean, runs) in [
            (other, Some(official(other))),
            (lean_release::VERSION, None),
        ] {
            let next = Next::of(Some(&official("4.32.0")), &official(lean), None);
            let right = Next {
                file: official(lean),
                runs,
                says: None,
            };
            assert_eq!(next, right);
        }
    }

    /// spec 031 FR145: what names the old slean still is said, by the way it was named: an override of this very directory, else the command itself. What names the
    /// new one already, or another toolchain than slean's, is nobody's concern.
    #[test]
    fn what_names_the_old_slean_still_is_said() {
        let dir = std::env::temp_dir().join(format!("slean-still-named-{}", std::process::id()));
        let project = dir.join("a project");
        std::fs::create_dir_all(&project).unwrap();
        let (old, new) = (slean("4.36.0", "1.28.0"), slean("4.37.0", "1.28.0"));
        let lean = official("4.36.0");
        let says =
            |overrides: &[(&Path, &str)], named: Option<&str>, started_as: &str, now: &str| {
                let lines = overrides
                    .iter()
                    .map(|(at, name)| format!("{:<40}\t{name:<20}\n", at.display().to_string()));
                still_named(&project, &lines.collect::<String>(), named, started_as, now)
            };
        let by_override = |instead: String| {
            Some(format!(
                "this directory's override is still `{old}`, which isn't made for the project's Lean any more; `{instead}`"
            ))
        };
        let set = by_override(format!("elan override set {new}"));
        for named in [None, Some(&*lean), Some(&*old)] {
            assert_eq!(
                says(&[(&dir, &new), (&project, &old)], named, &old, &new),
                set
            );
        }
        let newer = official("4.99.0");
        let unset = by_override("elan override unset".into());
        assert_eq!(says(&[(&project, &old)], Some(&lean), &old, &newer), unset);
        assert_eq!(says(&[(&project, &new)], Some(&lean), &old, &new), None);
        assert_eq!(says(&[(&project, "mine")], Some(&lean), "mine", &new), None);
        // (an override of a directory above it doesn't count: the project's own file does)
        let by_command = Some(format!(
            "`{old}`, which this command was started with, isn't made for the project's Lean any more; `{new}` is"
        ));
        for named in [None, Some(&*lean)] {
            assert_eq!(says(&[(&dir, &old)], named, &old, &new), by_command);
            assert_eq!(says(&[], named, &old, &new), by_command);
        }
        assert_eq!(says(&[], Some(&old), &old, &new), None);
        assert_eq!(says(&[], Some(&lean), &lean, &new), None);
        assert_eq!(says(&[], Some(&lean), &new, &new), None);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
