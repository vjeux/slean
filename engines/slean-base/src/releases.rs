//! spec 031 FR145: slean's releases as toolchains. A release has one number and is made for several versions of Lean, each under a tag of its own
//! (`v4.36.0-slean.1.28.0`). By that elan installs it from slean's repository, and a project's `lean-toolchain` names it: `vjeux/slean:v4.36.0-slean.1.28.0`.

use std::borrow::Cow;

/// slean's GitHub repository (`owner/name`): its releases (spec 035), and the toolchains that elan installs of them.
pub const REPO: &str = "vjeux/slean";

/// The versions of Lean that a release of slean is made for, each release for all of these. (Whoever makes one is held to it: RELEASE.md, stage 1.)
pub const LEANS: [&str; 6] = ["4.33.1", "4.34.1", "4.35.0", "4.36.0", "4.37.0", "4.37.1"];

/// In the directory of a release's toolchain: which release it is.
pub const MANIFEST: &str = "slean-release.json";

/// One of slean's releases, for one version of Lean.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Release<'a> {
    /// That version, `4.36.0`, or a candidate for one (`4.37.0-rc2`).
    pub lean: &'a str,
    /// Its own number, `1.28.0`.
    pub number: &'a str,
}

impl<'a> Release<'a> {
    /// The one with the tag `tag`.
    pub fn of_tag(tag: &'a str) -> Option<Release<'a>> {
        Release::of_versions(tag.strip_prefix('v')?)
    }

    /// The one that `name` is the toolchain of, as elan has it. (elan takes the tag without its `v`, too.)
    pub fn of_toolchain(name: &'a str) -> Option<Release<'a>> {
        let tag = name.strip_prefix(REPO)?.strip_prefix(':')?;
        Release::of_versions(tag.strip_prefix('v').unwrap_or(tag))
    }

    /// The one whose tag is `versions` with a `v` before it.
    fn of_versions(versions: &'a str) -> Option<Release<'a>> {
        let (lean, number) = versions.split_once("-slean.")?;
        let (base, candidate) = match lean.split_once("-rc") {
            Some((base, candidate)) => (base, Some(candidate)),
            None => (lean, None),
        };
        let is_number = |s: &str| {
            let digits = !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
            digits && (s == "0" || !s.starts_with('0'))
        };
        let is_three = |s: &str| {
            let numbers = || s.split(|c: char| !c.is_ascii_digit());
            let by_dots = s.bytes().all(|b| b == b'.' || b.is_ascii_digit());
            by_dots && numbers().count() == 3 && numbers().all(is_number)
        };
        let right = is_three(base) && is_three(number) && candidate.is_none_or(is_number);
        right.then_some(Release { lean, number })
    }

    /// Its tag.
    pub fn tag(&self) -> String {
        format!("v{}-slean.{}", self.lean, self.number)
    }

    /// Its toolchain's name.
    pub fn toolchain(&self) -> String {
        format!("{REPO}:{}", self.tag())
    }
}

/// The toolchain of official Lean's release `lean`.
pub fn official(lean: &str) -> String {
    format!("leanprover/lean4:v{lean}")
}

/// The toolchain that `name` stands for where toolchains are compared, one is chosen, or something that was made with one is asked for: for a release of slean's
/// the Lean that it's made for, for any other itself.
pub fn as_its_lean(name: &str) -> Cow<'_, str> {
    match Release::of_toolchain(name) {
        Some(release) => official(release.lean).into(),
        None => name.into(),
    }
}

/// slean's number by the text of a toolchain's [`MANIFEST`].
pub fn number_in(manifest: &str) -> Option<String> {
    let manifest = crate::json::Tree::of(manifest).ok()?;
    let tag = manifest.get("tag")?.as_str()?;
    Some(Release::of_tag(tag)?.number.to_string())
}

/// The number of the release that this program is of. One that was built from a checkout has none.
pub fn own_number() -> Option<String> {
    let own = crate::toolchain::Toolchain::own()?;
    number_in(&std::fs::read_to_string(own.root().join(MANIFEST)).ok()?)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR145: a release's name says its Lean and its number, with elan's shorter way to write it; whatever isn't quite one is somebody else's.
    #[test]
    fn a_release_is_known_by_its_name() {
        let release = |lean, number| Some(Release { lean, number });
        let is = |name: &str, of: Option<Release<'_>>| {
            assert_eq!(Release::of_toolchain(name), of, "{name}");
            let stands_for = of.map_or(name.to_string(), |r| official(r.lean));
            assert_eq!(as_its_lean(name), stands_for, "{name}");
        };
        let latest = release("4.36.0", "1.28.0");
        is("vjeux/slean:v4.36.0-slean.1.28.0", latest);
        is("vjeux/slean:4.36.0-slean.1.28.0", latest);
        is(
            "vjeux/slean:v4.38.0-rc2-slean.10.0.3",
            release("4.38.0-rc2", "10.0.3"),
        );
        for other in [
            "leanprover/lean4:v4.36.0",
            "leanprover/lean4:v4.36.0-slean.1.28.0",
            "v4.36.0-slean.1.28.0",
            "vjeux/slean",
            "vjeux/slean:",
            "vjeux/slean:stable",
            "vjeux/slean:v4.36.0",
            "vjeux/slean:v4.36.0-slean.",
            "vjeux/slean:v4.36.0-slean.1.28",
            "vjeux/slean:v4.36.0-slean.1.28.0 ",
            "vjeux/slean:v4.36.0-slean.1.28.0-slean.1.28.0",
            "vjeux/slean:v4.36-slean.1.28.0",
            "vjeux/slean:v4-36-0-slean.1.28.0",
            "vjeux/slean:v4.36.0.0-slean.1.28.0",
            "vjeux/slean:v4..0-slean.1.28.0",
            "vjeux/slean:v4.36.0-rc-slean.1.28.0",
            "vjeux/slean:v04.36.0-slean.1.28.0",
            "vjeux/slean:vv4.36.0-slean.1.28.0",
            "vjeux/slean-nightly:v4.36.0-slean.1.28.0",
            "xvjeux/slean:v4.36.0-slean.1.28.0",
        ] {
            is(other, None);
        }
        for r in [latest.unwrap(), release("4.38.0-rc2", "10.0.3").unwrap()] {
            assert_eq!(Release::of_toolchain(&r.toolchain()), Some(r));
            assert_eq!(Release::of_tag(&r.tag()), Some(r));
        }
        assert_eq!(
            official(crate::lean_release::VERSION),
            crate::lean_release::TOOLCHAIN
        );
    }

    /// spec 031 FR145: this Lean is one of those that slean's releases are for, and each is there once, in order.
    #[test]
    fn this_lean_is_one_of_the_releases() {
        assert!(LEANS.contains(&crate::lean_release::VERSION));
        let numbers = LEANS.map(|lean| {
            let named = Release {
                lean,
                number: "1.0.0",
            };
            assert_eq!(Release::of_tag(&named.tag()), Some(named));
            let numbers = lean.split(|c| c == '.');
            numbers.map(|n| n.parse().unwrap()).collect::<Vec<u32>>()
        });
        assert!(numbers.is_sorted_by(|a, b| a < b));
    }

    #[test]
    fn the_manifest_says_the_number() {
        let says = |text: &str| number_in(text);
        let manifest = r#"{"tag": "v4.36.0-slean.1.9.0", "commit": "ed5ab62071cf"}"#;
        assert_eq!(says(manifest).as_deref(), Some("1.9.0"));
        for none in [
            "",
            "not json",
            "{}",
            r#"{"tag": 1}"#,
            r#"{"tag": "v4.36.0"}"#,
        ] {
            assert_eq!(says(none), None, "{none}");
        }
    }
}
