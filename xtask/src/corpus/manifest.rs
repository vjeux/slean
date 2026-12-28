//! Corpus manifests (spec 040 FR64): pinned public Lean packages, one JSON file per tier under
//! `corpus/`, and `corpus import`, which makes one from a harvested package list.

use serde::{Deserialize, Serialize};
use slean_base::lean_release::{MAJOR, MINOR};
use std::path::{Path, PathBuf};

/// The tiers, each with the name of its manifest, `corpus/v<major>.<minor>-<name>.json` ([`tier_path`]):
/// the packages are pinned at commits of the branch's Lean release.
pub const TIERS: &[(&str, &str)] = &[
    ("smoke", "tier1"),
    ("mathlib-source", "mathlib-source"),
    ("release", "release"),
];

/// The toolchain every manifest targets: the reference's (spec 001).
pub use slean_base::lean_release::TOOLCHAIN;

/// Public code hosts a manifest may name (FR1: no other hostnames in the repository).
const PUBLIC_HOSTS: &[&str] = &["github.com", "gitlab.com", "codeberg.org", "git.sr.ht"];

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub description: String,
    /// The toolchain both sides implement.
    pub toolchain: String,
    pub packages: Vec<Package>,
}

/// One package: a repository at a pinned commit and how to build it.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Default)]
#[serde(deny_unknown_fields)]
pub struct Package {
    /// `owner/repository`.
    pub name: String,
    /// The repository's public HTTPS URL.
    pub url: String,
    /// The full 40-hex commit.
    pub rev: String,
    /// What the package exercises (compiler, kernel, tactics, smt, crypto, math, docs, ...).
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub category: String,
    /// The Lake workspace's directory inside the repository, when not its root.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub subdir: Option<String>,
    /// `lake build` targets (the workspace's default targets when empty).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub targets: Vec<String>,
    /// Modules whose built outputs are removed after preparing (a slice of a library whose
    /// build comes from a cache, such as Mathlib's), so both sides build them again.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub rebuild: Vec<String>,
    /// Extra environment of both sides' builds (`K=V`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub env: Vec<String>,
    /// The repository's own `lean-toolchain` (both sides build with the branch's release
    /// whatever it says).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pinned_toolchain: Option<String>,
    /// The Mathlib revision the package's `lake-manifest.json` locks, as recorded (FR13).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mathlib: Option<String>,
    /// Timeout of each build, in seconds.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub timeout_s: Option<u64>,
    /// Build from the sources only: a workspace that is Mathlib or depends on it gets no Mathlib
    /// cache, so both sides build every module (the `mathlib-source` tier: Mathlib's own outputs
    /// compared, spec 040 FR64).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub from_source: bool,
    /// How much memory a process of its builds may hold, in GiB, where the oracle's limit is too little (FR57).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_rss_gb: Option<u64>,
    /// Its lakefile turns Lean's profiler on: the profiler's lines, which are other ones in each run, aren't compared (FR129).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub profiler: bool,
    /// Tests of the project's own that `lake test` doesn't know, each as its arguments after `lake env` with blanks between: they run in the built
    /// workspace, eight at once, and what each says is compared (FR135).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub tests: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub notes: Option<String>,
}

impl Package {
    /// A file name for the package's directories: `owner--repo@<12 hex>` plus the subdirectory,
    /// for slices a hash of the modules rebuilt, and `~src` for a build from the sources only.
    pub fn key(&self) -> String {
        let mut k = format!(
            "{}@{}",
            sanitize(&self.name),
            &self.rev[..12.min(self.rev.len())]
        );
        if let Some(s) = &self.subdir {
            k.push('~');
            k.push_str(&sanitize(s));
        }
        if !self.rebuild.is_empty() {
            let h = slean_oracle::hash::bytes(self.rebuild.join("\n").as_bytes()).hex();
            k.push_str("~r");
            k.push_str(&h[..8]);
        }
        if self.from_source {
            k.push_str("~src");
        }
        k
    }

    /// The package's environment as pairs; fails on an entry without `=`.
    pub fn env_pairs(&self) -> Result<Vec<(String, String)>, String> {
        self.env
            .iter()
            .map(|e| {
                e.split_once('=')
                    .map(|(k, v)| (k.to_string(), v.to_string()))
                    .ok_or_else(|| format!("{}: env entry `{e}` is not K=V", self.name))
            })
            .collect()
    }
}

/// `owner/repo` → `owner--repo`, any other character outside `[A-Za-z0-9._-]` → `_`.
pub fn sanitize(s: &str) -> String {
    s.replace('/', "--")
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-') {
                c
            } else {
                '_'
            }
        })
        .collect()
}

/// The host of an `https://host/...` URL.
fn host(url: &str) -> Option<&str> {
    url.strip_prefix("https://")?.split('/').next()
}

/// spec 040 FR64: every entry names a public HTTPS URL on a public code host and a full
/// commit; names are unique.
pub fn validate(m: &Manifest) -> Result<(), String> {
    let mut seen = std::collections::BTreeSet::new();
    for p in &m.packages {
        if p.rev.len() != 40 || !p.rev.chars().all(|c| c.is_ascii_hexdigit()) {
            return Err(format!(
                "{}: rev `{}` is not a full 40-hex commit",
                p.name, p.rev
            ));
        }
        match host(&p.url) {
            Some(h) if PUBLIC_HOSTS.contains(&h) => {}
            _ => {
                return Err(format!(
                    "{}: url `{}` is not an https URL on a public code host ({})",
                    p.name,
                    p.url,
                    PUBLIC_HOSTS.join(", ")
                ));
            }
        }
        if let Some(s) = &p.subdir
            && (s.starts_with('/') || s.split('/').any(|c| c == ".."))
        {
            return Err(format!("{}: subdir `{s}` leaves the repository", p.name));
        }
        if !seen.insert(p.key()) {
            return Err(format!("{}: listed twice", p.name));
        }
        p.env_pairs()?;
        // (each has a file of its own for what it says)
        let named: std::collections::BTreeSet<String> =
            p.tests.iter().map(|t| sanitize(t)).collect();
        if p.tests.iter().any(|t| t.trim().is_empty()) || named.len() < p.tests.len() {
            return Err(format!(
                "{}: a test of its without a command, or one twice",
                p.name
            ));
        }
    }
    Ok(())
}

pub fn load(path: &Path) -> Result<Manifest, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let m: Manifest =
        serde_json::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))?;
    validate(&m).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(m)
}

/// The manifest of a tier, relative to `root`.
pub fn tier_path(root: &Path, tier: &str) -> Result<PathBuf, String> {
    TIERS
        .iter()
        .find(|(t, _)| *t == tier)
        .map(|(_, name)| root.join(format!("corpus/v{MAJOR}.{MINOR}-{name}.json")))
        .ok_or_else(|| {
            format!(
                "unknown tier `{tier}` (tiers: {})",
                TIERS.iter().map(|t| t.0).collect::<Vec<_>>().join(", ")
            )
        })
}

/// One entry of a harvested package list (only the fields `import` reads).
#[derive(Deserialize, Debug)]
struct Harvested {
    #[serde(rename = "fullName")]
    full_name: String,
    url: String,
    #[serde(default)]
    rev: Option<String>,
    #[serde(default)]
    toolchain: Option<String>,
    #[serde(default)]
    source: Option<String>,
    #[serde(default)]
    v436_verified: Option<bool>,
}

/// What `import` keeps.
#[derive(Default)]
pub struct ImportFilter {
    pub verified_only: bool,
    pub exact_toolchain: bool,
    pub source: Option<String>,
}

/// A manifest from a harvested package list (a JSON array of objects with `fullName`, `url`,
/// `rev`, `toolchain`, `source` and `v436_verified`): the entries the filter keeps that have a
/// full commit and a public URL, one per repository and commit, sorted by name.
pub fn import(harvest_json: &str, f: &ImportFilter, description: &str) -> Result<Manifest, String> {
    let list: Vec<Harvested> =
        serde_json::from_str(harvest_json).map_err(|e| format!("harvested list: {e}"))?;
    let mut packages: Vec<Package> = vec![];
    for h in list {
        if f.verified_only && h.v436_verified != Some(true) {
            continue;
        }
        if f.exact_toolchain && h.toolchain.as_deref() != Some(TOOLCHAIN) {
            continue;
        }
        if f.source
            .as_ref()
            .is_some_and(|s| h.source.as_ref() != Some(s))
        {
            continue;
        }
        let Some(rev) = h.rev.filter(|r| r.len() == 40) else {
            continue;
        };
        let url = h
            .url
            .trim_end_matches('/')
            .trim_end_matches(".git")
            .to_string();
        if !host(&url).is_some_and(|h| PUBLIC_HOSTS.contains(&h)) {
            continue;
        }
        let p = Package {
            name: h.full_name.trim().replace(' ', "-"),
            url,
            rev,
            pinned_toolchain: h.toolchain,
            ..Default::default()
        };
        if !packages.iter().any(|q| q.key() == p.key()) {
            packages.push(p);
        }
    }
    packages.sort_by(|a, b| a.name.to_lowercase().cmp(&b.name.to_lowercase()));
    let m = Manifest {
        description: description.to_string(),
        toolchain: TOOLCHAIN.to_string(),
        packages,
    };
    validate(&m)?;
    Ok(m)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pkg(name: &str, rev: &str, url: &str) -> Package {
        Package {
            name: name.into(),
            url: url.into(),
            rev: rev.into(),
            ..Default::default()
        }
    }

    const REV: &str = "637fdbb8689a2b1fd8b3e6d3a2b7c0e2f1e0c9a8";

    /// spec 040 FR64: entries need a full commit and a public HTTPS URL; names are unique.
    #[test]
    fn manifests_pin_public_commits() {
        let ok = |p: Vec<Package>| {
            validate(&Manifest {
                description: String::new(),
                toolchain: TOOLCHAIN.into(),
                packages: p,
            })
        };
        let gh = "https://github.com/leanprover-community/aesop";
        assert!(ok(vec![pkg("a/b", REV, gh)]).is_ok());
        assert!(
            ok(vec![pkg("a/b", "637fdbb8", gh)])
                .unwrap_err()
                .contains("40-hex")
        );
        assert!(ok(vec![pkg("a/b", "main", gh)]).is_err());
        // (a test of its own has a command, and is there once)
        let tests = |tests: &[&str]| {
            let tests = tests.iter().map(|t| t.to_string()).collect();
            ok(vec![Package {
                tests,
                ..pkg("a/b", REV, gh)
            }])
            .is_ok()
        };
        assert!(tests(&["lean --run A.lean", "lean --run B.lean"]));
        assert!(!tests(&["lean --run A.lean", "lean --run A.lean"]));
        assert!(!tests(&[""]));
        assert!(
            ok(vec![pkg("a/b", REV, "https://intern.example.net/x")])
                .unwrap_err()
                .contains("public code host")
        );
        assert!(ok(vec![pkg("a/b", REV, "http://github.com/a/b")]).is_err());
        assert!(ok(vec![pkg("a/b", REV, gh), pkg("a/b", REV, gh)]).is_err());
        let mut up = pkg("a/b", REV, gh);
        up.subdir = Some("../x".into());
        assert!(ok(vec![up]).is_err());
        let mut env = pkg("a/b", REV, gh);
        env.env = vec!["CI".into()];
        assert!(ok(vec![env]).is_err());
    }

    /// spec 040 FR64: every checked-in tier manifest is valid, and the first tier has one of the branch's Lean
    /// release, or of the one whose answers it has (spec 036 FR15).
    #[test]
    fn checked_in_tiers_are_valid() {
        let root = crate::util::repo_root();
        let answers = slean_base::lean_release::ANSWERS_AS;
        let toolchain = format!("leanprover/lean4:v{answers}");
        assert!(tier_path(&root, "smoke").unwrap().exists());
        for (tier, _) in TIERS {
            let p = tier_path(&root, tier).unwrap();
            if p.exists() {
                let m = load(&p).unwrap();
                assert_eq!(m.toolchain, toolchain, "{tier}");
                assert!(!m.packages.is_empty(), "{tier}");
            }
        }
        assert!(tier_path(&root, "nope").is_err());
    }

    /// spec 040 FR64, FR80: every checked-in manifest under `corpus/` is valid, the other Lean
    /// versions' too (`v4.35-tier1`, `v4.34-alpoge-dec14`): pinned, public, one toolchain.
    #[test]
    fn checked_in_manifests_are_valid() {
        let dir = crate::util::repo_root().join("corpus");
        let mut seen = 0;
        for entry in std::fs::read_dir(&dir).unwrap() {
            let p = entry.unwrap().path();
            if p.extension().is_some_and(|e| e == "json") {
                let m = load(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
                assert!(
                    m.toolchain.starts_with("leanprover/lean4:v4."),
                    "{}",
                    p.display()
                );
                assert!(!m.packages.is_empty(), "{}", p.display());
                seen += 1;
            }
        }
        assert!(seen >= 2);
    }

    /// spec 040 FR64: `import` keeps the filtered entries with full commits and public URLs, once.
    #[test]
    fn import_keeps_verified_pinned_entries() {
        let h = format!(
            r#"[
            {{"fullName":"x/a","url":"https://github.com/x/a","rev":"{REV}","toolchain":"{TOOLCHAIN}","source":"reservoir","v436_verified":true}},
            {{"fullName":"x/a","url":"https://github.com/x/a/","rev":"{REV}","toolchain":"{TOOLCHAIN}","source":"github","v436_verified":true}},
            {{"fullName":"x/b","url":"https://github.com/x/b","rev":"{REV}","toolchain":"{TOOLCHAIN}-rc2","source":"reservoir","v436_verified":true}},
            {{"fullName":"x/c","url":"https://github.com/x/c","rev":"{REV}","toolchain":"{TOOLCHAIN}","source":"reservoir","v436_verified":false}},
            {{"fullName":"x/d","url":"https://github.com/x/d","rev":null,"toolchain":"{TOOLCHAIN}","v436_verified":true}}
        ]"#
        );
        let all = import(
            &h,
            &ImportFilter {
                verified_only: true,
                ..Default::default()
            },
            "t",
        )
        .unwrap();
        let names: Vec<&str> = all.packages.iter().map(|p| p.name.as_str()).collect();
        assert_eq!(names, ["x/a", "x/b"]);
        assert_eq!(all.packages[0].url, "https://github.com/x/a");
        let exact = import(
            &h,
            &ImportFilter {
                exact_toolchain: true,
                ..Default::default()
            },
            "t",
        )
        .unwrap();
        let names: Vec<&str> = exact.packages.iter().map(|p| p.name.as_str()).collect();
        assert_eq!(names, ["x/a", "x/c"]);
    }

    #[test]
    fn keys_name_the_commit_subdirectory_and_slice() {
        let mut p = pkg(
            "leanprover-community/mathlib4",
            REV,
            "https://github.com/a/b",
        );
        assert_eq!(p.key(), "leanprover-community--mathlib4@637fdbb8689a");
        p.subdir = Some("lib/x y".into());
        p.rebuild = vec!["Mathlib.Order.Basic".into()];
        assert!(
            p.key()
                .starts_with("leanprover-community--mathlib4@637fdbb8689a~lib--x_y~r")
        );
        // spec 040 FR64: a build from the sources only has trees of its own.
        p.from_source = true;
        assert!(p.key().ends_with("~src"), "{}", p.key());
    }
}
