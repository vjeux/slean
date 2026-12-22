//! `corpus import-repos` (spec 040 FR85): a tier from a list of GitHub repositories, such as the
//! ones a web page links. Each repository's default branch head is pinned, with what it declares:
//! its `lean-toolchain` and the Mathlib revision its `lake-manifest.json` locks. Repositories
//! without a Lake project at their root are left out and counted.

use super::manifest::{Manifest, Package, TOOLCHAIN};
use std::collections::BTreeMap;
use std::process::Command;

/// What one repository declares.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct RepoInfo {
    pub name: String,
    pub url: String,
    pub rev: String,
    pub toolchain: Option<String>,
    pub mathlib: Option<String>,
    pub lake_project: bool,
    /// The directory of the Lake project, when it is not at the root.
    pub subdir: Option<String>,
    /// How many `.lean` files the repository has (counted when it has no root lakefile).
    pub lean_files: Option<usize>,
    pub error: Option<String>,
}

/// The `https://github.com/<owner>/<repo>` links of a page, once each, in order of first
/// appearance (a trailing `.git` or `.` dropped; links to GitHub's own pages left out).
pub fn github_repos(page: &str) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    let prefix = "https://github.com/";
    let mut rest = page;
    while let Some(i) = rest.find(prefix) {
        rest = &rest[i + prefix.len()..];
        let end = rest
            .find(|c: char| !(c.is_ascii_alphanumeric() || "-_./".contains(c)))
            .unwrap_or(rest.len());
        let mut parts = rest[..end].split('/');
        let (Some(owner), Some(repo)) = (parts.next(), parts.next()) else {
            continue;
        };
        let repo = repo.trim_end_matches('.').trim_end_matches(".git");
        if owner.is_empty()
            || repo.is_empty()
            || [
                "features", "orgs", "topics", "settings", "about", "sponsors",
            ]
            .contains(&owner)
        {
            continue;
        }
        let url = format!("{prefix}{owner}/{repo}");
        if !out.contains(&url) {
            out.push(url);
        }
    }
    out
}

fn command_output(cmd: &mut Command) -> Option<String> {
    let o = cmd.output().ok()?;
    o.status
        .success()
        .then(|| String::from_utf8_lossy(&o.stdout).to_string())
}

/// A file of a GitHub repository at a revision, through raw.githubusercontent.com.
fn raw_file(owner_repo: &str, rev: &str, file: &str) -> Option<String> {
    let url = format!("https://raw.githubusercontent.com/{owner_repo}/{rev}/{file}");
    slean_pack::cdn::curl_get(std::path::Path::new("curl"), &url, Some(60))
        .ok()
        .map(|b| String::from_utf8_lossy(&b).to_string())
}

/// The Mathlib revision a `lake-manifest.json` locks.
pub fn manifest_mathlib(text: &str) -> Option<String> {
    let v: serde_json::Value = serde_json::from_str(text).ok()?;
    v["packages"]
        .as_array()?
        .iter()
        .find(|p| p["name"].as_str() == Some("mathlib"))
        .and_then(|p| p["rev"].as_str())
        .map(str::to_string)
}

/// Looks one repository up: its head, toolchain, Mathlib lock and Lake project.
pub fn inspect(url: &str) -> RepoInfo {
    let name = url.trim_start_matches("https://github.com/").to_string();
    let mut info = RepoInfo {
        name: name.clone(),
        url: url.to_string(),
        ..Default::default()
    };
    let Some(head) = command_output(Command::new("git").args(["ls-remote", url, "HEAD"])) else {
        info.error = Some("git ls-remote failed (gone or private?)".into());
        return info;
    };
    let Some(rev) = head.split_whitespace().next().filter(|r| r.len() == 40) else {
        info.error = Some("no HEAD".into());
        return info;
    };
    info.rev = rev.to_string();
    info.toolchain = raw_file(&name, rev, "lean-toolchain").map(|s| s.trim().to_string());
    info.mathlib = raw_file(&name, rev, "lake-manifest.json")
        .as_deref()
        .and_then(manifest_mathlib);
    info.lake_project = raw_file(&name, rev, "lakefile.toml").is_some()
        || raw_file(&name, rev, "lakefile.lean").is_some();
    if !info.lake_project {
        // A Lake project in a subdirectory: the shallowest lakefile of the tree.
        if let Some(paths) = tree_paths(url, rev) {
            info.lean_files = Some(paths.iter().filter(|p| p.ends_with(".lean")).count());
            if let Some(dir) = shallowest_lake_project(&paths) {
                info.toolchain = raw_file(&name, rev, &format!("{dir}/lean-toolchain"))
                    .map(|s| s.trim().to_string());
                info.mathlib = raw_file(&name, rev, &format!("{dir}/lake-manifest.json"))
                    .as_deref()
                    .and_then(manifest_mathlib);
                info.lake_project = true;
                info.subdir = Some(dir);
            }
        }
    }
    info
}

/// The paths of a repository's tree at `rev`, from a shallow clone without file contents.
fn tree_paths(url: &str, rev: &str) -> Option<Vec<String>> {
    let tmp =
        std::env::temp_dir().join(format!("corpus-tree-{}-{}", std::process::id(), &rev[..12]));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).ok()?;
    let git = |args: &[&str]| command_output(Command::new("git").args(args).current_dir(&tmp));
    let paths = git(&["init", "--quiet"])
        .and_then(|_| git(&["remote", "add", "origin", url]))
        .and_then(|_| {
            git(&[
                "fetch",
                "--quiet",
                "--depth",
                "1",
                "--filter=blob:none",
                "origin",
                rev,
            ])
        })
        .and_then(|_| git(&["ls-tree", "-r", "--name-only", "FETCH_HEAD"]));
    let _ = std::fs::remove_dir_all(&tmp);
    Some(paths?.lines().map(str::to_string).collect())
}

/// The directory of the shallowest `lakefile.lean` or `lakefile.toml` (outside `.lake`), the
/// first by name among equals.
pub fn shallowest_lake_project(paths: &[String]) -> Option<String> {
    let mut dirs: Vec<&str> = paths
        .iter()
        .filter(|p| !p.split('/').any(|c| c == ".lake"))
        .filter_map(|p| {
            p.strip_suffix("/lakefile.lean")
                .or_else(|| p.strip_suffix("/lakefile.toml"))
        })
        .collect();
    dirs.sort_by_key(|d| (d.matches('/').count(), d.to_string()));
    dirs.first().map(|d| d.to_string())
}

/// The tier: the repositories with a Lake project, each pinned at its head.
pub fn manifest_of(infos: &[RepoInfo], description: &str, category: &str) -> Manifest {
    Manifest {
        description: description.to_string(),
        toolchain: TOOLCHAIN.to_string(),
        packages: infos
            .iter()
            .filter(|i| i.error.is_none() && i.lake_project)
            .map(|i| Package {
                name: i.name.clone(),
                url: i.url.clone(),
                rev: i.rev.clone(),
                category: category.to_string(),
                pinned_toolchain: i.toolchain.clone(),
                mathlib: i.mathlib.clone(),
                subdir: i.subdir.clone(),
                ..Default::default()
            })
            .collect(),
    }
}

/// How many repositories declare each toolchain, and the ones left out with why.
pub fn summary(infos: &[RepoInfo]) -> Vec<String> {
    let mut by_tc: BTreeMap<String, usize> = BTreeMap::new();
    let mut lines = vec![];
    for i in infos {
        if let Some(e) = &i.error {
            lines.push(format!("left out {}: {e}", i.name));
            continue;
        }
        if !i.lake_project {
            let why = match i.lean_files {
                Some(0) => "no .lean files (not a Lean repository)".to_string(),
                Some(n) => format!("no lakefile ({n} .lean files)"),
                None => "no lakefile at its root".to_string(),
            };
            lines.push(format!("left out {}: {why}", i.name));
            continue;
        }
        *by_tc
            .entry(
                i.toolchain
                    .clone()
                    .unwrap_or_else(|| "(no lean-toolchain)".into()),
            )
            .or_default() += 1;
    }
    let with_mathlib = infos
        .iter()
        .filter(|i| i.error.is_none() && i.lake_project && i.mathlib.is_some())
        .count();
    let kept: usize = by_tc.values().sum();
    lines.push(format!(
        "{kept} of {} repositories have a Lake project ({with_mathlib} depend on Mathlib); by lean-toolchain:",
        infos.len()
    ));
    let mut v: Vec<(&String, &usize)> = by_tc.iter().collect();
    v.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
    for (tc, n) in v {
        lines.push(format!("  {n:4}  {tc}"));
    }
    lines
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR85: a page's repository links are found once each, and the tier keeps the
    /// repositories with a Lake project, with their declared toolchain and Mathlib lock.
    #[test]
    fn repository_lists_become_tiers_with_their_declared_versions() {
        let page = r#"<a href="https://github.com/a/law-one">x</a> https://github.com/a/law-one.git
            "https://github.com/b/two." https://github.com/features/actions https://github.com/c/three/tree/main"#;
        assert_eq!(
            github_repos(page),
            vec![
                "https://github.com/a/law-one",
                "https://github.com/b/two",
                "https://github.com/c/three"
            ]
        );
        assert_eq!(
            manifest_mathlib(
                r#"{"packages":[{"name":"batteries","rev":"b"},{"name":"mathlib","rev":"m"}]}"#
            )
            .as_deref(),
            Some("m")
        );
        let infos = vec![
            RepoInfo {
                name: "a/law-one".into(),
                url: "https://github.com/a/law-one".into(),
                rev: "1".repeat(40),
                toolchain: Some("leanprover/lean4:v4.24.0".into()),
                mathlib: Some("m".into()),
                lake_project: true,
                error: None,
                ..Default::default()
            },
            RepoInfo {
                name: "b/two".into(),
                url: "https://github.com/b/two".into(),
                rev: "2".repeat(40),
                toolchain: None,
                lake_project: false,
                ..Default::default()
            },
        ];
        assert_eq!(
            shallowest_lake_project(&[
                "README.md".into(),
                "a/b/lakefile.toml".into(),
                "proj/lakefile.lean".into(),
                "proj/.lake/packages/x/lakefile.lean".into(),
            ])
            .as_deref(),
            Some("proj")
        );
        let m = manifest_of(&infos, "law", "law");
        assert_eq!(m.packages.len(), 1);
        assert_eq!(m.packages[0].mathlib.as_deref(), Some("m"));
        let s = summary(&infos);
        assert!(s.contains(&"left out b/two: no lakefile at its root".to_string()));
        assert!(s.contains(&"     1  leanprover/lean4:v4.24.0".to_string()));
    }
}

/// The modules of a package's default library layout at a revision, from its tree's paths: for
/// each `X.lean` at the package's root with a directory `X/` beside it (Lake's default layout,
/// `srcDir = "."`), `X` and every `X/…/Y.lean` as `X.….Y`. Sorted.
pub fn layout_modules(paths: &[String], subdir: Option<&str>) -> Vec<String> {
    let prefix = subdir
        .map(|s| format!("{}/", s.trim_end_matches('/')))
        .unwrap_or_default();
    let rel: Vec<&str> = paths
        .iter()
        .filter_map(|p| p.strip_prefix(prefix.as_str()))
        .filter(|p| !p.split('/').any(|c| c == ".lake"))
        .collect();
    let dirs: std::collections::BTreeSet<&str> = rel
        .iter()
        .filter_map(|p| p.split_once('/').map(|(d, _)| d))
        .collect();
    let roots: std::collections::BTreeSet<&str> = rel
        .iter()
        .filter(|p| !p.contains('/'))
        .filter_map(|p| p.strip_suffix(".lean"))
        .filter(|s| *s != "lakefile" && dirs.contains(s))
        .collect();
    let mut mods: Vec<String> = rel
        .iter()
        .filter_map(|p| p.strip_suffix(".lean"))
        .filter(|stem| roots.contains(stem.split('/').next().unwrap_or("")))
        .map(|stem| stem.replace('/', "."))
        .collect();
    mods.sort();
    mods
}

/// `n` items spread evenly over `v` (all of `v` when it has at most `n`).
pub fn spread(v: &[String], n: usize) -> Vec<String> {
    if v.len() <= n || n == 0 {
        return v.to_vec();
    }
    (0..n).map(|i| v[i * v.len() / n].clone()).collect()
}

/// `corpus slice` (spec 040 FR76): each package without targets whose default library layout
/// has more than `max` modules builds `count` of them instead, spread over the sorted list (each
/// with its import closure), and says so in its notes. Returns a line per package sliced.
pub fn slice(m: &mut Manifest, max: usize, count: usize) -> Vec<String> {
    let idx: Vec<usize> = (0..m.packages.len())
        .filter(|&i| m.packages[i].targets.is_empty())
        .collect();
    let found = crate::util::par_map(&idx, 8, |&i| {
        let p = &m.packages[i];
        tree_paths(&p.url, &p.rev).map(|paths| layout_modules(&paths, p.subdir.as_deref()))
    });
    let mut lines = vec![];
    for (&i, mods) in idx.iter().zip(found) {
        let Some(mods) = mods else {
            lines.push(format!(
                "{}: tree not listed, left whole",
                m.packages[i].name
            ));
            continue;
        };
        if mods.len() <= max {
            continue;
        }
        let picks = spread(&mods, count);
        let p = &mut m.packages[i];
        p.targets = picks.iter().map(|t| format!("+{t}")).collect();
        let note = format!(
            "slice: {} of its {} modules, spread over them, with their import closures",
            picks.len(),
            mods.len()
        );
        lines.push(format!("{}: {note}", p.name));
        p.notes = Some(match p.notes.take() {
            Some(n) => format!("{n}; {note}"),
            None => note,
        });
    }
    lines
}

#[cfg(test)]
mod slice_tests {
    use super::*;

    /// spec 040 FR76: a package's modules are those of its default layout (a root `X.lean` with
    /// `X/` beside it), and a slice spreads its picks evenly over them.
    #[test]
    fn slices_pick_spread_modules_of_the_default_layout() {
        let paths: Vec<String> = [
            "lakefile.toml",
            "Law.lean",
            "Law/A.lean",
            "Law/B/C.lean",
            "scripts/gen.lean",
            "Other.lean",
            "sub/Pkg.lean",
            "sub/Pkg/X.lean",
            ".lake/packages/m/M.lean",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        assert_eq!(
            layout_modules(&paths, None),
            vec!["Law", "Law.A", "Law.B.C"]
        );
        assert_eq!(layout_modules(&paths, Some("sub")), vec!["Pkg", "Pkg.X"]);
        let v: Vec<String> = (0..10).map(|i| format!("M{i}")).collect();
        assert_eq!(spread(&v, 3), vec!["M0", "M3", "M6"]);
        assert_eq!(spread(&v, 20).len(), 10);
    }
}
