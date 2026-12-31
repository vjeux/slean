//! spec 040 FR113: packages built from what this machine has. Their sources come from Git repositories on its disks, and
//! Mathlib as the reference built it there. Nothing is fetched, but by [`mirror`], on a machine with a network for one without.

use super::manifest::{Package, sanitize};
use super::prepare::{cow_copy, remove};
use crate::release::git;
use crate::util::par_map;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// Where a run finds everything on this machine (`--sources`, `--mathlib`).
#[derive(Clone, Debug, Default)]
pub struct Local {
    repositories: Vec<PathBuf>,
    /// The workspaces that the reference built, Mathlib and its packages: each by its package's name, with its commit.
    built: BTreeMap<String, (PathBuf, String)>,
}

impl Local {
    /// The Git repositories that `sources` are or hold, and what the Mathlib workspace `mathlib` holds built. `None`
    /// where nothing was given.
    pub fn of(sources: &[PathBuf], mathlib: Option<&Path>) -> Result<Option<Local>, String> {
        if sources.is_empty() && mathlib.is_none() {
            return Ok(None);
        }
        let mut local = Local::default();
        for dir in sources {
            // (as a mirror has them: by host, owner and repository)
            repositories_in(dir, 4, &mut local.repositories);
        }
        if let Some(ws) = mathlib {
            let ws = std::path::absolute(ws).map_err(|e| format!("{}: {e}", ws.display()))?;
            let packages = ws.join(".lake/packages");
            let entries = std::fs::read_dir(&packages);
            for e in entries.map_err(|e| format!("{}: {e}", packages.display()))? {
                let e = e.map_err(|e| format!("{}: {e}", packages.display()))?;
                let name = e.file_name().to_string_lossy().into_owned();
                let commit = git(&e.path(), &["rev-parse", "HEAD"])?;
                local.built.insert(name, (e.path(), commit));
            }
            let commit = git(&ws, &["rev-parse", "HEAD"])?;
            local.built.insert("mathlib".into(), (ws, commit));
        }
        Ok(Some(local))
    }

    /// Mathlib as the reference built it, and its commit.
    pub fn mathlib(&self) -> Option<&(PathBuf, String)> {
        self.built.get("mathlib")
    }

    /// Checks the commit `rev` of the repository at `url` out at `dest`.
    pub fn checkout(&self, url: &str, rev: &str, dest: &Path) -> Result<(), String> {
        let commit = format!("{rev}^{{commit}}");
        let has = |r: &&PathBuf| git(r, &["cat-file", "-e", &commit]).is_ok();
        let from = self.repositories.iter().find(has);
        let from = from.ok_or_else(|| format!("no repository of --sources has {url} {rev}"))?;
        std::fs::create_dir_all(dest).map_err(|e| format!("{}: {e}", dest.display()))?;
        git(dest, &["init", "--quiet"])?;
        // Its objects stay where they are. (A repository without its whole history gives none away.)
        let there = |what: &str| -> Result<PathBuf, String> {
            Ok(from.join(git(from, &["rev-parse", "--git-path", what])?))
        };
        let own = dest.join(".git");
        let at = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
        let alternates = own.join("objects/info/alternates");
        let objects = format!("{}\n", there("objects")?.display());
        std::fs::write(&alternates, objects).map_err(|e| at(&alternates, e))?;
        let shallow = there("shallow")?;
        if shallow.is_file() {
            std::fs::copy(&shallow, own.join("shallow")).map_err(|e| at(&shallow, e))?;
        }
        git(dest, &["remote", "add", "origin", url])?;
        // (a file that Git LFS keeps elsewhere stays what the repository has of it)
        const NO_LFS: [&str; 6] = [
            "-c",
            "filter.lfs.smudge=",
            "-c",
            "filter.lfs.process=",
            "-c",
            "filter.lfs.required=false",
        ];
        let checkout = ["checkout", "--quiet", "--detach", rev];
        git(dest, &[&NO_LFS[..], &checkout].concat()).map(drop)
    }

    /// Puts each package that `ws`'s manifest names where Lake looks for it, so that it has nothing to fetch: as the
    /// reference built it, if that's at the manifest's commit, else its sources.
    pub fn lay_packages(&self, ws: &Path) -> Result<(), String> {
        let manifest = ws.join("lake-manifest.json");
        let Ok(text) = std::fs::read_to_string(&manifest) else {
            return Ok(());
        };
        let bad = |e: &dyn std::fmt::Display| format!("{}: {e}", manifest.display());
        let v: serde_json::Value = serde_json::from_str(&text).map_err(|e| bad(&e))?;
        let dir = ws.join(v["packagesDir"].as_str().unwrap_or(".lake/packages"));
        for p in v["packages"].as_array().into_iter().flatten() {
            let field = |k: &str| p[k].as_str();
            let (Some(name), Some(url), Some(rev)) = (field("name"), field("url"), field("rev"))
            else {
                continue;
            };
            let name = name.trim_matches(['«', '»']);
            let dest = dir.join(name);
            match self.built.get(name).filter(|(_, commit)| commit == rev) {
                Some((built, _)) => {
                    cow_copy(built, &dest)?;
                    remove(&dest.join(".lake/packages"))?;
                    git(&dest, &["remote", "set-url", "origin", url])?;
                }
                None => self.checkout(url, rev, &dest)?,
            }
        }
        Ok(())
    }
}

/// What the work directory keeps for a tier in `dir`: the repositories that its packages come from, and Mathlib at `commit` as the reference
/// built it. For a run that names neither, so that the full check's line is one, with a network and without.
pub fn kept(dir: &Path, commit: &str) -> (Vec<PathBuf>, Option<PathBuf>) {
    let there = |name: &str| Some(dir.join(name)).filter(|p| p.is_dir());
    let mathlib = there(&format!("mathlib-{}", &commit[..12]));
    (there("repositories").into_iter().collect(), mathlib)
}

/// The commits wanted of each repository, by its URL.
type Wanted = BTreeMap<String, Vec<String>>;

fn wanted(commits: impl IntoIterator<Item = (String, String)>) -> Wanted {
    let mut by_url = Wanted::new();
    for (url, rev) in commits {
        let revs = by_url.entry(url).or_default();
        if !revs.contains(&rev) {
            revs.push(rev);
        }
    }
    by_url
}

/// Where [`mirror`] puts the repository at `url` in `dir`.
fn mirrored(dir: &Path, url: &str) -> PathBuf {
    let place = url.split_once("://").map_or(url, |(_, place)| place);
    dir.join(sanitize(place.trim_start_matches('/')))
}

/// Fetches those of `wanted` into `dir` that aren't there, each commit without its history.
fn fetch_into(dir: &Path, wanted: &Wanted, jobs: usize) -> Result<(), String> {
    let of_one = |(url, revs): &(&String, &Vec<String>)| -> Result<(), String> {
        let at = mirrored(dir, url);
        std::fs::create_dir_all(&at).map_err(|e| format!("{}: {e}", at.display()))?;
        git(&at, &["init", "--quiet", "--bare"])?;
        let lacks =
            |rev: &&String| git(&at, &["cat-file", "-e", &format!("{rev}^{{commit}}")]).is_err();
        let lacking: Vec<&str> = revs.iter().filter(lacks).map(String::as_str).collect();
        if lacking.is_empty() {
            return Ok(());
        }
        let fetch = ["fetch", "--quiet", "--depth", "1", url];
        git(&at, &[&fetch[..], &lacking].concat()).map(drop)
    };
    let all: Vec<(&String, &Vec<String>)> = wanted.iter().collect();
    par_map(&all, jobs, of_one).into_iter().collect()
}

/// Fetches into `dir` what `packages` need, for a machine that has no network ([`kept`]): each one's own commit, and those of the packages that its `lake-manifest.json` names. Without
/// Mathlib, which such a machine has as the reference built it. Returns how many commits these are.
pub fn mirror(packages: &[Package], dir: &Path, jobs: usize) -> Result<usize, String> {
    let own = wanted(packages.iter().map(|p| (p.url.clone(), p.rev.clone())));
    fetch_into(dir, &own, jobs)?;
    let mut named = Vec::new();
    for p in packages {
        let at = mirrored(dir, &p.url);
        let manifest = Path::new(p.subdir.as_deref().unwrap_or("")).join("lake-manifest.json");
        let manifest = manifest.to_string_lossy();
        if git(&at, &["ls-tree", "--name-only", &p.rev, "--", &manifest])?.is_empty() {
            continue;
        }
        let text = git(&at, &["show", &format!("{}:{manifest}", p.rev)])?;
        let v: serde_json::Value =
            serde_json::from_str(&text).map_err(|e| format!("{}: {manifest}: {e}", p.name))?;
        for q in v["packages"].as_array().into_iter().flatten() {
            let field = |k: &str| q[k].as_str().map(str::to_string);
            if let (Some(url), Some(rev)) = (field("url"), field("rev"))
                && q["name"] != "mathlib"
            {
                named.push((url, rev));
            }
        }
    }
    let named = wanted(named);
    fetch_into(dir, &named, jobs)?;
    let both = own.into_iter().chain(named);
    let all =
        wanted(both.flat_map(|(url, revs)| revs.into_iter().map(move |rev| (url.clone(), rev))));
    Ok(all.values().map(Vec::len).sum())
}

/// Adds the Git repository at `dir`, or those up to `depth` directories below it, to `out`.
fn repositories_in(dir: &Path, depth: usize, out: &mut Vec<PathBuf>) {
    if dir.join(".git").exists() || (dir.join("HEAD").is_file() && dir.join("objects").is_dir()) {
        out.extend(std::path::absolute(dir));
        return;
    }
    let below = std::fs::read_dir(dir).into_iter().flatten().flatten();
    let mut below: Vec<PathBuf> = below.map(|e| e.path()).filter(|p| p.is_dir()).collect();
    below.sort();
    for d in below.iter().filter(|_| depth > 0) {
        repositories_in(d, depth - 1, out);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR113: a work directory has what it keeps for a tier under the tier's name, a Mathlib for each version by its commit; one that
    /// keeps nothing gives nothing, and what it lacks isn't made up.
    #[test]
    fn a_work_directory_keeps_what_a_tier_needs() {
        let d = std::env::temp_dir().join(format!("slean-corpus-kept-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (one, other) = ("0123456789ab".repeat(4), "ba9876543210".repeat(4));
        assert_eq!(kept(&d, &one), (vec![], None));
        let (repositories, mathlib) = (d.join("repositories"), d.join("mathlib-0123456789ab"));
        std::fs::create_dir_all(&repositories).unwrap();
        assert_eq!(kept(&d, &one), (vec![repositories.clone()], None));
        std::fs::create_dir_all(&mathlib).unwrap();
        assert_eq!(kept(&d, &one), (vec![repositories.clone()], Some(mathlib)));
        assert_eq!(kept(&d, &other), (vec![repositories], None));
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 040 FR113: what a machine with a network fetches for one without: each package's commit and those that its manifest names, but
    /// Mathlib's. What's there already is asked of nobody, and a run finds its sources there.
    #[test]
    fn a_mirror_has_what_packages_need() {
        let d = std::env::temp_dir().join(format!("slean-corpus-mirror-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        // A repository with these files, by its URL, and its commit.
        let made = |name: &str, files: &[(&str, &str)]| -> (String, String) {
            let at = d.join("elsewhere").join(name);
            for (file, text) in files {
                let file = at.join(file);
                std::fs::create_dir_all(file.parent().unwrap()).unwrap();
                std::fs::write(file, text).unwrap();
            }
            let who = ["-c", "user.name=t", "-c", "user.email=t@example.com"];
            git(&at, &["init", "--quiet"]).unwrap();
            git(&at, &["add", "."]).unwrap();
            git(
                &at,
                &[&who[..], &["commit", "--quiet", "-m", "one"]].concat(),
            )
            .unwrap();
            let commit = git(&at, &["rev-parse", "HEAD"]).unwrap();
            (at.to_string_lossy().into_owned(), commit)
        };
        let (cli, of_cli) = made("cli", &[("Cli.lean", "")]);
        let manifest = serde_json::json!({"packages": [
            {"type": "git", "name": "Cli", "url": cli, "rev": of_cli},
            {"type": "git", "name": "mathlib", "url": "nowhere", "rev": "1".repeat(40)},
            {"type": "path", "name": "beside", "dir": "../b"},
        ]});
        let files = [
            ("Mine.lean", ""),
            ("in/lake-manifest.json", &manifest.to_string()),
        ];
        let (mine, of_mine) = made("mine", &files);
        let package = |subdir: Option<&str>, rev: &str| Package {
            name: "owner/mine".into(),
            url: mine.clone(),
            rev: rev.into(),
            subdir: subdir.map(str::to_string),
            ..Default::default()
        };
        let (own, below) = (package(None, &of_mine), package(Some("in"), &of_mine));
        let mirrors = d.join("mirrors");
        assert_eq!(mirror(std::slice::from_ref(&own), &mirrors, 2), Ok(1));
        assert_eq!(mirror(&[own, below.clone()], &mirrors, 2), Ok(2));
        assert!(mirror(&[package(None, &"2".repeat(40))], &mirrors, 2).is_err());
        std::fs::remove_dir_all(d.join("elsewhere")).unwrap();
        assert_eq!(mirror(&[below], &mirrors, 2), Ok(2));
        let local = Local::of(&[mirrors], None).unwrap().unwrap();
        for (url, commit, file) in [(&mine, &of_mine, "Mine.lean"), (&cli, &of_cli, "Cli.lean")] {
            let at = d.join("checkouts").join(file);
            local.checkout(url, commit, &at).unwrap();
            assert!(at.join(file).is_file(), "{file}");
        }
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 040 FR113: a commit comes from whichever repository on this machine has it; the packages of a manifest lie
    /// where Lake looks for them, the ones that the reference built with their outputs; and a commit that's nowhere here
    /// is an error, not a download. A file that Git LFS keeps elsewhere is left as the repository has it.
    #[test]
    fn packages_come_from_this_machine() {
        let d = std::env::temp_dir().join(format!("slean-corpus-local-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        // A repository with one file, and its commit.
        let repository = |at: &Path, file: &str| -> String {
            std::fs::create_dir_all(at).unwrap();
            git(at, &["init", "--quiet"]).unwrap();
            std::fs::write(at.join(file), file).unwrap();
            std::fs::write(at.join(".gitattributes"), "*.png filter=lfs\n").unwrap();
            let who = ["-c", "user.name=t", "-c", "user.email=t@example.com"];
            let as_it_is = ["-c", "filter.lfs.clean=", "-c", "filter.lfs.process="];
            let not_required = ["-c", "filter.lfs.required=false"];
            std::fs::write(at.join("a.png"), "oid sha256:0").unwrap();
            let options = [&who[..], &as_it_is, &not_required].concat();
            git(at, &[&options[..], &["add", "."]].concat()).unwrap();
            git(
                at,
                &[&options[..], &["commit", "--quiet", "-m", "one"]].concat(),
            )
            .unwrap();
            git(at, &["remote", "add", "origin", "elsewhere"]).unwrap();
            git(at, &["rev-parse", "HEAD"]).unwrap()
        };
        let (mirrors, mathlib) = (d.join("mirrors"), d.join("mathlib4"));
        let mine = repository(&mirrors.join("host/owner/mine"), "Mine.lean");
        let old = repository(&mirrors.join("host/owner/batteries"), "Old.lean");
        let whole = repository(&mathlib, "Mathlib.lean");
        let batteries = repository(&mathlib.join(".lake/packages/batteries"), "B.lean");
        for ws in [&mathlib, &mathlib.join(".lake/packages/batteries")] {
            std::fs::create_dir_all(ws.join(".lake/build")).unwrap();
            std::fs::write(ws.join(".lake/build/built"), "").unwrap();
        }
        let local = Local::of(std::slice::from_ref(&mirrors), Some(&mathlib));
        let local = local.unwrap().unwrap();
        assert_eq!(local.mathlib(), Some(&(mathlib.clone(), whole.clone())));
        let lay = |packages: &[(&str, &str)]| {
            let ws = d.join("ws");
            let _ = std::fs::remove_dir_all(&ws);
            std::fs::create_dir_all(&ws).unwrap();
            let entry = |(name, rev): &(&str, &str)| {
                let url = format!("https://h/{name}");
                serde_json::json!({"type": "git", "name": name, "url": url, "rev": rev})
            };
            let mut entries: Vec<serde_json::Value> = packages.iter().map(entry).collect();
            entries.push(serde_json::json!({"type": "path", "name": "beside", "dir": "../b"}));
            let manifest = serde_json::json!({"version": "1.1.0", "packages": entries});
            std::fs::write(ws.join("lake-manifest.json"), manifest.to_string()).unwrap();
            local.lay_packages(&ws).map(|()| ws.join(".lake/packages"))
        };
        let of = [
            ("mathlib", &*whole),
            ("batteries", &batteries),
            ("«mine»", &mine),
        ];
        let packages = lay(&of).unwrap();
        for (name, commit, file, built) in [
            ("mathlib", &whole, "Mathlib.lean", true),
            ("batteries", &batteries, "B.lean", true),
            ("mine", &mine, "Mine.lean", false),
        ] {
            let at = packages.join(name);
            assert_eq!(&git(&at, &["rev-parse", "HEAD"]).unwrap(), commit);
            let url = git(&at, &["remote", "get-url", "origin"]).unwrap();
            assert!(url.starts_with("https://h/"), "{url}");
            assert!(at.join(file).is_file());
            let image = std::fs::read_to_string(at.join("a.png"));
            assert_eq!(image.unwrap(), "oid sha256:0");
            assert_eq!(at.join(".lake/build/built").exists(), built, "{name}");
        }
        assert!(!packages.join("mathlib/.lake/packages").exists());
        // Another commit of a package that is built here is taken from its sources.
        let packages = lay(&[("batteries", &old)]).unwrap();
        assert!(packages.join("batteries/Old.lean").is_file());
        let nowhere = lay(&[("mine", &"1".repeat(40))]).unwrap_err();
        assert!(
            nowhere.contains("no repository of --sources has"),
            "{nowhere}"
        );
        assert!(Local::of(&[], None).unwrap().is_none());
        let _ = std::fs::remove_dir_all(&d);
    }
}
