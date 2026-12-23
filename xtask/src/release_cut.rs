//! `cargo xtask release cut` and `cargo xtask release ship` (spec 035 FR25, FR26): one command
//! starts the release workflow of every Lean version slean releases, at its branch's head, and
//! watches the runs; another takes the runs' verified archives and publishes each version's
//! release through `release publish`. Both drive GitHub through `gh`, as `release publish` does.

use crate::release::{DEFAULT_REPO, LEAN_VERSION, Platform, Tag, gh};
use crate::release_gate::verdict_name;
use crate::util::Args;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  release cut --version X.Y.Z [--leans LEAN,LEAN,...] [--platforms linux,windows,...]
              [--local-platforms linux] [--pgo-profile-url URL | --pgo-profiles-from X.Y.Z]
              [--repo OWNER/NAME] [--no-watch] [--dry-run]
      spec 035 FR25: starts the release workflow (release.yml) of each Lean version (--leans,
      default: those of the latest release) at the head of its branch (main for its own Lean,
      else lean-<version>), with the tag v<lean>-slean.X.Y.Z, that commit's full hash and
      --platforms (default: all five), after checking that no such tag exists, that X.Y.Z is newer
      than each Lean version's latest release, that each branch builds its Lean version (its
      xtask's LEAN_VERSION), that each commit holds main's soundness fixes (FR35: fetches
      origin's main and the branches first), and that `release X.Y.Z` is the last line of its
      engines/slean-base/rebuilds.txt (spec 017 FR73). It starts nothing else on GitHub
      (FR37: the release workflows are the only ones that run there). Then
      watches every run's jobs until all have ended and fails if one did not succeed
      (--no-watch: returns once the runs started). --local-platforms leaves those platforms to
      this machine (Linux x86_64's PGO build takes minutes on a large box, over an hour on
      GitHub's): it prints each version's `release build` and `release verify` steps, whose
      archives `release ship --local` attaches. --pgo-profile-url URL gives each run's PGO builds
      that merged profile (the workflow's `pgo_profile_url`: `release build --pgo-profile-url`),
      so they skip their instrumented build and training (FR29); --pgo-profiles-from X.Y.Z gives
      each Lean version's run the profiles its X.Y.Z release made (`release ship` keeps them in the
      CDN repository's pgo-profiles release). --dry-run prints the dispatches instead.
  release ship --version X.Y.Z --notes FILE [--leans LEAN,...] [--platforms linux,windows,...]
               [--repo OWNER/NAME] [--work DIR] [--local DIR] [--gates DIR] [--hold] [--dry-run]
      spec 035 FR26, FR31: for each Lean version (--leans as for cut), takes the archives and
      bootstrappers of the newest successful release workflow run of its branch that has one for
      each of --platforms (default: the first four; the Intel Mac's is taken when present), each
      archive's from --local DIR (or DIR/TAG) instead when it is there (a local `release build`),
      and publishes the version's release: `release publish` --draft at the archives' commit with
      FILE's release notes (Markdown: what changed since the previous release, from `git log
      --oneline <previous tag>..<commit>`; required), --attach of each, --finalize. The run's
      archives are downloaded into --work DIR (default target/slean-ship/X.Y.Z) one platform at a
      time, each deleted once it is attached. --gates DIR has the verdicts of release gates that
      ran here (`release gate --merge`), for want of a gate workflow's run (FR34). --hold leaves the
      draft with every archive attached and prints the command that publishes it. --dry-run
      downloads, then passes --dry-run to every `release publish`.
";

/// The release workflow's file (`.github/workflows/release.yml`, spec 035 FR1, DEC-7).
const WORKFLOW: &str = "release.yml";

/// The platforms a cut builds by default: every platform slean releases.
fn all_platforms() -> Vec<Platform> {
    vec![
        Platform::Linux,
        Platform::LinuxAarch64,
        Platform::DarwinAarch64,
        Platform::Windows,
        Platform::Darwin,
    ]
}

/// The platforms a ship requires by default: the release workflow's first wave (the Intel Mac's
/// archive is attached when its run has it).
fn wave_one() -> Vec<Platform> {
    vec![
        Platform::Linux,
        Platform::LinuxAarch64,
        Platform::DarwinAarch64,
        Platform::Windows,
    ]
}

/// The branch a Lean version's releases are cut from (spec 035 FR2, spec 036 FR6).
pub fn branch_of(lean: &str) -> String {
    if lean == LEAN_VERSION {
        "main".to_string()
    } else {
        format!("lean-{}", lean.split("-rc").next().unwrap_or(lean))
    }
}

/// `X.Y.Z` as slean's version.
pub fn parse_version(v: &str) -> Result<[u32; 3], String> {
    Tag::parse(&format!("v{LEAN_VERSION}-slean.{v}"))
        .map(|t| t.version)
        .map_err(|_| format!("{v}: a version is <major>.<minor>.<patch>, e.g. 1.7.0"))
}

/// The newest slean version the tags name and its Lean versions, main's first.
pub fn latest_release(tags: &[String]) -> Option<([u32; 3], Vec<String>)> {
    let parsed: Vec<Tag> = tags.iter().filter_map(|t| Tag::parse(t).ok()).collect();
    let newest = parsed.iter().map(|t| t.version).max()?;
    let mut leans: Vec<String> = parsed
        .iter()
        .filter(|t| t.version == newest)
        .map(|t| t.lean.clone())
        .collect();
    leans.sort_by_key(|l| (l != LEAN_VERSION, l.clone()));
    leans.dedup();
    Some((newest, leans))
}

/// What a cut reads of GitHub: the repository's tags, its branches' heads and the Lean version
/// each branch it may cut builds.
#[derive(Default)]
pub struct CutState {
    pub tags: Vec<String>,
    pub heads: BTreeMap<String, String>,
    pub leans: BTreeMap<String, String>,
}

/// One release workflow run to start: the Lean version, its branch, the commit and the tag.
#[derive(Clone, Debug, PartialEq)]
pub struct Dispatch {
    pub lean: String,
    pub branch: String,
    pub commit: String,
    pub tag: String,
}

fn is_full_hash(s: &str) -> bool {
    s.len() == 40 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

/// spec 035 FR25: the runs a cut of `version` for `leans` starts, or why it may not: no tag of it
/// may exist and it must be newer than each Lean version's latest release (FR2), and each Lean
/// version's branch must exist and build that Lean version.
pub fn plan_cut(
    state: &CutState,
    version: [u32; 3],
    leans: &[String],
) -> Result<Vec<Dispatch>, String> {
    if leans.is_empty() {
        return Err("release cut: no Lean version to release (--leans)".into());
    }
    let tags: Vec<Tag> = state
        .tags
        .iter()
        .filter_map(|t| Tag::parse(t).ok())
        .collect();
    let mut out = Vec::new();
    for lean in leans {
        let tag = Tag {
            lean: lean.clone(),
            version,
        }
        .name();
        if state.tags.contains(&tag) {
            return Err(format!(
                "release cut: the tag {tag} exists and is immutable (spec 035 FR2)"
            ));
        }
        // Each Lean version's releases only move forward; a cut may complete a version another cut
        // released for other Lean versions.
        if let Some(latest) = tags
            .iter()
            .filter(|t| t.lean == *lean)
            .map(|t| t.version)
            .max()
            && version <= latest
        {
            let [a, b, c] = latest;
            return Err(format!(
                "release cut: {}.{}.{} is not newer than Lean v{lean}'s latest release, {a}.{b}.{c} (spec 035 FR2)",
                version[0], version[1], version[2]
            ));
        }
        let branch = branch_of(lean);
        let commit = state
            .heads
            .get(&branch)
            .ok_or_else(|| format!("release cut: no branch {branch} for Lean v{lean}"))?;
        if !is_full_hash(commit) {
            return Err(format!(
                "release cut: {branch}'s head {commit} is not a full hash"
            ));
        }
        match state.leans.get(&branch) {
            Some(built) if built == lean => {}
            Some(built) => {
                return Err(format!(
                    "release cut: {branch} at {commit} builds Lean v{built}, not v{lean}"
                ));
            }
            None => {
                return Err(format!(
                    "release cut: {branch} at {commit}: its Lean version is not known"
                ));
            }
        }
        out.push(Dispatch {
            lean: lean.clone(),
            branch,
            commit: commit.clone(),
            tag,
        });
    }
    Ok(out)
}

/// The JSON list the workflow's `platforms` input takes.
fn platforms_json(platforms: &[Platform]) -> String {
    let names: Vec<String> = platforms
        .iter()
        .map(|p| format!("\"{}\"", p.informal()))
        .collect();
    format!("[{}]", names.join(", "))
}

/// The `gh` call that starts a dispatch's run.
pub fn dispatch_argv(
    d: &Dispatch,
    repo: &str,
    platforms: &[Platform],
    pgo_profile_url: Option<&str>,
) -> Vec<String> {
    let mut argv: Vec<String> = [
        "workflow",
        "run",
        WORKFLOW,
        "--repo",
        repo,
        "--ref",
        &d.branch,
        "-f",
        &format!("tag={}", d.tag),
        "-f",
        &format!("lean_version={}", d.lean),
        "-f",
        &format!("commit={}", d.commit),
        "-f",
        &format!("platforms={}", platforms_json(platforms)),
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    // spec 035 FR29: the runs' PGO builds take that profile.
    if let Some(url) = pgo_profile_url {
        argv.push("-f".into());
        argv.push(format!("pgo_profile_url={url}"));
    }
    argv
}

/// The Lean version an xtask's source builds: `LEAN_VERSION` in xtask/src/release.rs, a literal,
/// or slean-base's `lean_release::VERSION` (a Lean version branch's layout since multi-version,
/// Dec 18), read from `lean_release_rs` (engines/slean-base/src/lean_release.rs at the same
/// commit, fetched only then).
pub fn declared_lean(
    release_rs: &str,
    lean_release_rs: impl FnOnce() -> Option<String>,
) -> Option<String> {
    let quoted = |l: &str| Some(l.split_once('"')?.1.split_once('"')?.0.to_string());
    let line = release_rs.lines().find(|l| {
        l.trim_start()
            .starts_with("pub const LEAN_VERSION: &str = ")
    })?;
    if line.contains('"') {
        return quoted(line);
    }
    if !line.contains("lean_release::VERSION") {
        return None;
    }
    let src = lean_release_rs()?;
    let line = src
        .lines()
        .find(|l| l.trim_start().starts_with("pub const VERSION: &str = \""))?;
    quoted(line)
}

fn gh_lines(args: &[&str]) -> Result<Vec<String>, String> {
    Ok(gh(args)?.lines().map(str::to_string).collect())
}

fn read_tags(repo: &str) -> Result<Vec<String>, String> {
    Ok(gh_lines(&[
        "api",
        "--paginate",
        &format!("repos/{repo}/git/matching-refs/tags/v"),
        "--jq",
        ".[].ref",
    ])?
    .into_iter()
    .filter_map(|r| r.strip_prefix("refs/tags/").map(str::to_string))
    .collect())
}

fn read_cut_state(repo: &str, branches: &[String]) -> Result<CutState, String> {
    let mut state = CutState {
        tags: read_tags(repo)?,
        ..CutState::default()
    };
    for line in gh_lines(&[
        "api",
        "--paginate",
        &format!("repos/{repo}/git/matching-refs/heads/"),
        "--jq",
        ".[] | \"\\(.ref) \\(.object.sha)\"",
    ])? {
        if let Some((r, sha)) = line.split_once(' ')
            && let Some(b) = r.strip_prefix("refs/heads/")
        {
            state.heads.insert(b.to_string(), sha.to_string());
        }
    }
    for b in branches {
        let Some(sha) = state.heads.get(b).cloned() else {
            continue;
        };
        let src = gh(&[
            "api",
            &format!("repos/{repo}/contents/xtask/src/release.rs?ref={sha}"),
            "-H",
            "Accept: application/vnd.github.raw",
        ])?;
        let lean_release = || {
            gh(&[
                "api",
                &format!("repos/{repo}/contents/engines/slean-base/src/lean_release.rs?ref={sha}"),
                "-H",
                "Accept: application/vnd.github.raw",
            ])
            .ok()
        };
        if let Some(l) = declared_lean(&src, lean_release) {
            state.leans.insert(b.clone(), l);
        }
    }
    Ok(state)
}

fn platforms_arg(args: &Args, default: Vec<Platform>) -> Result<Vec<Platform>, String> {
    match args.value("platforms") {
        None => Ok(default),
        Some(list) => list
            .split(',')
            .map(|s| {
                Platform::parse(s.trim())
                    .ok_or_else(|| format!("--platforms: unknown platform {s}"))
            })
            .collect(),
    }
}

fn leans_arg(args: &Args, tags: &[String]) -> Result<Vec<String>, String> {
    match args.value("leans") {
        Some(list) => Ok(list.split(',').map(|s| s.trim().to_string()).collect()),
        None => latest_release(tags)
            .map(|(_, leans)| leans)
            .ok_or_else(|| "no release yet: give --leans".to_string()),
    }
}

/// A release workflow run of a branch: its id, head commit, creation time, status, conclusion
/// and page.
#[derive(Clone, Debug)]
pub struct Run {
    pub id: u64,
    pub branch: String,
    pub created: String,
    pub url: String,
}

fn list_runs(repo: &str, extra: &[&str]) -> Result<Vec<Run>, String> {
    let mut args = vec![
        "run",
        "list",
        "--repo",
        repo,
        "--workflow",
        WORKFLOW,
        "--limit",
        "50",
        "--json",
        "databaseId,headBranch,headSha,createdAt,status,conclusion,url",
    ];
    args.extend_from_slice(extra);
    let v: serde_json::Value =
        serde_json::from_str(&gh(&args)?).map_err(|e| format!("gh run list: {e}"))?;
    Ok(v.as_array()
        .into_iter()
        .flatten()
        .map(|r| Run {
            id: r["databaseId"].as_u64().unwrap_or_default(),
            branch: r["headBranch"].as_str().unwrap_or_default().into(),
            created: r["createdAt"].as_str().unwrap_or_default().into(),
            url: r["url"].as_str().unwrap_or_default().into(),
        })
        .collect())
}

/// spec 035 FR25: the run each dispatch started: its branch's first run created at or after
/// `since` (GitHub's RFC 3339 times sort as text) that no other dispatch took.
pub fn match_runs(dispatches: &[Dispatch], runs: &[Run], since: &str) -> Vec<Option<Run>> {
    let mut taken = std::collections::HashSet::new();
    dispatches
        .iter()
        .map(|d| {
            let mut mine: Vec<&Run> = runs
                .iter()
                .filter(|r| r.branch == d.branch && r.created.as_str() >= since)
                .filter(|r| !taken.contains(&r.id))
                .collect();
            mine.sort_by(|a, b| a.created.cmp(&b.created));
            let r = mine.first().map(|r| (*r).clone());
            if let Some(r) = &r {
                taken.insert(r.id);
            }
            r
        })
        .collect()
}

/// GitHub's time now, RFC 3339 in UTC to the second (`gh run list`'s `createdAt` form).
fn utc_now() -> String {
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());
    let (days, rem) = (secs / 86_400, secs % 86_400);
    // Civil date from days since 1970-01-01 (Howard Hinnant's algorithm).
    let z = days as i64 + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + i64::from(m <= 2);
    format!(
        "{y:04}-{m:02}-{d:02}T{:02}:{:02}:{:02}Z",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

/// A run's jobs: name, status and conclusion.
fn jobs(repo: &str, run: u64) -> Result<Vec<(String, String, String)>, String> {
    let v: serde_json::Value = serde_json::from_str(&gh(&[
        "run",
        "view",
        &run.to_string(),
        "--repo",
        repo,
        "--json",
        "jobs",
    ])?)
    .map_err(|e| format!("gh run view {run}: {e}"))?;
    Ok(v["jobs"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|j| {
            (
                j["name"].as_str().unwrap_or_default().to_string(),
                j["status"].as_str().unwrap_or_default().to_string(),
                j["conclusion"].as_str().unwrap_or_default().to_string(),
            )
        })
        .collect())
}

/// spec 035 FR25: every run's jobs, printed as they change, until all have ended; an error naming
/// the jobs that did not succeed.
fn watch(repo: &str, runs: &[(Dispatch, Run)]) -> Result<(), String> {
    let mut last: BTreeMap<(String, String), String> = BTreeMap::new();
    loop {
        let mut all_done = true;
        let mut failed = Vec::new();
        for (d, r) in runs {
            let js = jobs(repo, r.id)?;
            if js.is_empty() {
                all_done = false;
            }
            for (name, status, conclusion) in js {
                let state = if status == "completed" {
                    conclusion.clone()
                } else {
                    all_done = false;
                    status.clone()
                };
                let key = (d.tag.clone(), name.clone());
                if last.get(&key) != Some(&state) {
                    println!("release cut: {} {name}: {state}", d.tag);
                    last.insert(key, state);
                }
                if status == "completed" && conclusion != "success" {
                    failed.push(format!("{} {name} ({conclusion}): {}", d.tag, r.url));
                }
            }
        }
        if all_done {
            if failed.is_empty() {
                println!(
                    "release cut: every job of the {} runs succeeded: `cargo xtask release ship` next",
                    runs.len()
                );
                return Ok(());
            }
            return Err(format!(
                "release cut: {} job(s) did not succeed:\n  {}",
                failed.len(),
                failed.join("\n  ")
            ));
        }
        std::thread::sleep(std::time::Duration::from_secs(60));
    }
}

/// spec 035 FR25: how this machine builds a dispatch's archive for a platform the workflow skips
/// (`release build` and `release verify` in a checkout of the dispatch's commit), which `release
/// ship --local` then attaches.
pub fn local_build_steps(d: &Dispatch, p: Platform, version: [u32; 3]) -> String {
    let tag = Tag {
        lean: d.lean.clone(),
        version,
    };
    let dir = format!("target/slean-release-{}", d.tag);
    format!(
        "release cut: {} for {}: in a checkout of {} at {}:\n  cargo xtask release build --tag {} --profile pgo --out {dir} && cargo xtask release verify {dir}/{}\n  then `cargo xtask release ship --version {}.{}.{} --local <that checkout>/{dir}`",
        p.informal(),
        d.tag,
        d.branch,
        d.commit,
        d.tag,
        tag.archive(p),
        version[0],
        version[1],
        version[2],
    )
}

/// spec 035 DEC-18: a release is a minor version, `X.Y.0`: each train takes the next minor and
/// whatever is green on `main` then; there are no point releases.
pub fn minor_release(version: [u32; 3]) -> Result<[u32; 3], String> {
    if version[2] != 0 {
        return Err(format!(
            "{}.{}.{}: no point releases (spec 035 DEC-18): cut {}.{}.0, the next minor, with what main has",
            version[0],
            version[1],
            version[2],
            version[0],
            version[1] + 1
        ));
    }
    Ok(version)
}

/// `release cut` (spec 035 FR25).
pub fn cut(args: &Args) -> Result<(), String> {
    let version = minor_release(parse_version(
        args.value("version")
            .ok_or("release cut: --version X.Y.Z")?,
    )?)?;
    let repo = args.value("repo").unwrap_or(DEFAULT_REPO);
    // Platforms built on this machine (a fast local Linux PGO build) are not built by the workflow.
    let local: Vec<Platform> = match args.value("local-platforms") {
        None => Vec::new(),
        Some(list) => list
            .split(',')
            .map(|s| {
                Platform::parse(s.trim())
                    .ok_or_else(|| format!("--local-platforms: unknown platform {s}"))
            })
            .collect::<Result<_, _>>()?,
    };
    let platforms: Vec<Platform> = platforms_arg(args, all_platforms())?
        .into_iter()
        .filter(|p| !local.contains(p))
        .collect();
    // spec 035 FR29: a profile for the runs' PGO builds: one URL, or each Lean version's from an
    // earlier release.
    let profiles_from = match (
        args.value("pgo-profile-url"),
        args.value("pgo-profiles-from"),
    ) {
        (Some(_), Some(_)) => {
            return Err("release cut: --pgo-profile-url or --pgo-profiles-from, not both".into());
        }
        (_, Some(v)) => Some(parse_version(v)?),
        _ => None,
    };
    let profile_url = |d: &Dispatch| -> Option<String> {
        match profiles_from {
            Some(version) => Some(shipped_profiles_url(
                slean_pack::cdn::CDN_REPO,
                &Tag {
                    lean: d.lean.clone(),
                    version,
                },
            )),
            None => args.value("pgo-profile-url").map(str::to_string),
        }
    };
    let tags = read_tags(repo)?;
    let leans = leans_arg(args, &tags)?;
    let branches: Vec<String> = leans.iter().map(|l| branch_of(l)).collect();
    let state = read_cut_state(repo, &branches)?;
    let dispatches = plan_cut(&state, version, &leans)?;
    // spec 035 FR35: each version's commit holds main's soundness fixes (or marks one
    // inapplicable) before its builds start.
    let root = crate::util::repo_root();
    let mut fetch = vec!["fetch", "--quiet", "origin", "main"];
    fetch.extend(branches.iter().map(String::as_str));
    crate::release::git(&root, &fetch)?;
    for d in &dispatches {
        crate::release_gate::soundness_covered(&root, "origin/main", &d.tag, &d.commit)?;
        crate::rebuilds::cut(&root, &d.commit, version)?;
    }
    for d in &dispatches {
        for p in &local {
            println!("{}", local_build_steps(d, *p, version));
        }
    }
    for d in &dispatches {
        println!(
            "release cut: {} from {} at {} ({})",
            d.tag,
            d.branch,
            d.commit,
            platforms_json(&platforms)
        );
    }
    if args.has("dry-run") {
        for d in &dispatches {
            println!(
                "gh {}",
                dispatch_argv(d, repo, &platforms, profile_url(d).as_deref()).join(" ")
            );
        }
        return Ok(());
    }
    let since = utc_now();
    for d in &dispatches {
        let argv = dispatch_argv(d, repo, &platforms, profile_url(d).as_deref());
        let argv: Vec<&str> = argv.iter().map(String::as_str).collect();
        gh(&argv)?;
    }
    // The runs appear in GitHub's list a few seconds after their dispatch.
    let mut matched = vec![None; dispatches.len()];
    for _ in 0..30 {
        matched = match_runs(
            &dispatches,
            &list_runs(repo, &["--event", "workflow_dispatch"])?,
            &since,
        );
        if matched.iter().all(Option::is_some) {
            break;
        }
        std::thread::sleep(std::time::Duration::from_secs(10));
    }
    let mut runs = Vec::new();
    for (d, r) in dispatches.iter().zip(matched) {
        let r = r.ok_or_else(|| format!("release cut: {}: its run did not appear", d.tag))?;
        println!("release cut: {} runs as {}", d.tag, r.url);
        runs.push((d.clone(), r));
    }
    if args.has("no-watch") {
        return Ok(());
    }
    watch(repo, &runs)
}

/// The artifact a release workflow run uploads for a tag's platform (release.yml).
pub fn artifact_name(tag: &str, p: Platform) -> String {
    format!("slean-{tag}-{}", p.informal())
}

/// spec 035 FR29: the platforms the release workflow builds with PGO (release.yml's `PROFILE`), whose
/// builds make or take a merged profile.
fn pgo_platforms() -> [Platform; 3] {
    [
        Platform::Linux,
        Platform::LinuxAarch64,
        Platform::DarwinAarch64,
    ]
}

/// spec 035 FR29: the artifact holding the PGO profile a run's build of a tag's platform made
/// (release.yml).
pub fn profile_artifact_name(tag: &str, p: Platform) -> String {
    format!("slean-pgo-profile-{tag}-{}", p.informal())
}

/// spec 035 FR29: the CDN repository's release holding the shipped releases' PGO profiles, each an
/// asset `<tag>-<platform>.profdata`.
pub const PROFILES_RELEASE: &str = "pgo-profiles";

/// spec 035 FR29: the asset of [`PROFILES_RELEASE`] holding a tag's platform's profile.
pub fn profile_asset_name(tag: &str, p: Platform) -> String {
    format!("{tag}-{}.profdata", p.informal())
}

/// spec 035 FR29: the profile URL (`{platform}` for each build's) a cut passes to a Lean version's run
/// to reuse the profiles its release `from` shipped.
pub fn shipped_profiles_url(cdn: &str, from: &Tag) -> String {
    format!(
        "https://github.com/{cdn}/releases/download/{PROFILES_RELEASE}/{}-{{platform}}.profdata",
        from.name()
    )
}

/// spec 035 FR26: the newest run (`runs` newest first, with their artifacts' names) that has an
/// artifact of `tag` for each of `required`.
pub fn pick_run<'a>(
    runs: &'a [(Run, Vec<String>)],
    tag: &str,
    required: &[Platform],
) -> Option<&'a (Run, Vec<String>)> {
    runs.iter().find(|(_, names)| {
        required
            .iter()
            .all(|p| names.contains(&artifact_name(tag, *p)))
    })
}

fn artifacts(repo: &str, run: u64) -> Result<Vec<String>, String> {
    gh_lines(&[
        "api",
        "--paginate",
        &format!("repos/{repo}/actions/runs/{run}/artifacts"),
        "--jq",
        ".artifacts[] | select(.expired | not) | .name",
    ])
}

/// The files a ship attaches from `dir` for `tag`: each platform's archive (with its
/// `.verified.json`, which `release publish --attach` requires) and bootstrapper.
fn attachments(dir: &Path, tag: &Tag) -> Result<Vec<PathBuf>, String> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).map_err(|e| format!("{}: {e}", d.display()))? {
            let p = e.map_err(|e| e.to_string())?.path();
            if p.is_dir() {
                stack.push(p);
                continue;
            }
            let name = p.file_name().and_then(|n| n.to_str()).unwrap_or_default();
            let archive = crate::release::parse_archive_name(name).is_some_and(|(t, _)| t == *tag);
            let bootstrapper = crate::release::parse_bootstrapper_name(name).is_some();
            if archive || bootstrapper {
                out.push(p);
            }
        }
    }
    out.sort();
    Ok(out)
}

/// Waits until `read` (GitHub's releases) lists `tag`'s draft release, which GitHub lists only a
/// while after it was made: at most `tries` reads, `pause` apart.
fn listed_draft(
    read: impl Fn() -> Result<crate::release::Remote, String>,
    tag: &Tag,
    tries: usize,
    pause: std::time::Duration,
) -> Result<(), String> {
    for i in 0..tries {
        if read()?.release(tag).is_some_and(|r| r.draft) {
            return Ok(());
        }
        if i + 1 < tries {
            std::thread::sleep(pause);
        }
    }
    Err(format!(
        "release ship: {}: GitHub does not list the draft release made for it",
        tag.name()
    ))
}

/// The commit an archive's verification recorded (the release's commit, spec 035 FR5, FR6).
fn archive_commit(archive: &Path) -> Result<String, String> {
    let sidecar = PathBuf::from(format!("{}.verified.json", archive.display()));
    let v: serde_json::Value = std::fs::read_to_string(&sidecar)
        .ok()
        .and_then(|t| serde_json::from_str(&t).ok())
        .ok_or_else(|| format!("{}: not verified", archive.display()))?;
    v["manifest"]["commit"]
        .as_str()
        .map(str::to_string)
        .ok_or_else(|| format!("{}: its verification names no commit", sidecar.display()))
}

/// `release ship` (spec 035 FR26).
pub fn ship(args: &Args) -> Result<(), String> {
    let version = parse_version(
        args.value("version")
            .ok_or("release ship: --version X.Y.Z")?,
    )?;
    let repo = args.value("repo").unwrap_or(DEFAULT_REPO);
    let required = platforms_arg(args, wave_one())?;
    let tags = read_tags(repo)?;
    let leans = leans_arg(args, &tags)?;
    let work = args.value("work").map(PathBuf::from).unwrap_or_else(|| {
        crate::util::repo_root()
            .join("target/slean-ship")
            .join(format!("{}.{}.{}", version[0], version[1], version[2]))
    });
    let local = args.value("local").map(PathBuf::from);
    let gates = PathBuf::from(args.value("gates").unwrap_or_default());
    let dry = args.has("dry-run");
    // spec 035 FR31: every release ships with its release notes.
    let notes = args.value("notes").ok_or(
        "release ship: --notes FILE (what changed since the previous release, from `git log \
         --oneline <previous tag>..<commit>`: spec 035 FR31)",
    )?;
    if std::fs::read_to_string(notes).map_or(true, |t| t.trim().is_empty()) {
        return Err(format!(
            "release ship: --notes {notes}: no release notes in it (spec 035 FR31)"
        ));
    }
    for lean in &leans {
        let tag = Tag {
            lean: lean.clone(),
            version,
        };
        let t = tag.name();
        let branch = branch_of(lean);
        let mut candidates = Vec::new();
        for r in list_runs(repo, &["--branch", &branch, "--status", "success"])? {
            let names = artifacts(repo, r.id)?;
            candidates.push((r, names));
        }
        let present = |names: &[String], p: Platform| names.contains(&artifact_name(&t, p));
        // The platforms a local build gives need not be in the run. Several versions' bootstrappers
        // have one name, so each version may have a directory of its own.
        let local = local.as_ref().map(|d| match d.join(&t) {
            own if own.is_dir() => own,
            _ => d.clone(),
        });
        let local_files = |p: Platform| -> Vec<PathBuf> {
            let names = [tag.archive(p), crate::release::bootstrapper_name(p)];
            let files = names.map(|n| local.as_ref().map(|d| d.join(n)));
            files
                .into_iter()
                .flatten()
                .filter(|f| f.is_file())
                .collect()
        };
        let local_has = |p: Platform| {
            local
                .as_ref()
                .is_some_and(|d| d.join(tag.archive(p)).is_file())
        };
        let from_run: Vec<Platform> = required
            .iter()
            .copied()
            .filter(|p| !local_has(*p))
            .collect();
        let (run, names) = pick_run(&candidates, &t, &from_run)
            .ok_or_else(|| {
                format!(
                    "release ship: {t}: no successful {WORKFLOW} run of {branch} has the archives of {}",
                    platforms_json(&from_run)
                )
            })?
            .clone();
        let dir = work.join(&t);
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let shipped: Vec<Platform> = all_platforms()
            .into_iter()
            .filter(|p| local_has(*p) || present(&names, *p))
            .collect();
        let publish = |extra: &[&str]| -> Result<(), String> {
            let mut argv: Vec<String> =
                vec!["--tag".into(), t.clone(), "--repo".into(), repo.into()];
            argv.extend(extra.iter().map(|s| s.to_string()));
            if dry {
                argv.push("--dry-run".into());
            }
            crate::release::publish_argv(argv)
        };
        // One platform at a time: a version's archives are over a gigabyte, which the machine that
        // uploads them may not have to spare.
        let mut drafted = false;
        for p in &shipped {
            let own = dir.join(p.informal());
            let files = if local_has(*p) {
                let files = local_files(*p);
                if files.len() < 2 {
                    return Err(format!(
                        "release ship: {t}: no {} beside its archive",
                        crate::release::bootstrapper_name(*p)
                    ));
                }
                files
            } else {
                // (what a ship that stopped halfway left there)
                let _ = std::fs::remove_dir_all(&own);
                gh(&[
                    "run",
                    "download",
                    &run.id.to_string(),
                    "--repo",
                    repo,
                    "-n",
                    &artifact_name(&t, *p),
                    "-D",
                    &own.display().to_string(),
                ])?;
                attachments(&own, &tag)?
            };
            let archive = files
                .iter()
                .find(|f| f.file_name().is_some_and(|n| *n == *tag.archive(*p)))
                .ok_or_else(|| format!("release ship: {t}: no {} archive", p.informal()))?;
            // (an archive of another commit than the draft's is refused by --attach)
            if !drafted {
                let commit = archive_commit(archive)?;
                println!(
                    "release ship: {t} from run {} ({}) at {commit}: {}",
                    run.id,
                    run.url,
                    platforms_json(&shipped)
                );
                publish(&["--draft", "--commit", &commit, "--notes", notes])?;
                // GitHub lists a release created a moment ago only after a while (Dec 20: 1.7.0's
                // first `--attach` found no draft): the attachments wait for the draft to be listed.
                if !dry {
                    listed_draft(
                        || crate::release::read_remote(repo, &tag),
                        &tag,
                        30,
                        std::time::Duration::from_secs(2),
                    )?;
                }
                drafted = true;
            }
            for f in &files {
                publish(&["--attach", &f.display().to_string()])?;
            }
            if own.is_dir() {
                std::fs::remove_dir_all(&own).map_err(|e| format!("{}: {e}", own.display()))?;
            }
        }
        // spec 035 FR34: the verdict of a gate that ran here, else a run's of the gate workflow.
        let list: Vec<&str> = shipped.iter().map(|p| p.informal()).collect();
        let (list, gate) = (
            list.join(","),
            gates.join(format!("{}.json", verdict_name(&t))),
        );
        let gate = gate.display().to_string();
        let mut last = vec!["--finalize", "--platforms", &list];
        if args.has("gates") {
            last.extend(["--gate", &gate]);
        }
        if args.has("hold") {
            println!(
                "release ship: {t} is a draft with every archive: `cargo xtask release publish --repo {repo} --tag {t} {}` publishes it",
                last.join(" ")
            );
            continue;
        }
        publish(&last)?;
        // spec 035 FR29: the run's PGO profiles, which the next cut's runs can take
        // (`--pgo-profiles-from`). The release is out already: a failure here is reported, not fatal.
        if !dry && let Err(e) = publish_profiles(repo, &run, &names, &t, &dir) {
            eprintln!("release ship: {t}: its PGO profiles were not published: {e}");
        }
    }
    Ok(())
}

/// spec 035 FR29: the PGO profiles of `tag`'s run (its artifacts `names`), downloaded into `dir`
/// and uploaded to the CDN repository's [`PROFILES_RELEASE`] (made the first time), each as
/// [`profile_asset_name`].
fn publish_profiles(
    repo: &str,
    run: &Run,
    names: &[String],
    tag: &str,
    dir: &Path,
) -> Result<(), String> {
    let cdn = slean_pack::cdn::CDN_REPO;
    let mut files = Vec::new();
    for p in pgo_platforms() {
        let name = profile_artifact_name(tag, p);
        if !names.contains(&name) {
            continue;
        }
        let into = dir.join("pgo").join(p.informal());
        gh(&[
            "run",
            "download",
            &run.id.to_string(),
            "--repo",
            repo,
            "-n",
            &name,
            "-D",
            &into.display().to_string(),
        ])?;
        let asset = dir.join("pgo").join(profile_asset_name(tag, p));
        std::fs::rename(into.join("slean.profdata"), &asset)
            .map_err(|e| format!("{}: {e}", into.display()))?;
        files.push(asset.display().to_string());
    }
    if files.is_empty() {
        return Ok(());
    }
    if gh(&["release", "view", PROFILES_RELEASE, "--repo", cdn]).is_err() {
        gh(&[
            "release",
            "create",
            PROFILES_RELEASE,
            "--repo",
            cdn,
            "--prerelease",
            "--title",
            "PGO profiles of slean's releases",
            "--notes",
            "Each asset is the merged PGO profile a release's build of a platform made (spec 035 FR29): `release cut --pgo-profiles-from X.Y.Z` lets the next release's PGO builds take it.",
        ])?;
    }
    let mut argv = vec![
        "release",
        "upload",
        PROFILES_RELEASE,
        "--repo",
        cdn,
        "--clobber",
    ];
    argv.extend(files.iter().map(String::as_str));
    gh(&argv)?;
    println!(
        "release ship: {tag}: {} PGO profile(s) in {cdn}'s {PROFILES_RELEASE}",
        files.len()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    /// spec 035 FR29: a cut given a merged PGO profile passes it to each run
    /// (`-f pgo_profile_url=URL`, which the workflow hands to `release build --pgo-profile-url`);
    /// without one, the dispatch names none.
    #[test]
    fn a_cut_passes_a_pgo_profile_to_its_runs() {
        let d = Dispatch {
            lean: "4.36.0".into(),
            branch: "main".into(),
            commit: "a".repeat(40),
            tag: "v4.36.0-slean.1.8.0".into(),
        };
        let url = "https://example.org/slean.profdata";
        let with = dispatch_argv(&d, "o/r", &all_platforms(), Some(url));
        assert_eq!(
            with[with.len() - 2..],
            ["-f".to_string(), format!("pgo_profile_url={url}")]
        );
        let without = dispatch_argv(&d, "o/r", &all_platforms(), None);
        assert!(!without.iter().any(|a| a.contains("pgo_profile_url")));
        assert_eq!(without.len() + 2, with.len());
        let yml = include_str!("../../.github/workflows/release.yml");
        assert!(yml.contains("pgo_profile_url:"));
        assert!(yml.contains("--pgo-profile-url"));
    }

    /// spec 035 FR29: the profiles a release's PGO builds made are kept as its run's artifacts
    /// (release.yml's name) and shipped to the CDN repository's pgo-profiles release, one asset per
    /// tag and platform, where a later cut's runs take them (`{platform}` filled in by each build);
    /// the PGO platforms are release.yml's.
    #[test]
    fn a_cut_takes_the_profiles_an_earlier_release_shipped() {
        let from = Tag {
            lean: "4.35.0".into(),
            version: [1, 8, 0],
        };
        assert_eq!(
            shipped_profiles_url("o/cdn", &from),
            "https://github.com/o/cdn/releases/download/pgo-profiles/v4.35.0-slean.1.8.0-{platform}.profdata"
        );
        assert_eq!(
            profile_asset_name(&from.name(), Platform::LinuxAarch64),
            "v4.35.0-slean.1.8.0-linux_aarch64.profdata"
        );
        assert_eq!(
            profile_artifact_name(&from.name(), Platform::Linux),
            "slean-pgo-profile-v4.35.0-slean.1.8.0-linux"
        );
        let yml = include_str!("../../.github/workflows/release.yml");
        assert!(yml.contains("name: slean-pgo-profile-${{ env.TAG }}-${{ matrix.platform }}"));
        assert!(yml.contains(
            "PROFILE: ${{ (matrix.platform == 'darwin' || matrix.platform == 'windows') && 'release' || 'pgo' }}"
        ));
        let pgo: Vec<&str> = pgo_platforms().iter().map(|p| p.informal()).collect();
        assert_eq!(pgo, ["linux", "linux_aarch64", "darwin_aarch64"]);
    }

    /// spec 035 DEC-18: a release is a minor version: `release cut` takes 1.8.0 and refuses a point
    /// release (1.7.1), naming the next minor to cut instead.
    #[test]
    fn a_cut_is_a_minor_version_never_a_point_release() {
        assert_eq!(super::minor_release([1, 8, 0]), Ok([1, 8, 0]));
        let e = super::minor_release([1, 7, 1]).unwrap_err();
        assert!(
            e.contains("no point releases") && e.contains("cut 1.8.0"),
            "{e}"
        );
    }

    use super::*;

    /// spec 035 FR26: `release ship` attaches its archives only once GitHub lists the draft it made
    /// (1.7.0's first `--attach`, a moment after the draft, found none), and fails when GitHub never
    /// lists it.
    #[test]
    fn a_ship_waits_for_github_to_list_its_draft() {
        use crate::release::{Remote, RemoteRelease};
        let tag = Tag {
            lean: "4.36.0".into(),
            version: [1, 7, 0],
        };
        let with = |draft: bool| Remote {
            releases: vec![RemoteRelease {
                tag: tag.name(),
                draft,
                target: String::new(),
                body: String::new(),
                assets: Vec::new(),
            }],
            ..Remote::default()
        };
        let reads = std::cell::Cell::new(0);
        let late = || {
            reads.set(reads.get() + 1);
            Ok(if reads.get() < 3 {
                Remote::default()
            } else {
                with(true)
            })
        };
        assert!(listed_draft(late, &tag, 5, std::time::Duration::ZERO).is_ok());
        assert_eq!(reads.get(), 3);
        let never = || Ok(Remote::default());
        assert!(listed_draft(never, &tag, 3, std::time::Duration::ZERO).is_err());
        let published = || Ok(with(false));
        assert!(listed_draft(published, &tag, 2, std::time::Duration::ZERO).is_err());
    }

    fn sha(c: char) -> String {
        std::iter::repeat_n(c, 40).collect()
    }

    fn state() -> CutState {
        let mut s = CutState::default();
        for lean in ["4.33.1", "4.34.1", "4.35.0", "4.36.0", "4.37.0"] {
            s.tags.push(format!("v{lean}-slean.1.6.0"));
            s.tags.push(format!("v{lean}-slean.1.5.0"));
            let b = branch_of(lean);
            s.heads.insert(b.clone(), sha('a'));
            s.leans.insert(b, lean.to_string());
        }
        s.heads.insert(format!("lean-{LEAN_VERSION}"), sha('b'));
        s
    }

    /// A Lean version that isn't `main`'s, whichever this branch takes for that.
    fn another() -> &'static str {
        match LEAN_VERSION {
            "4.35.0" => "4.34.1",
            _ => "4.35.0",
        }
    }

    /// spec 035 FR25: a cut starts each Lean version's run at its branch's head, main's Lean from
    /// main, with the full commit hash, the version's tag and the platforms.
    #[test]
    fn a_cut_starts_each_lean_versions_run_at_its_branch_head() {
        let s = state();
        let (latest, leans) = latest_release(&s.tags).unwrap();
        assert_eq!(latest, [1, 6, 0]);
        assert_eq!(leans[0], LEAN_VERSION, "main's Lean first");
        assert_eq!(leans.len(), 5);
        let d = plan_cut(&s, [1, 7, 0], &leans).unwrap();
        assert_eq!(d.len(), 5);
        let main = d.iter().find(|d| d.lean == LEAN_VERSION).unwrap();
        assert_eq!(main.branch, "main");
        assert_eq!(main.commit, sha('a'));
        assert_eq!(main.tag, format!("v{LEAN_VERSION}-slean.1.7.0"));
        let lean = another();
        let other = d.iter().find(|d| d.lean == lean).unwrap();
        assert_eq!(other.branch, format!("lean-{lean}"));
        let argv = dispatch_argv(other, "o/r", &all_platforms(), None).join(" ");
        assert_eq!(
            argv,
            format!(
                "workflow run release.yml --repo o/r --ref lean-{lean} -f tag=v{lean}-slean.1.7.0 -f lean_version={lean} -f commit={} -f platforms=[\"linux\", \"linux_aarch64\", \"darwin_aarch64\", \"windows\", \"darwin\"]",
                sha('a')
            )
        );
        assert_eq!(branch_of("4.38.0-rc1"), "lean-4.38.0");
        let steps = local_build_steps(other, Platform::Linux, [1, 7, 0]);
        assert!(steps.contains(&format!(
            "cargo xtask release build --tag v{lean}-slean.1.7.0 --profile pgo"
        )));
        assert!(steps.contains(&format!("slean-{lean}-slean.1.7.0-linux.tar.zst")));
        assert!(steps.contains("--local"));
    }

    /// spec 035 FR25, FR2: a cut refuses an existing tag, a version that is not newer than a Lean
    /// version's latest release, a missing branch, and a branch that builds another Lean version
    /// (named by a literal or by slean-base's `lean_release::VERSION`); it may complete a version
    /// another cut released for other Lean versions.
    #[test]
    fn a_cut_refuses_an_old_version_a_tag_or_a_branch_of_another_lean() {
        let s = state();
        let (lean, of_it) = (another(), format!("lean-{}", another()));
        let leans = vec![LEAN_VERSION.to_string(), lean.to_string()];
        assert!(
            plan_cut(&s, [1, 6, 0], &leans)
                .unwrap_err()
                .contains("exists")
        );
        assert!(
            plan_cut(&s, [1, 5, 9], &leans)
                .unwrap_err()
                .contains("not newer")
        );
        let mut tagged = state();
        tagged.tags.push(format!("v{lean}-slean.1.7.0"));
        assert!(
            plan_cut(&tagged, [1, 7, 0], &leans)
                .unwrap_err()
                .contains("exists")
        );
        // A cut may complete 1.7.0 for a Lean version another cut did not release.
        let rest = plan_cut(&tagged, [1, 7, 0], &[LEAN_VERSION.to_string()]).unwrap();
        assert_eq!(rest.len(), 1);
        let mut missing = state();
        missing.heads.remove(&of_it);
        assert!(
            plan_cut(&missing, [1, 7, 0], &leans)
                .unwrap_err()
                .contains("no branch")
        );
        let mut other = state();
        other.leans.insert(of_it, "4.33.1".into());
        assert!(
            plan_cut(&other, [1, 7, 0], &leans)
                .unwrap_err()
                .contains("builds Lean v4.33.1")
        );
        let mut short = state();
        short.heads.insert("main".into(), "abc123".into());
        assert!(
            plan_cut(&short, [1, 7, 0], &leans)
                .unwrap_err()
                .contains("full hash")
        );
        assert_eq!(
            declared_lean("x\npub const LEAN_VERSION: &str = \"4.35.0\";\n", || None).as_deref(),
            Some("4.35.0")
        );
        // A Lean version branch's release.rs names slean-base's constant (lean-4.37.0's).
        assert_eq!(
            declared_lean(
                "pub const LEAN_VERSION: &str = slean_base::lean_release::VERSION;\n",
                || Some(
                    "/// v\npub const VERSION: &str = \"4.37.0\";\npub const MAJOR: usize = 4;\n"
                        .into()
                )
            )
            .as_deref(),
            Some("4.37.0")
        );
        assert_eq!(
            declared_lean(
                "pub const LEAN_VERSION: &str = slean_base::lean_release::VERSION;\n",
                || None
            ),
            None
        );
    }

    fn run(id: u64, branch: &str, created: &str) -> Run {
        Run {
            id,
            branch: branch.into(),
            created: created.into(),
            url: format!("https://github.com/o/r/actions/runs/{id}"),
        }
    }

    /// spec 035 FR37: GitHub runs the release workflows and nothing else, so no workflow starts
    /// on a push and a cut dispatches the release workflow alone.
    #[test]
    fn github_runs_the_release_workflows_and_nothing_else() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../.github/workflows");
        let mut names: Vec<_> = std::fs::read_dir(&dir)
            .unwrap()
            .flatten()
            .map(|e| e.path())
            .collect();
        names.sort();
        assert!(!names.is_empty());
        for path in &names {
            let yml = std::fs::read_to_string(path).unwrap();
            let head = yml.split("\njobs:").next().unwrap();
            let triggers: String = head
                .lines()
                .filter(|l| !l.trim_start().starts_with('#'))
                .collect::<Vec<_>>()
                .join("\n");
            assert!(
                !triggers.lines().any(|l| l.trim() == "push:")
                    && !triggers.contains("pull_request"),
                "{}: no workflow starts on a push or a pull request",
                path.display()
            );
        }
        let d = Dispatch {
            lean: "4.34.1".into(),
            branch: "lean-4.34.1".into(),
            commit: sha('a'),
            tag: "v4.34.1-slean.1.10.0".into(),
        };
        let argv = dispatch_argv(&d, "o/r", &[Platform::Linux], None);
        assert_eq!(argv[..3], ["workflow", "run", WORKFLOW]);
    }

    /// spec 035 FR25: each dispatch's run is its branch's first created since the dispatches,
    /// never an earlier run or another dispatch's.
    #[test]
    fn each_dispatch_takes_its_branchs_first_run_since_the_cut() {
        let d = |b: &str| Dispatch {
            lean: String::new(),
            branch: b.into(),
            commit: sha('a'),
            tag: format!("t-{b}"),
        };
        let runs = vec![
            run(1, "main", "2026-12-19T10:00:00Z"),
            run(3, "main", "2026-12-20T03:00:09Z"),
            run(2, "lean-4.35.0", "2026-12-20T03:00:05Z"),
            run(4, "main", "2026-12-20T03:00:02Z"),
        ];
        let m = match_runs(
            &[d("main"), d("lean-4.35.0"), d("lean-4.37.0")],
            &runs,
            "2026-12-20T03:00:00Z",
        );
        assert_eq!(m[0].as_ref().map(|r| r.id), Some(4));
        assert_eq!(m[1].as_ref().map(|r| r.id), Some(2));
        assert!(m[2].is_none());
        assert_eq!(utc_now().len(), "2026-12-20T03:00:00Z".len());
    }

    /// spec 035 FR26: a ship takes the newest successful run with an archive of the tag for each
    /// required platform.
    #[test]
    fn a_ship_takes_the_newest_run_with_every_required_archive() {
        let t = "v4.36.0-slean.1.7.0";
        let names = |ps: &[Platform]| ps.iter().map(|p| artifact_name(t, *p)).collect::<Vec<_>>();
        let runs = vec![
            (
                run(9, "main", "c"),
                names(&[Platform::Linux, Platform::Windows]),
            ),
            (run(8, "main", "b"), names(&wave_one())),
            (run(7, "main", "a"), names(&all_platforms())),
        ];
        assert_eq!(pick_run(&runs, t, &wave_one()).map(|r| r.0.id), Some(8));
        assert_eq!(
            pick_run(&runs, t, &[Platform::Linux, Platform::Windows]).map(|r| r.0.id),
            Some(9)
        );
        assert!(pick_run(&runs, "v4.36.0-slean.1.8.0", &wave_one()).is_none());
        assert_eq!(
            artifact_name(t, Platform::DarwinAarch64),
            "slean-v4.36.0-slean.1.7.0-darwin_aarch64"
        );
    }
}
