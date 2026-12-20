//! Port of Lake's `Lake.Util.Git` (`src/lake/Lake/Util/Git.lean`): Git URL and revision helpers.
//! The repository operations, which run git, are the original's, but for `HEAD`'s revision, read
//! from the repository's `.git` when it holds it plainly (spec 031 FR62, [`super::git_native`]),
//! and for the queries a load makes of every dependency, started for all of them at once (spec
//! 031 FR63, [`super::git_prefetch`]).
//! Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;

/// `Lake.Git.filterUrl?`: nothing for `git…` URLs, else the URL without a `.git` suffix.
#[lean_obj::lean_export("Lake.Git.filterUrl?")]
pub fn filter_url_q(url: LString) -> LOption<LString> {
    let u = url.as_str();
    if u.starts_with("git") {
        LOption::none()
    } else if let Some(stripped) = u.strip_suffix(".git") {
        LOption::some(LString::new(stripped))
    } else {
        LOption::some(url.clone())
    }
}

fn is_full_sha1(rev: &str) -> bool {
    rev.len() == 40 && crate::util::string::is_hex(rev.as_bytes())
}

/// `Lake.Git.isFullObjectName`: 40 hex digits.
#[lean_obj::lean_export("Lake.Git.isFullObjectName", boxed)]
pub fn is_full_object_name(rev: &LString) -> bool {
    is_full_sha1(rev.as_str())
}

/// `Lake.GitRev.isFullSha1`: 40 hex digits.
#[lean_obj::lean_export("Lake.GitRev.isFullSha1", boxed)]
pub fn git_rev_is_full_sha1(rev: &LString) -> bool {
    is_full_sha1(rev.as_str())
}

/// `Lake.GitRev.withRemote remote rev`: `remote/rev`.
#[lean_obj::lean_export("Lake.GitRev.withRemote", boxed)]
pub fn with_remote(remote: LString, rev: &LString) -> LString {
    LString::new(&format!("{}/{}", remote.as_str(), rev.as_str()))
}

// ----- Repository operations (`GitRepo` is its directory, a one-field structure). `LogIO` ones
// take the log and return the `EResult` (crate::util::elog).

use crate::util::elog::{Failed, INFO, Log, TRACE, trim_ascii};
use crate::util::git_prefetch;
use crate::util::proc::{
    capture_proc_opt, capture_proc_prime_in, log_output, proc_in, raw_proc_in, spawn_args,
};
use lean_obj::{LArray, Obj, Value};
use lean_types::List;
use lean_types::containers::ListApi;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io::OutputApi;

fn s(p: &FilePath) -> String {
    p.to_string().as_str().to_string()
}

fn dir(repo: &Obj) -> &FilePath {
    FilePath::cast_ref(repo)
}

fn git(repo: &FilePath, args: &[&str]) -> lean_types::init::system::io::SpawnArgs {
    // spec 031 FR63: git running in the repository for anything but the started queries.
    if args != git_prefetch::REMOTE_URL && args != git_prefetch::NO_DIFF {
        git_prefetch::ran_in(std::path::Path::new(&s(repo)));
    }
    let args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
    spawn_args("git", &args, Some(repo), vec![])
}

fn run(log: Obj, body: impl FnOnce(&mut Log) -> Result<Obj, Failed>) -> Obj {
    let mut log = Log::of(log);
    let r = body(&mut log);
    log.finish(r)
}

fn unit() -> Obj {
    Obj::boxed(0)
}

fn opt_string(s: Option<String>) -> LOption<LString> {
    LOption::from_option(s.map(|s| LString::new(&s)))
}

/// `GitRepo.captureGit args` in a running port: the trimmed output.
fn capture_in(log: &mut Log, repo: &FilePath, args: &[&str]) -> Result<String, Failed> {
    let out = capture_proc_prime_in(log, &git(repo, args))?;
    Ok(trim_ascii(out.stdout().as_str()).to_string())
}

/// `GitRepo.execGit args` in a running port (quiet).
fn exec_in(log: &mut Log, repo: &FilePath, args: &[&str]) -> Result<(), Failed> {
    proc_in(log, &git(repo, args), true, &LOption::none())
}

/// spec 031 FR106, FR107: a git query whose answer Lake takes without starting git here (the
/// query started as the load began, or `.git`'s files read natively), observed for the plan as
/// the query it answers.
fn observed(dir: &std::path::Path, args: &[&str]) {
    let argv: Vec<&std::ffi::OsStr> = std::iter::once("git")
        .chain(args.iter().copied())
        .map(std::ffi::OsStr::new)
        .collect();
    crate::plan::obs::spawn(&argv, Some(dir));
}

fn capture_opt(repo: &FilePath, args: &[&str]) -> Option<String> {
    let dir = s(repo);
    let dir = std::path::Path::new(&dir);
    observed(dir, args);
    // spec 031 FR63: the answer of the query started as the load began, when it still holds.
    if let Some(git_prefetch::Answer::Captured(r)) = git_prefetch::take(dir, args) {
        return r;
    }
    // spec 031 FR65: the origin's URL from git's configuration files, when they hold it plainly.
    if args == git_prefetch::REMOTE_URL
        && let Some(url) = native_remote_url(dir)
    {
        return url;
    }
    capture_proc_opt(git(repo, args))
}

/// spec 031 FR65: `git remote get-url origin`'s answer read from git's configuration files, or
/// `None` when git must answer.
pub(crate) fn native_remote_url(repo: &std::path::Path) -> Option<Option<String>> {
    crate::util::git_native::remote_url(repo, crate::util::git_native::config_files()?)
}

fn test(repo: &FilePath, args: &[&str]) -> bool {
    observed(std::path::Path::new(&s(repo)), args);
    // spec 031 FR63: as in `capture_opt`.
    if let Some(git_prefetch::Answer::Tested(r)) =
        git_prefetch::take(std::path::Path::new(&s(repo)), args)
    {
        return r;
    }
    crate::util::proc::test_proc(git(repo, args))
}

/// `GitRepo.testExecGit args`: whether it succeeded, its output logged (verbosely when it did).
fn test_exec_in(log: &mut Log, repo: &FilePath, args: &[&str]) -> Result<bool, Failed> {
    let out = raw_proc_in(log, &git(repo, args), false, &LOption::none())?;
    let ok = out.exit_code() == 0;
    log_output(log, &out, if ok { TRACE } else { INFO });
    Ok(ok)
}

fn strings(args: &LArray<LString>) -> Vec<String> {
    args.iter().map(|a| a.as_str().to_string()).collect()
}

fn with_args<T>(args: &LArray<LString>, f: impl FnOnce(&[&str]) -> T) -> T {
    let a = strings(args);
    let a: Vec<&str> = a.iter().map(String::as_str).collect();
    f(&a)
}

/// `Lake.GitRepo.dirExists`.
#[lean_obj::lean_export("Lake.GitRepo.dirExists", world, boxed)]
pub fn dir_exists(repo: &Obj) -> bool {
    slean_init::system::init::system::io::is_dir(dir(repo))
}

/// `Lake.GitRepo.gitExists`: whether `dir/.git` exists.
#[lean_obj::lean_export("Lake.GitRepo.gitExists", world, boxed)]
pub fn git_exists(repo: Obj) -> bool {
    let p = crate::config::module::join(&s(dir(&repo)), ".git");
    slean_init::system::init::system::io::path_exists(&FilePath::mk(LString::new(&p)))
}

/// `Lake.GitRepo.captureGit args repo`.
#[lean_obj::lean_export("Lake.GitRepo.captureGit", world, boxed)]
pub fn capture_git(args: LArray<LString>, repo: Obj, log: Obj) -> Obj {
    run(log, |log| {
        let out = with_args(&args, |a| capture_in(log, dir(&repo), a))?;
        Ok(LString::new(&out).into_obj())
    })
}

/// `Lake.GitRepo.captureGit? args repo`.
#[lean_obj::lean_export("Lake.GitRepo.captureGit?", world, boxed)]
pub fn capture_git_q(args: LArray<LString>, repo: Obj) -> LOption<LString> {
    opt_string(with_args(&args, |a| capture_opt(dir(&repo), a)))
}

/// `Lake.GitRepo.execGit args repo`.
#[lean_obj::lean_export("Lake.GitRepo.execGit", world, boxed)]
pub fn exec_git(args: LArray<LString>, repo: Obj, log: Obj) -> Obj {
    run(log, |log| {
        with_args(&args, |a| exec_in(log, dir(&repo), a)).map(|()| unit())
    })
}

/// `Lake.GitRepo.testGit args repo`.
#[lean_obj::lean_export("Lake.GitRepo.testGit", world, boxed)]
pub fn test_git(args: LArray<LString>, repo: Obj) -> bool {
    with_args(&args, |a| test(dir(&repo), a))
}

/// `Lake.GitRepo.clone url repo`: `git clone url dir`, from the current directory.
#[lean_obj::lean_export("Lake.GitRepo.clone", world, boxed)]
pub fn clone(url: LString, repo: Obj, log: Obj) -> Obj {
    run(log, |log| {
        let args = vec!["clone".to_string(), url.as_str().to_string(), s(dir(&repo))];
        // spec 031 FR63: a repository may appear.
        git_prefetch::ran_anywhere();
        let args = spawn_args("git", &args, None, vec![]);
        proc_in(log, &args, true, &LOption::none()).map(|()| unit())
    })
}

macro_rules! exec_ports {
    ($($(#[$doc:meta])* $name:ident => [$($arg:expr),*];)*) => {$(
        $(#[$doc])*
        pub fn $name(repo: Obj, log: Obj) -> Obj {
            run(log, |log| exec_in(log, dir(&repo), &[$($arg),*]).map(|()| unit()))
        }
    )*};
}

exec_ports! {
    /// `Lake.GitRepo.quietInit`: `git init -q`.
    #[lean_obj::lean_export("Lake.GitRepo.quietInit", world, boxed)] quiet_init => ["init", "-q"];
    /// `Lake.GitRepo.bareInit`: `git init --bare -q`.
    #[lean_obj::lean_export("Lake.GitRepo.bareInit", world, boxed)] bare_init => ["init", "--bare", "-q"];
    /// `Lake.GitRepo.gcAuto`: `git gc --auto`.
    #[lean_obj::lean_export("Lake.GitRepo.gcAuto", world, boxed)] gc_auto => ["gc", "--auto"];
    /// `Lake.GitRepo.clean`: `git clean -xf`.
    #[lean_obj::lean_export("Lake.GitRepo.clean", world, boxed)] clean => ["clean", "-xf"];
}

/// `Lake.GitRepo.insideWorkTree`.
#[lean_obj::lean_export("Lake.GitRepo.insideWorkTree", world, boxed)]
pub fn inside_work_tree(repo: Obj) -> bool {
    test(dir(&repo), &["rev-parse", "--is-inside-work-tree"])
}

/// `Lake.GitRepo.fetch repo remote`: `git fetch --tags --force remote`.
#[lean_obj::lean_export("Lake.GitRepo.fetch", world, boxed)]
pub fn fetch(repo: Obj, remote: LString, log: Obj) -> Obj {
    run(log, |log| {
        let args = ["fetch", "--tags", "--force", remote.as_str()];
        exec_in(log, dir(&repo), &args).map(|()| unit())
    })
}

/// `Lake.GitRepo.addWorktreeDetach path rev repo`.
#[lean_obj::lean_export("Lake.GitRepo.addWorktreeDetach", world, boxed)]
pub fn add_worktree_detach(path: FilePath, rev: LString, repo: Obj, log: Obj) -> Obj {
    run(log, |log| {
        let p = s(&path);
        let args = ["worktree", "add", "--detach", p.as_str(), rev.as_str()];
        exec_in(log, dir(&repo), &args).map(|()| unit())
    })
}

/// `Lake.GitRepo.checkoutBranch branch repo`: `git checkout -B branch`.
#[lean_obj::lean_export("Lake.GitRepo.checkoutBranch", world, boxed)]
pub fn checkout_branch(branch: LString, repo: Obj, log: Obj) -> Obj {
    run(log, |log| {
        exec_in(log, dir(&repo), &["checkout", "-B", branch.as_str()]).map(|()| unit())
    })
}

/// `Lake.GitRepo.checkoutDetach hash repo`: `git checkout --detach hash --`.
#[lean_obj::lean_export("Lake.GitRepo.checkoutDetach", world, boxed)]
pub fn checkout_detach(hash: LString, repo: Obj, log: Obj) -> Obj {
    run(log, |log| {
        let args = ["checkout", "--detach", hash.as_str(), "--"];
        exec_in(log, dir(&repo), &args).map(|()| unit())
    })
}

fn resolve_opt(repo: &FilePath, rev: &str) -> Option<String> {
    // spec 031 FR62: `HEAD` from the repository's `.git` when it holds it plainly.
    if rev == "HEAD"
        && let Some(h) = crate::util::git_native::head(std::path::Path::new(&s(repo)))
    {
        observed(
            std::path::Path::new(&s(repo)),
            &["rev-parse", "--verify", "--end-of-options", "HEAD"],
        );
        return Some(h);
    }
    capture_opt(repo, &["rev-parse", "--verify", "--end-of-options", rev])
}

/// `Lake.GitRepo.resolveRevision? rev repo`.
#[lean_obj::lean_export("Lake.GitRepo.resolveRevision?", world, boxed)]
pub fn resolve_revision_q(rev: LString, repo: Obj) -> LOption<LString> {
    opt_string(resolve_opt(dir(&repo), rev.as_str()))
}

/// `Lake.GitRepo.findCommit? rev repo`: `rev^0` resolved (v4.37: `^0`, short for `^{commit}`,
/// whose braces a Git built on the MSYS2 runtime would expand).
#[lean_obj::lean_export("Lake.GitRepo.findCommit?", world, boxed)]
pub fn find_commit_q(rev: LString, repo: Obj) -> LOption<LString> {
    opt_string(resolve_opt(dir(&repo), &format!("{}^0", rev.as_str())))
}

/// `Lake.GitRepo.resolveRevision rev repo`: a full SHA-1 as is, else resolved, else an error.
#[lean_obj::lean_export("Lake.GitRepo.resolveRevision", world, boxed)]
pub fn resolve_revision(rev: LString, repo: Obj, log: Obj) -> Obj {
    run(log, |log| {
        if is_full_sha1(rev.as_str()) {
            return Ok(rev.clone().into_obj());
        }
        match resolve_opt(dir(&repo), rev.as_str()) {
            Some(r) => Ok(LString::new(&r).into_obj()),
            None => {
                let msg = format!("{}: revision not found '{}'", s(dir(&repo)), rev.as_str());
                Err(log.error(&msg))
            }
        }
    })
}

/// `Lake.GitRepo.getHeadRevision`.
#[lean_obj::lean_export("Lake.GitRepo.getHeadRevision", world, boxed)]
pub fn get_head_revision(repo: Obj, log: Obj) -> Obj {
    run(log, |log| match resolve_opt(dir(&repo), "HEAD") {
        Some(r) => Ok(LString::new(&r).into_obj()),
        None => Err(log.error(&format!(
            "{}: could not resolve 'HEAD' to a commit; the repository may be corrupt, so you \
             may need to remove it and try again",
            s(dir(&repo))
        ))),
    })
}

/// `Lake.GitRepo.fetchRevision? repo remote rev`: the fetched commit, or nothing when the fetch
/// fails.
#[lean_obj::lean_export("Lake.GitRepo.fetchRevision?", world, boxed)]
pub fn fetch_revision_q(repo: Obj, remote: LString, rev: LString, log: Obj) -> Obj {
    run(log, |log| {
        let repo = dir(&repo);
        let args = [
            "fetch",
            "--tags",
            "--force",
            "--filter=tree:0",
            remote.as_str(),
            rev.as_str(),
        ];
        if test_exec_in(log, repo, &args)? {
            match resolve_opt(repo, "FETCH_HEAD") {
                Some(r) => Ok(LOption::some(LString::new(&r)).into_obj()),
                None => Err(log.error(&format!(
                    "{}: could not resolve 'FETCH_HEAD' to a commit after fetching; this may be \
                     an issue with Lake; please report it",
                    s(repo)
                ))),
            }
        } else {
            Ok(LOption::<LString>::none().into_obj())
        }
    })
}

/// `Lake.GitRepo.getHeadRevisions repo n`: `git rev-list HEAD [-n n]`, one revision per line.
#[lean_obj::lean_export("Lake.GitRepo.getHeadRevisions", world, boxed)]
pub fn get_head_revisions(repo: Obj, n: lean_obj::Nat, log: Obj) -> Obj {
    run(log, |log| {
        let count = n.to_string();
        let mut args = vec!["rev-list", "HEAD"];
        if !n.is_zero() {
            args.extend(["-n", count.as_str()]);
        }
        let revs = capture_in(log, dir(&repo), &args)?;
        let v: Vec<LString> = revs.split('\n').map(LString::new).collect();
        Ok(LArray::from_vec(v).into_obj())
    })
}

fn resolve_remote(
    log: &mut Log,
    repo: &FilePath,
    rev: &str,
    remote: &str,
) -> Result<String, Failed> {
    if is_full_sha1(rev) {
        return Ok(rev.to_string());
    }
    if let Some(r) = resolve_opt(repo, &format!("{remote}/{rev}")) {
        return Ok(r);
    }
    if let Some(r) = resolve_opt(repo, rev) {
        return Ok(r);
    }
    Err(log.error(&format!("{}: revision not found '{rev}'", s(repo))))
}

/// `Lake.GitRepo.resolveRemoteRevision rev remote repo`: a full SHA-1 as is, else `remote/rev`,
/// else `rev`.
#[lean_obj::lean_export("Lake.GitRepo.resolveRemoteRevision", world, boxed)]
pub fn resolve_remote_revision(rev: LString, remote: LString, repo: Obj, log: Obj) -> Obj {
    run(log, |log| {
        let r = resolve_remote(log, dir(&repo), rev.as_str(), remote.as_str())?;
        Ok(LString::new(&r).into_obj())
    })
}

/// `Lake.GitRepo.findRemoteRevision repo rev? remote`: fetch, then resolve `rev?` (default
/// `master`) on the remote.
#[lean_obj::lean_export("Lake.GitRepo.findRemoteRevision", world, boxed)]
pub fn find_remote_revision(repo: Obj, rev: LOption<LString>, remote: LString, log: Obj) -> Obj {
    run(log, |log| {
        let repo = dir(&repo);
        exec_in(log, repo, &["fetch", "--tags", "--force", remote.as_str()])?;
        let rev = rev.get().map_or("master", |r| r.as_str());
        Ok(LString::new(&resolve_remote(log, repo, rev, remote.as_str())?).into_obj())
    })
}

/// `Lake.GitRepo.branchExists rev repo`.
#[lean_obj::lean_export("Lake.GitRepo.branchExists", world, boxed)]
pub fn branch_exists(rev: &LString, repo: Obj) -> bool {
    test(
        dir(&repo),
        &[
            "show-ref",
            "--verify",
            &format!("refs/heads/{}", rev.as_str()),
        ],
    )
}

/// `Lake.GitRepo.revisionExists rev repo`: `git rev-parse --verify <rev>^0` (v4.37: `^0` rather
/// than `^{commit}`, as in `findCommit?`).
#[lean_obj::lean_export("Lake.GitRepo.revisionExists", world, boxed)]
pub fn revision_exists(rev: LString, repo: Obj) -> bool {
    test(
        dir(&repo),
        &["rev-parse", "--verify", &format!("{}^0", rev.as_str())],
    )
}

/// `Lake.GitRepo.getTags`: `git tag`, one per line (none when it fails).
#[lean_obj::lean_export("Lake.GitRepo.getTags", world, boxed)]
pub fn get_tags(repo: Obj) -> List<LString> {
    match capture_opt(dir(&repo), &["tag"]) {
        Some(out) => List::from_vec(out.split('\n').map(LString::new).collect()),
        None => List::nil(),
    }
}

/// `Lake.GitRepo.findTag? rev repo`.
#[lean_obj::lean_export("Lake.GitRepo.findTag?", world, boxed)]
pub fn find_tag_q(rev: LString, repo: Obj) -> LOption<LString> {
    let args = ["describe", "--tags", "--exact-match", rev.as_str()];
    opt_string(capture_opt(dir(&repo), &args))
}

/// `Lake.GitRepo.getRemoteUrl? remote repo`.
#[lean_obj::lean_export("Lake.GitRepo.getRemoteUrl?", world, boxed)]
pub fn get_remote_url_q(remote: LString, repo: Obj) -> LOption<LString> {
    opt_string(capture_opt(
        dir(&repo),
        &["remote", "get-url", remote.as_str()],
    ))
}

/// `Lake.GitRepo.getFilteredRemoteUrl? remote repo`: the URL through `Git.filterUrl?`.
#[lean_obj::lean_export("Lake.GitRepo.getFilteredRemoteUrl?", world, boxed)]
pub fn get_filtered_remote_url_q(remote: LString, repo: Obj) -> LOption<LString> {
    match capture_opt(dir(&repo), &["remote", "get-url", remote.as_str()]) {
        Some(url) => filter_url_q(LString::new(&url)),
        None => LOption::none(),
    }
}

/// `Lake.GitRepo.addRemote remote url repo`.
#[lean_obj::lean_export("Lake.GitRepo.addRemote", world, boxed)]
pub fn add_remote(remote: LString, url: LString, repo: Obj, log: Obj) -> Obj {
    run(log, |log| {
        let args = ["remote", "add", remote.as_str(), url.as_str()];
        exec_in(log, dir(&repo), &args).map(|()| unit())
    })
}

/// `Lake.GitRepo.setRemoteUrl remote url repo`.
#[lean_obj::lean_export("Lake.GitRepo.setRemoteUrl", world, boxed)]
pub fn set_remote_url(remote: LString, url: LString, repo: Obj, log: Obj) -> Obj {
    run(log, |log| {
        let args = ["remote", "set-url", remote.as_str(), url.as_str()];
        exec_in(log, dir(&repo), &args).map(|()| unit())
    })
}

/// `Lake.GitRepo.pruneRemote remote repo`.
#[lean_obj::lean_export("Lake.GitRepo.pruneRemote", world, boxed)]
pub fn prune_remote(remote: LString, repo: Obj, log: Obj) -> Obj {
    run(log, |log| {
        exec_in(log, dir(&repo), &["remote", "prune", remote.as_str()]).map(|()| unit())
    })
}

/// `Lake.GitRepo.hasNoDiff`: `git diff --exit-code HEAD` succeeds.
#[lean_obj::lean_export("Lake.GitRepo.hasNoDiff", world, boxed)]
pub fn has_no_diff(repo: Obj) -> bool {
    test(dir(&repo), &["diff", "--exit-code", "HEAD"])
}

// ----- Constants and the remaining wrappers.

/// `Lake.Git.defaultRemote`.
#[lean_obj::lean_export("Lake.Git.defaultRemote", module = "Lake.Util.Git")]
pub fn default_remote() -> LString {
    LString::new("origin")
}

/// `Lake.Git.upstreamBranch`.
#[lean_obj::lean_export("Lake.Git.upstreamBranch", module = "Lake.Util.Git")]
pub fn upstream_branch() -> LString {
    LString::new("master")
}

/// `Lake.GitRev.head`.
#[lean_obj::lean_export("Lake.GitRev.head", module = "Lake.Util.Git")]
pub fn rev_head() -> LString {
    LString::new("HEAD")
}

/// `Lake.GitRev.fetchHead`.
#[lean_obj::lean_export("Lake.GitRev.fetchHead", module = "Lake.Util.Git")]
pub fn rev_fetch_head() -> LString {
    LString::new("FETCH_HEAD")
}

/// `Lake.GitRepo.cwd`: the repository at `.` (a one-field structure).
#[lean_obj::lean_export("Lake.GitRepo.cwd", module = "Lake.Util.Git")]
pub fn repo_cwd() -> Obj {
    lean_types::init::system::file_path::FilePath::mk(LString::new(".")).into_obj()
}

/// `_private.Lake.Util.Git.0.Lake.GitRepo.testExecGit args repo`: whether git succeeds, its
/// output logged (verbose on success, info on failure).
#[lean_obj::lean_export("_private.Lake.Util.Git.0.Lake.GitRepo.testExecGit", world, boxed)]
pub fn test_exec_git(args: LArray<LString>, repo: Obj, log: Obj) -> Obj {
    run(log, |log| {
        let ok = with_args(&args, |a| test_exec_in(log, dir(&repo), a))?;
        Ok(Obj::boxed(u64::from(ok) as usize))
    })
}

/// `Lake.GitRepo.getHeadRevision? repo`.
#[lean_obj::lean_export("Lake.GitRepo.getHeadRevision?", world, boxed)]
pub fn get_head_revision_q(repo: Obj) -> LOption<LString> {
    resolve_revision_q(LString::new("HEAD"), repo)
}

/// `Lake.GitRepo.hasDiff repo`.
#[lean_obj::lean_export("Lake.GitRepo.hasDiff", world, boxed)]
pub fn has_diff(repo: Obj) -> bool {
    !has_no_diff(repo)
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn dir_pap() -> lean_obj::closure::Closure = "l_Lake_GitRepo_instCoeFilePath___lam__0___boxed" / 1;
}

/// `Lake.GitRepo.instCoeFilePath`: `⟨(·.dir)⟩`; also `Lake.GitRepo.instToString`
/// (`⟨(·.dir.toString)⟩`: a path is its string, the same closure).
#[lean_obj::lean_export("Lake.GitRepo.instToString", module = "Lake.Util.Git")]
#[lean_obj::lean_export("Lake.GitRepo.instCoeFilePath", module = "Lake.Util.Git")]
pub fn git_repo_inst_coe_file_path() -> lean_obj::Obj {
    lean_obj::Value::into_obj(dir_pap())
}

/// `Lake.GitRepo.instCoeFilePath._lam_0`: `(·.dir)` (a repository is its directory).
#[lean_obj::lean_export("Lake.GitRepo.instCoeFilePath._lam_0", boxed)]
pub fn git_repo_inst_coe_file_path_lam_0(repo: &lean_obj::Obj) -> lean_obj::Obj {
    repo.clone()
}
