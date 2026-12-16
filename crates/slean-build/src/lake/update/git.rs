//! The Git commands `lake update` runs, as Lake runs them (spec 031 FR34): ports of Lake's
//! `Lake.Util.Git` (the commands `GitRepo`'s helpers run, with `proc`'s and `captureProc`'s
//! logging) and `materializeGitRepo` (Lake/Load/Materialize.lean; Copyright Microsoft Corporation,
//! Apache 2.0, authors Gabriel Ebner, Sebastian Ullrich, Mac Malone).

use std::path::{Path, PathBuf};
use std::process::Command;

/// The update's log (Lake's `LoggerIO` on standard error at the options' level).
pub trait Log {
    fn log(&self, rank: u8, msg: &str);
    fn trace(&self, msg: &str) {
        self.log(0, msg)
    }
    fn info(&self, msg: &str) {
        self.log(1, msg)
    }
    fn warning(&self, msg: &str) {
        self.log(2, msg)
    }
}

/// An error Lake logs (`error msg`): the command fails with exit code 1 after logging it.
#[derive(Debug)]
pub struct Failed;

/// `GitRepo`: a directory, shown as given (`ToString GitRepo`).
pub struct Repo {
    pub dir: PathBuf,
}

/// `Git.filterUrl?`.
pub fn filter_url(url: &str) -> Option<String> {
    if url.starts_with("git") {
        None
    } else if let Some(u) = url.strip_suffix(".git") {
        Some(u.to_string())
    } else {
        Some(url.to_string())
    }
}

/// `GitRev.isFullSha1`.
pub fn is_full_sha1(rev: &str) -> bool {
    rev.len() == 40 && rev.bytes().all(|b| b.is_ascii_hexdigit())
}

impl Repo {
    fn cmd(&self, args: &[&str]) -> Command {
        let mut c = Command::new("git");
        c.args(args).current_dir(&self.dir);
        c
    }

    /// `mkCmdLog`: `<cwd>> git <args>`.
    fn cmd_log(&self, args: &[&str]) -> String {
        format!("{}> git {}", self.dir.display(), args.join(" "))
    }

    /// `logOutput out log`.
    fn log_output(out: &std::process::Output, rank: u8, log: &dyn Log) {
        for (what, bytes) in [("stdout", &out.stdout), ("stderr", &out.stderr)] {
            let text = String::from_utf8_lossy(bytes);
            if !text.is_empty() {
                let t = text.trim_matches(|c: char| c.is_ascii_whitespace());
                log.log(rank, &format!("{what}:\n{t}"));
            }
        }
    }

    /// `execGit args` (`proc … (quiet := true)`): the command logged at trace level, its output
    /// at trace level on success; on failure its output at info level and Lake's error.
    pub fn exec(&self, args: &[&str], log: &dyn Log) -> Result<(), Failed> {
        log.trace(&self.cmd_log(args));
        match self.cmd(args).output() {
            Ok(out) if out.status.success() => {
                Self::log_output(&out, 0, log);
                Ok(())
            }
            Ok(out) => {
                Self::log_output(&out, 1, log);
                log.log(
                    3,
                    &format!(
                        "external command 'git' exited with code {}",
                        out.status.code().unwrap_or(1)
                    ),
                );
                Err(Failed)
            }
            Err(e) => {
                log.log(3, &format!("failed to execute 'git': {e}"));
                Err(Failed)
            }
        }
    }

    /// `testGit args`: whether the command succeeds (nothing logged).
    pub fn test(&self, args: &[&str]) -> bool {
        self.cmd(args)
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status()
            .is_ok_and(|s| s.success())
    }

    /// `captureGit? args`: its standard output, trimmed, when it succeeds.
    pub fn capture(&self, args: &[&str]) -> Option<String> {
        let out = self
            .cmd(args)
            .stderr(std::process::Stdio::null())
            .output()
            .ok()?;
        out.status.success().then(|| {
            String::from_utf8_lossy(&out.stdout)
                .trim_matches(|c: char| c.is_ascii_whitespace())
                .to_string()
        })
    }

    /// `testExecGit args`: the command logged at trace level, its output at trace level on
    /// success, at info level on failure; whether it succeeded.
    pub fn test_exec(&self, args: &[&str], log: &dyn Log) -> bool {
        log.trace(&self.cmd_log(args));
        match self.cmd(args).output() {
            Ok(out) => {
                let ok = out.status.success();
                Self::log_output(&out, if ok { 0 } else { 1 }, log);
                ok
            }
            Err(e) => {
                log.log(3, &format!("failed to execute 'git': {e}"));
                false
            }
        }
    }

    pub fn git_exists(&self) -> bool {
        self.dir.join(".git").exists()
    }

    pub fn resolve_revision(&self, rev: &str) -> Option<String> {
        self.capture(&["rev-parse", "--verify", "--end-of-options", rev])
    }

    pub fn head_revision(&self) -> Option<String> {
        self.resolve_revision("HEAD")
    }

    pub fn find_commit(&self, rev: &str) -> Option<String> {
        self.capture(&[
            "rev-parse",
            "--verify",
            "--end-of-options",
            &format!("{rev}^{{commit}}"),
        ])
    }

    pub fn remote_url(&self, remote: &str) -> Option<String> {
        self.capture(&["remote", "get-url", remote])
    }

    pub fn has_diff(&self) -> bool {
        !self.test(&["diff", "--exit-code", "HEAD"])
    }

    /// `fetchRevision?`.
    pub fn fetch_revision(
        &self,
        remote: &str,
        rev: &str,
        log: &dyn Log,
    ) -> Result<Option<String>, Failed> {
        let args = ["fetch", "--tags", "--force", "--filter=tree:0", remote, rev];
        if self.test_exec(&args, log) {
            match self.resolve_revision("FETCH_HEAD") {
                Some(r) => Ok(Some(r)),
                None => {
                    log.log(
                        3,
                        &format!(
                            "{}: could not resolve 'FETCH_HEAD' to a commit after fetching; this may be an issue with Lake; please report it",
                            self.dir.display()
                        ),
                    );
                    Err(Failed)
                }
            }
        } else {
            Ok(None)
        }
    }
}

/// `materializeGitRepo name repo url rev?`.
pub fn materialize_git_repo(
    name: &str,
    repo: &Repo,
    url: &str,
    rev: Option<&str>,
    log: &dyn Log,
) -> Result<(), Failed> {
    let rev = rev.unwrap_or("master");
    let remote = "origin";
    // `resolveUrl`: an existing path is resolved.
    let url = if Path::new(url).exists() {
        match std::fs::canonicalize(url) {
            Ok(p) => p.display().to_string(),
            Err(_) => {
                log.log(3, &format!("{name}: failed to resolve path:\n  {url}"));
                return Err(Failed);
            }
        }
    } else {
        url.to_string()
    };
    let check_diff = || {
        if repo.has_diff() {
            log.warning(&format!(
                "{name}: repository has local changes:\n  {}",
                repo.dir.display()
            ));
        }
    };
    let checkout = |rev: &str| -> Result<(), Failed> {
        log.info(&format!("{name}: checking out revision '{rev}'"));
        repo.exec(&["checkout", "--detach", rev, "--"], log)?;
        repo.exec(&["clean", "-xf"], log)?;
        check_diff();
        Ok(())
    };
    if repo.git_exists() {
        match repo.remote_url(remote) {
            Some(old) => {
                if old != url {
                    log.info(&format!(
                        "{name}: remote URL changed\n  old: {old}\n  new: {url}"
                    ));
                    repo.exec(&["remote", "set-url", remote, &url], log)?;
                }
            }
            None => repo.exec(&["remote", "add", remote, &url], log)?,
        }
        if repo.head_revision().as_deref() == Some(rev) {
            check_diff();
            return Ok(());
        }
        if is_full_sha1(rev) && repo.find_commit(rev).is_some() {
            return checkout(rev);
        }
    } else {
        log.info(&format!("{name}: materializing new dependency"));
        if std::fs::create_dir_all(&repo.dir).is_err() {
            log.log(
                3,
                &format!("{}: could not create the directory", repo.dir.display()),
            );
            return Err(Failed);
        }
        repo.exec(&["init", "-q"], log)?;
        repo.exec(&["remote", "add", remote, &url], log)?;
    }
    log.info(&format!("{name}: fetching revision '{rev}' from {url}"));
    let Some(fetched) = repo.fetch_revision(remote, rev, log)? else {
        log.log(
            3,
            &format!(
                "{name}: failed to fetch the package revision\n  {rev}\nfrom the Git repository at\n  {url}"
            ),
        );
        return Err(Failed);
    };
    if repo.head_revision().as_deref() == Some(fetched.as_str()) {
        check_diff();
        return Ok(());
    }
    checkout(&fetched)?;
    repo.exec(&["remote", "prune", remote], log)?;
    repo.exec(&["gc", "--auto"], log)?;
    Ok(())
}
