//! `cargo xtask stall-check [--watch] [--minutes N]`: whether origin/main has stopped moving while
//! pushes wait (the coordinator's alarm, Dec 9: an hour-long stall went unnoticed). A stall is
//! main unchanged for N minutes (default 20) while the push lock is held or queue refs exist;
//! the report names the lock holder and its lease, the queued pushes, and the push-log's tail.

use crate::push::{auth_options, git_out, unix_now};
use std::path::Path;

pub const USAGE: &str = "  stall-check [--watch] [--minutes N] [--landed-by HOLDER]
      Whether origin/main has stopped moving while pushes wait: unchanged for N minutes (default
      20) with the push lock held or queue refs present. Prints the state (main, its age, the
      lock holder and lease, queued pushes, the push-log's tail); exits 2 on a stall. --watch
      checks every 2 minutes and exits (2) at the first stall; with --landed-by it also exits (0)
      when a push by HOLDER lands (a new push-log entry naming it).
";

/// The state a check reads.
struct State {
    main: String,
    main_secs: u64,
    lock: Option<(String, u64)>,
    /// A reservation of the lock for a rebuilding retry (push::RESERVE_REF): holder, end.
    reserved: Option<(String, u64)>,
    queued: usize,
    log_tail: String,
}

fn read(dir: &Path, auth: &[String]) -> Result<State, String> {
    let mut f: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    f.extend([
        "fetch",
        "-q",
        "origin",
        "main",
        "+refs/heads/push-log:refs/remotes/origin/push-log",
    ]);
    let _ = git_out(dir, &f);
    let main = git_out(dir, &["rev-parse", "--short=12", "origin/main"])?
        .trim()
        .to_string();
    // When main last moved: its commit's time, or the push-log's last landing when later (a
    // commit is made, then waits for the lock: 00:06's landed at 00:21).
    let commit_secs: u64 = git_out(dir, &["log", "-1", "--format=%ct", "origin/main"])?
        .trim()
        .parse()
        .unwrap_or(0);
    let landed_secs: u64 = git_out(dir, &["log", "-1", "--format=%ct", "origin/push-log"])
        .ok()
        .and_then(|s| s.trim().parse().ok())
        .unwrap_or(0);
    let main_secs = commit_secs.max(landed_secs);
    // The holder with its current step (`lake-config (step: retry check)`), when it says one.
    let lock = crate::push::read_lock(dir, "origin", auth)?.map(|(who, until, sha)| {
        match crate::push::lock_step(dir, &sha) {
            Some(s) => (format!("{who} (step: {s})"), until),
            None => (who, until),
        }
    });
    let mut q: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    q.extend(["ls-remote", "origin", "refs/heads/queue/*"]);
    // Queue refs wait only while a merger runs (its heartbeat ref exists): with none, they are
    // leftovers their pushers push again.
    let mut h: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    h.extend(["ls-remote", "origin", crate::merge_queue::HEARTBEAT_REF]);
    let merger = git_out(dir, &h).is_ok_and(|s| !s.trim().is_empty());
    let queued = if merger {
        git_out(dir, &q).map(|s| s.lines().count()).unwrap_or(0)
    } else {
        0
    };
    let log_tail = git_out(
        dir,
        &[
            "log",
            "-5",
            "--format=%cd %s",
            "--date=format:%H:%M",
            "origin/push-log",
        ],
    )
    .unwrap_or_default();
    let reserved = crate::push::read_reservation(dir, "origin", auth, unix_now())
        .ok()
        .flatten()
        .map(|(who, until, _)| (who, until));
    Ok(State {
        main,
        main_secs,
        lock,
        reserved,
        queued,
        log_tail,
    })
}

/// The report of a state, and whether it is a stall: main unchanged since `since` for at least
/// `minutes` while pushes wait.
fn report(s: &State, since: u64, now: u64, minutes: u64) -> (String, bool) {
    let age = now.saturating_sub(since) / 60;
    let waiting = s.lock.is_some() || s.reserved.is_some() || s.queued > 0;
    let lock = match &s.lock {
        Some((who, until)) => format!(
            "push lock held by {who} (lease ends in {} s)",
            until.saturating_sub(now) as i64
        ),
        None => "push lock free".into(),
    };
    let lock = match &s.reserved {
        Some((who, until)) => format!(
            "{lock}; reserved by {who} for its rebuilding retry (ends in {} s)",
            until.saturating_sub(now) as i64
        ),
        None => lock,
    };
    let stalled = age >= minutes && waiting;
    (
        format!(
            "{}origin/main {} unchanged for {age} min; {lock}; {} queued push(es)\npush-log tail:\n{}",
            if stalled { "STALL: " } else { "" },
            s.main,
            s.queued,
            s.log_tail.trim_end()
        ),
        stalled,
    )
}
/// The first push-log line of `now` naming `holder` (`push-log: <holder> [<machine>] ...`) that
/// `initial` lacks: a push by `holder` that landed since the watch began.
fn landed_line(initial: &str, now: &str, holder: &str) -> Option<String> {
    now.lines()
        .find(|l| {
            !initial.lines().any(|i| i == *l)
                && l.split_once("push-log: ").is_some_and(|(_, rest)| {
                    rest.strip_prefix(holder)
                        .is_some_and(|r| r.starts_with(' '))
                })
        })
        .map(str::to_string)
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let minutes: u64 = args
        .iter()
        .position(|a| a == "--minutes")
        .and_then(|i| args.get(i + 1))
        .and_then(|m| m.parse().ok())
        .unwrap_or(20);
    let watch = args.iter().any(|a| a == "--watch");
    let landed_by = args
        .iter()
        .position(|a| a == "--landed-by")
        .and_then(|i| args.get(i + 1))
        .cloned();
    let mut first_tail: Option<String> = None;
    let dir = crate::util::repo_root();
    let auth = auth_options();
    // When main last changed: its commit time at first (a landed commit is rebased just before
    // its push), then the time this watch saw it change.
    let mut seen: Option<(String, u64)> = None;
    loop {
        // A transient read failure (a concurrent fetch of the same ref) waits for the next check.
        let s = match read(&dir, &auth) {
            Ok(s) => s,
            Err(e) if watch => {
                eprintln!("stall-check: reading the state failed, retrying: {e}");
                std::thread::sleep(std::time::Duration::from_secs(120));
                continue;
            }
            Err(e) => return Err(e),
        };
        let now = unix_now();
        let since = match &seen {
            Some((m, t)) if *m == s.main => *t,
            Some(_) => now,
            None => s.main_secs,
        };
        seen = Some((s.main.clone(), since));
        if let Some(h) = &landed_by {
            let initial = first_tail.get_or_insert_with(|| s.log_tail.clone());
            if let Some(line) = landed_line(initial, &s.log_tail, h) {
                println!("LANDED: {line}");
                return Ok(());
            }
        }
        let (text, stalled) = report(&s, since, now, minutes);
        if stalled || !watch {
            println!("{text}");
            if stalled {
                std::process::exit(2);
            }
            return Ok(());
        }
        std::thread::sleep(std::time::Duration::from_secs(120));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR13: a stall is main unchanged for the threshold while pushes wait; an idle
    /// spec 004 FR13: --landed-by sees a new push-log entry of that holder, not an old one nor
    /// another holder's.
    #[test]
    fn a_landing_of_the_named_holder_is_seen() {
        let old = "05:22 push-log: elab-decl [f4f281cd] waited 4 s held 3 s 13462ed5d02b";
        let new = "05:40 push-log: IR [1a2b3c4d] waited 9 s held 3 s abcdef012345\n05:22 push-log: elab-decl [f4f281cd] waited 4 s held 3 s 13462ed5d02b";
        assert!(landed_line(old, old, "elab-decl").is_none());
        assert!(landed_line(old, new, "IR").is_some_and(|l| l.contains("abcdef012345")));
        assert!(landed_line(old, new, "I").is_none());
        assert!(landed_line(old, new, "elab-decl").is_none());
    }

    /// spec 004 FR13: a reservation of the lock shows in the report and counts as a waiting push.
    #[test]
    fn a_reservation_shows_in_the_report() {
        let s = State {
            main: "abc".into(),
            main_secs: 0,
            lock: None,
            reserved: Some(("meta-match [1a2b3c4d]".into(), 4000)),
            queued: 0,
            log_tail: String::new(),
        };
        let (text, stalled) = report(&s, 0, 3600, 20);
        assert!(stalled);
        assert!(
            text.contains(
                "reserved by meta-match [1a2b3c4d] for its rebuilding retry (ends in 400 s)"
            ),
            "{text}"
        );
    }

    /// main with nothing waiting is not one.
    #[test]
    fn a_stall_needs_both_an_old_main_and_waiting_pushes() {
        let s = |lock: Option<(String, u64)>, queued: usize| State {
            main: "abc".into(),
            main_secs: 0,
            lock,
            reserved: None,
            queued,
            log_tail: "22:01 push-log: IR waited 2 s held 3 s abc".into(),
        };
        let (_, stalled) = report(&s(None, 0), 0, 3600, 20);
        assert!(!stalled);
        let (text, stalled) = report(&s(Some(("IR".into(), 3700)), 0), 0, 3600, 20);
        assert!(
            stalled && text.starts_with("STALL:") && text.contains("held by IR"),
            "{text}"
        );
        let (_, stalled) = report(&s(None, 3), 3000, 3600, 20);
        assert!(!stalled, "10 minutes is under the threshold");
        let (text, stalled) = report(&s(None, 3), 0, 3600, 20);
        assert!(stalled && text.contains("3 queued"), "{text}");
    }
}
