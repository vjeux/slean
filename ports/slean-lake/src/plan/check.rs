//! spec 031 FR106, FR108: a plan's observations checked again, in parallel, before Lean's runtime
//! starts: the first that no longer holds is why the plan is not taken.

use super::{Command, FileId, FileObs, Plan};
use slean_base::plan_file::racy;
use slean_base::sync::Mutex;
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};

pub(super) fn path_of(bytes: &[u8]) -> &Path {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        Path::new(std::ffi::OsStr::from_bytes(bytes))
    }
    #[cfg(not(unix))]
    {
        Path::new(std::str::from_utf8(bytes).unwrap_or(""))
    }
}

fn show(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// When the file at `path` was last read (`follow`: through a symbolic link).
fn accessed(path: &Path, follow: bool) -> Option<(i64, i64)> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        let md = if follow {
            std::fs::metadata(path)
        } else {
            std::fs::symlink_metadata(path)
        };
        md.ok().map(|md| (md.atime(), md.atime_nsec()))
    }
    #[cfg(not(unix))]
    {
        let _ = (path, follow);
        None
    }
}

/// Whether the plan at `path` is another user's, whose run saw what that user may see: git answers by who
/// asks, and a file one user reads another may not.
fn another_user_s(path: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        let own = nix::unistd::Uid::effective().as_raw();
        std::fs::metadata(path).is_ok_and(|m| m.uid() != own)
    }
    #[cfg(not(unix))]
    {
        let _ = path;
        false
    }
}

/// Whether every observation of `plan` still holds for `cmd`; else the first that does not.
pub(super) fn holds(plan: &Plan, cmd: &Command) -> Result<(), String> {
    if plan.args != cmd.args {
        return Err("other arguments".into());
    }
    if another_user_s(&super::plan_path(&cmd.root)) {
        return Err("another user's".into());
    }
    if plan.cwd != cmd.root.as_os_str().as_encoded_bytes() {
        return Err("another directory".into());
    }
    let exe = std::env::current_exe().map_err(|e| format!("the executable: {e}"))?;
    if exe.as_os_str().as_encoded_bytes() != plan.exe.as_slice()
        || FileId::at(&exe, true) != plan.exe_stamp
    {
        return Err("another executable".into());
    }
    if let Some(at) = plan.expires {
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(u64::MAX, |d| d.as_secs());
        if now >= at {
            return Err("an answer it observed is out of date".into());
        }
    }
    use std::io::IsTerminal;
    let ttys = u8::from(std::io::stdout().is_terminal())
        | (u8::from(std::io::stderr().is_terminal()) << 1);
    if ttys != plan.ttys {
        return Err("other terminals".into());
    }
    for (name, value) in &plan.env {
        let now = slean_base::env::of_the_process(path_of(name).as_os_str());
        if now.as_ref().map(|v| v.as_encoded_bytes()) != value.as_deref() {
            return Err(format!("${} changed", show(name)));
        }
    }
    for (name, _) in super::record::watched_now() {
        if plan
            .env
            .binary_search_by(|(n, _)| n.as_slice().cmp(&name))
            .is_err()
        {
            return Err(format!("${} is set", show(&name)));
        }
    }
    for (path, real) in &plan.realpaths {
        let now = std::fs::canonicalize(path_of(path)).ok();
        if now.as_ref().map(|p| p.as_os_str().as_encoded_bytes()) != real.as_deref() {
            return Err(format!("{}'s real path changed", show(path)));
        }
    }
    for (path, follow, at) in &plan.accessed {
        if accessed(path_of(path), *follow) != Some(*at) {
            return Err(format!("{} was read since", show(path)));
        }
    }
    for (path, names) in &plan.lists {
        let now = std::fs::read_dir(path_of(path)).ok().map(|rd| {
            let mut n: Vec<Vec<u8>> = rd
                .filter_map(Result::ok)
                .map(|e| e.file_name().into_encoded_bytes())
                .collect();
            n.sort();
            n
        });
        if &now != names {
            return Err(format!("{}'s entries changed", show(path)));
        }
    }
    files_hold(plan)
}

/// Whether every file observation holds (`start`: when the recorded run started, FR108), checked
/// on as many threads as the machine has cores (a Mathlib workspace's plan stats about 200 000
/// files).
fn files_hold(plan: &Plan) -> Result<(), String> {
    let (files, start) = (&plan.files[..], plan.start);
    let failed = AtomicBool::new(false);
    let why: Mutex<Option<String>> = Mutex::new(None);
    // spec 010 FR58: a file an item, on the threads the process's budget lends.
    {
        let (failed, why) = (&failed, &why);
        slean_base::concurrency::par_for(files.len(), |k| {
            let f = &files[k];
            if failed.load(Ordering::Relaxed) {
                return;
            }
            if let Err(e) = file_holds(plan.path(f), f, start) {
                failed.store(true, Ordering::Relaxed);
                let mut w = why.lock().unwrap_or_else(|e| e.into_inner());
                if w.is_none() {
                    *w = Some(e);
                }
            }
        });
    }
    match why.into_inner().unwrap_or_else(|e| e.into_inner()) {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

fn file_holds(path: &[u8], f: &FileObs, start: (i64, u32)) -> Result<(), String> {
    for (follow, seen) in [(true, f.follow), (false, f.nofollow)] {
        let Some(seen) = seen else {
            continue;
        };
        if let Some(s) = &seen
            && racy(s, start)
        {
            return Err(format!("{} is too recent to trust", show(path)));
        }
        if FileId::at(path_of(path), follow) != seen {
            return Err(format!("{} changed", show(path)));
        }
    }
    Ok(())
}
