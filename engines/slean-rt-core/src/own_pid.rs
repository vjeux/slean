//! spec 044 FR49: the process id of a run that shares its process with others.
//!
//! A module that asks for its process id gets one that no other module has, for the files it names by
//! it, and that is nobody else's, for what it sends signals to. A run that can't leave the process
//! ([`crate::session::leave`]) has an idle process, whose id is the run's.

use crate::session::{Session, SessionLocal};
use slean_base::sync::{Arc, OnceLock};
use std::process::{ChildStdin, Command, Stdio};

/// The bound session's idle process: it reads its input, which ends when this is dropped, or with
/// the process that runs the session.
struct Idle {
    id: u32,
    input: ChildStdin,
}

impl Drop for Idle {
    fn drop(&mut self) {
        #[cfg(unix)]
        crate::open_files::forget(std::os::fd::AsRawFd::as_raw_fd(&self.input));
    }
}

static IDLE: SessionLocal<OnceLock<Option<Idle>>> = SessionLocal::new();

/// The argument that makes `lean` an idle process: it reads its input to the end and does nothing else.
pub const IDLE_FLAG: &str = "--slean-idle";

/// What starts an idle process ([`set_idle`]).
static STARTS: OnceLock<fn() -> Command> = OnceLock::new();

/// Has `starts` start this process's idle ones: a program that ends when its input does.
pub fn set_idle(starts: fn() -> Command) {
    let _ = STARTS.set(starts);
}

/// The process id of the code running here.
pub(crate) fn id() -> u32 {
    let of_the_process = std::process::id;
    match crate::session::current().filter(|_| crate::session::shares_process()) {
        // (0: nothing the run does counts any more)
        Some(_) if crate::session::leave("its process id") => 0,
        Some(s) => IDLE.with(|idle| {
            let idle = idle.get().unwrap_or_else(|| {
                // (Not while it's kept: a process may need the end of another thread, which whoever makes a one-time value can't wait for, `with_room`. One too many ends with its
                // input.)
                let started = start(&s);
                idle.get_or_init(|| started.map_err(|e| without_id(&s, &e)).ok())
            });
            idle.as_ref().map_or(0, |idle| idle.id)
        }),
        None => of_the_process(),
    }
}

/// The process id that [`id`] told the code running here; before it asked, this process's.
pub(crate) fn told() -> u32 {
    let of = |idle: &OnceLock<Option<Idle>>| idle.get()?.as_ref().map(|idle| idle.id);
    let own = crate::session::bound().then(|| IDLE.with(of)).flatten();
    own.unwrap_or_else(std::process::id)
}

/// The run `s` ends as if its process had been killed: no process could be started for it, so there is no
/// id to give it, and what it did with this process's would be wrong unseen.
fn without_id(s: &Session, e: &std::io::Error) {
    let said = format!("no process could be started whose id this file's would be: {e}\n");
    s.last_words(said.as_bytes(), true);
    const KILL: u8 = 9;
    s.stop().killed(KILL);
}

fn start(s: &Arc<Session>) -> std::io::Result<Idle> {
    let starts = STARTS.get().ok_or(std::io::ErrorKind::NotFound)?;
    let mut command = starts();
    let command = command
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    let mut idle = slean_base::thread::with_room(|| command.spawn())?;
    let input = idle.stdin.take().expect("a pipe");
    // (it ends with the session, FR46)
    #[cfg(unix)]
    crate::open_files::note(
        std::os::fd::AsRawFd::as_raw_fd(&input),
        core::ptr::null_mut(),
    );
    let id = idle.id();
    let s = Arc::downgrade(s);
    // The run that kills its process ends as that would.
    let watch = move || {
        #[cfg(unix)]
        if let Ok(ended) = idle.wait()
            && let Some(signal) = std::os::unix::process::ExitStatusExt::signal(&ended)
            && let Some(s) = s.upgrade()
        {
            // fits: a signal's number
            s.stop().killed(signal as u8);
        }
        #[cfg(not(unix))]
        drop((idle.wait(), s));
    };
    let _ = slean_base::thread::Builder::new()
        .name("own-pid".into())
        .spawn(watch);
    Ok(Idle { id, input })
}
