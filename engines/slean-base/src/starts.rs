//! spec 010 FR121: how slean starts a program.
//!
//! What a program inherits is a matter of the whole process on Windows and macOS. To give a program its streams, Windows wants handles that anybody inherits, and
//! macOS makes a pipe or a socket first and is told afterwards that nobody inherits it. So where one thread starts a program at the moment at which another one does
//! either, that program gets an end of the other's pipe. Whoever reads the pipe finds its end only once that program is gone, too: with one of `lake build`'s own
//! processes, when the build is over.
//!
//! So these come one after the other there ([`alone`]): a start, from the first handle that may be inherited until the system has made the process and no longer, and what
//! macOS makes, until it's marked. std does so with its own [`Command`]s on Windows, by a lock that nobody else can take; so slean's come through here, and so does the
//! runtime's own call of the system (`IO.Process.spawn`). On Linux an end is made as one that nobody inherits, in one call, and nothing is waited for.
//!
//! Where the system refuses a process for want of room, one of the desks' threads that sleeps ends for it (FR116); nothing is held meanwhile.

use crate::sync::Mutex;
use crate::thread::with_room;
use std::io;
use std::process::{Child, Command, ExitStatus, Output, Stdio};

/// Runs `start`, which starts a program or makes what one could inherit, and waits for nothing and starts no other: alone, where what's inherited is a matter of the whole
/// process. (A process that comes out of a `fork` in there lets go of its own copy of this, as the one thread that it has is the one that took it.)
pub fn alone<R>(start: impl FnOnce() -> R) -> R {
    static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());
    let one = || ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let _alone = slean_os::INHERITS_FROM_ALL_THREADS.then(one);
    start()
}

/// `command` started. What it says of no stream is this process's own, and how many files its program may have open is what this process was started with (spec 031 FR149).
pub fn spawn(command: &mut Command) -> io::Result<Child> {
    slean_os::start::with_its_limit_back(command);
    with_room(|| alone(|| command.spawn()))
}

/// `command` run to its end. What it says of no stream is this process's own.
pub fn status(command: &mut Command) -> io::Result<ExitStatus> {
    spawn(command)?.wait()
}

/// `command` run to its end, and what it writes, to either stream; it reads `input`, or nothing.
pub fn output(command: &mut Command, input: Option<Stdio>) -> io::Result<Output> {
    let command = command.stdin(input.unwrap_or_else(Stdio::null));
    spawn(command.stdout(Stdio::piped()).stderr(Stdio::piped()))?.wait_with_output()
}
