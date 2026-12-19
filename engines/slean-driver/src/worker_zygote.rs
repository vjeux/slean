//! spec 042 FR1: the language server's file workers forked from a warm zygote.
//!
//! `lean --server` (the watchdog) is multi-threaded, so it cannot fork its workers itself
//! (`fork_runtime` refuses a process with other threads). It starts a zygote instead,
//! `lean --slean-worker-zygote <socket>`, which sets the runtime up as `lean` does up to option
//! processing (slean-rt's `init_fork_server`) and stays single-threaded, and it gives the workers
//! it spawns the zygote's socket in `SLEAN_INTERNAL_WORKER_ZYGOTE`. Its protocol is unchanged: it still
//! spawns `lean --worker … <uri>` with pipes, kills it and waits for it.
//!
//! Such a `lean --worker` is a shim ([`shim`]), before the runtime starts: it listens on a socket
//! of its own, asks the zygote for a worker (`{"args": [...], "cwd": DIR, "sock": PATH}`), and
//! relays its standard streams to the worker the zygote forks (`fork_runtime`), which connects to
//! the shim's socket twice (its stdin and stdout on the first connection, its stderr on the
//! second) and runs `lean <args>` (`run_shell`). The zygote answers with the worker's pid
//! (`{"pid": N}`) once forked, then with its status once it exited (`{"code": N}` or
//! `{"signal": N}`), which the shim exits with; or with `{"declined": REASON}`, and the shim runs
//! the worker itself. A shim that dies (the watchdog kills it) closes its connection, and the zygote
//! kills its worker; the zygote ends within a second of the watchdog, and its workers with it (the
//! parent-death signal).
//!
//! The workers share the zygote's pages copy-on-write.

use crate::replicas;
use nix::poll::{PollFd, PollFlags, PollTimeout, poll};
use nix::sys::signal::SigSet;
use nix::sys::signal::Signal;
use nix::sys::signalfd::{SfdFlags, SignalFd};
use std::io::{BufRead, BufReader, Read, Write};
use std::os::fd::{AsFd, AsRawFd};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};

/// `lean --slean-worker-zygote <socket>`.
pub const FLAG: &str = "--slean-worker-zygote";

/// The variable that makes `lean --worker` a shim: the zygote's socket.
pub const ENV: &str = "SLEAN_INTERNAL_WORKER_ZYGOTE";

/// `lean --slean-worker-zygote <socket> --idle <seconds>`: a fork server (spec 042 FR4), kept
/// while it is used instead of while its parent lives.
pub const IDLE_FLAG: &str = "--idle";

/// `lean --slean-worker-zygote <socket> [--idle <seconds>]`; returns the exit code.
pub fn main(args: &[String]) -> i32 {
    let (socket, idle) = match args {
        [socket] => (socket, None),
        [socket, flag, secs] if flag == IDLE_FLAG && secs.parse::<u64>().is_ok() => (
            socket,
            secs.parse().ok().map(std::time::Duration::from_secs),
        ),
        _ => {
            eprintln!("usage: lean {FLAG} <socket> [{IDLE_FLAG} <seconds>]");
            return 2;
        }
    };
    // spec 042 FR6: the language server's zygote, and every worker it forks (the flag is
    // inherited), maps no transparent huge page: a 2 MiB page made resident the untouched and
    // the purged pages around the blocks a worker uses (a file importing Mathlib: 150 MiB of its
    // worker's anonymous memory).
    if idle.is_none() {
        let _ = nix::sys::prctl::set_thp_disable(true);
    }
    // spec 011 FR32: its preloads, then each worker's import, in processes forked from it
    slean_olean_abi::reader::share_regions();
    // spec 042 FR4: what `lean` sets up before its shell (the packages' native code, the kernel's
    // speculative checks, the IR engine's setup), which every worker forked from here inherits:
    // without it each run checked its declarations one after another.
    crate::aot::set_up();
    slean_frontend::set_up_shell();
    match serve(Path::new(socket), idle) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("slean worker zygote: {e}");
            1
        }
    }
}

/// A worker: its pid and the connection its status goes to (closed when its shim dies).
struct Worker {
    pid: nix::unistd::Pid,
    conn: UnixStream,
    /// spec 042 FR4: the instructions it runs in user space, its threads' included (none where
    /// the machine counts none).
    instructions: Option<perf_event::Counter>,
}

/// What the zygote's loop holds that a worker must not keep.
struct Zygote {
    /// The zygote's socket, where its workers send their imports (spec 042 FR2).
    socket: PathBuf,
    listener: UnixListener,
    /// SIGCHLD, blocked and read here (Linux; elsewhere the loop wakes often while workers run,
    /// reaping them).
    exits: SignalFd,
    sigchld: SigSet,
    workers: Vec<Worker>,
    /// spec 042 FR4: in a fork server's pristine zygote, the import parent of each header (its
    /// imports' names) and its socket. The pristine zygote imports nothing itself.
    parents: Option<std::collections::HashMap<Vec<String>, Parent>>,
    /// In a pristine zygote, the headers asked for once: a header gets its import parent when it
    /// is asked again.
    seen: std::collections::HashSet<Vec<String>>,
    /// The number the next import parent's socket is named with.
    next_parent: usize,
    /// In an import parent, the pristine zygote's socket: where a run goes back to when the
    /// import parent can fork no more runs.
    pristine: Option<PathBuf>,
    /// An import parent that can fork no more runs: its socket removed, it ends once its runs
    /// did.
    retired: bool,
    /// spec 042 FR4: a replica of a fork server's pristine zygote (forked from it, importing
    /// nothing), which forks the runs of headers asked for the first time.
    replica: bool,
    /// spec 042 FR4: in a fork server's pristine zygote, its replicas
    /// ([`replicas::replica_count`] slots), and the slot the next header asked for the first time
    /// goes to.
    replicas: Vec<Option<Parent>>,
    next_replica: usize,
    /// spec 042 FR4: the modules whose parts this zygote built itself since it was forked (a
    /// replica takes no more runs once they are [`replicas::REPLICA_LAG`]).
    built: usize,
    /// spec 042 FR2: in the language server's zygote, the imports its workers made themselves that
    /// it has not made yet ([`Pending`]).
    pending: Pending,
}

/// spec 042 FR2: the imports a language server's workers made themselves, which the zygote makes
/// only before it forks a worker of the same header again: a header opened once (one file, its
/// edits) costs the zygote nothing, where making each one at once held a second import of it
/// beside its worker's for no worker (a Mathlib header's 0.3 GB of anonymous memory).
#[derive(Default)]
struct Pending {
    /// Each import's header (its modules' names, sorted, without `Init`) and the file of its
    /// arguments ([`send_preload`]), oldest first.
    imports: Vec<(Vec<String>, PathBuf)>,
}

impl Pending {
    /// The most imports kept (spec 042 FR2's three; the oldest goes first).
    const MAX: usize = 3;

    /// Keeps the import of `header` whose arguments are in `file`, in place of an earlier one of
    /// the same header.
    fn add(&mut self, header: Vec<String>, file: PathBuf) {
        self.imports.retain(|(h, f)| {
            let same = *h == header;
            if same {
                let _ = std::fs::remove_file(f);
            }
            !same
        });
        self.imports.push((header, file));
        while self.imports.len() > Self::MAX {
            let (_, f) = self.imports.remove(0);
            let _ = std::fs::remove_file(f);
        }
    }

    /// The file of the arguments of the import of `header`, no longer kept here.
    fn take(&mut self, header: &[String]) -> Option<PathBuf> {
        let i = self.imports.iter().position(|(h, _)| h == header)?;
        Some(self.imports.remove(i).1)
    }

    /// Removes every file kept.
    fn clear(&mut self) {
        for (_, f) in self.imports.drain(..) {
            let _ = std::fs::remove_file(f);
        }
    }
}

/// spec 042 FR2: an import's header as [`Pending`] keys it: its modules' names, sorted, without
/// `Init` (which a header without `prelude` imports implicitly).
fn header_of(mut modules: Vec<String>) -> Vec<String> {
    modules.retain(|m| m != "Init");
    modules.sort();
    modules.dedup();
    modules
}

/// Serves workers on `socket` until the watchdog that started the zygote is gone, or, for a fork
/// server (`idle`), until it served none for that long.
/// spec 042 FR4: an import parent of a fork server's pristine zygote: its socket, and when a run
/// was last sent to it.
struct Parent {
    sock: PathBuf,
    pid: nix::unistd::Pid,
    used: std::time::Instant,
    /// The runs sent to it (a replica is replaced once it took [`replicas::REPLICA_RUNS`]).
    runs: usize,
}

/// spec 042 FR4: the most import parents a fork server keeps (each holds its header's import: a
/// Mathlib header's 0.3 GB of its own, the rest shared with the pristine zygote). leap-bench, Dec
/// 18: at 16 a server, repeated builds of batteries in two worktrees kept 38 idle processes and
/// 4.2 GiB of anonymous memory; a header edited again and again needs one.
const MAX_PARENTS: usize = 4;

/// spec 042 FR4: how long an import parent is kept without a run (its pristine zygote is kept
/// `fork_server::IDLE_S`): long enough for the next edit of the file whose header it imported.
const PARENT_IDLE: std::time::Duration = std::time::Duration::from_secs(300);

fn serve(socket: &Path, idle: Option<std::time::Duration>) -> Result<(), String> {
    // The watchdog that started the zygote: the zygote ends once it is gone.
    let parent = nix::unistd::getppid();
    let mut active = std::time::Instant::now();
    // spec 042 FR4: the open files a forked run may hold are the zygote's limit, which outlives the
    // shell that started it (perf-db: a server started under `ulimit -n 256` kept it for every
    // later run): the soft limit raised to the hard one, at most 65,536.
    {
        use nix::sys::resource::{Resource, getrlimit, setrlimit};
        if let Ok((soft, hard)) = getrlimit(Resource::RLIMIT_NOFILE) {
            let want = hard.min(65_536);
            if soft < want {
                let _ = setrlimit(Resource::RLIMIT_NOFILE, want, hard);
            }
        }
    }
    slean_rt::startup::init_fork_server()?;
    // spec 042 FR2: the zygote's imports validate their files on its own thread: worker threads would
    // outlive them and refuse every later fork.
    slean_olean::prevalidate::disable();
    let _ = std::fs::remove_file(socket);
    let listener = UnixListener::bind(socket).map_err(|e| format!("{}: {e}", socket.display()))?;
    let (exits, sigchld) = {
        let mut sigchld = SigSet::empty();
        sigchld.add(Signal::SIGCHLD);
        sigchld
            .thread_block()
            .map_err(|e| format!("sigprocmask: {e}"))?;
        let exits = SignalFd::with_flags(&sigchld, SfdFlags::SFD_CLOEXEC | SfdFlags::SFD_NONBLOCK)
            .map_err(|e| format!("signalfd: {e}"))?;
        (exits, sigchld)
    };
    let mut z = Zygote {
        socket: socket.to_path_buf(),
        listener,
        exits,
        sigchld,
        workers: Vec::new(),
        parents: idle.map(|_| std::collections::HashMap::new()),
        seen: std::collections::HashSet::new(),
        next_parent: 0,
        pristine: None,
        retired: false,
        replica: false,
        replicas: if idle.is_some() {
            (0..replicas::replica_count(
                std::thread::available_parallelism().map_or(1, |n| n.get()),
            ))
                .map(|_| None)
                .collect()
        } else {
            Vec::new()
        },
        next_replica: 0,
        built: 0,
        pending: Pending::default(),
    };
    {
        let mut out = std::io::stdout().lock();
        let _ = writeln!(out, "ready");
        let _ = out.flush();
    }
    loop {
        let (accept, exited, hung_up) = {
            let mut fds = vec![PollFd::new(z.listener.as_fd(), PollFlags::POLLIN)];
            fds.push(PollFd::new(z.exits.as_fd(), PollFlags::POLLIN));
            let first_worker = fds.len();
            fds.extend(
                z.workers
                    .iter()
                    .map(|w| PollFd::new(w.conn.as_fd(), PollFlags::POLLIN)),
            );
            match poll(&mut fds, PollTimeout::from(1000u16)) {
                Ok(_) => {}
                Err(nix::errno::Errno::EINTR) => continue,
                Err(e) => return Err(format!("poll: {e}")),
            }
            // A pristine zygote ends after its import parents and its replicas (the parent-death
            // signal would end their runs).
            let parents_gone = z
                .parents
                .iter()
                .flat_map(|ps| ps.values())
                .chain(z.replicas.iter().flatten())
                .all(|p| nix::sys::signal::kill(p.pid, None).is_err());
            // An import parent (its pristine zygote's socket known) for at most `PARENT_IDLE`.
            let idle = idle.map(|i| {
                if z.pristine.is_some() {
                    i.min(PARENT_IDLE)
                } else {
                    i
                }
            });
            let done = match idle {
                None => nix::unistd::getppid() != parent,
                Some(idle) => {
                    z.workers.is_empty()
                        && (z.retired || active.elapsed() > idle)
                        && (parents_gone || active.elapsed() > idle)
                }
            };
            if done {
                // Its own socket (an import parent's is not the one it was started with), and
                // a pristine zygote's import parents' (they end with it).
                let _ = std::fs::remove_file(&z.socket);
                z.pending.clear();
                for p in z
                    .parents
                    .iter()
                    .flat_map(|p| p.values())
                    .chain(z.replicas.iter().flatten())
                {
                    let _ = std::fs::remove_file(&p.sock);
                }
                return Ok(());
            }
            if !z.workers.is_empty() {
                active = std::time::Instant::now();
            }
            let ready = |f: &PollFd| f.revents().is_some_and(|r| !r.is_empty());
            let hung_up: Vec<nix::unistd::Pid> = z
                .workers
                .iter()
                .zip(&fds[first_worker..])
                .filter(|(_, f)| ready(f))
                .map(|(w, _)| w.pid)
                .collect();
            let exited = first_worker > 1 && ready(&fds[1]);
            (ready(&fds[0]), exited, hung_up)
        };
        // A shim only reads its connection: anything readable there is its end (it died).
        for pid in hung_up {
            let _ = nix::sys::signal::kill(pid, Signal::SIGKILL);
        }
        if exited {
            while let Ok(Some(_)) = z.exits.read_signal() {}
        }
        z.reap();
        if accept {
            active = std::time::Instant::now();
            match z.listener.accept() {
                Ok((conn, _)) => {
                    if let Some(w) = z.start_worker(conn) {
                        z.workers.push(w);
                    }
                    // An import parent forked from the pristine zygote serves its header's runs
                    // until it served none for as long.
                    if z.parents.is_none() && idle.is_some() {
                        active = std::time::Instant::now();
                    }
                }
                Err(e) => eprintln!("slean worker zygote: accept: {e}"),
            }
        }
    }
}

impl Zygote {
    /// Reads a request from `conn` and forks its worker: `None` when it was answered at once
    /// (declined, malformed, sent to an import parent) or the connection failed.
    fn start_worker(&mut self, conn: UnixStream) -> Option<Worker> {
        let mut line = String::new();
        if BufReader::new(&conn).read_line(&mut line).is_err() {
            return None;
        }
        let req: serde_json::Value = match serde_json::from_str(&line) {
            Ok(v) => v,
            Err(e) => {
                answer(
                    &conn,
                    serde_json::json!({ "declined": format!("malformed request: {e}") }),
                );
                return None;
            }
        };
        // spec 042 FR4: a fork server asked to end (another server's start, at the cap of
        // `fork_server::MAX_SERVERS`, or its pristine zygote at its cap of import parents): no
        // new run, and it ends once its runs did (a pristine zygote after its import parents).
        if req.get("shutdown").is_some() {
            let _ = std::fs::remove_file(&self.socket);
            self.retired = true;
            for p in self
                .parents
                .iter()
                .flat_map(|ps| ps.values())
                .chain(self.replicas.iter().flatten())
            {
                crate::fork_server::shut_down(&p.sock);
            }
            answer(&conn, serde_json::json!({ "ok": true }));
            return None;
        }
        // spec 042 FR2: a worker's import, made here too for the workers forked afterwards.
        if let Some(path) = req.get("preload").and_then(|v| v.as_str()) {
            // spec 042 FR4: a fork server's pristine zygote imports nothing, nor do its replicas:
            // the run forked for a header's first run makes its import itself, and the header's
            // import parent, if it is asked again, makes it then.
            if self.parents.is_some() || self.replica {
                let _ = std::fs::remove_file(path);
            } else if let (None, Some(header)) = (
                &self.pristine,
                req.get("header").and_then(|h| h.as_array()).map(|h| {
                    header_of(
                        h.iter()
                            .filter_map(|m| m.as_str().map(String::from))
                            .collect(),
                    )
                }),
            ) {
                // The language server's zygote: made before it forks a worker of the header
                // again ([`Pending`]).
                self.pending.add(header, PathBuf::from(path));
            } else {
                preload(Path::new(path));
            }
            return None;
        }
        let args: Option<Vec<String>> = req.get("args").and_then(|a| {
            a.as_array()?
                .iter()
                .map(|a| a.as_str().map(String::from))
                .collect()
        });
        let (Some(args), Some(cwd), Some(sock)) = (
            args,
            req.get("cwd").and_then(|v| v.as_str()),
            req.get("sock").and_then(|v| v.as_str()),
        ) else {
            answer(
                &conn,
                serde_json::json!({ "declined": "malformed request" }),
            );
            return None;
        };
        let file = args
            .iter()
            .rev()
            .find_map(|u| file_of_arg(u, Path::new(cwd)));
        // spec 042 FR4: a fork server's pristine zygote forks no worker: each header's runs go to
        // an import parent of its own, forked from it once, whose imports are made and frozen
        // there (FR2). A run never meets the state another header's initializers left (spec 011
        // FR32), and none runs fresh for it. A run loading plugins or dynamic libraries (`fresh`)
        // is forked from here: they load before its import (an import parent imported first),
        // with the parts built ahead here shared.
        let fresh = req.get("fresh").and_then(|v| v.as_bool()) == Some(true);
        // spec 015 FR21: the run's native imports, which its import (and so its header's import
        // parent's) runs the initializers of.
        let natives = req
            .get("native_imports")
            .and_then(|v| v.as_str())
            .map(PathBuf::from);
        if self.parents.is_some() && !fresh {
            let header = file
                .as_deref()
                .and_then(slean_lean::env::pack_read::header_key);
            // spec 042 FR4: when the header's direct imports lack parts here, the modules whose
            // parts its imports lack are found first, and when they are many
            // (`replicas::builds_first`: a cold build's first runs, each importing much of
            // Mathlib) built before the run is answered, so that the replica forking it shares
            // them, rather than each replica building its own copy.
            let mut plan = None;
            let mut built_first = false;
            if let (Some(f), Some(imports)) = (file.as_deref(), &header)
                && !slean_lean::env::pack_read::imports_built(imports)
            {
                plan = plan_ahead(f);
                if plan
                    .as_ref()
                    .is_some_and(|p| replicas::builds_first(p.len()))
                {
                    build_plan(plan.take(), Some(f));
                    built_first = true;
                }
            }
            let key = header.map(|mut k| {
                if let Some(n) = &natives {
                    k.push(format!("\0native imports {}", n.display()));
                }
                k
            });
            match key {
                // A header asked for the first time gets no import parent: a replica forks its
                // run, which makes its import itself, which ends with it. A cold `lake build`'s
                // modules each have a header of their own, and an import parent kept for one run
                // held its import for nothing (perf-jit's batteries build at -j 12 kept 21 of
                // them, 4.2 GB of its 6.3 GB peak); a header asked again (an edited file's, a
                // server's next run) gets one, which its later runs share.
                Some(key)
                    if self.parents.as_ref().is_some_and(|p| p.contains_key(&key))
                        || !self.seen.insert(key.clone()) =>
                {
                    let _ = self.to_import_parent(conn, Some(key), natives.as_deref());
                }
                // A header's first run goes to a replica, which forks it: the pristine zygote,
                // whose fork copies the page tables of every part it built, forks none.
                Some(_) if !self.replicas.is_empty() => {
                    let _ = self.to_import_parent(conn, None, None);
                }
                Some(_) => {
                    return self.fork_worker(
                        conn,
                        file.as_deref(),
                        &args,
                        cwd,
                        sock,
                        natives.as_deref(),
                    );
                }
                None => {
                    answer(
                        &conn,
                        serde_json::json!({ "declined": "no header to serve" }),
                    );
                    return None;
                }
            }
            // The run is answered (redirected) before the parts it imports are built here: an
            // import parent or a replica builds what it lacks itself, and this zygote's memo is
            // kept up to date for the ones forked later (perf-daemon, Dec 18: 155 s of a cold
            // Mathlib build's 868 s were these builds, on this one thread).
            if !built_first {
                match plan {
                    Some(p) => build_plan(Some(p), file.as_deref()),
                    None => file.as_deref().map_or(0, build_ahead),
                };
            }
            return None;
        }
        self.fork_worker(conn, file.as_deref(), &args, cwd, sock, natives.as_deref())
    }

    /// spec 042 FR3: forks the worker of the run `conn` asked for (`args` in `cwd`, its streams
    /// on `sock`), the modules its `file` imports built ahead from their packs here first, where
    /// every later worker shares them (a replica that built the parts of
    /// [`replicas::REPLICA_LAG`] modules takes no more runs).
    fn fork_worker(
        &mut self,
        conn: UnixStream,
        file: Option<&Path>,
        args: &[String],
        cwd: &str,
        sock: &str,
        natives: Option<&Path>,
    ) -> Option<Worker> {
        if let Some(f) = file {
            // spec 042 FR2: the import a worker of this header made itself, made here first, for
            // this worker and the ones after it.
            if !self.pending.imports.is_empty()
                && let Some(args) = slean_lean::env::pack_read::header_key(f)
                    .and_then(|h| self.pending.take(&header_of(h)))
            {
                preload(&args);
            }
            self.built += build_ahead(f);
        }
        // spec 042 FR4: the worker waits until its instructions are counted (a counter opened on
        // it counts only the threads it starts afterwards).
        let counted = nix::unistd::pipe().ok();
        match slean_rt::task::fork_runtime() {
            Err(e) => {
                // spec 042 FR4: an import parent whose import left threads behind (a cold
                // import's decode pools) can fork no run: it sends the run back to the pristine
                // zygote, which forks a fresh import parent (the import warm by then), and
                // retires.
                if let Some(pristine) = &self.pristine {
                    answer(
                        &conn,
                        serde_json::json!({ "redirect": pristine.to_string_lossy() }),
                    );
                    let _ = std::fs::remove_file(&self.socket);
                    self.retired = true;
                    return None;
                }
                answer(&conn, serde_json::json!({ "declined": e }));
                None
            }
            Ok(0) => {
                if let Some((r, w)) = counted {
                    drop(w);
                    let mut b = [0u8; 1];
                    let _ = nix::unistd::read(&r, &mut b);
                }
                // The worker: none of the zygote's descriptors, and SIGCHLD as a fresh process has
                // it. It never returns to the loop, so closing them by number is final.
                let _ = nix::unistd::close(self.listener.as_raw_fd());
                let _ = nix::unistd::close(self.exits.as_raw_fd());
                for w in &self.workers {
                    let _ = nix::unistd::close(w.conn.as_raw_fd());
                    if let Some(c) = &w.instructions {
                        let _ = nix::unistd::close(c.as_raw_fd());
                    }
                }
                let _ = nix::unistd::close(conn.as_raw_fd());
                {
                    let _ = self.sigchld.thread_unblock();
                    let _ = nix::sys::prctl::set_pdeathsig(Signal::SIGKILL);
                }
                slean_lean::compiler_ir::compiler::init_attr::set_native_imports(natives);
                std::process::exit(run_worker(
                    &args,
                    Path::new(cwd),
                    Path::new(sock),
                    &self.socket,
                ))
            }
            Ok(pid) => {
                // spec 042 FR4: its instructions:u, from before it runs on (it waits for the
                // counter) to its exit, its threads' included: what `perf stat` counts of a `lean`
                // that runs by itself, which counts only the shim of a served one.
                let instructions =
                    perf_event::Builder::new(perf_event::events::Hardware::INSTRUCTIONS)
                        .observe_pid(pid)
                        .any_cpu()
                        .inherit(true)
                        .exclude_kernel(true)
                        .exclude_hv(true)
                        .enabled(true)
                        .build()
                        .ok();
                if let Some((r, w)) = counted {
                    drop(r);
                    let _ = nix::unistd::write(&w, &[1]);
                }
                answer(&conn, serde_json::json!({ "pid": pid }));
                // spec 042 FR4: a replica that built the parts of `replicas::REPLICA_LAG` modules
                // itself takes no more runs, and ends once its runs did: the pristine zygote
                // forks a fresh one.
                if self.replica && !replicas::takes_runs(self.built) {
                    let _ = std::fs::remove_file(&self.socket);
                    self.retired = true;
                }
                Some(Worker {
                    pid: nix::unistd::Pid::from_raw(pid),
                    conn,
                    instructions,
                })
            }
        }
    }

    /// spec 042 FR4: sends the run `conn` asked for to the import parent of its header `key`, or
    /// (`None`, a header asked for the first time) to the next of the replicas, forked from this
    /// pristine zygote first if none serves it (a replica that took [`replicas::REPLICA_RUNS`]
    /// runs ends once its runs did, and a fresh one takes its place): `{"redirect": SOCKET}`.
    fn to_import_parent(
        &mut self,
        conn: UnixStream,
        key: Option<Vec<String>>,
        natives: Option<&Path>,
    ) -> Option<Worker> {
        let slot = match &key {
            None => {
                let slot = self.next_replica % self.replicas.len();
                self.next_replica += 1;
                Some(slot)
            }
            Some(_) => None,
        };
        let parents = self.parents.as_mut()?;
        let live = |p: &Parent| nix::sys::signal::kill(p.pid, None).is_ok() && p.sock.exists();
        let target = match (&key, slot) {
            (Some(k), _) => parents.get_mut(k),
            (None, Some(s)) => self.replicas[s].as_mut(),
            (None, None) => None,
        };
        if let Some(p) = target
            && live(p)
            && (key.is_some() || p.runs < replicas::REPLICA_RUNS)
        {
            p.used = std::time::Instant::now();
            p.runs += 1;
            answer(
                &conn,
                serde_json::json!({ "redirect": p.sock.to_string_lossy() }),
            );
            return None;
        }
        match slot {
            // The replica it replaces takes no more runs and ends once its runs did.
            Some(s) => {
                if let Some(old) = self.replicas[s].take() {
                    crate::fork_server::shut_down(&old.sock);
                }
            }
            // At most `MAX_PARENTS` import parents: the one sent a run longest ago takes no
            // more and ends once its runs did.
            None => {
                parents.retain(|_, p| live(p));
                if parents.len() >= MAX_PARENTS
                    && let Some(k) = parents
                        .iter()
                        .min_by_key(|(_, p)| p.used)
                        .map(|(k, _)| k.clone())
                    && let Some(p) = parents.remove(&k)
                {
                    crate::fork_server::shut_down(&p.sock);
                }
            }
        }
        let stem = self.socket.with_extension("");
        // A replica's socket is named apart from the import parents' (`-r<slot>-<n>`).
        let sock = match slot {
            Some(s) => PathBuf::from(format!("{}-r{s}-{}.sock", stem.display(), self.next_parent)),
            None => PathBuf::from(format!("{}-{}.sock", stem.display(), self.next_parent)),
        };
        self.next_parent += 1;
        let _ = std::fs::remove_file(&sock);
        let listener = match UnixListener::bind(&sock) {
            Ok(l) => l,
            Err(e) => {
                answer(&conn, serde_json::json!({ "declined": e.to_string() }));
                return None;
            }
        };
        match slean_rt::task::fork_runtime() {
            Err(e) => {
                answer(&conn, serde_json::json!({ "declined": e }));
                None
            }
            Ok(0) => {
                // The import parent: its own socket, no worker and no import parent of the
                // pristine zygote's; it ends with it (the parent-death signal).
                let _ = nix::unistd::close(self.listener.as_raw_fd());
                for w in std::mem::take(&mut self.workers) {
                    let _ = nix::unistd::close(w.conn.as_raw_fd());
                    std::mem::forget(w.conn);
                }
                let _ = nix::unistd::close(conn.as_raw_fd());
                std::mem::forget(conn);
                let old = std::mem::replace(&mut self.listener, listener);
                std::mem::forget(old);
                self.pristine = Some(std::mem::replace(&mut self.socket, sock));
                self.parents = None;
                self.replica = slot.is_some();
                self.built = 0;
                self.replicas = Vec::new();
                // An import parent imports its header with its runs' native imports.
                if slot.is_none() {
                    slean_lean::compiler_ir::compiler::init_attr::set_native_imports(natives);
                }
                let _ = nix::sys::prctl::set_pdeathsig(Signal::SIGKILL);
                None
            }
            Ok(pid) => {
                drop(listener);
                answer(
                    &conn,
                    serde_json::json!({ "redirect": sock.to_string_lossy() }),
                );
                let p = Parent {
                    sock,
                    pid: nix::unistd::Pid::from_raw(pid),
                    used: std::time::Instant::now(),
                    runs: 1,
                };
                match (key, slot) {
                    (Some(k), _) => {
                        if let Some(ps) = self.parents.as_mut() {
                            ps.insert(k, p);
                        }
                    }
                    (None, Some(s)) => self.replicas[s] = Some(p),
                    (None, None) => {}
                }
                None
            }
        }
    }

    /// Answers the requests whose workers exited with their status, and what they used (spec 042
    /// FR4: the CPU time and peak memory of the worker, `SLEAN_LOG=zygote` in its shim).
    fn reap(&mut self) {
        use nix::sys::resource::{UsageWho, getrusage};
        use nix::sys::wait::{WaitPidFlag, WaitStatus, waitpid};
        loop {
            // The children's usage before and after one is reaped: that child's.
            let before = getrusage(UsageWho::RUSAGE_CHILDREN).ok();
            let (pid, mut v) = match waitpid(None, Some(WaitPidFlag::WNOHANG)) {
                Ok(WaitStatus::Exited(pid, code)) => (pid, serde_json::json!({ "code": code })),
                Ok(WaitStatus::Signaled(pid, sig, _)) => {
                    (pid, serde_json::json!({ "signal": sig as i32 }))
                }
                Ok(WaitStatus::StillAlive) | Err(nix::errno::Errno::ECHILD) => return,
                Err(nix::errno::Errno::EINTR) | Ok(_) => continue,
                Err(e) => {
                    eprintln!("slean worker zygote: waitpid: {e}");
                    return;
                }
            };
            if let (Some(b), Ok(a)) = (before, getrusage(UsageWho::RUSAGE_CHILDREN)) {
                let us =
                    |t: nix::sys::time::TimeVal| t.tv_sec() * 1_000_000 + i64::from(t.tv_usec());
                v["user_us"] = (us(a.user_time()) - us(b.user_time())).into();
                v["sys_us"] = (us(a.system_time()) - us(b.system_time())).into();
                v["maxrss_kb"] = a.max_rss().into();
            }
            if let Some(k) = self.workers.iter().position(|w| w.pid == pid) {
                let mut w = self.workers.swap_remove(k);
                // Only a count the machine kept the whole time (a counter it shared with other
                // processes' counts only part of it).
                if let Some(c) = w
                    .instructions
                    .as_mut()
                    .and_then(|c| c.read_count_and_time().ok())
                    && c.time_running > 0
                    && c.time_running == c.time_enabled
                {
                    v["instructions"] = c.count.into();
                }
                answer(&w.conn, v);
            }
        }
    }
}

/// In a worker: its standard streams on two connections to its shim's socket, then
/// `lean <args>` in the shim's directory.
fn run_worker(args: &[String], cwd: &Path, sock: &Path, zygote: &Path) -> i32 {
    let connect = |tag: &[u8]| -> std::io::Result<UnixStream> {
        let mut s = UnixStream::connect(sock)?;
        s.write_all(tag)?;
        Ok(s)
    };
    let (Ok(io), Ok(err)) = (connect(b"o"), connect(b"e")) else {
        return 1;
    };
    if nix::unistd::dup2_stdin(&io).is_err()
        || nix::unistd::dup2_stdout(&io).is_err()
        || nix::unistd::dup2_stderr(&err).is_err()
    {
        return 1;
    }
    drop((io, err));
    if std::env::set_current_dir(cwd).is_err() {
        return 1;
    }
    // spec 042 FR2: an import the worker makes itself (not one the zygote froze) is sent to the
    // zygote, which makes it too for the workers it forks afterwards.
    let zygote = zygote.to_path_buf();
    slean_lean::elab::import::set_preload_hook(Box::new(move |args| send_preload(&zygote, args)));
    // spec 011 FR32: the file's header must hold every module whose initializers ran in the zygote
    // (an import it made for another file): otherwise the file would see what they did to
    // process-wide state (a package's `IO.Ref`s), and the worker ends at once for its shim to run
    // it fresh. Once the header is covered, the shim needs no restart.
    let sock = sock.to_path_buf();
    slean_lean::elab::import::set_import_hook(Box::new(move |env| {
        if slean_lean::compiler_ir::compiler::init_attr::foreign_inits_of(env).is_some() {
            // At once (`IO.Process.forceExit`): the stream locks `exit`'s flush takes are held by
            // the thread reading the worker's input, and nothing the worker wrote is owed to its
            // client.
            slean_rt::io::lean_io_force_exit(RUN_FRESH);
        }
        if let Ok(mut s) = UnixStream::connect(&sock) {
            let _ = s.write_all(COVERED);
        }
    }));
    slean_rt::startup::run_shell(&crate::proof_cache_flag(args.to_vec()))
}

/// The exit code of a worker whose header lacks a module whose initializers ran in the zygote
/// (spec 011 FR32): its shim runs the worker fresh, its input so far replayed.
const RUN_FRESH: u8 = 75;

/// The tag of the connection a worker makes to its shim once its header holds every module whose
/// initializers ran in the zygote: the shim forgets the input it kept for a restart.
const COVERED: &[u8] = b"c";

fn answer(mut conn: &UnixStream, v: serde_json::Value) {
    let _ = writeln!(conn, "{v}");
    let _ = conn.flush();
}

/// `lean --worker <rest>` started with the zygote's socket in [`ENV`]: asks the zygote for the
/// worker and relays its standard streams until it ends; `Some(exit code)` once it did, `None`
/// when there is no zygote to ask or it declined (the caller runs the worker itself: nothing was
/// read from its standard input yet).
pub fn shim(args: &[String]) -> Option<i32> {
    let zygote = std::env::var_os(ENV)?;
    shim_with(Path::new(&zygote), args, false)
}

/// [`shim`] with the zygote's socket `zygote` (a fork server's too, spec 042 FR4).
/// spec 015 FR21: the variable naming a run's native imports, sent with the run to the fork server
/// (spec 042 FR4) rather than naming its server.
pub const NATIVE_IMPORTS: &str = "SLEAN_INTERNAL_NATIVE_IMPORTS";

pub fn shim_with(zygote: &Path, args: &[String], fresh: bool) -> Option<i32> {
    let cwd = std::env::current_dir().ok()?;
    let sock = own_socket_path(zygote);
    let _ = std::fs::remove_file(&sock);
    let listener = UnixListener::bind(&sock).ok()?;
    let _cleanup = RemoveOnDrop(sock.clone());
    let mut control = UnixStream::connect(zygote).ok()?;
    let mut req = serde_json::json!({
        "args": args,
        "cwd": cwd.to_string_lossy(),
        "sock": sock.to_string_lossy(),
    });
    // spec 042 FR4: a run loading plugins or dynamic libraries is forked from a fork server's
    // pristine zygote, never sent to an import parent.
    if fresh {
        req["fresh"] = true.into();
    }
    if let Some(n) = std::env::var_os(NATIVE_IMPORTS) {
        req["native_imports"] = n.to_string_lossy().into_owned().into();
    }
    writeln!(control, "{req}").ok()?;
    let mut control = BufReader::new(control);
    let mut line = String::new();
    control.read_line(&mut line).ok()?;
    let mut first: serde_json::Value = serde_json::from_str(&line).ok()?;
    // spec 042 FR4: a fork server's pristine zygote sends the run to its header's import parent
    // or a replica, and an import parent that can fork no more runs sends it back (a few hops at
    // most); one that ended meanwhile (a replica that took its last run, its socket removed) sends
    // the run back to the pristine zygote, which forks a fresh one.
    for _ in 0..4 {
        let Some(to) = first.get("redirect").and_then(|v| v.as_str()) else {
            break;
        };
        let mut c = UnixStream::connect(to)
            .or_else(|_| UnixStream::connect(zygote))
            .ok()?;
        writeln!(c, "{req}").ok()?;
        control = BufReader::new(c);
        line.clear();
        control.read_line(&mut line).ok()?;
        first = serde_json::from_str(&line).ok()?;
    }
    first.get("pid")?.as_i64()?;
    let (status, journal) = relay(listener, control);
    // spec 011 FR32: a worker whose header the zygote's imports did not let it check ended before
    // anything but its header's import: it runs again, fresh, on the input it had read.
    match journal {
        Some(input) if status == i32::from(RUN_FRESH) => Some(run_fresh(args, &input)),
        _ => Some(status),
    }
}

/// `lean <args>` as a process of its own (not forked from the zygote): `input` first on its
/// standard input, then the shim's, and its standard output and error the shim's; its exit code.
fn run_fresh(args: &[String], input: &[u8]) -> i32 {
    use std::process::{Command, Stdio};
    let Ok(exe) = std::env::current_exe() else {
        return 1;
    };
    let mut cmd = Command::new(exe);
    cmd.args(args).env_remove(ENV).stdin(Stdio::piped());
    // spec 042 FR4: a fork server's run that runs fresh runs without the server.
    cmd.env(crate::fork_server::OFF, "1");
    let Ok(mut child) = cmd.spawn() else {
        return 1;
    };
    let Some(mut stdin) = child.stdin.take() else {
        return 1;
    };
    let input = input.to_vec();
    // The worker's input: what the first one read, then the shim's own, until either ends.
    std::thread::spawn(move || {
        if stdin.write_all(&input).is_ok() {
            let _ = std::io::copy(&mut std::io::stdin().lock(), &mut stdin);
        }
    });
    match child.wait() {
        Ok(st) => st.code().unwrap_or_else(|| {
            128 + std::os::unix::process::ExitStatusExt::signal(&st).unwrap_or(9)
        }),
        Err(_) => 1,
    }
}

/// The shim's socket: next to the zygote's, named after this process.
fn own_socket_path(zygote: &Path) -> PathBuf {
    let dir = zygote.parent().unwrap_or(Path::new("/tmp"));
    dir.join(format!("slean-worker-{}.sock", std::process::id()))
}

/// Removes a file when dropped.
struct RemoveOnDrop(PathBuf);

impl Drop for RemoveOnDrop {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// The shim's relay: its stdin to the worker's first connection, that connection to its stdout,
/// the second to its stderr, until the zygote tells how the worker ended and both connections
/// are drained; the worker's exit code (128 + its signal when killed), and the input the worker
/// read, kept until the worker said its header was covered ([`COVERED`]).
fn relay(listener: UnixListener, mut control: BufReader<UnixStream>) -> (i32, Option<Vec<u8>>) {
    let mut journal: Option<Vec<u8>> = Some(Vec::new());
    let mut io: Option<UnixStream> = None;
    let mut err: Option<UnixStream> = None;
    let mut stdin_open = true;
    let mut status: Option<i32> = None;
    let mut buf = vec![0u8; 1 << 16];
    let stdin = std::io::stdin();
    loop {
        // Done once the worker's status is known and its streams are drained (or never came).
        if status.is_some() && io.is_none() && err.is_none() {
            break;
        }
        let mut fds = vec![
            PollFd::new(listener.as_fd(), PollFlags::POLLIN),
            PollFd::new(control.get_ref().as_fd(), PollFlags::POLLIN),
        ];
        let io_at = io.as_ref().map(|s| {
            fds.push(PollFd::new(s.as_fd(), PollFlags::POLLIN));
            fds.len() - 1
        });
        let err_at = err.as_ref().map(|s| {
            fds.push(PollFd::new(s.as_fd(), PollFlags::POLLIN));
            fds.len() - 1
        });
        let stdin_at = (stdin_open && io.is_some()).then(|| {
            fds.push(PollFd::new(stdin.as_fd(), PollFlags::POLLIN));
            fds.len() - 1
        });
        // Once the status is known, the streams get a moment to drain, not forever.
        let timeout = if status.is_some() { 1000u16 } else { 60_000 };
        match poll(&mut fds, PollTimeout::from(timeout)) {
            Ok(0) if status.is_some() => break,
            Ok(_) => {}
            Err(nix::errno::Errno::EINTR) => continue,
            Err(_) => break,
        }
        let ready = |i: usize| fds[i].revents().is_some_and(|r| !r.is_empty());
        let (accept, control_ready) = (ready(0), ready(1));
        let (io_ready, err_ready, stdin_ready) = (
            io_at.is_some_and(ready),
            err_at.is_some_and(ready),
            stdin_at.is_some_and(ready),
        );
        drop(fds);
        if accept && let Ok((mut s, _)) = listener.accept() {
            let mut tag = [0u8; 1];
            if s.read_exact(&mut tag).is_ok() {
                match &tag {
                    b"o" => io = Some(s),
                    b"e" => err = Some(s),
                    t if t == COVERED => journal = None,
                    _ => {}
                }
            }
        }
        if control_ready {
            let mut line = String::new();
            match control.read_line(&mut line) {
                Ok(0) | Err(_) => {
                    // The zygote is gone without a status: the worker died with it.
                    status.get_or_insert(128 + Signal::SIGKILL as i32);
                }
                Ok(_) => {
                    if let Ok(v) = serde_json::from_str::<serde_json::Value>(&line) {
                        if let Some(u) = v.get("user_us").and_then(|u| u.as_i64()) {
                            let n = |k: &str| v.get(k).and_then(|x| x.as_i64()).unwrap_or(0);
                            // spec 042 FR4: and its instructions:u, where the machine counts them.
                            let instructions = v
                                .get("instructions")
                                .and_then(|x| x.as_u64())
                                .map(|i| format!(", {i} instructions:u"))
                                .unwrap_or_default();
                            slean_base::logln!(
                                "zygote",
                                "worker used {:.3} s user, {:.3} s system, peak {} KB{instructions}",
                                u as f64 / 1e6,
                                n("sys_us") as f64 / 1e6,
                                n("maxrss_kb")
                            );
                        }
                        if let Some(c) = v.get("code").and_then(|c| c.as_i64()) {
                            status = Some(c as i32);
                        } else if let Some(s) = v.get("signal").and_then(|s| s.as_i64()) {
                            status = Some(128 + s as i32);
                        }
                    }
                }
            }
        }
        if io_ready && let Some(s) = io.as_mut() {
            match s.read(&mut buf) {
                Ok(0) | Err(_) => io = None,
                Ok(n) => {
                    let mut out = std::io::stdout().lock();
                    if out.write_all(&buf[..n]).and_then(|_| out.flush()).is_err() {
                        io = None;
                    }
                }
            }
        }
        if err_ready && let Some(s) = err.as_mut() {
            match s.read(&mut buf) {
                Ok(0) | Err(_) => err = None,
                Ok(n) => {
                    let mut e = std::io::stderr().lock();
                    let _ = e.write_all(&buf[..n]).and_then(|_| e.flush());
                }
            }
        }
        if stdin_ready && let Some(s) = io.as_mut() {
            match stdin.lock().read(&mut buf) {
                Ok(0) | Err(_) => {
                    // The watchdog closed the worker's stdin: so does the worker see it.
                    stdin_open = false;
                    let _ = s.shutdown(std::net::Shutdown::Write);
                }
                Ok(n) => {
                    if let Some(j) = journal.as_mut() {
                        j.extend_from_slice(&buf[..n]);
                    }
                    if s.write_all(&buf[..n]).is_err() {
                        stdin_open = false;
                    }
                }
            }
        }
    }
    (status.unwrap_or(1), journal)
}

#[cfg(test)]
mod tests {
    /// spec 042 FR1: a worker started without the zygote's socket runs itself (the shim declines
    /// before touching its standard streams).
    #[test]
    fn worker_zygote_shim_needs_a_zygote() {
        if std::env::var_os(super::ENV).is_none() {
            assert_eq!(
                super::shim(&["--worker".into(), "file:///x.lean".into()]),
                None
            );
        }
        // A socket nothing listens on: declined too.
        let dir = std::env::temp_dir().join(format!("slean-zygote-test-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let missing = dir.join("no-zygote.sock");
        assert_eq!(
            super::shim_with(&missing, &["--worker".into()], false),
            None
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 042 FR2: the language server's zygote keeps a worker's import for the next worker of
    /// the same header (its modules, in any order, `Init` or not), one per header, the oldest
    /// dropped past three, each dropped one's file removed.
    #[test]
    fn a_worker_s_import_waits_for_the_next_worker_of_its_header() {
        use super::{Pending, header_of};
        let dir = std::env::temp_dir().join(format!("slean-pending-test-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let file = |n: &str| {
            let f = dir.join(n);
            std::fs::write(&f, b"x").unwrap();
            f
        };
        let h = |ms: &[&str]| header_of(ms.iter().map(|m| m.to_string()).collect());
        let mut p = Pending::default();
        let a1 = file("a1");
        p.add(h(&["Init", "Mathlib"]), a1.clone());
        // Another worker of the same header: its file replaces the first.
        let a2 = file("a2");
        p.add(h(&["Mathlib"]), a2.clone());
        assert!(!a1.exists());
        let (b, c, d) = (file("b"), file("c"), file("d"));
        p.add(h(&["B", "A"]), b.clone());
        p.add(h(&["C"]), c.clone());
        // A fourth header: the oldest (Mathlib's) goes.
        p.add(h(&["D"]), d.clone());
        assert!(!a2.exists());
        assert_eq!(p.take(&h(&["Mathlib"])), None);
        assert_eq!(p.take(&h(&["A", "B", "Init"])), Some(b.clone()));
        assert_eq!(p.take(&h(&["A", "B"])), None);
        p.clear();
        assert!(!c.exists() && !d.exists() && b.exists());
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// In a worker: the arguments of an import it made itself, saved to a file (a compacted region,
/// as a module's data is) that the zygote reads, and the zygote asked to make it too.
fn send_preload(zygote: &Path, args: lean_obj::Obj) {
    let dir = zygote.parent().unwrap_or(Path::new("/tmp"));
    let file = dir.join(format!("slean-worker-import-{}.olean", std::process::id()));
    let header = slean_lean::elab::import::import_args_modules(&args);
    if !save_import(&file, args) {
        return;
    }
    if let Ok(mut c) = UnixStream::connect(zygote) {
        let req = serde_json::json!({ "preload": file.to_string_lossy(), "header": header });
        let _ = writeln!(c, "{req}");
    }
}

/// The arguments of an import (`preload_import`'s) saved to `file`, a compacted region as a
/// module's data is: whether it was written.
pub(crate) fn save_import(file: &Path, args: lean_obj::Obj) -> bool {
    use lean_types::init::prelude::NameApi as _;
    use lean_types::init::system::file_path::FilePathApi as _;
    let fname = lean_types::init::system::file_path::FilePath::mk(lean_obj::LString::new(
        &file.to_string_lossy(),
    ));
    // The region writer takes any object graph without closures: `ModuleData` names its type only.
    let data = lean_types::lean::environment::ModuleData::from_obj(args);
    slean_lean::env::module_data::save_module_data(
        &fname,
        &lean_types::init::prelude::Name::anonymous(),
        &data,
    )
    .is_ok()
}

/// In the zygote: the import a worker's file describes (see [`send_preload`]), made, frozen and
/// kept (slean-elab's `preload_import`). The file's region stays mapped, as the environment holds
/// its objects; the file itself is removed.
pub(crate) fn preload(file: &Path) {
    use lean_types::init::system::file_path::FilePathApi as _;
    let fname = lean_types::init::system::file_path::FilePath::mk(lean_obj::LString::new(
        &file.to_string_lossy(),
    ));
    let read = slean_lean::env::module_data::read_module_data(&fname);
    let _ = std::fs::remove_file(file);
    let Ok(read) = read else {
        return;
    };
    let args = lean_types::ProdApi::fst(&read).clone().into_obj();
    if let Err(e) = slean_lean::elab::import::preload_import(args) {
        eprintln!(
            "slean worker zygote: importing a worker's header: {}",
            slean_init::system::init::system::io_error::to_string(e).as_str()
        );
    }
    // An import ends with initializers' execution off (`withImporting`): the workers forked
    // afterwards import with it on, as `lean` sets it up.
    slean_lean::data::util::importing_flag::enable_initializers_execution();
}

/// spec 042 FR3: the modules `file` imports, built ahead from their packs in this zygote (pure
/// data: no environment, no initializer), where every worker forked afterwards shares them: the
/// number of modules built (none when they could not be).
fn build_ahead(file: &Path) -> usize {
    build_plan(plan_ahead(file), Some(file))
}

/// spec 042 FR3: the modules `file` imports whose parts this zygote lacks, found (nothing built):
/// `None` when they cannot be.
fn plan_ahead(file: &Path) -> Option<slean_lean::env::pack_read::Preload> {
    slean_lean::env::pack_read::plan_file(file)
        .map_err(|e| {
            slean_base::logln!(
                "zygote",
                "preloading {}: {}",
                file.display(),
                slean_init::system::init::system::io_error::to_string(e).as_str()
            )
        })
        .ok()
}

/// spec 042 FR3: builds the parts `plan` found of `file`'s imports here, where every worker
/// forked afterwards shares them: the number of modules built.
fn build_plan(plan: Option<slean_lean::env::pack_read::Preload>, file: Option<&Path>) -> usize {
    let (Some(plan), Some(file)) = (plan, file) else {
        return 0;
    };
    let t = std::time::Instant::now();
    match plan.build() {
        Ok(n) => {
            slean_base::logln!(
                "zygote",
                "preloaded {n} modules of {} in {:.2} s",
                file.display(),
                t.elapsed().as_secs_f64()
            );
            n
        }
        Err(e) => {
            slean_base::logln!(
                "zygote",
                "preloading {}: {}",
                file.display(),
                slean_init::system::init::system::io_error::to_string(e).as_str()
            );
            0
        }
    }
}

/// The local path of a `file://` URI (percent-escapes decoded), as the watchdog names a worker's
/// file.
/// The file a worker's last argument names: a language server worker's `file://` URI, or a
/// fork server run's `.lean` path (spec 042 FR4) relative to its directory `cwd`.
fn file_of_arg(arg: &str, cwd: &Path) -> Option<PathBuf> {
    if arg.starts_with("file://") {
        return file_of_uri(arg);
    }
    let path = cwd.join(arg);
    (arg.ends_with(".lean") && path.is_file()).then_some(path)
}

fn file_of_uri(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    let bytes = rest.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let Ok(b) = u8::from_str_radix(std::str::from_utf8(&bytes[i + 1..i + 3]).ok()?, 16)
        {
            out.push(b);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    let path = PathBuf::from(String::from_utf8(out).ok()?);
    path.is_file().then_some(path)
}
