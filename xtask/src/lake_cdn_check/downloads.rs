//! Step 13 (spec 035 FR39): whatever the server does with a download, a build is right. A server on this
//! machine gives each of the channel's files wrong in each of a dozen ways: every time, or the first time
//! only. The build must be what stock Lake's is, the damage must not stay in the cache, and where a second
//! try can get the right file, the dependency must come from the channel after all.

pub(super) mod another_slean;
pub(super) mod cache_get;
pub(super) mod own_directories;
pub(super) mod own_names;
pub(super) mod update_hook;

use super::{command_in, comparable, copy_tree, git, run_in, write};
use std::collections::BTreeMap;
use std::io::{Read as _, Write as _};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// What the server does instead of giving a file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fault {
    /// An error status.
    Status(u16),
    /// `200`, and nothing in it.
    Empty,
    /// `200`, and a page for people: a network that asks for a login.
    Page,
    /// The right length, one byte another.
    OneByte,
    /// What the channel had at another time: a file that is right in itself, of other sources.
    Old,
    /// An index that is right in itself, but names another package's files for this one's.
    Swapped,
    /// Its first half, said to be the whole.
    Half,
    /// Its first half of the length said, then the connection closed.
    Cut,
    /// The connection closed before any answer.
    Dropped,
    /// Its first half, then nothing more on an open connection.
    Stalled,
    /// Cut, and what is asked from there on answered with the file's start.
    WrongRange,
    /// Cut, by a server that knows no ranges: it sends the whole again.
    NoRanges,
}

/// Every fault, and whether a second try gets the right file when the server fails once only.
const FAULTS: [Fault; 13] = [
    Fault::Status(404),
    Fault::Status(503),
    Fault::Empty,
    Fault::Page,
    Fault::OneByte,
    Fault::Old,
    Fault::Swapped,
    Fault::Half,
    Fault::Cut,
    Fault::Dropped,
    Fault::Stalled,
    Fault::WrongRange,
    Fault::NoRanges,
];

/// The files of a channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum File {
    Index,
    Object,
    LakeFiles,
}

fn file_of(name: &str) -> Option<File> {
    match name {
        "index.json" => Some(File::Index),
        n if n.ends_with(".lake.tar.zst") => Some(File::LakeFiles),
        n if n.ends_with(".slean") => Some(File::Object),
        _ => None,
    }
}

/// A channel's directory, what it had at another time, and one whose index is [`Fault::Swapped`].
pub(super) struct Channel {
    pub(super) now: PathBuf,
    pub(super) old: PathBuf,
    pub(super) swapped: PathBuf,
}

/// The server: `now`'s files, but for its fault.
struct Server {
    port: u16,
    state: Arc<State>,
}

struct State {
    now: BTreeMap<String, Vec<u8>>,
    old: BTreeMap<String, Vec<u8>>,
    swapped: BTreeMap<String, Vec<u8>>,
    /// The file given wrong, how, and how many times (`usize::MAX`: always).
    fault: Mutex<Option<(File, Fault, usize)>>,
    /// How long it waits between two pieces of 2 KiB.
    pace: Duration,
    /// For each file, the bytes sent of it.
    sent: Mutex<BTreeMap<String, u64>>,
    stop: AtomicBool,
}

fn files_in(dir: &Path) -> Result<BTreeMap<String, Vec<u8>>, String> {
    let mut out = BTreeMap::new();
    for e in std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        let bytes = std::fs::read(e.path()).map_err(|e| e.to_string())?;
        out.insert(e.file_name().to_string_lossy().into_owned(), bytes);
    }
    Ok(out)
}

impl Server {
    fn start(
        channel: &Channel,
        fault: Option<(File, Fault, usize)>,
        pace: Duration,
    ) -> Result<Server, String> {
        let listener = TcpListener::bind("127.0.0.1:0").map_err(|e| format!("a server: {e}"))?;
        let port = listener.local_addr().map_err(|e| e.to_string())?.port();
        let state = Arc::new(State {
            now: files_in(&channel.now)?,
            old: files_in(&channel.old)?,
            swapped: files_in(&channel.swapped)?,
            fault: Mutex::new(fault),
            pace,
            sent: Mutex::new(BTreeMap::new()),
            stop: AtomicBool::new(false),
        });
        let own = state.clone();
        slean_base::thread::spawn(move || {
            for c in listener.incoming() {
                if own.stop.load(Ordering::Relaxed) {
                    return;
                }
                let state = own.clone();
                if let Ok(c) = c {
                    slean_base::thread::spawn(move || drop(state.answer(c)));
                }
            }
        });
        Ok(Server { port, state })
    }

    fn url(&self) -> String {
        format!("http://127.0.0.1:{}/channel", self.port)
    }

    /// From here on it gives every file right.
    fn heal(&self) {
        *self.state.fault.lock().unwrap() = None;
    }

    fn sent(&self) -> BTreeMap<String, u64> {
        self.state.sent.lock().unwrap().clone()
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        self.state.stop.store(true, Ordering::Relaxed);
        let _ = TcpStream::connect(("127.0.0.1", self.port));
    }
}

impl State {
    /// The fault of this request of `file`, taken from the count of those left.
    fn next_fault(&self, file: File) -> Option<Fault> {
        let mut fault = self.fault.lock().unwrap();
        let (of, how, left) = fault.as_mut()?;
        if *of != file || *left == 0 {
            return None;
        }
        *left = left.saturating_sub(usize::from(*left != usize::MAX));
        Some(*how)
    }

    fn answer(&self, mut c: TcpStream) -> std::io::Result<()> {
        let mut head = Vec::new();
        let mut buf = [0u8; 1024];
        while !head.windows(4).any(|w| w == b"\r\n\r\n") {
            let n = c.read(&mut buf)?;
            if n == 0 {
                return Ok(());
            }
            head.extend_from_slice(&buf[..n]);
        }
        let head = String::from_utf8_lossy(&head).into_owned();
        let name = head
            .split_whitespace()
            .nth(1)
            .and_then(|p| p.rsplit('/').next())
            .unwrap_or_default()
            .to_string();
        let from: usize = head
            .lines()
            .find_map(|l| {
                l.to_ascii_lowercase()
                    .strip_prefix("range: bytes=")
                    .map(str::to_string)
            })
            .and_then(|r| r.trim().trim_end_matches('-').parse().ok())
            .unwrap_or(0);
        // (An index of another time names files of its own, which are still there.)
        let right = [&self.now, &self.old, &self.swapped]
            .into_iter()
            .find_map(|files| files.get(&name));
        let (Some(right), Some(file)) = (right, file_of(&name)) else {
            return write!(c, "HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\n\r\n");
        };
        let fault = self.next_fault(file);
        let mut bytes = right.clone();
        match fault {
            Some(Fault::Status(code)) => {
                return write!(c, "HTTP/1.1 {code} No\r\nContent-Length: 2\r\n\r\nno");
            }
            Some(Fault::Dropped) => return Ok(()),
            Some(Fault::Empty) => bytes.clear(),
            Some(Fault::Page) => {
                bytes = b"<!DOCTYPE html><html><body>Please log in.</body></html>\n".to_vec();
            }
            Some(Fault::OneByte) => {
                let at = bytes.len() / 2;
                bytes[at] ^= 1;
            }
            Some(f @ (Fault::Old | Fault::Swapped)) => {
                let from = if f == Fault::Old {
                    &self.old
                } else {
                    &self.swapped
                };
                let other = from.iter().find(|(n, _)| file_of(n) == Some(file));
                bytes = other.map(|(_, b)| b.clone()).unwrap_or_default();
            }
            Some(Fault::Half) => bytes.truncate(right.len() / 2),
            _ => {}
        }
        let ranges = fault != Some(Fault::NoRanges);
        let from = if ranges { from } else { 0 };
        if from > 0 && from >= bytes.len() {
            let len = bytes.len();
            return write!(
                c,
                "HTTP/1.1 416 Range Not Satisfiable\r\nContent-Range: bytes */{len}\r\nContent-Length: 0\r\n\r\n"
            );
        }
        let (len, rest) = (bytes.len(), bytes.len() - from);
        if from > 0 {
            write!(
                c,
                "HTTP/1.1 206 Partial Content\r\nContent-Range: bytes {from}-{}/{len}\r\nContent-Length: {rest}\r\n\r\n",
                len - 1
            )?;
        } else {
            write!(c, "HTTP/1.1 200 OK\r\nContent-Length: {len}\r\n\r\n")?;
        }
        let body = match fault {
            Some(Fault::WrongRange) if from > 0 => &bytes[..rest],
            _ => &bytes[from..],
        };
        let cut = matches!(
            fault,
            Some(Fault::Cut | Fault::Stalled | Fault::WrongRange | Fault::NoRanges)
        ) && from == 0;
        let body = if cut { &body[..body.len() / 2] } else { body };
        for piece in body.chunks(2048) {
            c.write_all(piece)?;
            *self.sent.lock().unwrap().entry(name.clone()).or_default() += piece.len() as u64;
            if !self.pace.is_zero() {
                std::thread::sleep(self.pace);
            }
        }
        c.flush()?;
        while fault == Some(Fault::Stalled) && !self.stop.load(Ordering::Relaxed) {
            std::thread::sleep(Duration::from_millis(20));
        }
        Ok(())
    }
}

/// What the check has: slean's and stock Lean's Lake, a directory of its own, the workspace that requires
/// the dependency with its packages cloned and unbuilt, and the channel.
pub(super) struct Setting<'a> {
    pub(super) lake: &'a Path,
    pub(super) reference: &'a Path,
    pub(super) scratch: &'a Path,
    pub(super) template: &'a Path,
    pub(super) channel: Channel,
}

/// One build of a workspace of its own and what `lean` then reads of it.
struct Built {
    code: i32,
    out: String,
    probe: Vec<String>,
    log: String,
    took: Duration,
}

impl Built {
    /// Whether the dependency came from the channel, now or before.
    fn from_channel(&self) -> bool {
        !self.out.contains("Built Dep")
    }
}

const PROBE: &str = "import Consumer\n#eval (Dep.limit, Dep.next, Consumer.msg)\n\
     example : Dep.limit = 3 := Dep.uses\n#print axioms Dep.uses\n";

/// A build is stopped after this long.
const LIMIT: Duration = Duration::from_secs(90);

/// What a download that never ends may cost a build of three modules.
const LONGEST: Duration = Duration::from_secs(45);

/// The exit code of `cmd` (-2: still running after `limit`, and killed), and what it printed.
fn within(limit: Duration, mut cmd: Command, ws: &Path) -> Result<(i32, String), String> {
    let said = ws.with_extension("out");
    let file = std::fs::File::create(&said).map_err(|e| format!("{}: {e}", said.display()))?;
    let both = file.try_clone().map_err(|e| e.to_string())?;
    let mut child = cmd
        .stdout(file)
        .stderr(both)
        .spawn()
        .map_err(|e| format!("a build: {e}"))?;
    let t = Instant::now();
    let code = loop {
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            break status.code().unwrap_or(-1);
        }
        if t.elapsed() > limit {
            let _ = child.kill();
            let _ = child.wait();
            break -2;
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    Ok((code, std::fs::read_to_string(&said).unwrap_or_default()))
}

/// The toolchain of the program `lake`: its own, not the one the check's environment names (stock Lean, whose
/// `lean` would write the modules, and never as `.slean` files).
fn toolchain_of(lake: &Path) -> Result<String, String> {
    let dir = lake.parent().and_then(Path::parent);
    let dir = dir.ok_or_else(|| format!("{}: in no toolchain", lake.display()))?;
    Ok(dir.display().to_string())
}

impl Setting<'_> {
    fn workspace(&self, name: &str) -> Result<PathBuf, String> {
        let d = self.scratch.join("downloads").join(name);
        copy_tree(self.template, &d)?;
        write(&d.join("Probe.lean"), PROBE)?;
        Ok(d)
    }

    fn build(
        &self,
        lake: &Path,
        ws: &Path,
        url: Option<&str>,
        cache: &Path,
        pack: bool,
    ) -> Result<Built, String> {
        self.build_as(lake, ws, url, cache, pack, &|_| {})
    }

    /// [`Setting::build`], its `lake` changed by `change` before it runs.
    fn build_as(
        &self,
        lake: &Path,
        ws: &Path,
        url: Option<&str>,
        cache: &Path,
        pack: bool,
        change: &dyn Fn(&mut std::process::Command),
    ) -> Result<Built, String> {
        let log = ws.with_extension("log");
        let _ = std::fs::remove_file(&log);
        let log_s = format!("cdn={}", log.display());
        let cache = cache.display().to_string();
        let sysroot = toolchain_of(lake)?;
        let mut env = vec![
            ("XDG_CACHE_HOME", cache.as_str()),
            ("LEAN_SYSROOT", sysroot.as_str()),
        ];
        if let Some(url) = url {
            env.extend([("SLEAN_CDN", url), ("SLEAN_LOG", log_s.as_str())]);
        }
        if !pack {
            env.push(("SLEAN_PACK", "0"));
        }
        let t = Instant::now();
        let mut build = command_in(ws, lake, &["build"], &env);
        change(&mut build);
        let (code, out) = within(LIMIT, build, ws)?;
        let took = t.elapsed();
        let p = run_in(ws, lake, &["env", "lean", "Probe.lean"], &env)?;
        Ok(Built {
            code,
            out,
            probe: comparable(&format!("{}{}exit {}", p.out, p.err, p.code), ws),
            log: std::fs::read_to_string(&log).unwrap_or_default(),
            took,
        })
    }
}

/// The dependency at another time: the same package with other sources (`limit` is 7), built and published
/// as if it were the one the workspace requires.
pub(super) fn old_channel(
    scratch: &Path,
    toolchain: &Path,
    dep: &Path,
    rev: &str,
) -> Result<PathBuf, String> {
    let old = scratch.join("dep-old");
    copy_tree(dep, &old)?;
    write(&old.join("Dep/Basic.lean"), &super::dep_basic(7))?;
    write(&old.join("Dep/Uses.lean"), &super::dep_uses(7))?;
    git(&old, &["commit", "-q", "-a", "-m", "old"])?;
    let own = git(&old, &["rev-parse", "HEAD"])?;
    let project = format!("dep@{rev}");
    let (object, lake_files) =
        crate::cdn::build_project(&old, toolchain, &project, &scratch.join("out-old"))?;
    let sidecar = PathBuf::from(format!("{}.packages.json", object.display()));
    let pins =
        std::fs::read_to_string(&sidecar).map_err(|e| format!("{}: {e}", sidecar.display()))?;
    write(&sidecar, &pins.replace(&own, rev))?;
    published(&scratch.join("mirror-old"), &project, &object, &lake_files)
}

/// The channel at `now` with an index that names the files of the package at `other`, another of the
/// workspace's, for those of the dependency: the size and the digest are right, of the wrong
/// package.
pub(super) fn swapped_channel(
    scratch: &Path,
    toolchain: &Path,
    now: &Path,
    other: &Path,
) -> Result<PathBuf, String> {
    let project = "other@0";
    let (object, lake_files) =
        crate::cdn::build_project(other, toolchain, project, &scratch.join("out-other"))?;
    let dir = published(&scratch.join("mirror-other"), project, &object, &lake_files)?;
    let index = |dir: &Path| -> Result<slean_pack::cdn::Index, String> {
        let at = dir.join("index.json");
        let text = std::fs::read_to_string(&at).map_err(|e| format!("{}: {e}", at.display()))?;
        slean_pack::cdn::Index::parse(&text)
    };
    let (right, mut index) = (index(now)?, index(&dir)?);
    let (Some(entry), Some(of)) = (index.objects.first_mut(), right.objects.first()) else {
        return Err("an index with no object".into());
    };
    entry.project = of.project.clone();
    entry.packages = of.packages.clone();
    let text = serde_json::to_string(&index).map_err(|e| e.to_string())?;
    write(&dir.join("index.json"), &text)?;
    Ok(dir)
}

/// The channel's directory in the mirror `mirror`, with `project` published into it.
fn published(
    mirror: &Path,
    project: &str,
    object: &Path,
    lake_files: &Path,
) -> Result<PathBuf, String> {
    crate::cdn::run(
        [
            "publish".to_string(),
            "--mirror".into(),
            mirror.display().to_string(),
            "--object".into(),
            format!("{project}={}", object.display()),
            "--lake-files".into(),
            format!("{project}={}", lake_files.display()),
        ]
        .into_iter(),
    )?;
    let mut tags = std::fs::read_dir(mirror).map_err(|e| format!("{}: {e}", mirror.display()))?;
    match tags.next() {
        Some(Ok(e)) => Ok(e.path()),
        _ => Err(format!("{}: no channel", mirror.display())),
    }
}

/// What is wrong in any of the ways.
pub(super) fn wrong(s: &Setting<'_>) -> Result<Vec<String>, String> {
    // Stock Lake's build, and what stock `lean` reads of it.
    let stock = s.workspace("stock")?;
    let none = s.scratch.join("downloads/no-cache");
    let stock = s.build(s.reference, &stock, None, &none, true)?;
    if stock.code != 0 || !stock.probe.iter().any(|l| l == "exit 0") {
        return Err(format!(
            "stock Lake's build: {}{:?}",
            stock.out, stock.probe
        ));
    }
    // Each file wrong in each way, always and the first time, as packs and as `.olean` files.
    let mut cases = Vec::new();
    for pack in [true, false] {
        for file in [File::Index, File::Object, File::LakeFiles] {
            // (An object holds its Lake files, which an install as a pack does not fetch: FR23.)
            if pack && file == File::LakeFiles {
                continue;
            }
            for fault in FAULTS {
                cases.push((pack, file, fault, usize::MAX));
                cases.push((pack, file, fault, 1));
            }
        }
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let found: Mutex<Vec<String>> = Mutex::new(Vec::new());
    slean_base::sync::scope(|threads| {
        for _ in 0..24 {
            threads.spawn(|| {
                while let Some(&(pack, file, fault, times)) =
                    cases.get(next.fetch_add(1, Ordering::Relaxed))
                {
                    let what = format!(
                        "{file:?} {fault:?}{}{}",
                        if times == 1 { " once" } else { "" },
                        if pack { "" } else { " (SLEAN_PACK=0)" }
                    );
                    if let Err(e) = one(s, &stock, pack, file, fault, times) {
                        found.lock().unwrap().push(format!("{what}: {e}"));
                    }
                }
            });
        }
    });
    let mut found = found.into_inner().unwrap();
    found.sort();
    found.extend(at_once(s, &stock)?);
    found.extend(begun(s, &stock)?);
    #[cfg(unix)]
    found.extend(without_a_home(s, &stock)?);
    Ok(found)
}

/// One file wrong in one way: a build of a fresh workspace with a cache of its own, then, the server
/// giving every file right, that workspace again and a fresh one with the same cache.
fn one(
    s: &Setting<'_>,
    stock: &Built,
    pack: bool,
    file: File,
    fault: Fault,
    times: usize,
) -> Result<(), String> {
    let name = format!("{file:?}-{fault:?}-{pack}-{}", times == 1)
        .replace(['(', ')'], "")
        .to_lowercase();
    let server = Server::start(&s.channel, Some((file, fault, times)), Duration::ZERO)?;
    let cache = s.scratch.join("downloads").join(format!("{name}-cache"));
    let ws = s.workspace(&name)?;
    let url = server.url();
    let mut wrong = Vec::new();
    let mut judge = |which: &str, b: &Built, from_channel: bool| {
        if b.code != 0 || b.probe != stock.probe {
            wrong.push(format!(
                "{which} build: exit {}, `lean` reads {:?}\n{}{}",
                b.code, b.probe, b.out, b.log
            ));
        } else if from_channel && !b.from_channel() {
            wrong.push(format!("{which} build built the dependency: {}", b.log));
        }
        if b.took > LONGEST {
            wrong.push(format!("{which} build took {} s", b.took.as_secs()));
        }
    };
    // A second try gets the file, but there is none after an answer that says there is no such file, nor
    // after an index that is one.
    let whole = file == File::Index && matches!(fault, Fault::Old | Fault::Swapped);
    let again = times == 1 && fault != Fault::Status(404) && !whole;
    judge(
        "the first",
        &s.build(s.lake, &ws, Some(&url), &cache, pack)?,
        again,
    );
    server.heal();
    judge(
        "the same workspace's next",
        &s.build(s.lake, &ws, Some(&url), &cache, pack)?,
        false,
    );
    let fresh = s.workspace(&format!("{name}-fresh"))?;
    judge(
        "a fresh workspace's",
        &s.build(s.lake, &fresh, Some(&url), &cache, pack)?,
        true,
    );
    drop(server);
    if wrong.is_empty() {
        Ok(())
    } else {
        Err(wrong.join("\n"))
    }
}

/// Builds that share one cache at the same time, and builds killed while they download.
fn at_once(s: &Setting<'_>, stock: &Built) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    let mut judge = |which: &str, b: &Built| {
        if b.code != 0 || b.probe != stock.probe || !b.from_channel() {
            wrong.push(format!(
                "{which}: exit {}, `lean` reads {:?}\n{}{}",
                b.code, b.probe, b.out, b.log
            ));
        }
    };
    // Four workspaces at once, and a slow server: each file comes once.
    let slow = Duration::from_millis(25);
    let server = Server::start(&s.channel, None, slow)?;
    let url = server.url();
    let cache = s.scratch.join("downloads/together-cache");
    let together = (0..4)
        .map(|k| s.workspace(&format!("together-{k}")))
        .collect::<Result<Vec<_>, _>>()?;
    let built: Vec<Result<Built, String>> = slean_base::sync::scope(|threads| {
        let (url, cache) = (&url, &cache);
        let builds: Vec<_> = together
            .iter()
            .map(|ws| threads.spawn(move || s.build(s.lake, ws, Some(url), cache, false)))
            .collect();
        builds
            .into_iter()
            .map(|b| {
                b.join()
                    .unwrap_or_else(|_| Err("a build's thread panicked".into()))
            })
            .collect()
    });
    for (k, b) in built.into_iter().enumerate() {
        judge(&format!("workspace {k} of four at once"), &b?);
    }
    let sent = server.sent();
    drop(server);
    let mut left = Vec::new();
    // A build killed at a time of its own, then that workspace and a fresh one at once with the same cache,
    // while the program that downloads for the first may still run.
    for ms in [20u64, 60, 120, 200, 300, 450, 700] {
        let server = Server::start(&s.channel, None, slow)?;
        let url = server.url();
        let cache = s.scratch.join(format!("downloads/killed-{ms}-cache"));
        let ws = s.workspace(&format!("killed-{ms}"))?;
        let fresh = s.workspace(&format!("killed-{ms}-fresh"))?;
        let cache_s = cache.display().to_string();
        let sysroot = toolchain_of(s.lake)?;
        let env = [
            ("SLEAN_CDN", url.as_str()),
            ("LEAN_SYSROOT", sysroot.as_str()),
            ("XDG_CACHE_HOME", cache_s.as_str()),
            ("SLEAN_PACK", "0"),
        ];
        let mut child = command_in(&ws, s.lake, &["build"], &env)
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .spawn()
            .map_err(|e| format!("{}: {e}", s.lake.display()))?;
        std::thread::sleep(Duration::from_millis(ms));
        let _ = child.kill();
        let _ = child.wait();
        let (again, other) = slean_base::sync::scope(|threads| {
            let (url, cache, ws) = (&url, &cache, &ws);
            let again = threads.spawn(move || s.build(s.lake, ws, Some(url), cache, false));
            let other = s.build(s.lake, &fresh, Some(url), cache, false);
            (
                again
                    .join()
                    .unwrap_or_else(|_| Err("a build's thread panicked".into())),
                other,
            )
        });
        judge(
            &format!("the workspace of a build killed after {ms} ms"),
            &again?,
        );
        judge(
            &format!("another one, after a build killed after {ms} ms"),
            &other?,
        );
        left.extend(staged_files(&ws));
    }
    if !left.is_empty() {
        wrong.push(format!("killed builds left {left:?}"));
    }
    for (name, bytes) in &s.channel.sizes()? {
        let sent = sent.get(name).copied().unwrap_or(0);
        if file_of(name) != Some(File::Index) && sent > bytes + bytes / 4 {
            wrong.push(format!(
                "four builds at once: {sent} bytes sent of {name}, which has {bytes}"
            ));
        }
    }
    Ok(wrong)
}

/// Without a home (spec 007 FR11): what is downloaded lies in a directory of the user's own among the temporary
/// files. One that others can write to is not taken, whatever it holds: then the dependency is compiled.
#[cfg(unix)]
fn without_a_home(s: &Setting<'_>, stock: &Built) -> Result<Vec<String>, String> {
    use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};
    let mut wrong = Vec::new();
    let server = Server::start(&s.channel, None, Duration::ZERO)?;
    let url = server.url();
    for (pack, open) in [(true, false), (true, true), (false, false), (false, true)] {
        let ws = s.workspace(&format!("homeless-{pack}-{open}"))?;
        let temp = ws.with_extension("tmp");
        let at = |e: std::io::Error| format!("{}: {e}", temp.display());
        std::fs::create_dir_all(&temp).map_err(at)?;
        let user = std::fs::metadata(&temp).map_err(at)?.uid();
        let own = temp.join(format!("slean-cdn-{user}"));
        if open {
            for (name, bytes) in &s.channel.sizes()? {
                write(&own.join(name), &"?".repeat(*bytes as usize))?;
            }
            std::fs::set_permissions(&own, std::fs::Permissions::from_mode(0o777)).map_err(at)?;
        }
        let without = |c: &mut std::process::Command| {
            c.env_remove("HOME")
                .env_remove("XDG_CACHE_HOME")
                .env("TMPDIR", &temp);
        };
        let b = s.build_as(s.lake, &ws, Some(&url), &temp, pack, &without)?;
        let mode = std::fs::metadata(&own).map_or(0, |m| m.mode() & 0o777);
        if b.code != 0
            || b.probe != stock.probe
            || b.from_channel() == open
            || mode != (if open { 0o777 } else { 0o700 })
        {
            wrong.push(format!(
                "without a home (packs: {pack}, its directory open to others: {open}, now {mode:o}): exit {}, `lean` reads {:?}\n{}{}",
                b.code, b.probe, b.out, b.log
            ));
        }
    }
    Ok(wrong)
}

/// Packages an earlier build began to compile, while nothing came from the channel. As long as one was never
/// built, the next build asks the channel, which fills the others while the build waits (the server is slow);
/// when all were begun it goes on compiling, and says how to download one instead, which then does. After an
/// edit in a package that the channel gave, nothing is said.
fn begun(s: &Setting<'_>, stock: &Built) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    let server = Server::start(&s.channel, None, Duration::from_millis(100))?;
    let url = server.url();
    let cache = s.scratch.join("downloads/begun-cache");
    for pack in [true, false] {
        let some = s.workspace(&format!("begun-some-{pack}"))?;
        let all = s.workspace(&format!("begun-{pack}"))?;
        let mut run = |ws: &Path, what: &str, args: &[&str], compiled: bool, told: bool| {
            let env = if pack { "1" } else { "0" };
            if !args.is_empty() {
                let sysroot = toolchain_of(s.lake)?;
                let env = [
                    ("SLEAN_CDN", url.as_str()),
                    ("LEAN_SYSROOT", sysroot.as_str()),
                    ("SLEAN_PACK", env),
                ];
                let o = run_in(ws, s.lake, args, &env)?;
                if o.code != 0 {
                    return Err(format!("lake {}: {}{}", args.join(" "), o.out, o.err));
                }
            }
            let b = s.build(s.lake, ws, Some(&url), &cache, pack)?;
            // (an edited package has a warning of Lake's too)
            let right = stock.probe.iter().all(|l| b.probe.contains(l));
            let says = b
                .log
                .contains("compiling dep, as an earlier build began to");
            if b.code != 0 || !right || b.from_channel() == compiled || says != told {
                wrong.push(format!(
                    "{what} (packs: {pack}): exit {}, `lean` reads {:?}, told of `lake clean`: {says}\n{}{}",
                    b.code, b.probe, b.out, b.log
                ));
            }
            Ok(())
        };
        let begin = ["build", "--no-cdn", "Dep.Basic", "Extra"];
        run(
            &some,
            "one of two packages begun",
            &begin[..3],
            false,
            false,
        )?;
        run(&all, "both packages begun", &begin, true, true)?;
        run(
            &all,
            "the same, one cleaned",
            &["clean", "dep"],
            false,
            false,
        )?;
        let own = all.join(".lake/packages/dep/Dep/Basic.lean");
        write(&own, &(super::dep_basic(3) + "\n-- an edit\n"))?;
        run(&all, "a package edited", &[], true, false)?;
    }
    Ok(wrong)
}

/// The files in the workspace's staging directories, which its next install removes.
fn staged_files(ws: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let mut dirs: Vec<PathBuf> = std::fs::read_dir(ws.join(".lake"))
        .into_iter()
        .flatten()
        .flatten()
        .filter(|e| e.file_name().to_string_lossy().starts_with("slean-cdn."))
        .map(|e| e.path())
        .filter(|p| p.is_dir())
        .collect();
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
            if e.path().is_dir() {
                dirs.push(e.path());
            } else {
                found.push(e.path());
            }
        }
    }
    found
}

impl Channel {
    fn sizes(&self) -> Result<BTreeMap<String, u64>, String> {
        Ok(files_in(&self.now)?
            .into_iter()
            .map(|(name, bytes)| (name, bytes.len() as u64))
            .collect())
    }
}
