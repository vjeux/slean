//! spec 031 FR106: slean-lake's `lake build` plans and their file, `.lake/config/slean-plan.build`:
//! pointer-free, little-endian, checksummed, written aside and renamed into place. Paths, sorted,
//! share their prefix with the one before (front coding): a Mathlib workspace's plan holds about
//! 100 000 of them. Here, std only, for slean-lake (which records and replays them) and xtask
//! (whose checks read them).

use crate::stamp::Stamp;
use std::path::Path;

/// What a recorded run observed of one path: its stamp through symbolic links (`stat`) and of
/// the link itself (`lstat`), each `None` when not observed and `Some(None)` when observed
/// absent.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FileObs {
    /// Its path: bytes `start..start + len` of the plan's [`Plan::paths`].
    pub start: u32,
    pub len: u32,
    pub follow: Option<Option<Stamp>>,
    pub nofollow: Option<Option<Stamp>>,
}

/// A recorded `lake build`: what it was asked, what it observed, what it printed.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Plan {
    /// Its arguments after `lake`.
    pub args: Vec<Vec<u8>>,
    /// Its working directory (the workspace's).
    pub cwd: Vec<u8>,
    /// The running executable's path and stamp.
    pub exe: Vec<u8>,
    pub exe_stamp: Option<Stamp>,
    /// When it started (seconds and nanoseconds since the epoch): a stamp younger than two
    /// seconds before this is not trusted (FR108).
    pub start: (i64, u32),
    /// Its exit code.
    pub code: i32,
    /// Whether its standard output (bit 0) and standard error (bit 1) were terminals.
    pub ttys: u8,
    /// The workspace directory it started the ahead-of-time library update for (spec 015 FR37).
    pub aot: Option<Vec<u8>>,
    /// When (Unix seconds) an answer it observed stops holding: the plan is not taken after.
    pub expires: Option<u64>,
    /// Environment variables, by name: their values, `None` when unset.
    pub env: Vec<(Vec<u8>, Option<Vec<u8>>)>,
    /// Files, by path (their paths in [`Plan::paths`]).
    pub files: Vec<FileObs>,
    /// The files' paths, one after the other (no allocation per path: a plan holds about 160 000).
    pub paths: Vec<u8>,
    /// Directory listings, by path: their entries' names (sorted), `None` when unreadable.
    pub lists: Vec<(Vec<u8>, Option<Vec<Vec<u8>>>)>,
    /// `realPath` answers, by path.
    pub realpaths: Vec<(Vec<u8>, Option<Vec<u8>>)>,
    /// When the paths whose metadata Lean code asked for were last read (seconds and nanoseconds),
    /// through links or not: the one time of a file its stamp leaves out.
    pub accessed: Vec<(Vec<u8>, bool, (i64, i64))>,
    /// What it printed, in order: standard output (1) or error (2), and the bytes.
    pub output: Vec<(u8, Vec<u8>)>,
    /// Whether the run can be replayed (its output, exit code and ahead-of-time update): it
    /// changed nothing and built nothing (spec 031 FR106).
    pub replay: bool,
    /// The root package's module sources a later build may find changed and still reuse the
    /// run's jobs (spec 031 FR112), when their headers did not change.
    pub sources: Vec<Vec<u8>>,
    /// The run's jobs a later build reuses (spec 031 FR112): the length and checksum of the
    /// plan's jobs file ([`jobs_path`], encoded by slean-lake), read only to reuse them.
    pub jobs: Option<(u64, u64)>,
}

impl Plan {
    /// The path of the file observation `f`.
    pub fn path(&self, f: &FileObs) -> &[u8] {
        &self.paths[f.start as usize..f.start as usize + f.len as usize]
    }

    /// Adds a file observation (paths are added in their sorted order).
    pub fn push_file(
        &mut self,
        path: &[u8],
        follow: Option<Option<Stamp>>,
        nofollow: Option<Option<Stamp>>,
    ) {
        let start = u32::try_from(self.paths.len()).expect("a plan's paths over 4 GiB");
        self.paths.extend_from_slice(path);
        self.files.push(FileObs {
            start,
            len: path.len() as u32,
            follow,
            nofollow,
        });
    }
}

/// spec 031 FR108: a stamp younger than this when the run started is not trusted, on a file system
/// that keeps whole seconds (or coarser): a file written in the same tick as an observation could
/// change again without its stamp changing.
pub const RACY_SECS: i64 = 2;

/// spec 031 FR108: the same, in nanoseconds, on a file system that keeps sub-second times (a stamp
/// with nanoseconds): the kernel's clock moves every few milliseconds at most.
pub const RACY_NANOS: i64 = 50_000_000;

/// spec 031 FR108: whether `s` was modified or changed (`max(mtime, ctime)`: a change keeps an old
/// modification time with `touch -d` or `cp -p`) too shortly before `start` to be trusted, or
/// after: [`RACY_NANOS`] when either time has nanoseconds, else [`RACY_SECS`].
pub fn racy(s: &Stamp, start: (i64, u32)) -> bool {
    let latest = std::cmp::max((s.mtime, s.mtime_nsec), (s.ctime, s.ctime_nsec));
    let fine = s.mtime_nsec != 0 || s.ctime_nsec != 0;
    let window = if fine {
        RACY_NANOS
    } else {
        RACY_SECS * 1_000_000_000
    };
    let start_ns = i128::from(start.0) * 1_000_000_000 + i128::from(start.1);
    let latest_ns = i128::from(latest.0) * 1_000_000_000 + i128::from(latest.1);
    latest_ns >= start_ns - i128::from(window)
}

const MAGIC: &[u8; 8] = b"SLEANPLN";
/// The format's version: a plan of another version is not read (Lake runs and records again).
const VERSION: u32 = 3;

/// A checksum of `bytes`, eight at a time (a Mathlib workspace's plan is about 10 MB, checked on
/// every `lake build`): a plan whose bytes do not match is not read.
fn checksum(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325 ^ bytes.len() as u64;
    let mut words = bytes.chunks_exact(8);
    for w in &mut words {
        let w = u64::from_le_bytes(w.try_into().expect("8 bytes"));
        h = (h ^ w).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29);
    }
    for &b in words.remainder() {
        h = (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
    }
    h
}

/// Writes `plan` to `path` (its directory created when missing), through a file beside it.
pub fn write(path: &Path, plan: &Plan) -> std::io::Result<()> {
    let mut w = Writer(Vec::with_capacity(1 << 20));
    w.encode(plan);
    let body = w.0;
    let mut out = Vec::with_capacity(body.len() + 20);
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&VERSION.to_le_bytes());
    out.extend_from_slice(&checksum(&body).to_le_bytes());
    out.extend_from_slice(&body);
    crate::replace::replace_file(path, &out)
}

/// spec 031 FR112: the jobs file beside the plan at `plan`.
pub fn jobs_path(plan: &Path) -> std::path::PathBuf {
    plan.with_extension("jobs")
}

/// spec 031 FR112: `bytes` written as the jobs file of the plan at `plan` (aside, then renamed);
/// their length and checksum, which the plan keeps.
pub fn write_jobs(plan: &Path, bytes: &[u8]) -> std::io::Result<(u64, u64)> {
    crate::replace::replace_file(&jobs_path(plan), bytes)?;
    Ok((bytes.len() as u64, checksum(bytes)))
}

/// spec 031 FR112: the jobs file of the plan at `plan`, when its length and checksum are `want`.
pub fn read_jobs(plan: &Path, want: (u64, u64)) -> Option<Vec<u8>> {
    let bytes = std::fs::read(jobs_path(plan)).ok()?;
    (bytes.len() as u64 == want.0 && checksum(&bytes) == want.1).then_some(bytes)
}

/// The plan at `path`, or `None` when there is none, or it is of another version or damaged.
pub fn read(path: &Path) -> Option<Plan> {
    let bytes = std::fs::read(path).ok()?;
    decode(&bytes)
}

/// The plan `bytes` encode ([`write`]).
pub fn decode(bytes: &[u8]) -> Option<Plan> {
    let rest = bytes.strip_prefix(MAGIC)?;
    let version = u32::from_le_bytes(rest.get(..4)?.try_into().ok()?);
    if version != VERSION {
        return None;
    }
    let sum = u64::from_le_bytes(rest.get(4..12)?.try_into().ok()?);
    let body = rest.get(12..)?;
    if checksum(body) != sum {
        return None;
    }
    let mut r = Reader(body);
    let plan = r.plan()?;
    r.0.is_empty().then_some(plan)
}

struct Writer(Vec<u8>);

impl Writer {
    fn u8(&mut self, v: u8) {
        self.0.push(v);
    }
    fn u32(&mut self, v: u32) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    fn u64(&mut self, v: u64) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    fn i64(&mut self, v: i64) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    fn len(&mut self, n: usize) {
        self.u32(u32::try_from(n).expect("a plan part over 4 GiB"));
    }
    fn bytes(&mut self, b: &[u8]) {
        self.len(b.len());
        self.0.extend_from_slice(b);
    }
    fn opt_bytes(&mut self, b: Option<&[u8]>) {
        match b {
            Some(b) => {
                self.u8(1);
                self.bytes(b);
            }
            None => self.u8(0),
        }
    }
    fn stamp(&mut self, s: &Stamp) {
        self.u8(s.kind);
        self.u64(s.size);
        self.i64(s.mtime);
        self.u32(s.mtime_nsec);
        self.i64(s.ctime);
        self.u32(s.ctime_nsec);
        self.u64(s.ino);
        self.u64(s.dev);
    }
    /// An observation: 0 not observed, 1 absent, 2 a stamp.
    fn seen(&mut self, s: &Option<Option<Stamp>>) {
        match s {
            None => self.u8(0),
            Some(None) => self.u8(1),
            Some(Some(s)) => {
                self.u8(2);
                self.stamp(s);
            }
        }
    }

    fn encode(&mut self, p: &Plan) {
        self.len(p.args.len());
        for a in &p.args {
            self.bytes(a);
        }
        self.bytes(&p.cwd);
        self.bytes(&p.exe);
        self.seen(&Some(p.exe_stamp));
        self.i64(p.start.0);
        self.u32(p.start.1);
        self.u32(p.code as u32);
        self.u8(p.ttys);
        self.opt_bytes(p.aot.as_deref());
        match p.expires {
            Some(at) => {
                self.u8(1);
                self.u64(at);
            }
            None => self.u8(0),
        }
        self.len(p.env.len());
        for (k, v) in &p.env {
            self.bytes(k);
            self.opt_bytes(v.as_deref());
        }
        self.len(p.files.len());
        let mut prev: &[u8] = &[];
        for f in &p.files {
            let path = p.path(f);
            let shared = prev.iter().zip(path).take_while(|(a, b)| a == b).count();
            self.len(shared);
            self.bytes(&path[shared..]);
            self.seen(&f.follow);
            self.seen(&f.nofollow);
            prev = path;
        }
        self.len(p.lists.len());
        for (path, names) in &p.lists {
            self.bytes(path);
            match names {
                Some(names) => {
                    self.u8(1);
                    self.len(names.len());
                    for n in names {
                        self.bytes(n);
                    }
                }
                None => self.u8(0),
            }
        }
        self.len(p.realpaths.len());
        for (path, real) in &p.realpaths {
            self.bytes(path);
            self.opt_bytes(real.as_deref());
        }
        self.len(p.accessed.len());
        for (path, follow, (sec, nsec)) in &p.accessed {
            self.bytes(path);
            self.u8(u8::from(*follow));
            self.i64(*sec);
            self.i64(*nsec);
        }
        self.len(p.output.len());
        for (fd, bytes) in &p.output {
            self.u8(*fd);
            self.bytes(bytes);
        }
        self.u8(u8::from(p.replay));
        self.len(p.sources.len());
        for s in &p.sources {
            self.bytes(s);
        }
        match p.jobs {
            None => self.u8(0),
            Some((len, sum)) => {
                self.u8(1);
                self.u64(len);
                self.u64(sum);
            }
        }
    }
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (a, b) = (self.0.get(..n)?, self.0.get(n..)?);
        self.0 = b;
        Some(a)
    }
    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn i64(&mut self) -> Option<i64> {
        Some(i64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn len(&mut self) -> Option<usize> {
        let n = self.u32()? as usize;
        // No part is longer than what is left: a damaged length allocates nothing.
        (n <= self.0.len()).then_some(n)
    }
    fn bytes(&mut self) -> Option<&'a [u8]> {
        let n = self.u32()? as usize;
        self.take(n)
    }
    fn opt_bytes(&mut self) -> Option<Option<Vec<u8>>> {
        match self.u8()? {
            0 => Some(None),
            1 => Some(Some(self.bytes()?.to_vec())),
            _ => None,
        }
    }
    fn stamp(&mut self) -> Option<Stamp> {
        Some(Stamp {
            kind: self.u8()?,
            size: self.u64()?,
            mtime: self.i64()?,
            mtime_nsec: self.u32()?,
            ctime: self.i64()?,
            ctime_nsec: self.u32()?,
            ino: self.u64()?,
            dev: self.u64()?,
        })
    }
    fn seen(&mut self) -> Option<Option<Option<Stamp>>> {
        match self.u8()? {
            0 => Some(None),
            1 => Some(Some(None)),
            2 => Some(Some(Some(self.stamp()?))),
            _ => None,
        }
    }

    fn plan(&mut self) -> Option<Plan> {
        let mut p = Plan::default();
        for _ in 0..self.len()? {
            p.args.push(self.bytes()?.to_vec());
        }
        p.cwd = self.bytes()?.to_vec();
        p.exe = self.bytes()?.to_vec();
        p.exe_stamp = self.seen()??;
        p.start = (self.i64()?, self.u32()?);
        p.code = self.u32()? as i32;
        p.ttys = self.u8()?;
        p.aot = self.opt_bytes()?;
        p.expires = match self.u8()? {
            0 => None,
            1 => Some(self.u64()?),
            _ => return None,
        };
        for _ in 0..self.len()? {
            let k = self.bytes()?.to_vec();
            p.env.push((k, self.opt_bytes()?));
        }
        let n = self.len()?;
        p.files.reserve(n);
        p.paths.reserve(self.0.len());
        let mut prev = 0..0;
        for _ in 0..n {
            let shared = self.u32()? as usize;
            let suffix = self.bytes()?;
            if shared > prev.len() {
                return None;
            }
            let start = p.paths.len();
            p.paths.extend_from_within(prev.start..prev.start + shared);
            p.paths.extend_from_slice(suffix);
            let follow = self.seen()?;
            let nofollow = self.seen()?;
            prev = start..p.paths.len();
            p.files.push(FileObs {
                start: u32::try_from(start).ok()?,
                len: u32::try_from(prev.len()).ok()?,
                follow,
                nofollow,
            });
        }
        for _ in 0..self.len()? {
            let path = self.bytes()?.to_vec();
            let names = match self.u8()? {
                0 => None,
                1 => {
                    let mut names = Vec::new();
                    for _ in 0..self.len()? {
                        names.push(self.bytes()?.to_vec());
                    }
                    Some(names)
                }
                _ => return None,
            };
            p.lists.push((path, names));
        }
        for _ in 0..self.len()? {
            let path = self.bytes()?.to_vec();
            p.realpaths.push((path, self.opt_bytes()?));
        }
        for _ in 0..self.len()? {
            let path = self.bytes()?.to_vec();
            let follow = match self.u8()? {
                0 => false,
                1 => true,
                _ => return None,
            };
            p.accessed.push((path, follow, (self.i64()?, self.i64()?)));
        }
        for _ in 0..self.len()? {
            let fd = self.u8()?;
            p.output.push((fd, self.bytes()?.to_vec()));
        }
        p.replay = match self.u8()? {
            0 => false,
            1 => true,
            _ => return None,
        };
        for _ in 0..self.len()? {
            p.sources.push(self.bytes()?.to_vec());
        }
        p.jobs = match self.u8()? {
            0 => None,
            1 => Some((self.u64()?, self.u64()?)),
            _ => return None,
        };
        Some(p)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> Plan {
        let s = Stamp {
            kind: 1,
            size: 10,
            mtime: 1_700_000_000,
            mtime_nsec: 5,
            ctime: 1_700_000_001,
            ctime_nsec: 6,
            ino: 42,
            dev: 7,
        };
        let mut p = Plan {
            args: vec![b"build".to_vec()],
            cwd: b"/ws".to_vec(),
            exe: b"/tc/bin/lake".to_vec(),
            exe_stamp: Some(s),
            start: (1_800_000_000, 123),
            code: 0,
            ttys: 1,
            aot: Some(b"/ws".to_vec()),
            expires: Some(1_800_003_600),
            env: vec![
                (b"LEAN_PATH".to_vec(), None),
                (b"PATH".to_vec(), Some(b"/bin".to_vec())),
            ],
            files: Vec::new(),
            paths: Vec::new(),
            lists: vec![(b"/ws".to_vec(), Some(vec![b"A.lean".to_vec()]))],
            realpaths: vec![(b".".to_vec(), Some(b"/ws".to_vec()))],
            accessed: vec![(b"A.lean".to_vec(), true, (1_797_000_000, 5))],
            output: vec![
                (1, b"Build completed successfully.\n".to_vec()),
                (2, b"x".to_vec()),
            ],
            replay: true,
            sources: vec![b"/ws/A.lean".to_vec()],
            jobs: Some((4, 0x1234)),
        };
        p.push_file(b"/ws/A.lean", Some(Some(s)), None);
        p.push_file(b"/ws/A.olean", Some(None), Some(Some(s)));
        p
    }

    fn stamp(m: (i64, u32), c: (i64, u32)) -> Stamp {
        Stamp {
            kind: 1,
            size: 1,
            mtime: m.0,
            mtime_nsec: m.1,
            ctime: c.0,
            ctime_nsec: c.1,
            ino: 1,
            dev: 1,
        }
    }

    /// spec 031 FR108: on a file system of whole seconds, a stamp modified or changed less than two
    /// seconds before the run started (or after) is not trusted, an older one is; with sub-second
    /// times, less than 50 ms.
    #[test]
    fn a_stamp_from_the_two_seconds_before_the_run_is_not_trusted() {
        let start = (1_000_000, 500);
        assert!(!racy(&stamp((999_990, 0), (999_990, 0)), start));
        assert!(!racy(&stamp((999_998, 0), (999_998, 0)), start));
        assert!(racy(&stamp((999_999, 0), (999_990, 0)), start));
        // A change (its time `ctime`) with an old modification time: `touch -d`, `cp -p`.
        assert!(racy(&stamp((999_000, 0), (999_999, 0)), start));
        assert!(racy(&stamp((1_000_001, 0), (1_000_001, 0)), start));
        // Sub-second times: 60 ms before the start is old enough, 40 ms is not.
        let start = (1_000_000, 100_000_000);
        assert!(!racy(
            &stamp((1_000_000, 40_000_000), (1_000_000, 40_000_000)),
            start
        ));
        assert!(racy(
            &stamp((1_000_000, 60_000_000), (1_000_000, 60_000_000)),
            start
        ));
        assert!(racy(
            &stamp((999_999, 999_000_000), (1_000_000, 70_000_000)),
            start
        ));
    }

    /// spec 031 FR106: a plan reads back as it was written; a damaged or other-version plan reads
    /// as none.
    #[test]
    fn a_plan_reads_back_as_written_and_a_damaged_one_as_none() {
        let dir = std::env::temp_dir().join(format!("slean-plan-file-{}", std::process::id()));
        let path = dir.join(".lake/config/slean-plan.build");
        let plan = sample();
        write(&path, &plan).unwrap();
        assert_eq!(read(&path), Some(plan));
        let mut bytes = std::fs::read(&path).unwrap();
        let last = bytes.len() - 1;
        bytes[last] ^= 1;
        assert_eq!(decode(&bytes), None, "a flipped byte");
        bytes[last] ^= 1;
        bytes[8] = 0xff;
        assert_eq!(decode(&bytes), None, "another version");
        assert_eq!(decode(&bytes[..bytes.len() / 2]), None, "cut short");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
