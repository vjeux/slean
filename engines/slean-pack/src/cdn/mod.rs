//! slean-cdn (spec 035): the index of prebuilt package packs a channel publishes, and their
//! verified, resumable fetch into the cache, shared by slean and the bootstrapper (DEC-2).
//!
//! An object is a compact package pack (FR22, spec 017 FR52, FR53) named by its file's BLAKE3-256
//! digest (FR1, DEC-1); a channel is one Lean build and pack revision (Lean version and githash,
//! `crate::format::REVISION`), with one `index.json` (FR2). Downloads go through the system's
//! `curl` (`-fL`, resuming with `-C -`), so that slean carries no TLS stack (DEC-2). A fetched
//! object is data: this module only downloads, checks, names and installs files.

pub mod files;
pub mod install;

use serde::{Deserialize, Serialize};
use slean_base::Cache;
use slean_base::hash::is_hex;
use std::fs::{File, TryLockError};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

/// The index schema this fetcher reads and the publisher writes (FR2).
pub const SCHEMA: u32 = 1;

/// The CDN's GitHub repository (`owner/name`), whose releases are the channels (DEC-6). (slean's own is [`slean_base::releases::REPO`].)
pub const CDN_REPO: &str = "vjeux/slean-cdn";

/// The CDN's revision of the channels this build reads and publishes: the second number of a
/// channel's tag (FR3, DEC-7, FR22). `v4.36.0-pk2.2` serves the toolchains whose Lean core is a
/// package pack of pack revision 2, with objects that hold their Lake files (FR23); `-pk2.1`'s
/// objects did not, and served the releases up to 1.6. (The channels of value stores,
/// `v4.36.0-f6.3` to `-f7.5`, served the releases up to 1.5, whose objects were deltas over their
/// Lean core's store.)
pub const REVISION: u32 = 2;

/// The pack revision this slean reads and publishes (FR22).
pub const PACK: u32 = crate::format::REVISION;

/// The Lean core's package pack in a toolchain's `lib/lean` (spec 017 FR52).
pub const CORE_PACK: &str = crate::install::CORE;

/// One Lean build and pack revision: the key of an index (FR2, FR22, spec 035 Terms).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Channel {
    /// `4.36.0`.
    pub lean_version: String,
    /// `lean --githash`: every module file an object gives back carries it, and Lean refuses
    /// another build's parts.
    pub lean_githash: String,
    /// The CDN's revision ([`REVISION`], DEC-7).
    pub revision: u32,
    /// The pack revision of its objects ([`PACK`]).
    pub pack: u32,
    /// The number of the slean that made its objects, in hexadecimal (spec 017 FR73): no other reads them.
    /// (None in the channels from before there was one.)
    #[serde(default)]
    pub made: String,
}

impl Channel {
    /// The channel's release tag on the CDN repository (FR3, DEC-7, FR22): `v4.36.0-pk2.2.` and the
    /// first 8 digits of its number.
    pub fn tag(&self) -> String {
        let made = self
            .made
            .get(..8)
            .map_or_else(String::new, |n| format!(".{n}"));
        let (version, pack, revision) = (&self.lean_version, self.pack, self.revision);
        format!("v{version}-pk{pack}.{revision}{made}")
    }

    /// The channel of the Lean `lean_version` built as `lean_githash` that this slean reads and
    /// publishes (FR22).
    pub fn of(lean_version: &str, lean_githash: &str) -> Channel {
        Channel {
            lean_version: lean_version.to_string(),
            lean_githash: lean_githash.to_string(),
            revision: REVISION,
            pack: PACK,
            made: slean_base::made::hex(),
        }
    }
}

/// One published object: a project at a revision (FR2).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Entry {
    /// `lean`, `mathlib@v4.36.0`, ...
    pub project: String,
    /// The object file's BLAKE3-256 digest, lowercase hex: its name is `<digest>.slean` (FR1).
    pub digest: String,
    /// The object file's size in bytes.
    pub size: u64,
    /// The pack's content id, its first 16 bytes (lowercase hex).
    pub content_id: String,
    /// The closure's roots: display and audit only.
    #[serde(default)]
    pub roots: Vec<String>,
    /// The modules the object holds, sorted (a set closed under imports), unless a
    /// `<digest>.modules` asset lists them.
    #[serde(default)]
    pub modules: Vec<String>,
    /// The asset listing the modules, one per line, when they are not inline.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub modules_asset: Option<String>,
    /// The asset of the modules' Lake files (`.trace`, `.hash` files, `.ilean`) as Lake wrote them
    /// when the project was built for publishing, `<digest>.lake.tar.zst` (spec 035 DEC-13).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lake_files: Option<Asset>,
    /// spec 035 FR23: whether the object's package pack holds its modules' Lake files in sections
    /// of its own (spec 017 DEC-10: each `.ilean` in `Ilean`, every other file but their C in
    /// `LakeTraces`), so that an install as a package pack fetches the object alone; the Lake files
    /// asset stays, for an install with `SLEAN_PACK=0`.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub lake_files_in_pack: bool,
    /// spec 035 FR54: the asset that names the files which the object was made of, each by its digest ([`files`]), `<digest>.files.zst`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub files: Option<Asset>,
    /// The Lake packages the object holds, each at the git revision it was built from (DEC-5): a
    /// workspace whose `lake-manifest.json` pins every one of them at that revision can use it.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub packages: Vec<PackageRev>,
}

/// A Lake package at a git revision (DEC-5).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PackageRev {
    pub name: String,
    pub rev: String,
}

/// A release asset with its size and BLAKE3-256 digest (lowercase hex), which a fetch checks.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Asset {
    pub name: String,
    pub size: u64,
    pub digest: String,
}

impl Entry {
    /// The object's asset name (FR1).
    pub fn file_name(&self) -> String {
        slean_base::part::Part::Slean.name(&self.digest)
    }

    /// The object as an asset (FR1).
    pub fn object(&self) -> Asset {
        Asset {
            name: self.file_name(),
            size: self.size,
            digest: self.digest.clone(),
        }
    }

    /// The name of the object's Lake files asset (DEC-4).
    pub fn lake_files_name(&self) -> String {
        format!("{}.lake.tar.zst", self.digest)
    }

    /// The name of the asset with the files that the object was made of (FR54).
    pub fn files_name(&self) -> String {
        format!("{}.files.zst", self.digest)
    }

    /// Whether the object holds every module in `imports` (FR2): an object is a closure, so it
    /// covers a project's imports exactly when each of them is among its modules.
    pub fn covers(&self, imports: &[&str]) -> bool {
        imports
            .iter()
            .all(|m| self.modules.binary_search_by(|x| x.as_str().cmp(m)).is_ok())
    }
}

/// A channel's index (FR2). Unknown fields are ignored, as later schemas may add them.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Index {
    pub schema: u32,
    pub channel: Channel,
    pub objects: Vec<Entry>,
}

impl Index {
    /// Parses and checks an index (FR2): refuses a schema or pack revision this fetcher does not
    /// know (it reads [`PACK`]'s), an entry that is not well formed, and one naming a base (FR20:
    /// an object is self-contained).
    pub fn parse(json: &str) -> Result<Index, String> {
        let v: serde_json::Value =
            serde_json::from_str(json).map_err(|e| format!("index.json: {e}"))?;
        if v["objects"]
            .as_array()
            .is_some_and(|os| os.iter().any(|o| !o["base"].is_null()))
        {
            return Err("index.json: an object is a delta over a base, which no pack is".into());
        }
        let mut index: Index = serde_json::from_value(v).map_err(|e| format!("index.json: {e}"))?;
        if index.schema > SCHEMA {
            return Err(format!(
                "index.json: schema {} is newer than this slean's {SCHEMA}",
                index.schema
            ));
        }
        let c = &index.channel;
        if c.pack != PACK || c.made != slean_base::made::hex() {
            return Err(format!(
                "index.json: channel {} (pack revision {}) is not one this slean reads",
                c.tag(),
                c.pack
            ));
        }
        for e in &mut index.objects {
            if !is_hex(&e.digest, 64) || !is_hex(&e.content_id, 32) {
                return Err(format!(
                    "index.json: {}: a digest is 64 and a content id 32 lowercase hex digits",
                    e.project
                ));
            }
            e.modules.sort();
        }
        Ok(index)
    }

    /// Whether this index serves the toolchain whose `lean --githash` is `githash` (FR2).
    pub fn serves(&self, githash: &str) -> bool {
        self.channel.lean_githash == githash
    }

    /// The object published for `project` (`mathlib@v4.36.0`).
    pub fn find(&self, project: &str) -> Option<&Entry> {
        self.objects.iter().find(|e| e.project == project)
    }

    /// The smallest object covering every module of `imports` (FR2), if one does.
    pub fn covering(&self, imports: &[&str]) -> Option<&Entry> {
        self.objects
            .iter()
            .filter(|e| e.covers(imports))
            .min_by_key(|e| e.size)
    }

    /// The object for a workspace whose manifest pins `pins` (package, revision) (DEC-5): of the
    /// objects whose every package the workspace pins at the same revision, the one holding the
    /// most packages, then the smallest.
    pub fn for_pins(&self, pins: &[PackageRev]) -> Option<&Entry> {
        self.objects
            .iter()
            .filter(|e| !e.packages.is_empty() && e.packages.iter().all(|p| pins.contains(p)))
            .max_by_key(|e| (e.packages.len(), std::cmp::Reverse(e.size)))
    }
}

/// A file's size and BLAKE3-256 digest.
fn digest_of(path: &Path) -> Result<(u64, slean_base::hash::Digest), String> {
    let file = slean_olean::file::open(path).and_then(|f| Ok((f.id().size(), f.digest()?)));
    file.map_err(|e| format!("{}: {e}", path.display()))
}

/// A file's size and BLAKE3-256 digest (lowercase hex).
pub fn digest_file(path: &Path) -> Result<(u64, String), String> {
    digest_of(path).map(|(size, digest)| (size, slean_base::hash::hex(&digest)))
}

/// Checks a downloaded object against its index entry (FR1): its size and its digest, which is
/// also its name.
pub fn verify(path: &Path, entry: &Entry) -> Result<(), String> {
    verify_asset(path, &entry.object())
}

/// Checks a downloaded asset against its size and digest (FR1).
pub fn verify_asset(path: &Path, asset: &Asset) -> Result<(), String> {
    let entry = asset;
    let (size, digest) = digest_file(path)?;
    if size != entry.size || digest != entry.digest {
        return Err(format!(
            "{}: {size} bytes with digest {digest}, but the index says {} bytes with digest {}",
            path.display(),
            entry.size,
            entry.digest
        ));
    }
    Ok(())
}

/// Appends a line to the file `SLEAN_LOG=cdn=<file>` names, if any (FR5): what the CDN did or why
/// it was not used. Never standard output or standard error, whose bytes stay stock Lean's: a
/// `cdn` area without a file logs nothing.
pub fn log(line: &str) {
    let file = match slean_base::log("cdn") {
        Some(slean_base::LogTarget::File(f)) => Some(f),
        _ => None,
    };
    log_to(file.as_deref(), line)
}

/// [`log`]s a line and, when standard error is a terminal, prints it there too (FR5, DEC-8): a
/// fetch starting, or a fallback because the CDN could not be used. Piped or captured, standard
/// error stays stock Lean's.
pub fn notice(line: &str) {
    use std::io::IsTerminal;
    log(line);
    let err = std::io::stderr();
    notice_to(line, err.is_terminal(), &mut err.lock());
}

fn notice_to(line: &str, terminal: bool, w: &mut dyn std::io::Write) {
    if terminal {
        let _ = writeln!(w, "{line}");
    }
}

fn log_to(file: Option<&Path>, line: &str) {
    use std::io::Write;
    if let Some(file) = file
        && let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(file)
    {
        let _ = writeln!(f, "{line}");
    }
}

/// Downloads objects of one channel into a cache directory (FR4).
#[derive(Clone, Debug)]
pub struct Fetcher {
    /// Where the channel's assets are: `https://github.com/<repo>/releases/download/<tag>`, or a
    /// `file://` directory.
    pub base_url: String,
    /// The cache: `$XDG_CACHE_HOME/slean/cdn` by default.
    pub cache: PathBuf,
    /// The `curl` to run, a bare name or an absolute path: it's started in the directory that it writes to.
    pub curl: PathBuf,
}

impl Fetcher {
    /// A fetcher of `base_url` into the default cache (FR4).
    pub fn new(base_url: &str) -> Result<Fetcher, String> {
        Ok(Fetcher {
            base_url: base_url.trim_end_matches('/').to_string(),
            cache: default_cache()?,
            curl: PathBuf::from("curl"),
        })
    }

    /// Where `entry`'s object is (or will be) in the cache.
    pub fn object_path(&self, entry: &Entry) -> PathBuf {
        self.cache.join(entry.file_name())
    }

    /// `entry`'s object in the cache, verified (FR1, FR4): reused when a verified copy is there,
    /// else downloaded (resuming a partial download), checked, and only then given its name. A
    /// copy that fails its check is deleted.
    pub fn fetch(&self, entry: &Entry) -> Result<PathBuf, String> {
        self.fetch_asset(&entry.object(), &entry.project)
    }

    /// `entry`'s Lake files (`.trace`, `.hash` files, `.ilean`; DEC-4) in the cache, verified as
    /// the object is, or `None` when the entry has none.
    pub fn fetch_lake_files(&self, entry: &Entry) -> Result<Option<PathBuf>, String> {
        match &entry.lake_files {
            Some(a) => self
                .fetch_asset(a, &format!("{}'s Lake files", entry.project))
                .map(Some),
            None => Ok(None),
        }
    }

    /// An asset in the cache, verified (FR1, FR4), as [`Fetcher::fetch`] describes; `what` names it
    /// in the log.
    pub fn fetch_asset(&self, asset: &Asset, what: &str) -> Result<PathBuf, String> {
        if asset.name.contains('/') || asset.name.starts_with('.') {
            return Err(format!("{}: not an asset name", asset.name));
        }
        let dst = self.cache.join(&asset.name);
        if let Some(kept) = kept(&dst, asset) {
            return Ok(kept);
        }
        std::fs::create_dir_all(&self.cache)
            .map_err(|e| format!("{}: {e}", self.cache.display()))?;
        // spec 035 FR39: one download of an asset at a time: a build that began it first is waited for.
        let shared = self.cache.join(format!("{}.part", asset.name));
        // (longer than all the tries of a holder that gets nothing)
        let patience = Duration::from_secs(TRIES * (STALL_SECS + 5));
        let lock = self.cache.join(format!("{}.lock", asset.name));
        let lock = hold(&lock, &shared, patience);
        if let Some(kept) = kept(&dst, asset) {
            return Ok(kept);
        }
        // (No lock: its holder doesn't get on, or this file system has none. A download of its own.)
        let own = || format!("{}.{}.part", asset.name, std::process::id());
        let part = lock
            .as_ref()
            .map_or_else(|| self.cache.join(own()), |_| shared);
        let url = format!("{}/{}", self.base_url, asset.name);
        download(
            &self.curl,
            &url,
            &part,
            Some(asset.size),
            lock.as_ref(),
            &|p| verify_asset(p, asset),
        )?;
        slean_base::replace::place(&part, &dst).map_err(|e| format!("{}: {e}", dst.display()))?;
        log(&format!(
            "slean-cdn: fetched {what} ({} bytes) from {url}",
            asset.size
        ));
        Cache::Cdn.trim(&self.cache, &[&dst]);
        Ok(dst)
    }

    /// The channel's index (FR2), downloaded afresh: it is the one asset that changes.
    pub fn fetch_index(&self) -> Result<Index, String> {
        std::fs::create_dir_all(&self.cache)
            .map_err(|e| format!("{}: {e}", self.cache.display()))?;
        let tmp = self
            .cache
            .join(format!("index.json.{}.part", std::process::id()));
        let once = || {
            let r = curl_small(&self.curl, &format!("{}/index.json", self.base_url), &tmp);
            let text = r.and_then(|()| {
                std::fs::read_to_string(&tmp).map_err(|e| format!("{}: {e}", tmp.display()))
            });
            let _ = std::fs::remove_file(&tmp);
            Index::parse(&text?)
        };
        // spec 035 FR39: a second try for a connection that dropped or stalled, or another file in the
        // index's place.
        once().or_else(|e| {
            if next_try(&e, false, asks_several()) == Try::No {
                return Err(e);
            }
            log(&format!("slean-cdn: {e}; asking for it again"));
            std::thread::sleep(Duration::from_millis(300));
            once()
        })
    }
}

/// `dst`, when it is there and is `asset`; another file there is deleted.
fn kept(dst: &Path, asset: &Asset) -> Option<PathBuf> {
    if !dst.exists() {
        return None;
    }
    match verify_asset(dst, asset) {
        Ok(()) => {
            slean_base::cache::mark_used(dst);
            Some(dst.to_path_buf())
        }
        Err(e) => {
            log(&format!("slean-cdn: {e}; downloading it again"));
            let _ = std::fs::remove_file(dst);
            None
        }
    }
}

/// spec 035 FR39: `lock` held, once no other build downloads into `part`; `None` when the one that
/// does has got no further for `patience` (its process is stopped, say), or there are no locks here.
fn hold(lock: &Path, part: &Path, patience: Duration) -> Option<File> {
    let file = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(lock)
        .ok()?;
    let len = || std::fs::metadata(part).map_or(0, |m| m.len());
    let mut last = (len(), Instant::now());
    loop {
        match file.try_lock() {
            Ok(()) => return Some(file),
            Err(TryLockError::Error(_)) => return None,
            Err(TryLockError::WouldBlock) => {}
        }
        let now = len();
        if now != last.0 {
            last = (now, Instant::now());
        }
        if last.1.elapsed() > patience {
            return None;
        }
        std::thread::sleep(Duration::from_millis(50));
    }
}

/// What glibc's resolver goes by beside `/etc/resolv.conf`, a user's own words for it.
const RESOLVER: &str = "RES_OPTIONS";

/// spec 035 FR17: each of several name servers is asked for 2 seconds, and all of them twice. By itself glibc asks each for 5 seconds, all that a
/// connection has: where the first server is silent, the second would never be asked. And curl 7.81 (Ubuntu 22.04's) waits for the resolver's
/// end, whatever its own limit is: 28 s where three are silent.
const ASKS_NAMES: &str = "timeout:2 attempts:2";

/// Whether `conf`, the text of `/etc/resolv.conf`, names several servers. (One alone is often a program of this machine that asks others itself,
/// systemd's by 127.0.0.53: it can need all of a connection's time once, and answer at once when it's asked again.)
fn names_several(conf: &str) -> bool {
    let is_one = |l: &&str| {
        l.strip_prefix("nameserver")
            .is_some_and(|rest| rest.starts_with([' ', '\t']))
    };
    conf.lines().filter(is_one).nth(1).is_some()
}

/// [`names_several`] of this machine.
fn asks_several() -> bool {
    std::fs::read_to_string("/etc/resolv.conf").is_ok_and(|conf| names_several(&conf))
}

/// spec 035 FR39: a transfer of fewer than [`STALL_BYTES`] bytes a second for this long has stalled.
const STALL_SECS: u64 = 10;

/// See [`STALL_SECS`].
const STALL_BYTES: u64 = 1024;

/// spec 035 FR39: how many tries in a row may get less than [`FURTHER`].
const TRIES: u64 = 3;

/// See [`TRIES`].
const FURTHER: u64 = 1 << 20;

/// spec 035 FR39: `url`'s file at `part`, as `check` accepts it, of `size` bytes when that is known. A
/// download that was cut off, by an earlier run too, goes on from what it got, as long as each try
/// gets further ([`FURTHER`]) and [`TRIES`] times where none does; it begins from the start once,
/// when the server can't go on or what came together is not the file. curl holds `lock` too: it
/// writes on when this process is killed.
pub fn download(
    curl: &Path,
    url: &str,
    part: &Path,
    size: Option<u64>,
    lock: Option<&File>,
    check: &dyn Fn(&Path) -> Result<(), String>,
) -> Result<(), String> {
    let len = || std::fs::metadata(part).map_or(0, |m| m.len());
    let (mut idle, mut got, mut anew) = (0, 0, false);
    loop {
        let had = len();
        let whole = had > 0 && size.is_some_and(|n| had >= n);
        let tried = if whole {
            Ok(())
        } else {
            let mut cmd = curl_command(curl, url);
            if let Some(n) = size {
                cmd.args(["--max-filesize", &n.to_string()]);
            }
            if had > 0 {
                cmd.args(["-C", "-"]);
            }
            // (the lock's file goes along, so that nobody takes the lock while curl still writes)
            let lock = lock.and_then(|l| l.try_clone().ok()).map(Into::into);
            run_with(into_file(&mut cmd, part).arg(url), lock, curl, url).map(drop)
        };
        let (e, next) = match tried {
            Ok(()) => match check(part) {
                Ok(()) => return Ok(()),
                Err(e) => (e, Try::Anew),
            },
            Err(e) => {
                let more = len().saturating_sub(had);
                got += more;
                idle = if more < FURTHER { idle + 1 } else { 0 };
                let next = next_try(&e, got > 0, asks_several());
                (e, if idle == TRIES { Try::No } else { next })
            }
        };
        match next {
            Try::On => std::thread::sleep(Duration::from_millis(300 * (idle + 1))),
            Try::Anew => {
                let _ = std::fs::remove_file(part);
                if anew {
                    return Err(e);
                }
                anew = true;
            }
            Try::No => return Err(e),
        }
        log(&format!("slean-cdn: {e}; trying again"));
    }
}

/// What to do after a [`curl`] error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Try {
    /// Go on from what came.
    On,
    /// Begin from the start.
    Anew,
    /// Nothing: another try gets the same answer.
    No,
}

/// [`Try`] after the error `err` (any that is not curl's is about what came), `some` of the file
/// having come, on a machine that asks one name server or `several`.
fn next_try(err: &str, some: bool, several: bool) -> Try {
    let Some(code) = exit_code(err) else {
        return Try::Anew;
    };
    let status = |of: &[&str]| of.iter().any(|s| err.contains(&format!("error: {s}")));
    match code {
        // The server can't go on from there, its file ends before, or is larger than the one asked for.
        33 | 36 | 63 => Try::Anew,
        22 if status(&["416"]) => Try::Anew,
        // An error of the moment.
        22 if status(&["408", "425", "429", "5"]) => Try::On,
        // No name server answers, of several that were asked twice ([`ASKS_NAMES`]): as no address, below.
        28 if !some && several && err.contains("Resolving timed out") => Try::No,
        // The transfer cut off, stalled or broken: a stream of HTTP/2 or 3 (16, 92, 95), too little
        // sent (18), a timeout (28), TLS (35), the connection (52, 55, 56).
        16 | 18 | 28 | 35 | 52 | 55 | 56 | 92 | 95 => Try::On,
        // No address, or no server there: when it was there a moment ago.
        5..=7 if some => Try::On,
        _ => Try::No,
    }
}

/// curl's exit code in the error [`run`] made.
fn exit_code(err: &str) -> Option<u32> {
    let after = err.strip_prefix("curl ")?.split_once(": exit ")?.1;
    after.split_once(':')?.0.parse().ok()
}

/// The protocols curl may use for `url` (DEC-2): https and file, and plain http only to this
/// machine (a loopback mirror: a benchmark's, a local one), where nothing sits in between.
/// Redirects go to https or file only, whatever the first request was.
pub fn protocols(url: &str) -> &'static str {
    if is_loopback_http(url) {
        "=https,file,http"
    } else {
        "=https,file"
    }
}

/// Whether `url` is plain http to a loopback address (`localhost`, `127.0.0.0/8`, `::1`).
fn is_loopback_http(url: &str) -> bool {
    let Some(rest) = url.strip_prefix("http://") else {
        return false;
    };
    let authority = rest.split(['/', '?', '#']).next().unwrap_or("");
    let host_port = authority.rsplit('@').next().unwrap_or(authority);
    let host = match host_port.strip_prefix('[') {
        Some(h) => h.split(']').next().unwrap_or(""),
        None => host_port.split(':').next().unwrap_or(""),
    };
    host.eq_ignore_ascii_case("localhost")
        || host
            .parse::<std::net::IpAddr>()
            .is_ok_and(|a| a.is_loopback())
}

/// The system's curl (DEC-2) for `url`: failing on HTTP errors, silent but for errors, following
/// redirects over the protocols [`protocols`] allows, and giving up on a connection that does not
/// open within 5 seconds (FR5), so that a machine offline or behind a firewall falls back at once, and
/// on one that has stalled ([`STALL_SECS`], FR39).
fn curl_command(curl: &Path, url: &str) -> Command {
    let mut cmd = Command::new(curl);
    if slean_base::env::of_the_process(RESOLVER.as_ref()).is_none() && asks_several() {
        cmd.env(RESOLVER, ASKS_NAMES);
    }
    cmd.args(["-fsSL", "--connect-timeout", "5", "--proto", protocols(url)])
        .args(["--proto-redir", "=https,file"])
        .args(["--speed-limit", &STALL_BYTES.to_string()])
        .args(["--speed-time", &STALL_SECS.to_string()]);
    cmd
}

/// The body of `url` (https or file; http to this machine, [`protocols`]) fetched with the system's
/// curl (DEC-2), retrying 3 times, within `max_time` seconds when given: for the pages and small
/// files slean's tools read (xtask's corpus census), not for archives, which
/// [`curl`] writes to disk.
pub fn curl_get(curl: &Path, url: &str, max_time: Option<u32>) -> Result<Vec<u8>, String> {
    let mut cmd = curl_command(curl, url);
    cmd.args(["--retry", "3"]);
    if let Some(t) = max_time {
        cmd.args(["--max-time", &t.to_string()]);
    }
    Ok(run(cmd.arg(url), curl, url)?.stdout)
}

/// The address that `url` leads to, its redirects followed, without what is there.
pub fn leads_to(curl: &Path, url: &str) -> Result<String, String> {
    let mut cmd = curl_command(curl, url);
    cmd.args([
        "--head",
        "--retry",
        "3",
        "--write-out",
        "\n%{url_effective}",
    ]);
    let said = run(cmd.arg(url), curl, url)?.stdout;
    let said = String::from_utf8_lossy(&said);
    Ok(said.lines().last().unwrap_or_default().to_string())
}

/// Downloads `url` (https or file; http to this machine, [`protocols`]) to `to` with the system's
/// curl (DEC-2), retrying 3 times, resuming a partial file when `resume` is set.
pub fn curl(curl: &Path, url: &str, to: &Path, resume: bool) -> Result<(), String> {
    run(
        &mut download_command(curl, url, to, resume, false),
        curl,
        url,
    )
    .map(drop)
}

/// [`curl`] for a small file a build waits on, a channel's index: one try of at most 15 seconds.
pub fn curl_small(curl: &Path, url: &str, to: &Path) -> Result<(), String> {
    run(&mut download_command(curl, url, to, false, true), curl, url).map(drop)
}

/// The command [`curl`] (`small`: [`curl_small`]) runs.
fn download_command(curl: &Path, url: &str, to: &Path, resume: bool, small: bool) -> Command {
    let mut cmd = curl_command(curl, url);
    if small {
        // (no index is larger: what it is then has no use)
        cmd.args(["--max-time", "15", "--max-filesize", "67108864"]);
    } else {
        cmd.args(["--retry", "3"]);
    }
    if resume && to.exists() {
        cmd.args(["-C", "-"]);
    }
    into_file(&mut cmd, to).arg(url);
    cmd
}

/// The curl command `cmd`, writing the file `to`: curl is started in its directory and given its name alone. Windows' curl reads its
/// arguments in the system's code page, and a home directory can have letters which that hasn't.
fn into_file<'a>(cmd: &'a mut Command, to: &Path) -> &'a mut Command {
    if let Some(dir) = to.parent().filter(|d| !d.as_os_str().is_empty()) {
        cmd.current_dir(dir);
    }
    cmd.arg("-o").arg(to.file_name().unwrap_or(to.as_os_str()))
}

/// Runs a curl command; a failure names curl's exit code ([`unreachable`] reads it).
fn run(cmd: &mut Command, curl: &Path, url: &str) -> Result<std::process::Output, String> {
    run_with(cmd, None, curl, url)
}

/// [`run`] of one whose standard input is `input`, if it has one.
fn run_with(
    cmd: &mut Command,
    input: Option<std::process::Stdio>,
    curl: &Path,
    url: &str,
) -> Result<std::process::Output, String> {
    let out = slean_base::desks::rests(|| slean_base::starts::output(cmd, input))
        .map_err(|e| format!("{}: {e}", curl.display()))?;
    if !out.status.success() {
        let code = out
            .status
            .code()
            .map_or_else(|| "killed".to_string(), |c| c.to_string());
        return Err(format!(
            "curl {url}: exit {code}: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(out)
}

/// Whether a [`curl`] error says that the server could not be reached (no network, no DNS, a
/// firewall, a timeout), rather than that it answered (a missing file, a refused request).
pub fn unreachable(err: &str) -> bool {
    // curl's exit codes: 5 and 6 (no proxy or host address), 7 (no connection), 28 (timeout), 35
    // (TLS handshake), 52, 55 and 56 (the connection dropped).
    exit_code(err).is_some_and(|c| [5, 6, 7, 28, 35, 52, 55, 56].contains(&c))
}

/// The cache of downloads ([`Cache::Cdn`], FR4), or where there is none and none can be made a directory of the user's own among the temporary
/// files: what lies there is believed by its name, so nobody else may put it there (spec 007 FR11).
pub fn default_cache() -> Result<PathBuf, String> {
    let cache = Cache::Cdn
        .dir()
        .filter(|d| std::fs::create_dir_all(d).is_ok());
    let temp = || slean_olean::archive::own_temp_dir(Cache::Cdn);
    cache.or_else(temp).ok_or_else(|| {
        "no directory of this user's own to download to (set XDG_CACHE_HOME)".to_string()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::lean_release::{GITHASH, TAG, VERSION};

    fn scratch(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("slean-cdn-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    fn channel() -> Channel {
        Channel::of(VERSION, GITHASH)
    }

    /// spec 035 DEC-11: a page's body through the system's curl, as a file's is written (the one
    /// helper slean's tools fetch with), and an error for a missing one.
    #[test]
    fn curl_get_reads_a_body_through_the_system_curl() {
        let d = scratch("curl-get");
        let f = d.join("page.txt");
        std::fs::write(&f, b"body\n").unwrap();
        let url = format!("file://{}", f.display());
        assert_eq!(
            curl_get(Path::new("curl"), &url, Some(30)).unwrap(),
            b"body\n"
        );
        let missing = format!("file://{}", d.join("absent").display());
        assert!(curl_get(Path::new("curl"), &missing, None).is_err());
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 035 FR19: where an address leads to is known without what is there, and an error is one.
    #[test]
    fn an_address_leads_where_its_redirects_do() {
        use std::io::{BufRead as _, Write as _};
        let d = scratch("leads-to");
        std::fs::write(d.join("v1"), b"a page").unwrap();
        let page = format!("file://{}", d.join("v1").display());
        let server = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let at = format!("http://{}", server.local_addr().unwrap());
        let to = page.clone();
        let answers = slean_base::thread::spawn(move || {
            for status in ["302 Found", "404 Not Found"] {
                let (mut asked, _) = server.accept().unwrap();
                let lines = std::io::BufReader::new(asked.try_clone().unwrap()).lines();
                let head = lines.map_while(Result::ok).take_while(|l| !l.is_empty());
                assert!(head.count() > 0);
                let answer = format!(
                    "HTTP/1.1 {status}\r\nLocation: {to}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                );
                asked.write_all(answer.as_bytes()).unwrap();
            }
        });
        let curl = Path::new("curl");
        assert_eq!(leads_to(curl, &format!("{at}/latest")).unwrap(), page);
        assert!(leads_to(curl, &format!("{at}/none")).is_err());
        answers.join().unwrap();
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 035 FR15, DEC-16, FR22, spec 017 FR73: a channel's tag names its pack revision, the CDN's
    /// revision and the number of the slean that made its objects.
    #[test]
    fn channel_tags_name_the_cdn_revision_and_the_number() {
        let ch = channel();
        let number = slean_base::made::hex();
        assert_eq!(
            ch.tag(),
            format!("{TAG}-pk{PACK}.{REVISION}.{}", &number[..8])
        );
        let json = serde_json::to_string(&ch).unwrap();
        assert!(json.contains(&format!("\"revision\":{REVISION}")), "{json}");
        assert!(json.contains(&format!("\"pack\":{PACK}")), "{json}");
        assert!(json.contains(&format!("\"made\":\"{number}\"")), "{json}");
        let others = [
            Channel {
                revision: REVISION + 1,
                ..channel()
            },
            Channel {
                made: "0".repeat(32),
                ..channel()
            },
        ];
        assert!(others.iter().all(|o| o.tag() != ch.tag()));
    }

    /// An object with these bytes, published in `dir`, and its entry.
    fn publish(dir: &Path, project: &str, bytes: &[u8], modules: &[&str]) -> Entry {
        let digest = slean_base::hash::hex(&slean_base::hash::digest(bytes));
        std::fs::write(dir.join(format!("{digest}.slean")), bytes).unwrap();
        Entry {
            project: project.into(),
            digest,
            size: bytes.len() as u64,
            content_id: "0123456789abcdef0123456789abcdef".into(),
            roots: vec![],
            modules: modules.iter().map(|s| s.to_string()).collect(),
            modules_asset: None,
            lake_files: None,
            lake_files_in_pack: false,
            files: None,
            packages: vec![],
        }
    }

    fn fetcher(release: &Path, cache: &Path) -> Fetcher {
        Fetcher {
            base_url: format!("file://{}", release.display()),
            cache: cache.to_path_buf(),
            curl: PathBuf::from("curl"),
        }
    }

    /// spec 035 FR15, FR22: a channel's release tag names its Lean version and pack revision.
    #[test]
    fn channels_are_tagged_by_lean_and_pack_revision() {
        assert!(channel().tag().starts_with(&format!("{TAG}-pk{PACK}.")));
    }

    /// spec 035 FR14: an index round-trips, unknown fields are ignored, and a newer schema, an
    /// unknown format version or layout, or a malformed digest is refused.
    /// spec 035 DEC-11: curl fetches over https or from files, and over plain http only from this
    /// machine (a loopback mirror, perf-sat's benchmark): nothing between to tamper, and objects
    /// are checked by digest anyway (FR1).
    /// spec 035 FR17, FR39: a CDN that cannot be reached fails at once (a connection opens within 5
    /// seconds and does not stall for 10; the index arrives within 15), and the error says so.
    #[test]
    fn an_unreachable_cdn_fails_fast() {
        let d = scratch("unreachable");
        let to = d.join("index.json");
        let words = |c: Command| -> Vec<String> {
            c.get_args()
                .map(|w| w.to_string_lossy().into_owned())
                .collect()
        };
        let curl = Path::new("curl");
        let small = words(download_command(
            curl,
            "https://cdn.invalid/index.json",
            &to,
            false,
            true,
        ));
        for w in [
            ["--connect-timeout", "5"],
            ["--max-time", "15"],
            ["--speed-time", "10"],
        ] {
            assert!(small.windows(2).any(|p| p == w), "{small:?}");
        }
        let big = words(download_command(
            curl,
            "https://cdn.invalid/x.slean",
            &to,
            false,
            false,
        ));
        for w in [
            ["--connect-timeout", "5"],
            ["--retry", "3"],
            ["--speed-time", "10"],
        ] {
            assert!(big.windows(2).any(|p| p == w), "{big:?}");
        }
        assert!(!big.iter().any(|a| a == "--max-time"), "{big:?}");
        // (one of several name servers that doesn't answer leaves time to ask the next, unless the user says otherwise)
        let resolver = |c: &Command| {
            let its = c.get_envs().find(|(k, _)| *k == RESOLVER);
            its.and_then(|(_, v)| Some(v?.to_string_lossy().into_owned()))
        };
        let its = std::env::var_os(RESOLVER).is_none() && asks_several();
        assert_eq!(
            resolver(&curl_command(curl, "https://cdn.invalid/")).as_deref(),
            its.then_some("timeout:2 attempts:2")
        );
        for (conf, several) in [
            (
                "# nameserver 1.1.1.1\nnameserver 127.0.0.53\noptions edns0 trust-ad\nsearch lan\n",
                false,
            ),
            (
                "nameserver 10.0.0.1\n;nameserver 10.0.0.2\nnameserver\t10.0.0.3\n",
                true,
            ),
            ("", false),
        ] {
            assert_eq!(names_several(conf), several, "{conf}");
        }
        // A loopback port nothing listens on, and that the system gives to nobody who asks for any: refused at once.
        let t = std::time::Instant::now();
        let e = curl_small(curl, "http://127.0.0.1:1/index.json", &to).unwrap_err();
        assert!(unreachable(&e), "{e}");
        assert!(
            t.elapsed() < std::time::Duration::from_secs(10),
            "{:?}",
            t.elapsed()
        );
        assert!(unreachable(
            "curl https://x/index.json: exit 28: Connection timed out after 5001 milliseconds"
        ));
        // A server that answers was reached.
        assert!(!unreachable(
            "curl https://x/index.json: exit 22: The requested URL returned error: 404"
        ));
        assert!(!unreachable(
            "index.json: schema 2 is newer than this slean's 1"
        ));
    }

    /// spec 035 FR17: a download into a directory whose name has letters of any kind is one, whatever the system's code page
    /// (Windows' curl gets its arguments in that): curl is given no path of this machine's.
    #[test]
    fn a_cache_s_directory_can_have_any_name() {
        let d = scratch("any-name");
        let (release, cache) = (d.join("release"), d.join("Zoë 李 ∀"));
        std::fs::create_dir_all(&release).unwrap();
        for resume in [false, true] {
            let cmd = download_command(
                Path::new("curl"),
                "https://x/y",
                &cache.join("y"),
                resume,
                false,
            );
            assert!(cmd.get_args().all(|a| a.is_ascii()), "{cmd:?}");
            assert_eq!(cmd.get_current_dir(), Some(&*cache));
        }
        let entry = publish(&release, "lean", &[7u8; 100_000], &["Init"]);
        let index = Index {
            schema: SCHEMA,
            channel: channel(),
            objects: vec![entry.clone()],
        };
        std::fs::write(
            release.join("index.json"),
            serde_json::to_string(&index).unwrap(),
        )
        .unwrap();
        let f = fetcher(&release, &cache);
        assert_eq!(f.fetch_index().unwrap(), index);
        assert_eq!(f.fetch(&entry).unwrap(), cache.join(entry.file_name()));
        // (what one try got, the next goes on from)
        let file = cache.join(entry.file_name());
        std::fs::remove_file(&file).unwrap();
        std::fs::write(
            cache.join(format!("{}.part", entry.file_name())),
            [7u8; 1000],
        )
        .unwrap();
        assert!(verify(&f.fetch(&entry).unwrap(), &entry).is_ok());
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 035 FR17, DEC-17: a notice reaches standard error only when it is a terminal.
    #[test]
    fn notices_reach_a_terminal_only() {
        let mut out = Vec::new();
        notice_to("slean: fetching", false, &mut out);
        assert!(out.is_empty());
        notice_to("slean: fetching", true, &mut out);
        assert_eq!(out, b"slean: fetching\n");
    }

    #[test]
    fn only_loopback_mirrors_may_be_plain_http() {
        for ok in [
            "http://127.0.0.1:8080/v4.36.0-f6.2/index.json",
            "http://localhost/x",
            "http://LOCALHOST:9/x",
            "http://[::1]:9/x",
            "http://127.1.2.3/x",
            "http://user@127.0.0.1/x",
        ] {
            assert_eq!(protocols(ok), "=https,file,http", "{ok}");
        }
        for no in [
            "http://example.com/x",
            "http://127.0.0.1.example.com/x",
            "http://127.0.0.1@example.com/x",
            "http://10.0.0.1/x",
            "https://127.0.0.1/x",
            "file:///tmp/x",
        ] {
            assert_eq!(protocols(no), "=https,file", "{no}");
        }
    }

    #[test]
    fn indexes_refuse_what_this_slean_cannot_read() {
        let entry = Entry {
            project: "lean".into(),
            digest: "a".repeat(64),
            size: 3,
            content_id: "b".repeat(32),
            roots: vec!["Lean".into()],
            modules: vec!["Lean".into(), "Init".into()],
            modules_asset: None,
            lake_files: None,
            lake_files_in_pack: false,
            files: None,
            packages: vec![],
        };
        let index = Index {
            schema: SCHEMA,
            channel: channel(),
            objects: vec![entry],
        };
        let json = serde_json::to_string(&index).unwrap();
        let back = Index::parse(&json).unwrap();
        assert_eq!(
            back.objects[0].modules,
            ["Init", "Lean"],
            "modules are sorted"
        );
        let mut v: serde_json::Value = serde_json::from_str(&json).unwrap();
        v["later_field"] = serde_json::json!(1);
        assert!(Index::parse(&v.to_string()).is_ok(), "unknown fields");
        let with = |f: &dyn Fn(&mut serde_json::Value)| {
            let mut v: serde_json::Value = serde_json::from_str(&json).unwrap();
            f(&mut v);
            Index::parse(&v.to_string())
        };
        assert!(with(&|v| v["schema"] = serde_json::json!(SCHEMA + 1)).is_err());
        assert!(with(&|v| v["channel"]["pack"] = serde_json::json!(PACK + 1)).is_err());
        // FR20: an object is self-contained: an entry naming a base (a value store's delta) is
        // refused.
        assert!(with(&|v| v["objects"][0]["base"] = serde_json::json!("c".repeat(32))).is_err());
        assert!(with(&|v| v["objects"][0]["digest"] = serde_json::json!("A".repeat(64))).is_err());
        assert!(with(&|v| v["objects"][0]["content_id"] = serde_json::json!("b")).is_err());
    }

    /// spec 035 FR14: an index serves only its Lean build, and an object covers imports exactly
    /// when each is among its modules; the smallest covering object is chosen.
    #[test]
    fn objects_cover_imports_within_their_modules() {
        let d = scratch("cover");
        let lean = publish(&d, "lean", b"lean", &["Init", "Lean", "Std"]);
        let mathlib = publish(
            &d,
            "mathlib@v4.36.0",
            b"mathlib!",
            &["Init", "Lean", "Mathlib", "Std"],
        );
        let index = Index {
            schema: SCHEMA,
            channel: channel(),
            objects: vec![mathlib.clone(), lean.clone()],
        };
        assert!(index.serves(GITHASH));
        assert!(!index.serves("0000000000000000000000000000000000000000"));
        assert_eq!(index.covering(&["Lean"]), Some(&lean));
        assert_eq!(index.covering(&["Lean", "Mathlib"]), Some(&mathlib));
        assert_eq!(index.covering(&["Batteries"]), None);
        assert_eq!(index.find("lean"), Some(&lean));
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR13, FR16: an object is fetched, checked, and named only once it passes; a
    /// verified copy is reused without a download; a copy that fails its check is deleted.
    #[test]
    fn fetched_objects_are_verified_and_reused() {
        let d = scratch("fetch");
        let (release, cache) = (d.join("release"), d.join("cache"));
        std::fs::create_dir_all(&release).unwrap();
        let entry = publish(&release, "lean", &[7u8; 100_000], &["Init"]);
        let f = fetcher(&release, &cache);
        let path = f.fetch(&entry).unwrap();
        assert_eq!(path, cache.join(entry.file_name()));
        assert!(verify(&path, &entry).is_ok());
        std::fs::remove_file(release.join(entry.file_name())).unwrap();
        assert_eq!(f.fetch(&entry).unwrap(), path, "reused without a download");
        std::fs::write(&path, b"tampered").unwrap();
        assert!(
            f.fetch(&entry).is_err(),
            "re-download fails: the asset is gone"
        );
        assert!(!path.exists(), "the bad copy is deleted");
        let bad = Entry {
            digest: "f".repeat(64),
            ..entry.clone()
        };
        std::fs::write(release.join(bad.file_name()), [7u8; 100_000]).unwrap();
        assert!(
            f.fetch(&bad).is_err(),
            "contents that do not match the digest"
        );
        assert!(!f.object_path(&bad).exists());
        assert!(!cache.join(format!("{}.part", bad.file_name())).exists());
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 DEC-14: a workspace gets the object whose every package it pins at the same
    /// revision, the one holding the most packages; none when a revision differs.
    #[test]
    fn objects_are_found_by_the_revisions_a_workspace_pins() {
        let pin = |n: &str, r: &str| PackageRev {
            name: n.into(),
            rev: r.into(),
        };
        let entry = |project: &str, packages: Vec<PackageRev>| Entry {
            project: project.into(),
            digest: "0".repeat(64),
            size: 1,
            content_id: "0".repeat(32),
            roots: vec![],
            modules: vec![],
            modules_asset: None,
            lake_files: None,
            lake_files_in_pack: false,
            files: None,
            packages,
        };
        let index = Index {
            schema: SCHEMA,
            channel: channel(),
            objects: vec![
                entry("mathlib", vec![pin("mathlib", "x"), pin("aesop", "y")]),
                entry("batteries", vec![pin("batteries", "z")]),
                entry("mathlib-next", vec![pin("mathlib", "w")]),
                entry("lean", vec![]),
            ],
        };
        let all = [
            pin("mathlib", "x"),
            pin("aesop", "y"),
            pin("batteries", "z"),
        ];
        assert_eq!(index.for_pins(&all).unwrap().project, "mathlib");
        assert_eq!(index.for_pins(&all[2..]).unwrap().project, "batteries");
        assert_eq!(
            index.for_pins(&[pin("mathlib", "x")]),
            None,
            "aesop is not pinned"
        );
        assert_eq!(
            index.for_pins(&[pin("mathlib", "v")]),
            None,
            "another revision"
        );
    }

    /// spec 035 FR16, DEC-13: an object's Lake files are fetched and checked as the object is; an
    /// entry without them has none, and an asset name that is a path is refused.
    #[test]
    fn lake_files_are_fetched_and_checked_as_objects_are() {
        let d = scratch("lake");
        let (release, cache) = (d.join("release"), d.join("cache"));
        std::fs::create_dir_all(&release).unwrap();
        let mut entry = publish(&release, "lean", b"object", &["Init"]);
        let f = fetcher(&release, &cache);
        assert_eq!(f.fetch_lake_files(&entry).unwrap(), None);
        let bytes = b"lake files";
        std::fs::write(release.join(entry.lake_files_name()), bytes).unwrap();
        entry.lake_files = Some(Asset {
            name: entry.lake_files_name(),
            size: bytes.len() as u64,
            digest: slean_base::hash::hex(&slean_base::hash::digest(bytes)),
        });
        let path = f.fetch_lake_files(&entry).unwrap().unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), bytes);
        let mut wrong = entry.clone();
        wrong.lake_files.as_mut().unwrap().size += 1;
        std::fs::remove_file(&path).unwrap();
        assert!(f.fetch_lake_files(&wrong).is_err());
        let mut escape = entry.clone();
        escape.lake_files.as_mut().unwrap().name = "../x".into();
        assert!(f.fetch_lake_files(&escape).is_err());
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR16, FR39: an interrupted download resumes where it stopped: kept bytes are not fetched
    /// again. A wrong prefix makes the resumed object fail its check: it is deleted, and the download
    /// begins from the start, once.
    #[test]
    fn interrupted_downloads_resume() {
        let d = scratch("resume");
        let (release, cache) = (d.join("release"), d.join("cache"));
        std::fs::create_dir_all(&release).unwrap();
        std::fs::create_dir_all(&cache).unwrap();
        let bytes: Vec<u8> = (0..200_000u32).map(|i| (i % 251) as u8).collect();
        let entry = publish(&release, "lean", &bytes, &["Init"]);
        let part = cache.join(format!("{}.part", entry.file_name()));
        let f = fetcher(&release, &cache);
        std::fs::write(&part, &bytes[..77_777]).unwrap();
        let path = f.fetch(&entry).unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), bytes);
        for wrong in [77_777, 200_000, 300_000] {
            std::fs::remove_file(&path).unwrap();
            std::fs::write(&part, vec![0u8; wrong]).unwrap();
            f.fetch(&entry).unwrap();
            assert_eq!(
                std::fs::read(&path).unwrap(),
                bytes,
                "after {wrong} wrong bytes"
            );
        }
        std::fs::remove_file(&path).unwrap();
        std::fs::write(&part, vec![0u8; 77_777]).unwrap();
        std::fs::write(release.join(entry.file_name()), &bytes[1..]).unwrap();
        assert!(f.fetch(&entry).is_err(), "the release's file is another");
        assert!(
            !part.exists() && !path.exists(),
            "a download that fails its check is deleted"
        );
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR39: what a download does after each of curl's errors: go on, begin from the start (once),
    /// or give up, as after an answer that another try gets too.
    #[test]
    fn a_failed_download_is_tried_again_where_that_can_help() {
        let of = |code: u32, said: &str| {
            format!("curl https://x/y.slean: exit {code}: curl: ({code}) {said}")
        };
        let http = |status: u32| of(22, &format!("The requested URL returned error: {status}"));
        for (err, some, next) in [
            (
                of(18, "transfer closed with 9 bytes remaining to read"),
                true,
                Try::On,
            ),
            (of(28, "Operation too slow"), false, Try::On),
            (of(28, "Connection timed out"), false, Try::On),
            (
                of(28, "Resolving timed out after 5000 milliseconds"),
                false,
                Try::No,
            ),
            (
                of(28, "Resolving timed out after 5000 milliseconds"),
                true,
                Try::On,
            ),
            (of(52, "Empty reply from server"), false, Try::On),
            (
                of(56, "Recv failure: Connection reset by peer"),
                false,
                Try::On,
            ),
            (of(33, "Cannot resume"), true, Try::Anew),
            (http(416), true, Try::Anew),
            (http(503), false, Try::On),
            (http(429), false, Try::On),
            (http(404), true, Try::No),
            (http(403), false, Try::No),
            (of(6, "Could not resolve host"), false, Try::No),
            (of(6, "Could not resolve host"), true, Try::On),
            (
                of(23, "Failure writing output to destination"),
                true,
                Try::No,
            ),
            (of(63, "Maximum file size exceeded"), false, Try::Anew),
            ("index.json: not an index".to_string(), false, Try::Anew),
        ] {
            assert_eq!(
                next_try(&err, some, true),
                next,
                "{err}, some of it there: {some}"
            );
        }
        // (the one name server that was silent may know the address now)
        let silent = of(28, "Resolving timed out after 5000 milliseconds");
        assert_eq!(next_try(&silent, false, false), Try::On);
    }

    /// spec 035 FR39: a download waits for another of the same file as long as that one gets further, and
    /// no longer: then it is made apart, in a file no other writes.
    #[test]
    fn a_download_waits_for_one_that_gets_further() {
        let d = scratch("hold");
        let (lock, part) = (d.join("x.lock"), d.join("x.part"));
        let ms = Duration::from_millis;
        let held = hold(&lock, &part, ms(300)).expect("nobody holds it");
        let t = Instant::now();
        assert!(
            hold(&lock, &part, ms(300)).is_none(),
            "its holder gets nothing"
        );
        assert!(t.elapsed() >= ms(300));
        slean_base::sync::scope(|s| {
            // (longer than the other one's patience in all, and each step much shorter: on a full machine this thread can be without a
            // processor for a second)
            s.spawn(|| {
                for n in 1..=25 {
                    std::fs::write(&part, vec![0u8; n]).unwrap();
                    std::thread::sleep(ms(200));
                }
                drop(held);
            });
            assert!(
                hold(&lock, &part, ms(4000)).is_some(),
                "its holder gets further, then ends"
            );
        });
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR39: threads that want one asset at once download it once; one that finds the lock held
    /// by a download that gets no further would fetch a copy of its own ([`hold`]).
    #[test]
    fn an_asset_is_downloaded_once_at_a_time() {
        let d = scratch("once");
        let (release, cache) = (d.join("release"), d.join("cache"));
        std::fs::create_dir_all(&release).unwrap();
        let entry = publish(&release, "lean", &[3u8; 300_000], &["Init"]);
        let f = fetcher(&release, &cache);
        slean_base::sync::scope(|s| {
            for _ in 0..8 {
                s.spawn(|| assert!(verify(&f.fetch(&entry).unwrap(), &entry).is_ok()));
            }
        });
        let mut there: Vec<String> = std::fs::read_dir(&cache)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        there.sort();
        let name = entry.file_name();
        assert_eq!(there, [name.clone(), format!("{name}.lock")]);
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR14: the index is fetched and checked as it is published.
    #[test]
    fn indexes_are_fetched_and_checked() {
        let d = scratch("index");
        let (release, cache) = (d.join("release"), d.join("cache"));
        std::fs::create_dir_all(&release).unwrap();
        let entry = publish(&release, "lean", b"x", &["Init"]);
        let index = Index {
            schema: SCHEMA,
            channel: channel(),
            objects: vec![entry],
        };
        std::fs::write(
            release.join("index.json"),
            serde_json::to_string(&index).unwrap(),
        )
        .unwrap();
        let f = fetcher(&release, &cache);
        assert_eq!(f.fetch_index().unwrap(), index);
        let (pack, made) = (PACK + 1, "0".repeat(32));
        for channel in [Channel { pack, ..channel() }, Channel { made, ..channel() }] {
            let other = Index {
                channel,
                ..index.clone()
            };
            let json = serde_json::to_string(&other).unwrap();
            std::fs::write(release.join("index.json"), json).unwrap();
            assert!(
                f.fetch_index().is_err(),
                "a channel of another pack revision, or another slean's"
            );
        }
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR17: the CDN's notes go to the log `SLEAN_LOG=cdn=<file>` names, and nowhere
    /// without one.
    #[test]
    fn notes_go_to_the_named_log_only() {
        let d = scratch("log");
        let file = d.join("cdn.log");
        log_to(Some(&file), "slean-cdn: one");
        log_to(Some(&file), "slean-cdn: two");
        log_to(None, "slean-cdn: nowhere");
        assert_eq!(
            std::fs::read_to_string(&file).unwrap(),
            "slean-cdn: one\nslean-cdn: two\n"
        );
        let _ = std::fs::remove_dir_all(d);
    }
}
