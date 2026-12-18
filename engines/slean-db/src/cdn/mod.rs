//! slean-cdn (spec 035): the index of prebuilt `.slean` databases a channel publishes, and their
//! verified, resumable fetch into the cache, shared by slean and the bootstrapper (DEC-2).
//!
//! An object is a closure database named by its file's BLAKE3-256 digest (FR1, DEC-1); a channel
//! is one Lean build and database format (Lean version and githash, `crate::format::VERSION`,
//! `values::LAYOUT`), with one `index.json` (FR2). Downloads go through the system's `curl`
//! (`-fL`, resuming with `-C -`), so that slean carries no TLS stack (DEC-2). A fetched object is
//! data: this crate only downloads, checks and names files.

#![forbid(unsafe_code)]

pub mod core;
pub mod install;

use serde::{Deserialize, Serialize};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The index schema this fetcher reads and the publisher writes (FR2).
pub const SCHEMA: u32 = 1;

/// slean's GitHub repository (`owner/name`): its releases (spec 035), and the elan toolchains they
/// install as (`<repo>:<tag>`). With [`CDN_REPO`], the one place a repository is named.
pub const SLEAN_REPO: &str = "vjeux/slean";

/// The CDN's GitHub repository (`owner/name`), whose releases are the channels (DEC-6).
pub const CDN_REPO: &str = "vjeux/slean-cdn";

/// The CDN's revision of the channels this build reads and publishes: the second number of a
/// channel's tag (FR3, DEC-7). A channel's objects are deltas over the Lean core of the toolchains
/// that read it (FR8), so a release whose core store changes takes a new revision: `v4.36.0-f6.3`
/// serves v4.36.0-slean.1.2.0, `v4.36.0-f6.4` serves 1.3.0 and 1.3.1, whose store records Lake's part
/// hashes and keeps its module table raw (spec 017 FR45, FR49), and `v4.36.0-f7.5` the builds of value
/// store layout 4 (database format 7, Dec 14), which nothing serves until its objects are published.
pub const REVISION: u32 = 5;

/// The CDN's revision of the channels of packs (spec 035 FR22: an object is a compact package pack,
/// spec 017 DEC-9), the second number of their tags: `v4.36.0-pk2.1` serves the toolchains whose
/// Lean core is a package pack of pack revision 2.
pub const PACK_REVISION: u32 = 1;

/// The pack revision this slean reads and publishes in a channel of packs (FR22).
pub const PACK: u32 = slean_pack::format::REVISION;

/// The Lean core's package pack in a toolchain's `lib/lean`, whose presence makes the toolchain
/// read a channel of packs (FR22).
pub const CORE_PACK: &str = slean_pack::install::CORE;

/// One Lean build and database format: the key of an index (FR2, spec 035 Terms).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Channel {
    /// `4.36.0`.
    pub lean_version: String,
    /// `lean --githash`: every hydrated file carries it, and Lean refuses another build's parts.
    pub lean_githash: String,
    /// `crate::format::VERSION`.
    pub format: u32,
    /// `crate::values::LAYOUT`.
    pub layout: u32,
    /// The CDN's revision ([`REVISION`], DEC-7). Indexes written before revision 4 have none: their
    /// revision is their layout.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub revision: u32,
    /// spec 035 FR22: the pack revision of a channel of packs (`slean_pack::format::REVISION`), whose
    /// objects are compact package packs; 0 for a channel of value stores.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub pack: u32,
}

fn is_zero(n: &u32) -> bool {
    *n == 0
}

impl Channel {
    /// The channel's release tag on the CDN repository (FR3, DEC-7): `v4.36.0-f6.4`; a channel of
    /// packs (FR22) `v4.36.0-pk2.1`.
    pub fn tag(&self) -> String {
        if self.pack != 0 {
            return format!("v{}-pk{}.{}", self.lean_version, self.pack, self.revision);
        }
        let revision = if self.revision == 0 {
            self.layout
        } else {
            self.revision
        };
        format!("v{}-f{}.{revision}", self.lean_version, self.format)
    }

    /// spec 035 FR22: the channel of packs of the Lean `lean_version` built as `lean_githash`, which
    /// this slean reads and publishes.
    pub fn of_packs(lean_version: &str, lean_githash: &str) -> Channel {
        Channel {
            lean_version: lean_version.to_string(),
            lean_githash: lean_githash.to_string(),
            format: 0,
            layout: 0,
            revision: PACK_REVISION,
            pack: PACK,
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
    /// The value store's content id (lowercase hex), which names its hydrated modules (FR1).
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
    /// The Lake packages the object holds, each at the git revision it was built from (DEC-5): a
    /// workspace whose `lake-manifest.json` pins every one of them at that revision can use it.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub packages: Vec<PackageRev>,
    /// For a delta store (FR8), the content id of the store it is written against: the
    /// toolchain's Lean core (spec 035 FR8), whose objects it does not repeat.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub base: Option<String>,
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
        format!("{}.slean", self.digest)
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

/// What a fetcher can read: the database format versions and value store layouts it knows (FR2).
#[derive(Clone, Copy, Debug)]
pub struct Known<'a> {
    pub formats: &'a [u32],
    pub layouts: &'a [u32],
    /// The pack revisions of the channels of packs it reads (FR22).
    pub packs: &'a [u32],
}

impl Index {
    /// Parses and checks an index (FR2): refuses a schema, format version or layout this fetcher
    /// does not know, and an entry that is not well formed.
    pub fn parse(json: &str, known: Known) -> Result<Index, String> {
        let mut index: Index =
            serde_json::from_str(json).map_err(|e| format!("index.json: {e}"))?;
        if index.schema > SCHEMA {
            return Err(format!(
                "index.json: schema {} is newer than this slean's {SCHEMA}",
                index.schema
            ));
        }
        let c = &index.channel;
        if c.pack != 0 {
            if !known.packs.contains(&c.pack) {
                return Err(format!(
                    "index.json: channel {} (pack revision {}) is not one this slean reads",
                    c.tag(),
                    c.pack
                ));
            }
        } else if !known.formats.contains(&c.format) || !known.layouts.contains(&c.layout) {
            return Err(format!(
                "index.json: channel {} (format {}, layout {}) is not one this slean reads",
                c.tag(),
                c.format,
                c.layout
            ));
        }
        for e in &mut index.objects {
            if !is_hex(&e.digest, 64)
                || !is_hex(&e.content_id, 32)
                || e.base.as_deref().is_some_and(|b| !is_hex(b, 32))
            {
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

fn is_hex(s: &str, len: usize) -> bool {
    s.len() == len
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// A file's size and BLAKE3-256 digest (lowercase hex).
pub fn digest_file(path: &Path) -> Result<(u64, String), String> {
    let mut f = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut h = blake3::Hasher::new();
    let mut buf = vec![0u8; 1 << 20];
    let mut size = 0u64;
    loop {
        let n = f
            .read(&mut buf)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
        size += n as u64;
    }
    Ok((size, h.finalize().to_hex().to_string()))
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
/// fetch starting, or a fallback because the CDN cannot be reached. Piped or captured, standard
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
    /// The `curl` to run.
    pub curl: PathBuf,
}

impl Fetcher {
    /// A fetcher of `base_url` into the default cache (FR4).
    pub fn new(base_url: &str) -> Fetcher {
        Fetcher {
            base_url: base_url.trim_end_matches('/').to_string(),
            cache: default_cache(),
            curl: PathBuf::from("curl"),
        }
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
        if dst.exists() {
            match verify_asset(&dst, asset) {
                Ok(()) => return Ok(dst),
                Err(e) => {
                    log(&format!("slean-cdn: {e}; downloading it again"));
                    let _ = std::fs::remove_file(&dst);
                }
            }
        }
        std::fs::create_dir_all(&self.cache)
            .map_err(|e| format!("{}: {e}", self.cache.display()))?;
        let part = self.cache.join(format!("{}.part", asset.name));
        let url = format!("{}/{}", self.base_url, asset.name);
        if let Err(e) = self.download(&url, &part, true) {
            // A server that cannot resume (no byte ranges) fails a resumed download: start over.
            if !part.exists() {
                return Err(e);
            }
            log(&format!(
                "slean-cdn: {e}; downloading {what} from the start"
            ));
            let _ = std::fs::remove_file(&part);
            self.download(&url, &part, false)?;
        }
        if let Err(e) = verify_asset(&part, asset) {
            let _ = std::fs::remove_file(&part);
            return Err(e);
        }
        std::fs::rename(&part, &dst).map_err(|e| format!("{}: {e}", dst.display()))?;
        log(&format!(
            "slean-cdn: fetched {what} ({} bytes) from {url}",
            asset.size
        ));
        gc_cache(&self.cache, &dst);
        Ok(dst)
    }

    /// The channel's index (FR2), downloaded afresh: it is the one asset that changes.
    pub fn fetch_index(&self, known: Known) -> Result<Index, String> {
        std::fs::create_dir_all(&self.cache)
            .map_err(|e| format!("{}: {e}", self.cache.display()))?;
        let tmp = self
            .cache
            .join(format!("index.json.{}.part", std::process::id()));
        let r = self.download_small(&format!("{}/index.json", self.base_url), &tmp);
        let text = r.and_then(|()| {
            std::fs::read_to_string(&tmp).map_err(|e| format!("{}: {e}", tmp.display()))
        });
        let _ = std::fs::remove_file(&tmp);
        Index::parse(&text?, known)
    }

    fn download(&self, url: &str, to: &Path, resume: bool) -> Result<(), String> {
        curl(&self.curl, url, to, resume)
    }

    fn download_small(&self, url: &str, to: &Path) -> Result<(), String> {
        curl_small(&self.curl, url, to)
    }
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
/// open within 5 seconds (FR5), so that a machine offline or behind a firewall falls back at once.
fn curl_command(curl: &Path, url: &str) -> Command {
    let mut cmd = Command::new(curl);
    cmd.args(["-fsSL", "--connect-timeout", "5", "--proto", protocols(url)])
        .args(["--proto-redir", "=https,file"]);
    cmd
}

/// The body of `url` (https or file; http to this machine, [`protocols`]) fetched with the system's
/// curl (DEC-2), retrying 3 times, within `max_time` seconds when given: for the pages and small
/// files slean's tools read (xtask's corpus census, its Kimina datasets), not for archives, which
/// [`curl`] writes to disk.
pub fn curl_get(curl: &Path, url: &str, max_time: Option<u32>) -> Result<Vec<u8>, String> {
    let mut cmd = curl_command(curl, url);
    cmd.args(["--retry", "3"]);
    if let Some(t) = max_time {
        cmd.args(["--max-time", &t.to_string()]);
    }
    Ok(run(cmd.arg(url), curl, url)?.stdout)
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

/// [`curl`] for a small file a build waits on, a channel's index: at most 15 seconds, one retry.
pub fn curl_small(curl: &Path, url: &str, to: &Path) -> Result<(), String> {
    run(&mut download_command(curl, url, to, false, true), curl, url).map(drop)
}

/// The command [`curl`] (`small`: [`curl_small`]) runs.
fn download_command(curl: &Path, url: &str, to: &Path, resume: bool, small: bool) -> Command {
    let mut cmd = curl_command(curl, url);
    if small {
        cmd.args(["--max-time", "15", "--retry", "1"]);
    } else {
        cmd.args(["--retry", "3"]);
    }
    if resume && to.exists() {
        cmd.args(["-C", "-"]);
    }
    cmd.arg("-o").arg(to).arg(url);
    cmd
}

/// Runs a curl command; a failure names curl's exit code ([`unreachable`] reads it).
fn run(cmd: &mut Command, curl: &Path, url: &str) -> Result<std::process::Output, String> {
    let out = cmd
        .output()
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
    err.starts_with("curl ")
        && [5, 6, 7, 28, 35, 52, 55, 56]
            .iter()
            .any(|c| err.contains(&format!(": exit {c}: ")))
}

/// spec 007 FR9: the CDN cache kept under `SLEAN_TUNE=cdn-max-bytes` (default 20 GiB), its
/// hydrated objects under half of it, least recently used first; `keep` (an object just fetched)
/// stays. What goes is fetched or hydrated again when asked for: installs hold copies or links.
pub fn gc_cache(cache: &Path, keep: &Path) {
    let max: u64 =
        slean_base::tune("cdn-max-bytes").unwrap_or_else(|| slean_base::lru::budget("cdn"));
    slean_base::evict_lru(&cache.join("hydrated"), max / 2, &[]);
    slean_base::evict_lru(cache, max, &[keep]);
}

/// slean-config's cache `cdn` (FR4: `$XDG_CACHE_HOME/slean/cdn`, else `~/.cache/slean/cdn`;
/// spec 007 FR1), else the temporary directory's `slean/cdn`.
pub fn default_cache() -> PathBuf {
    slean_base::cache_dir("cdn").unwrap_or_else(|| std::env::temp_dir().join("slean").join("cdn"))
}

#[cfg(test)]
mod tests {
    use super::*;

    const KNOWN: Known = Known {
        formats: &[6],
        layouts: &[1],
        packs: &[crate::cdn::PACK],
    };

    fn scratch(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("slean-cdn-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    fn channel() -> Channel {
        Channel {
            lean_version: "4.36.0".into(),
            lean_githash: "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9".into(),
            format: 6,
            layout: 1,
            revision: 0,
            pack: 0,
        }
    }

    /// spec 035 FR15, DEC-16: a channel's tag names the CDN's revision; the indexes written before
    /// revision 4 carry none, and their tag names their layout, as they were published.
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

    #[test]
    fn channel_tags_name_the_cdn_revision() {
        // This build's: database format 7, store layout 4.
        let ch = Channel {
            format: 7,
            layout: 4,
            revision: REVISION,
            pack: 0,
            ..channel()
        };
        assert_eq!(ch.tag(), "v4.36.0-f7.5");
        assert!(
            serde_json::to_string(&ch)
                .unwrap()
                .contains("\"revision\":5")
        );
        // 1.3.x's channel, database format 6 and layout 3, is not this build's.
        let f64 = Channel {
            format: 6,
            layout: 3,
            revision: 4,
            pack: 0,
            ..channel()
        };
        assert_eq!(f64.tag(), "v4.36.0-f6.4");
        assert_ne!(f64.tag(), ch.tag());
        let old: Channel = serde_json::from_str(
            r#"{"lean_version": "4.36.0", "lean_githash": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9", "format": 6, "layout": 3}"#,
        )
        .unwrap();
        assert_eq!((old.revision, old.tag().as_str()), (0, "v4.36.0-f6.3"));
    }

    /// An object with these bytes, published in `dir`, and its entry.
    fn publish(dir: &Path, project: &str, bytes: &[u8], modules: &[&str]) -> Entry {
        let digest = blake3::hash(bytes).to_hex().to_string();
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
            packages: vec![],
            base: None,
        }
    }

    fn fetcher(release: &Path, cache: &Path) -> Fetcher {
        Fetcher {
            base_url: format!("file://{}", release.display()),
            cache: cache.to_path_buf(),
            curl: PathBuf::from("curl"),
        }
    }

    /// spec 035 FR15: a channel's release tag names its Lean version, format version and layout.
    #[test]
    fn channels_are_tagged_by_lean_format_and_layout() {
        assert_eq!(channel().tag(), "v4.36.0-f6.1");
    }

    /// spec 035 FR14: an index round-trips, unknown fields are ignored, and a newer schema, an
    /// unknown format version or layout, or a malformed digest is refused.
    /// spec 035 DEC-11: curl fetches over https or from files, and over plain http only from this
    /// machine (a loopback mirror, perf-sat's benchmark): nothing between to tamper, and objects
    /// are checked by digest anyway (FR1).
    /// spec 035 FR17: a CDN that cannot be reached fails at once (a connection opens within 5
    /// seconds; the index arrives within 15, with one retry), and the error says so.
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
            ["--retry", "1"],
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
        for w in [["--connect-timeout", "5"], ["--retry", "3"]] {
            assert!(big.windows(2).any(|p| p == w), "{big:?}");
        }
        assert!(!big.iter().any(|a| a == "--max-time"), "{big:?}");
        // A loopback port nothing listens on: refused at once.
        let port = std::net::TcpListener::bind("127.0.0.1:0")
            .unwrap()
            .local_addr()
            .unwrap()
            .port();
        let t = std::time::Instant::now();
        let url = format!("http://127.0.0.1:{port}/index.json");
        let e = curl_small(curl, &url, &to).unwrap_err();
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
            packages: vec![],
            base: None,
        };
        let index = Index {
            schema: SCHEMA,
            channel: channel(),
            objects: vec![entry],
        };
        let json = serde_json::to_string(&index).unwrap();
        let back = Index::parse(&json, KNOWN).unwrap();
        assert_eq!(
            back.objects[0].modules,
            ["Init", "Lean"],
            "modules are sorted"
        );
        // FR8: a delta store's entry names its base by content id.
        let mut delta = index.clone();
        delta.objects[0].base = Some("c".repeat(32));
        let back = Index::parse(&serde_json::to_string(&delta).unwrap(), KNOWN).unwrap();
        assert_eq!(back.objects[0].base.as_deref(), Some(&*"c".repeat(32)));
        delta.objects[0].base = Some("not a content id".into());
        assert!(Index::parse(&serde_json::to_string(&delta).unwrap(), KNOWN).is_err());
        let mut v: serde_json::Value = serde_json::from_str(&json).unwrap();
        v["later_field"] = serde_json::json!(1);
        assert!(
            Index::parse(&v.to_string(), KNOWN).is_ok(),
            "unknown fields"
        );
        let with = |f: &dyn Fn(&mut serde_json::Value)| {
            let mut v: serde_json::Value = serde_json::from_str(&json).unwrap();
            f(&mut v);
            Index::parse(&v.to_string(), KNOWN)
        };
        assert!(with(&|v| v["schema"] = serde_json::json!(SCHEMA + 1)).is_err());
        assert!(with(&|v| v["channel"]["format"] = serde_json::json!(7)).is_err());
        assert!(with(&|v| v["channel"]["layout"] = serde_json::json!(2)).is_err());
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
        assert!(index.serves("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"));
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
            packages,
            base: None,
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
            digest: blake3::hash(bytes).to_hex().to_string(),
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

    /// spec 035 FR16: an interrupted download resumes where it stopped: kept bytes are not fetched
    /// again (a wrong prefix makes the resumed object fail its check, and is then deleted).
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
        std::fs::write(&part, vec![0u8; 77_777]).unwrap();
        assert!(f.fetch(&entry).is_err(), "resumed after the wrong prefix");
        assert!(
            !part.exists(),
            "a partial download that fails its check is deleted"
        );
        std::fs::write(&part, &bytes[..77_777]).unwrap();
        let path = f.fetch(&entry).unwrap();
        assert_eq!(std::fs::read(path).unwrap(), bytes);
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
        assert_eq!(f.fetch_index(KNOWN).unwrap(), index);
        let unknown = Known {
            formats: &[5],
            layouts: &[1],
            packs: &[crate::cdn::PACK],
        };
        assert!(f.fetch_index(unknown).is_err());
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
