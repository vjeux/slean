//! spec 031 FR44: `lake cache get`, `lake cache put` and `lake cache put-staged` natively: Lake's
//! remote cache services (Lake/Config/Cache.lean `CacheService`: Reservoir or an S3 bucket, its
//! artifacts moved by one `curl -Z` run each way and its revisions' mappings by `curl`), the system
//! configuration that names them (Lake/Load/Toml.lean `loadLakeConfig`), and the commands
//! (Lake/CLI/Main.lean `cache.get`, `cache.put`, `cache.putStaged`). What Lake would decide
//! differently from what is ported here goes to Lake ([`Unported`]).

use super::cache_cmd::{Entry, load_map, output_descrs, write_map_as};
use super::hash::Hash;
use std::io::{BufRead, Read, Write};
use std::path::{Path, PathBuf};

/// The MIME type of a Lake/Reservoir artifact.
pub const ARTIFACT_CONTENT_TYPE: &str = "application/vnd.reservoir.artifact";
/// The MIME type of a revision's input-to-output mappings.
pub const MAP_CONTENT_TYPE: &str = "application/vnd.reservoir.outputs+json-lines";
/// `Reservoir.lakeHeaders`.
pub const RESERVOIR_HEADERS: [&str; 2] = [
    "X-Reservoir-Api-Version:1.0.0",
    "X-Lake-Registry-Api-Version:0.1.0",
];

/// A command line or a configuration the port leaves to Lake: the reason.
#[derive(Debug)]
pub struct Unported(pub String);

/// Lake's log of a CLI command, streamed to standard error at the out level (`LoggerIO`).
pub struct Log {
    pub min: u8,
}

impl Log {
    fn entry(&mut self, rank: u8, level: &str, msg: &str) {
        if rank >= self.min {
            let _ = writeln!(std::io::stderr().lock(), "{level}: {msg}");
        }
    }
    pub fn trace(&mut self, msg: &str) {
        self.entry(0, "trace", msg);
    }
    pub fn info(&mut self, msg: &str) {
        self.entry(1, "info", msg);
    }
    pub fn warning(&mut self, msg: &str) {
        self.entry(2, "warning", msg);
    }
    pub fn error(&mut self, msg: &str) {
        self.entry(3, "error", msg);
    }
}

/// A failure already logged (Lake's `failure`, after `logError`).
#[derive(Debug)]
pub struct Failed;

/// `error msg`: logged, then the failure.
fn fail<T>(log: &mut Log, msg: &str) -> Result<T, Failed> {
    log.error(msg);
    Err(Failed)
}

/// `CacheServiceScope`: a scope (`--scope`) or a GitHub repository (`--repo`).
#[derive(Clone, Debug, PartialEq)]
pub enum Scope {
    Str(String),
    Repo(String),
}

impl Scope {
    pub fn is_repo(&self) -> bool {
        matches!(self, Scope::Repo(_))
    }
    pub fn as_str(&self) -> &str {
        match self {
            Scope::Str(s) | Scope::Repo(s) => s,
        }
    }
}

impl std::fmt::Display for Scope {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// `CacheService`: Reservoir (its API endpoint) or an S3 bucket (its artifact and revision
/// endpoints, and the key uploads sign with).
#[derive(Clone, Debug, Default)]
pub struct Service {
    pub name: Option<String>,
    pub key: String,
    pub artifact_endpoint: String,
    pub revision_endpoint: String,
    pub is_reservoir: bool,
    pub api_endpoint: String,
}

impl Service {
    pub fn reservoir(api: &str, name: Option<&str>) -> Service {
        Service {
            name: name.map(str::to_string),
            is_reservoir: true,
            api_endpoint: api.to_string(),
            ..Service::default()
        }
    }
    pub fn download(art: &str, rev: &str, name: Option<&str>) -> Service {
        Service {
            name: name.map(str::to_string),
            artifact_endpoint: art.to_string(),
            revision_endpoint: rev.to_string(),
            ..Service::default()
        }
    }
    pub fn with_key(mut self, key: &str) -> Service {
        self.key = key.to_string();
        self
    }
}

/// `appendScope`: each `/`-separated component of the scope URI-encoded after a `/`.
fn append_scope(endpoint: &str, scope: &str) -> String {
    let mut s = endpoint.to_string();
    for c in scope.split('/') {
        s.push('/');
        s.push_str(&super::build_cache::uri_encode(c));
    }
    s
}

fn s3_artifact_url(hash: Hash, s: &Service, scope: &Scope) -> String {
    format!(
        "{}/{hash}.art",
        append_scope(&s.artifact_endpoint, scope.as_str())
    )
}

fn reservoir_base(s: &Service, scope: &Scope) -> String {
    match scope {
        Scope::Repo(r) => append_scope(&format!("{}/repositories", s.api_endpoint), r),
        Scope::Str(r) => append_scope(&format!("{}/packages", s.api_endpoint), r),
    }
}

/// `CacheService.artifactUrl`.
pub fn artifact_url(hash: Hash, s: &Service, scope: &Scope) -> String {
    if s.is_reservoir {
        format!("{}/artifacts/{hash}.art", reservoir_base(s, scope))
    } else {
        s3_artifact_url(hash, s, scope)
    }
}

/// `StdVer.parse` then `toString`: `major.minor.patch` (each a natural number, printed without
/// leading zeros), with an optional `-<special>` of letters, digits, `.` and `-`.
pub fn std_ver(s: &str) -> Option<String> {
    let (core, special) = match s.split_once('-') {
        Some((c, sp)) => (c, Some(sp)),
        None => (s, None),
    };
    let nums: Vec<&str> = core.split('.').collect();
    if nums.len() != 3
        || nums
            .iter()
            .any(|n| n.is_empty() || !n.bytes().all(|b| b.is_ascii_digit()))
    {
        return None;
    }
    let nums: Vec<u64> = nums.iter().map(|n| n.parse().unwrap_or(0)).collect();
    let mut out = format!("{}.{}.{}", nums[0], nums[1], nums[2]);
    if let Some(sp) = special {
        if sp.is_empty()
            || !sp
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'-')
        {
            return None;
        }
        out = format!("{out}-{sp}");
    }
    Some(out)
}

/// `Date.ofString?`: `YYYY-MM-DD` with a valid month and day.
fn date_of(s: &str) -> Option<String> {
    let b = s.as_bytes();
    if b.len() != 10 || b[4] != b'-' || b[7] != b'-' {
        return None;
    }
    let (y, m, d) = (
        s[..4].parse::<u32>().ok()?,
        s[5..7].parse::<u32>().ok()?,
        s[8..].parse::<u32>().ok()?,
    );
    ((1..=12).contains(&m) && (1..=31).contains(&d)).then(|| format!("{y:04}-{m:02}-{d:02}"))
}

/// `normalizeToolchain` (`ToolchainVer.ofString`, then `toString`): a release, nightly or PR
/// release of Lean's official origins in its canonical form, anything else as it is.
pub fn normalize_toolchain(ver: &str) -> String {
    const DEF: &str = "leanprover/lean4";
    const PR: &str = "leanprover/lean4-pr-releases";
    let (origin, tag) = match ver.split_once(':') {
        Some((o, t)) => (o, t),
        None => ("", ver),
    };
    let no_origin = origin.is_empty();
    if let Some(v) = tag.strip_prefix('v') {
        if let Some(sv) = std_ver(v)
            && (no_origin || origin == DEF)
        {
            return format!("{DEF}:v{sv}");
        }
    } else if let Some(rest) = tag.strip_prefix("nightly-") {
        let date = rest.get(..10).and_then(date_of);
        let rev = rest
            .get(10..)
            .and_then(|r| r.strip_prefix("-rev"))
            .and_then(|r| r.parse::<u64>().ok());
        if let Some(date) = date
            && (rest.chars().count() <= 10 || rev.is_some())
        {
            let ok = no_origin
                || origin
                    .strip_prefix(DEF)
                    .is_some_and(|s| s.is_empty() || s == "-nightly");
            if ok {
                return format!(
                    "{DEF}:nightly-{date}{}",
                    rev.map(|r| format!("-rev{r}")).unwrap_or_default()
                );
            }
        }
    } else if let Some(n) = tag.strip_prefix("pr-release-") {
        if let Ok(n) = n.parse::<u64>()
            && (no_origin || origin == PR)
        {
            return format!("{PR}:pr-release-{n}");
        }
    } else if let Some(sv) = std_ver(ver)
        && (no_origin || origin == DEF)
    {
        return format!("{DEF}:v{sv}");
    }
    ver.to_string()
}

/// `toolchain2Dir`: a toolchain name as a directory name (`/` as `--`, `:` as `---`).
pub fn toolchain_to_dir(t: &str) -> String {
    t.replace('/', "--").replace(':', "---")
}

fn s3_revision_url(
    rev: &str,
    s: &Service,
    scope: &Scope,
    platform: &str,
    toolchain: &str,
) -> String {
    match scope {
        Scope::Str(sc) => format!("{}/{rev}.jsonl", append_scope(&s.revision_endpoint, sc)),
        Scope::Repo(sc) => {
            let mut url = append_scope(&s.revision_endpoint, sc);
            if !platform.is_empty() {
                url = format!("{url}/pt/{}", super::build_cache::uri_encode(platform));
            }
            if !toolchain.is_empty() {
                url = format!(
                    "{url}/tc/{}",
                    super::build_cache::uri_encode(&toolchain_to_dir(toolchain))
                );
            }
            format!("{url}/{rev}.jsonl")
        }
    }
}

/// `CacheService.revisionUrl`.
fn revision_url(rev: &str, s: &Service, scope: &Scope, platform: &str, toolchain: &str) -> String {
    if s.is_reservoir {
        let mut url = format!("{}/build-outputs?rev={rev}", reservoir_base(s, scope));
        if !platform.is_empty() {
            url = format!(
                "{url}&platform={}",
                super::build_cache::uri_encode(platform)
            );
        }
        if !toolchain.is_empty() {
            url = format!(
                "{url}&toolchain={}",
                super::build_cache::uri_encode(toolchain)
            );
        }
        url
    } else {
        s3_revision_url(rev, s, scope, platform, toolchain)
    }
}

/// `Internal.getCurl`: `CURL`, else `curl`.
pub(crate) fn curl() -> String {
    std::env::var("CURL").unwrap_or_else(|_| "curl".into())
}

/// curl's `%{json}` output as Lake reads it (`Json.parse`, a `JsonObject`).
fn curl_json(text: &str) -> Result<serde_json::Map<String, serde_json::Value>, String> {
    match serde_json::from_str::<serde_json::Value>(text.trim()) {
        Ok(serde_json::Value::Object(o)) => Ok(o),
        Ok(_) => Err("expected an object".into()),
        Err(e) => Err(e.to_string()),
    }
}

/// `response_code`, else `http_code`, as Lake reads it.
fn response_code(data: &serde_json::Map<String, serde_json::Value>) -> Result<Option<u64>, String> {
    match data.get("response_code").or_else(|| data.get("http_code")) {
        None | Some(serde_json::Value::Null) => Ok(None),
        Some(v) => v
            .as_u64()
            .map(Some)
            .ok_or_else(|| format!("expected a natural number: {v}")),
    }
}

/// `captureProc'`: the command's standard output and error, a failure (its output logged as
/// Lake's `proc` logs it) when it exits with an error.
fn capture(log: &mut Log, cmd: &str, args: &[String]) -> Result<(String, String), Failed> {
    let out = std::process::Command::new(cmd).args(args).output();
    let out = match out {
        Ok(o) => o,
        Err(e) => return fail(log, &format!("failed to execute '{cmd}': {e}")),
    };
    let (stdout, stderr) = (
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    );
    if out.status.success() {
        return Ok((stdout, stderr));
    }
    log.trace(&super::exe::cmd_log(Path::new(cmd), args));
    for (name, text) in [("stdout", &stdout), ("stderr", &stderr)] {
        let t = text.trim();
        if !t.is_empty() {
            log.info(&format!("{name}:\n{t}"));
        }
    }
    fail(
        log,
        &format!(
            "external command '{cmd}' exited with code {}",
            out.status.code().unwrap_or(1)
        ),
    )
}

/// `uploadS3`: one file `PUT` to an S3 bucket, signed with the key.
fn upload_s3(
    log: &mut Log,
    file: &Path,
    content_type: &str,
    url: &str,
    key: &str,
) -> Result<(), Failed> {
    let args: Vec<String> = [
        "-s",
        "-w",
        "%{stderr}%{json}\n",
        "--aws-sigv4",
        "aws:amz:auto:s3",
        "--user",
        key,
        "-X",
        "PUT",
        "-T",
        &file.display().to_string(),
        url,
        "-H",
        &format!("Content-Type: {content_type}"),
    ]
    .map(String::from)
    .to_vec();
    let (stdout, stderr) = capture(log, &curl(), &args)?;
    match curl_json(&stderr) {
        Ok(data) => {
            let code = match response_code(&data) {
                Ok(Some(c)) => c,
                Ok(None) => {
                    return fail(
                        log,
                        &format!(
                            "curl's JSON output did not contain a response code; JSON received:\n{stderr}"
                        ),
                    );
                }
                Err(e) => {
                    return fail(
                        log,
                        &format!(
                            "curl's JSON output contained an invalid JSON response code: {e}; JSON received:\n{stderr}"
                        ),
                    );
                }
            };
            if code != 200 {
                return fail(
                    log,
                    &format!("failed to upload artifact, error {code}; received:\n{stdout}"),
                );
            }
            Ok(())
        }
        Err(e) => fail(
            log,
            &format!("curl produced invalid JSON output: {e}; received:\n{stderr}"),
        ),
    }
}

/// `getUrl?`: a URL's body (`None` on a 404).
fn get_url(log: &mut Log, url: &str, headers: &[&str]) -> Result<Option<String>, Failed> {
    let mut args: Vec<String> = ["-s", "-L", "-w", "%{stderr}%{json}\n", "--retry", "3"]
        .map(String::from)
        .to_vec();
    for h in headers {
        args.extend(["-H".to_string(), h.to_string()]);
    }
    args.push(url.to_string());
    let (stdout, stderr) = capture(log, &curl(), &args)?;
    match curl_json(&stderr) {
        Ok(data) => match response_code(&data) {
            Ok(Some(200)) => Ok(Some(stdout.trim().to_string())),
            Ok(Some(404)) => Ok(None),
            Ok(Some(code)) => fail(
                log,
                &format!("failed to GET URL, error {code}; received:\n{stdout}"),
            ),
            Ok(None) => fail(log, "curl's JSON output did not contain a response code"),
            Err(e) => fail(
                log,
                &format!("curl's JSON output contained an invalid JSON response code: {e}"),
            ),
        },
        Err(e) => fail(log, &format!("curl produced invalid JSON output: {e}")),
    }
}

/// A transfer (`TransferInfo`): its URL, the artifact's hash, its path, and the other paths a
/// downloaded artifact is copied to.
#[derive(Clone, Debug)]
struct Info {
    url: String,
    hash: Hash,
    path: PathBuf,
    extra: Vec<PathBuf>,
}

/// `TransferDict.add`: a new transfer, or the path added to the one of the same hash (as the
/// main path unless `extra`).
fn dict_add(infos: &mut Vec<Info>, url: String, hash: Hash, path: PathBuf, extra: bool) {
    match infos.iter_mut().find(|i| i.hash == hash) {
        Some(i) if extra => i.extra.push(path),
        Some(i) => {
            let old = std::mem::replace(&mut i.path, path);
            i.extra.push(old);
        }
        None => infos.push(Info {
            url,
            hash,
            path,
            extra: Vec::new(),
        }),
    }
}

/// `tmpPath`: the path with `.tmp` added.
fn tmp_path(p: &Path) -> PathBuf {
    PathBuf::from(format!("{}.tmp", p.display()))
}

/// `String.quote`: the string between quotes, `\` and `"` escaped.
fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `transferArtifacts`: one `curl -Z` run downloading (`put` false) or uploading the
/// transfers, its `%{json}` lines monitored as Lake's `monitorTransfer` does.
fn transfer(
    log: &mut Log,
    put: bool,
    scope: &Scope,
    infos: &[Info],
    key: &str,
) -> Result<(), Failed> {
    let action = if put { "upload" } else { "download" };
    let cfg = std::env::temp_dir().join(format!(
        "slean-lake-transfer-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos())
    ));
    let mut text = String::new();
    for i in infos {
        if put {
            text.push_str(&format!("-T {}\n", quote(&i.path.display().to_string())));
            text.push_str(&format!("url = {}\n", quote(&i.url)));
        } else {
            let tmp = tmp_path(&i.path);
            let _ = std::fs::remove_file(&tmp);
            text.push_str(&format!("url = {}\n", quote(&i.url)));
            text.push_str(&format!("-o {}\n", quote(&tmp.display().to_string())));
        }
    }
    if std::fs::write(&cfg, text).is_err() {
        return fail(log, "failed to write curl's configuration");
    }
    let content_type = format!("Content-Type: {ARTIFACT_CONTENT_TYPE}");
    let cfg_s = cfg.display().to_string();
    let args: Vec<&str> = if put {
        vec![
            "-Z",
            "-X",
            "PUT",
            "-L",
            "-H",
            &content_type,
            "--retry",
            "3",
            "--aws-sigv4",
            "aws:amz:auto:s3",
            "--user",
            key,
            "-s",
            "-w",
            "%{stderr}%{json}\n",
            "--config",
            &cfg_s,
        ]
    } else {
        vec![
            "-Z",
            "-X",
            "GET",
            "-L",
            "--retry",
            "3",
            "-s",
            "-w",
            "%{stderr}%{json}\n",
            "--config",
            &cfg_s,
        ]
    };
    let child = std::process::Command::new(curl())
        .args(&args)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn();
    let mut child = match child {
        Ok(c) => c,
        Err(e) => {
            let _ = std::fs::remove_file(&cfg);
            return fail(log, &format!("failed to execute '{}': {e}", curl()));
        }
    };
    let mut out = child.stdout.take().expect("piped");
    let err = std::io::BufReader::new(child.stderr.take().expect("piped"));
    let (mut did_error, mut successes) = (false, 0usize);
    for line in err.lines() {
        let Ok(line) = line else { break };
        if line.trim().is_empty() {
            break;
        }
        let data = match curl_json(&line) {
            Ok(d) => d,
            Err(e) => {
                log.error(&format!(
                    "curl produced invalid JSON: {e}; received: {}",
                    line.trim()
                ));
                did_error = true;
                continue;
            }
        };
        let Some(info) = data
            .get("urlnum")
            .and_then(|v| v.as_u64())
            .and_then(|i| infos.get(i as usize))
        else {
            log.error(&format!(
                "{scope}: unidentifiable transfer completed: {}",
                line.trim()
            ));
            did_error = true;
            continue;
        };
        let code = data.get("http_code").and_then(|v| v.as_u64());
        let exit_ok = matches!(data.get("exitcode"), None | Some(serde_json::Value::Null))
            || data.get("exitcode").and_then(|v| v.as_u64()) == Some(0);
        if exit_ok && matches!(code, Some(200 | 201)) {
            if put {
                log.info(&format!(
                    "{scope}: uploaded artifact {}\n  local path: {}\n  remote URL: {}",
                    info.hash,
                    info.path.display(),
                    info.url
                ));
                successes += 1;
                continue;
            }
            let tmp = tmp_path(&info.path);
            let downloaded = || {
                format!(
                    "{scope}: downloaded artifact {}\n  local path: {}\n  remote URL: {}",
                    info.hash,
                    info.path.display(),
                    info.url
                )
            };
            match std::fs::read(&tmp) {
                Ok(contents) => {
                    log.info(&downloaded());
                    let actual = Hash::of_bytes(&contents);
                    if actual != info.hash {
                        log.error(&format!(
                            "{}: downloaded artifact hash mismatch, got {actual}",
                            tmp.display()
                        ));
                        did_error = true;
                    } else if let Err(e) = std::fs::rename(&tmp, &info.path) {
                        log.error(&format!(
                            "{}: failed to persist temporary artifact: {e}",
                            info.path.display()
                        ));
                        did_error = true;
                    } else {
                        for extra in &info.extra {
                            if let Err(e) = std::fs::write(extra, &contents) {
                                log.error(&format!(
                                    "{}: failed to copy artifact: {e}",
                                    extra.display()
                                ));
                                did_error = true;
                            }
                        }
                        successes += 1;
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    failure(log, put, scope, info, code, &data, &line, &mut out);
                    did_error = true;
                }
                Err(e) => {
                    log.info(&downloaded());
                    log.error(&format!(
                        "{}: failed to read downloaded artifact: {e}",
                        tmp.display()
                    ));
                    did_error = true;
                }
            }
        } else {
            failure(log, put, scope, info, code, &data, &line, &mut out);
            did_error = true;
        }
    }
    let rc = child.wait().map_or(1, |s| s.code().unwrap_or(1));
    let mut rest = Vec::new();
    let _ = out.read_to_end(&mut rest);
    let _ = std::fs::remove_file(&cfg);
    if successes < infos.len() {
        log.error(&format!("{scope}: failed to {action} some artifacts"));
        did_error = true;
    }
    let rest = String::from_utf8_lossy(&rest);
    if !rest.is_empty() {
        log.warning(&format!(
            "{scope}: curl produced unexpected output:\n{}",
            rest.trim_end()
        ));
    }
    if rc != 0 {
        log.error(&format!("{scope}: curl exited with code {rc}"));
        did_error = true;
    }
    if did_error { Err(Failed) } else { Ok(()) }
}

/// `monitorTransfer.handleFailure`.
#[allow(clippy::too_many_arguments)]
fn failure(
    log: &mut Log,
    put: bool,
    scope: &Scope,
    info: &Info,
    code: Option<u64>,
    data: &serde_json::Map<String, serde_json::Value>,
    line: &str,
    out: &mut impl Read,
) {
    let action = if put { "upload" } else { "download" };
    let mut msg = format!("{scope}: failed to {action} artifact {}", info.hash);
    if let Some(c) = code {
        msg = format!("{msg} (status code: {c})");
    }
    if let Some(e) = data.get("errormsg").and_then(|v| v.as_str()) {
        msg = format!("{msg}\n  curl error: {e}");
    }
    msg = format!(
        "{msg}\n  local path: {}\n  remote URL: {}",
        info.path.display(),
        info.url
    );
    let size = data
        .get("size_download")
        .and_then(|v| v.as_u64())
        .unwrap_or(0);
    if put {
        if size > 0 {
            let mut buf = vec![0u8; size as usize];
            let mut got = 0;
            while got < buf.len() {
                match out.read(&mut buf[got..]) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => got += n,
                }
            }
            buf.truncate(got);
            if let Ok(resp) = String::from_utf8(buf) {
                msg = format!("{msg}\nunexpected response:\n{resp}");
            }
        }
    } else if code != Some(404)
        && size > 0
        && data
            .get("content_type")
            .and_then(|v| v.as_str())
            .is_some_and(|t| t != ARTIFACT_CONTENT_TYPE)
        && let Ok(resp) = std::fs::read_to_string(tmp_path(&info.path))
    {
        msg = format!("{msg}\nunexpected response:\n{resp}");
    }
    log.error(&msg);
    log.trace(&format!("curl JSON: {}", line.trim_end()));
}

/// `CacheService.downloadArtifacts`: the artifacts (paths in the cache's `artifacts`) not there
/// yet, or every one when forced, downloaded; one already there copied to the others of its hash.
fn download_artifacts(
    log: &mut Log,
    descrs: &[String],
    cache: &Path,
    s: &Service,
    scope: &Scope,
    force: bool,
) -> Result<(), Failed> {
    if descrs.is_empty() {
        log.warning("no artifacts to download");
        return Ok(());
    }
    let mut infos = Vec::new();
    for rel in descrs {
        let hash_hex = rel.split('.').next().unwrap_or(rel);
        let Some(hash) = Hash::from_hex(hash_hex) else {
            continue;
        };
        let url = artifact_url(hash, s, scope);
        let path = cache.join("artifacts").join(rel);
        if force {
            let _ = std::fs::remove_file(&path);
            dict_add(&mut infos, url, hash, path, true);
        } else if path.exists() {
            dict_add(&mut infos, url, hash, path, false);
        } else {
            dict_add(&mut infos, url, hash, path, true);
        }
    }
    let mut keep = Vec::new();
    for i in infos {
        if i.extra.is_empty() {
            if !i.path.exists() {
                keep.push(i);
            }
            continue;
        }
        match std::fs::read(&i.path) {
            Ok(contents) => {
                for e in &i.extra {
                    if let Err(err) = std::fs::write(e, &contents) {
                        return fail(log, &format!("failed to copy artifact: {err}"));
                    }
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => keep.push(i),
            Err(e) => return fail(log, &format!("failed to copy artifact: {e}")),
        }
    }
    if keep.is_empty() {
        return Ok(());
    }
    if s.is_reservoir {
        keep = fetch_urls(
            log,
            &format!("{}/artifacts", reservoir_base(s, scope)),
            keep,
        )?;
    }
    let _ = std::fs::create_dir_all(cache.join("artifacts"));
    transfer(log, false, scope, &keep, "")
}

/// `downloadArtifacts.fetchUrls`: Reservoir's storage URLs of the artifacts, in one `POST`.
fn fetch_urls(log: &mut Log, url: &str, mut infos: Vec<Info>) -> Result<Vec<Info>, Failed> {
    let body = serde_json::Value::Array(
        infos
            .iter()
            .map(|i| serde_json::Value::String(i.hash.to_string()))
            .collect(),
    );
    let file = std::env::temp_dir().join(format!("slean-lake-urls-{}", std::process::id()));
    if std::fs::write(&file, body.to_string()).is_err() {
        return fail(log, "failed to write the artifact list");
    }
    let mut args: Vec<String> = [
        "-X",
        "POST",
        "-L",
        "-d",
        &format!("@{}", file.display()),
        "--retry",
        "3",
        "-s",
        "-w",
        "%{stderr}%{json}\n",
        "-H",
        "Content-Type: application/json",
    ]
    .map(String::from)
    .to_vec();
    for h in RESERVOIR_HEADERS {
        args.extend(["-H".to_string(), h.to_string()]);
    }
    args.push(url.to_string());
    log.trace(&super::exe::cmd_log(Path::new(&curl()), &args));
    let out = std::process::Command::new(curl()).args(&args).output();
    let _ = std::fs::remove_file(&file);
    let out = match out {
        Ok(o) => o,
        Err(e) => return fail(log, &format!("failed to execute '{}': {e}", curl())),
    };
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    // `ReservoirResp`: `{"data": …}` or `{"error": {"status": …, "message": …}}`.
    if let Ok(serde_json::Value::Object(o)) = serde_json::from_str::<serde_json::Value>(&stdout) {
        if let Some(serde_json::Value::Array(urls)) = o.get("data") {
            if urls.len() != infos.len() {
                return fail(
                    log,
                    &format!(
                        "failed to fetch artifact URLs\n  POST {url}\nIncorrect number of results: expected {}, got {}",
                        infos.len(),
                        urls.len()
                    ),
                );
            }
            for (i, u) in infos.iter_mut().zip(urls) {
                i.url = u.as_str().unwrap_or_default().to_string();
            }
            return Ok(infos);
        }
        if let Some(e) = o.get("error") {
            let status = e.get("status").map(|v| v.to_string()).unwrap_or_default();
            let message = e
                .get("message")
                .and_then(|v| v.as_str())
                .unwrap_or_default();
            return fail(
                log,
                &format!(
                    "failed to fetch artifact URLs (status code: {status})\n  POST {url}\nReservoir error: {message}"
                ),
            );
        }
    }
    match curl_json(&stderr) {
        Ok(o) => {
            let mut msg = "failed to fetch artifact URLs".to_string();
            if let Some(c) = o.get("http_code").and_then(|v| v.as_u64()) {
                msg = format!("{msg} (status code: {c})");
            }
            msg = format!("{msg}\n  POST {url}");
            if let Some(e) = o.get("errormsg").and_then(|v| v.as_str()) {
                msg = format!("{msg}\n  Transfer error: {e}");
            }
            if !stdout.is_empty() {
                msg = format!("{msg}\nstdout:\n{}", stdout.trim_end());
            }
            log.error(&msg);
            log.trace(&format!("curl JSON:\n{}", stderr.trim_end()));
        }
        Err(e) => {
            log.error(&format!(
                "failed to fetch artifact URLs\n  POST {url}\n          \nInvalid curl JSON: {e}; received: {}",
                stderr.trim()
            ));
            if !stdout.is_empty() {
                log.warning(&format!(
                    "curl produced unexpected output:\n{}",
                    stdout.trim_end()
                ));
            }
        }
    }
    fail(
        log,
        &format!("curl exited with code {}", out.status.code().unwrap_or(1)),
    )
}

/// `CacheService.downloadRevisionOutputs?`: a revision's mappings (`revisions/<scope>/<rev>.jsonl`
/// in the cache, downloaded unless there and not forced); `None` when the service has none.
#[allow(clippy::too_many_arguments)]
fn download_revision_outputs(
    log: &mut Log,
    rev: &str,
    cache: &Path,
    s: &Service,
    local_scope: &str,
    remote_scope: &Scope,
    platform: &str,
    toolchain: &str,
    force: bool,
) -> Result<Option<Vec<Entry>>, Failed> {
    let path = cache
        .join("revisions")
        .join(local_scope)
        .join(format!("{rev}.jsonl"));
    if path.exists() && !force {
        return load_mappings(log, &path).map(Some);
    }
    let url = revision_url(rev, s, remote_scope, platform, toolchain);
    log.info(&format!(
        "{local_scope}: downloading build outputs for revision {rev}\n  local path: {}\n  remote URL: {url}",
        path.display()
    ));
    let headers: &[&str] = if s.is_reservoir {
        &RESERVOIR_HEADERS
    } else {
        &[]
    };
    let contents = match get_url(log, &url, headers) {
        Ok(c) => c,
        Err(f) => {
            log.error(&format!("{remote_scope}: output lookup failed"));
            return Err(f);
        }
    };
    let Some(contents) = contents else {
        return Ok(None);
    };
    if let Some(d) = path.parent() {
        let _ = std::fs::create_dir_all(d);
    }
    if std::fs::write(&path, contents).is_err() {
        return fail(log, &format!("{}: failed to write file", path.display()));
    }
    load_mappings(log, &path).map(Some)
}

/// `CacheMap.load` of a file another machine wrote: what [`load_map`] does not read is Lake's
/// warning or error, which is not ported.
fn load_mappings(log: &mut Log, path: &Path) -> Result<Vec<Entry>, Failed> {
    load_map(path).or_else(|e| fail(log, &format!("{e} (not read as Lake would)")))
}

/// `CacheService.uploadArtifacts`.
fn upload_artifacts(
    log: &mut Log,
    descrs: &[String],
    paths: &[PathBuf],
    s: &Service,
    scope: &Scope,
) -> Result<(), Failed> {
    if descrs.is_empty() {
        log.warning("no artifacts to upload");
        return Ok(());
    }
    let mut infos: Vec<Info> = Vec::new();
    for (rel, p) in descrs.iter().zip(paths) {
        let Some(hash) = Hash::from_hex(rel.split('.').next().unwrap_or(rel)) else {
            continue;
        };
        if !infos.iter().any(|i| i.hash == hash) {
            infos.push(Info {
                url: artifact_url(hash, s, scope),
                hash,
                path: p.clone(),
                extra: Vec::new(),
            });
        }
    }
    transfer(log, true, scope, &infos, &s.key)
}

/// The system configuration's services (`LoadedLakeConfig`): each by name in its order
/// (Reservoir's added last unless declared), the default download service, the default upload
/// service.
#[derive(Clone, Debug)]
pub struct LakeConfig {
    pub services: Vec<(String, Service)>,
    pub default_service: Service,
    pub default_upload: Option<Service>,
}

impl LakeConfig {
    pub fn find(&self, name: &str) -> Option<&Service> {
        self.services
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, s)| s)
    }
    pub fn names(&self) -> Vec<String> {
        self.services.iter().map(|(n, _)| n.clone()).collect()
    }
}

/// `Lake.Env.reservoirApiUrl`.
pub fn reservoir_api_url() -> String {
    let get = |var: &str| {
        std::env::var(var)
            .ok()
            .map(|u| u.strip_suffix('/').unwrap_or(&u).to_string())
    };
    get("RESERVOIR_API_URL").unwrap_or_else(|| {
        let base = get("RESERVOIR_API_BASE_URL")
            .unwrap_or_else(|| "https://reservoir.lean-lang.org/api".into());
        format!("{base}/v1")
    })
}

/// `loadLakeConfig`: the system configuration (`LAKE_CONFIG`, else `~/.lake/config.toml`), the
/// default one without it. A configuration Lake would report errors in is [`Unported`].
pub fn load_lake_config() -> Result<LakeConfig, Unported> {
    let api = reservoir_api_url();
    let default = Service::reservoir(&api, Some("reservoir"));
    let path = std::env::var("LAKE_CONFIG")
        .ok()
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var("HOME")
                .ok()
                .map(|h| PathBuf::from(h).join(".lake/config.toml"))
        });
    let mut cfg = LakeConfig {
        services: Vec::new(),
        default_service: default.clone(),
        default_upload: None,
    };
    let Some(path) = path.filter(|p| p.exists()) else {
        cfg.services.push(("reservoir".into(), default));
        return Ok(cfg);
    };
    let text =
        std::fs::read_to_string(&path).map_err(|e| Unported(format!("{}: {e}", path.display())))?;
    let table = super::toml::load(&text)
        .map_err(|_| Unported("system configuration: TOML errors".into()))?;
    use super::toml::elab::Value;
    let s = |v: Option<&Value>| match v {
        Some(Value::String(_, s)) => Ok(s.clone()),
        None => Ok(String::new()),
        _ => Err(Unported(
            "system configuration: a field that is not a string".into(),
        )),
    };
    let (mut default_name, mut upload_name) = (String::new(), String::new());
    for (k, v) in &table.0 {
        if k != "cache" {
            return Err(Unported(format!("system configuration: field {k}")));
        }
        let Value::Table(_, cache) = v else {
            return Err(Unported("system configuration: cache".into()));
        };
        for (k, v) in &cache.0 {
            match k.as_str() {
                "defaultService" => default_name = s(Some(v))?,
                "defaultUploadService" => upload_name = s(Some(v))?,
                "service" | "services" => {
                    let Value::Array(_, items) = v else {
                        return Err(Unported("system configuration: cache.service".into()));
                    };
                    for it in items {
                        let Value::Table(_, t) = it else {
                            return Err(Unported("system configuration: cache.service".into()));
                        };
                        if t.0.iter().any(|(k, _)| {
                            !matches!(
                                k.as_str(),
                                "name"
                                    | "kind"
                                    | "type"
                                    | "apiEndpoint"
                                    | "artifactEndpoint"
                                    | "revisionEndpoint"
                            )
                        }) {
                            return Err(Unported("system configuration: a service field".into()));
                        }
                        let name = s(t.get("name"))?;
                        let kind = s(t.get("kind").or_else(|| t.get("type")))?;
                        // `validateUrl`: required, a trailing `/` dropped.
                        let url = |key: &str| -> Result<String, Unported> {
                            let u = s(t.get(key))?;
                            if u.is_empty() {
                                return Err(Unported(format!(
                                    "cache service `{name}` is missing field `{key}`"
                                )));
                            }
                            Ok(u.strip_suffix('/').map(str::to_string).unwrap_or(u))
                        };
                        let service = match kind.as_str() {
                            "reservoir" => Service::reservoir(&url("apiEndpoint")?, Some(&name)),
                            "s3" => Service::download(
                                &url("artifactEndpoint")?,
                                &url("revisionEndpoint")?,
                                Some(&name),
                            ),
                            _ => return Err(Unported(format!("cache service `{name}`: kind"))),
                        };
                        match cfg.services.iter_mut().find(|(n, _)| *n == name) {
                            Some(slot) => slot.1 = service,
                            None => cfg.services.push((name, service)),
                        }
                    }
                }
                _ => return Err(Unported(format!("system configuration: cache.{k}"))),
            }
        }
    }
    if default_name.is_empty() {
        if let Some(r) = cfg.find("reservoir") {
            cfg.default_service = r.clone();
        }
    } else {
        cfg.default_service = cfg.find(&default_name).cloned().ok_or_else(|| {
            Unported("the configured default cache service is not defined".into())
        })?;
    }
    if !upload_name.is_empty() {
        cfg.default_upload = Some(cfg.find(&upload_name).cloned().ok_or_else(|| {
            Unported("the configured default upload service is not defined".into())
        })?);
    }
    if cfg.find("reservoir").is_none() {
        cfg.services.push(("reservoir".into(), default));
    }
    Ok(cfg)
}

/// `serviceNotFound`.
pub fn service_not_found(name: &str, cfg: &LakeConfig) -> String {
    let names = cfg.names();
    let msg = format!("service `{name}` not found in system configuration");
    if names.is_empty() {
        format!("{msg}; no services configured")
    } else {
        // (Lake folds the names in with no separator but their indent.)
        names
            .iter()
            .fold(format!("{msg}; configured services:\n"), |m, n| {
                format!("{m}  {n}")
            })
    }
}

fn env_nonempty(k: &str) -> Option<String> {
    std::env::var(k).ok()
}

/// `normalizeUrl` of an environment endpoint.
fn env_url(k: &str) -> Option<String> {
    env_nonempty(k).map(|u| u.strip_suffix('/').map(str::to_string).unwrap_or(u))
}

/// The options of `lake cache get|put|put-staged` the port reads.
#[derive(Clone, Debug, Default)]
pub struct Opts {
    pub service: Option<String>,
    pub scope: Option<Scope>,
    pub package: Option<String>,
    pub platform: Option<String>,
    pub toolchain: Option<String>,
    pub rev: Option<String>,
    pub max_revs: u64,
    pub force_download: bool,
    pub mappings_only: bool,
    pub overwrite: Option<bool>,
    /// `failLv ≤ .warning`: a warning fails the command.
    pub fail_on_warning: bool,
}

/// What a package gives the commands: its directory, cache scope (`Package.cacheScope`),
/// Reservoir scope (`reservoirScope?`), pretty name, and whether its cache path leaves the
/// platform (`isPlatformIndependent`) and the toolchain (`fixedToolchain`, `bootstrap`) out.
#[derive(Clone, Debug)]
pub struct Pkg {
    pub dir: PathBuf,
    pub cache_scope: String,
    pub reservoir_scope: Option<Scope>,
    pub pretty_name: String,
    pub platform_independent: bool,
    pub no_toolchain: bool,
}

/// `git` in the package's directory: its trimmed standard output when it succeeds.
fn git(dir: &Path, args: &[&str]) -> Option<String> {
    let out = std::process::Command::new("git")
        .args(args)
        .current_dir(dir)
        .output()
        .ok()?;
    out.status
        .success()
        .then(|| String::from_utf8_lossy(&out.stdout).trim().to_string())
}

/// `GitRepo.hasDiff`.
fn has_diff(dir: &Path) -> bool {
    !std::process::Command::new("git")
        .args(["diff", "--exit-code", "HEAD"])
        .current_dir(dir)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

/// `lake cache get [<mappings>]`: a mappings file's artifacts downloaded (its mappings recorded
/// under the remote scope), or each package's latest committed revision's (Reservoir's for its
/// dependencies when no scope is set).
#[allow(clippy::too_many_arguments)]
pub fn get(
    log: &mut Log,
    mappings: Option<&str>,
    opts: &Opts,
    cache: &Path,
    pkgs: &[Pkg],
    pkg: Option<usize>,
    cfg: &LakeConfig,
    cache_toolchain: &str,
    platform_system: &str,
) -> Result<(), Failed> {
    let overwrite = opts.overwrite.unwrap_or(true);
    if !overwrite {
        return fail(log, "`--no-overwrite` is not supported for `cache get`");
    }
    let deprecation = "configuring the cache service via environment variables is deprecated; use --service instead";
    if let Some(file) = mappings {
        if opts.mappings_only {
            return fail(
                log,
                "`--mappings-only` is not supported with a mappings file; use `lake cache add` instead",
            );
        }
        if opts.rev.is_some() {
            log.warning("the `--rev` option does nothing for `cache get` with a mappings file");
            if opts.fail_on_warning {
                return Err(Failed);
            }
        }
        if opts.platform.is_some() || opts.toolchain.is_some() {
            log.warning(
                "the `--platform` and `--toolchain` options do nothing for `cache get` with a mappings file",
            );
            if opts.fail_on_warning {
                return Err(Failed);
            }
        }
        let Some(remote) = opts.scope.clone() else {
            return fail(
                log,
                "to use `cache get` with a mappings file, `--scope` or `--repo` must be set",
            );
        };
        let service = if let Some(name) = &opts.service {
            match cfg.find(name) {
                Some(s) => s.clone(),
                None => return fail(log, &service_not_found(name, cfg)),
            }
        } else if let Some(art) = env_url("LAKE_CACHE_ARTIFACT_ENDPOINT") {
            log.warning(deprecation);
            let mut s = Service::download(&art, "", None);
            s.name = env_nonempty("LAKE_CACHE_SERVICE").map(|n| n.trim().to_string());
            s
        } else {
            cfg.default_service.clone()
        };
        let entries = load_mappings(log, Path::new(file))?;
        let local = pkg.map_or(&pkgs[0].cache_scope, |i| &pkgs[i].cache_scope);
        write_map_as(
            cache,
            local,
            &entries,
            service.name.as_deref(),
            Some(&remote),
            overwrite,
        )
        .or_else(|e| fail(log, &e.to_string()))?;
        let descrs = output_descrs(&entries).or_else(|e| fail(log, &e))?;
        return download_artifacts(log, &descrs, cache, &service, &remote, opts.force_download);
    }
    let platform = opts
        .platform
        .clone()
        .unwrap_or_else(|| platform_system.to_string());
    let toolchain = opts
        .toolchain
        .clone()
        .unwrap_or_else(|| cache_toolchain.to_string());
    let service = if let Some(name) = &opts.service {
        match cfg.find(name) {
            Some(s) => s.clone(),
            None => return fail(log, &service_not_found(name, cfg)),
        }
    } else {
        match (
            env_url("LAKE_CACHE_ARTIFACT_ENDPOINT"),
            env_url("LAKE_CACHE_REVISION_ENDPOINT"),
        ) {
            (Some(a), Some(r)) => {
                log.warning(deprecation);
                if opts.mappings_only {
                    return fail(
                        log,
                        "`--mappings-only` requires services to be configured\n              via the Lake system configuration (not environment variables)",
                    );
                }
                let mut s = Service::download(&a, &r, None);
                s.name = env_nonempty("LAKE_CACHE_SERVICE").map(|n| n.trim().to_string());
                s
            }
            (None, None) => cfg.default_service.clone(),
            (a, r) => {
                log.warning(deprecation);
                return fail(
                    log,
                    &format!(
                        "invalid endpoint configuration:\n  LAKE_CACHE_ARTIFACT_ENDPOINT={}\n  LAKE_CACHE_REVISION_ENDPOINT={}\nTo use `cache get` with a custom endpoint, both environment variables must be set to non-empty strings. To use Reservoir, neither should be set.",
                        a.unwrap_or_default(),
                        r.unwrap_or_default()
                    ),
                );
            }
        }
    };
    let fetch = |log: &mut Log, p: &Pkg, remote: &Scope| -> Result<(), Failed> {
        let platform = if p.platform_independent {
            ""
        } else {
            platform.as_str()
        };
        let toolchain = if p.no_toolchain {
            ""
        } else {
            toolchain.as_str()
        };
        let entries = if let Some(rev) = &opts.rev {
            let full = rev.len() == 40 && rev.bytes().all(|b| b.is_ascii_hexdigit());
            let rev = if full {
                rev.clone()
            } else {
                match git(&p.dir, &["rev-parse", "--verify", "--end-of-options", rev]) {
                    Some(r) => r,
                    None => {
                        return fail(
                            log,
                            &format!("{}: revision not found '{rev}'", p.dir.display()),
                        );
                    }
                }
            };
            match download_revision_outputs(
                log,
                &rev,
                cache,
                &service,
                &p.cache_scope,
                remote,
                platform,
                toolchain,
                opts.force_download,
            )? {
                Some(e) => e,
                None => {
                    return fail(
                        log,
                        &format!("{remote}: outputs not found for revision {rev}"),
                    );
                }
            }
        } else {
            if has_diff(&p.dir) {
                log.warning(&format!(
                    "{}: package has changes; only artifacts for committed code will be downloaded",
                    p.pretty_name
                ));
                if opts.fail_on_warning {
                    return Err(Failed);
                }
            }
            let n = opts.max_revs;
            let mut args = vec!["rev-list", "HEAD"];
            let n_s = n.to_string();
            if n != 0 {
                args.extend(["-n", &n_s]);
            }
            let revs: Vec<String> = match git(&p.dir, &args) {
                Some(out) => out.split('\n').map(str::to_string).collect(),
                None => return fail(log, &format!("{}: git rev-list failed", p.dir.display())),
            };
            let mut found = None;
            for rev in &revs {
                if let Some(e) = download_revision_outputs(
                    log,
                    rev,
                    cache,
                    &service,
                    &p.cache_scope,
                    remote,
                    platform,
                    toolchain,
                    opts.force_download,
                )? {
                    found = Some(e);
                    break;
                }
            }
            match found {
                Some(e) => e,
                None => {
                    let which = if n == 0 || (revs.len() as u64) < n {
                        "for any revision".to_string()
                    } else {
                        format!("in {n} revisions from HEAD")
                    };
                    return fail(log, &format!("{remote}: no outputs found {which}"));
                }
            }
        };
        write_map_as(
            cache,
            &p.cache_scope,
            &entries,
            service.name.as_deref(),
            Some(remote),
            overwrite,
        )
        .or_else(|e| fail(log, &e.to_string()))?;
        if !opts.mappings_only {
            let descrs = output_descrs(&entries).or_else(|e| fail(log, &e))?;
            download_artifacts(log, &descrs, cache, &service, remote, opts.force_download)?;
        }
        Ok(())
    };
    if let Some(remote) = &opts.scope {
        if !remote.is_repo() && service.is_reservoir {
            return fail(
                log,
                "to use `cache get` with `--scope`, a custom endpoint must be set (not Reservoir); if you instead want to download artifacts for a fork of the package, use `--repo`",
            );
        }
        let p = &pkgs[pkg.unwrap_or(0)];
        return fetch(log, p, remote);
    }
    if !service.is_reservoir {
        return fail(
            log,
            "to use `cache get` with a custom endpoint, the `--scope` or `--repo` option must be set",
        );
    }
    if let Some(i) = pkg {
        let p = &pkgs[i];
        let Some(remote) = p.reservoir_scope.clone() else {
            return fail(
                log,
                &format!(
                    "{}: not a Reservoir dependency and no `--scope` or `--repo` set",
                    p.pretty_name
                ),
            );
        };
        return fetch(log, p, &remote);
    }
    if opts.rev.is_some() {
        return fail(
            log,
            "the `--rev` option is not supported for a multi-package Reservoir `cache get`",
        );
    }
    let mut ok = true;
    for p in pkgs.iter().skip(1) {
        let Some(remote) = p.reservoir_scope.clone() else {
            log.info(&format!(
                "{}: skipping non-Reservoir dependency",
                p.pretty_name
            ));
            continue;
        };
        if fetch(log, p, &remote).is_err() {
            ok = false;
        }
    }
    if !ok {
        return fail(log, "failed to download artifacts for some dependencies");
    }
    Ok(())
}

/// `computeUploadService`.
pub fn upload_service(
    log: &mut Log,
    service: Option<&str>,
    cfg: &LakeConfig,
) -> Result<Service, Failed> {
    let key = env_nonempty("LAKE_CACHE_KEY").map(|k| k.trim().to_string());
    let missing_key = "uploads require an authentication key configured through `LAKE_CACHE_KEY`";
    if let Some(name) = service {
        let Some(s) = cfg.find(name) else {
            return fail(log, &service_not_found(name, cfg));
        };
        let Some(key) = key else {
            return fail(log, missing_key);
        };
        return Ok(s.clone().with_key(&key));
    }
    match (
        key,
        env_url("LAKE_CACHE_ARTIFACT_ENDPOINT"),
        env_url("LAKE_CACHE_REVISION_ENDPOINT"),
    ) {
        (Some(key), Some(a), Some(r)) => Ok(Service::download(&a, &r, None).with_key(&key)),
        (key, None, None) => match &cfg.default_upload {
            Some(s) => match key {
                Some(key) => Ok(s.clone().with_key(&key)),
                None => fail(log, missing_key),
            },
            None => fail(
                log,
                "no default upload service configured; the `--service` option must be set",
            ),
        },
        (key, a, r) => fail(
            log,
            &format!(
                "invalid endpoint configuration:\n  LAKE_CACHE_KEY is {}\n  LAKE_CACHE_ARTIFACT_ENDPOINT={}\n  LAKE_CACHE_REVISION_ENDPOINT={}\nTo upload, these environment variables must be set to non-empty strings.",
                if key.is_none() { "unset" } else { "set" },
                a.unwrap_or_default(),
                r.unwrap_or_default()
            ),
        ),
    }
}

/// `putCore`: the mapped artifacts (in `art_dir`) uploaded, then the mappings (so that a download
/// finding the mappings finds the artifacts).
#[allow(clippy::too_many_arguments)]
pub fn put_core(
    log: &mut Log,
    rev: &str,
    outputs: &Path,
    art_dir: &Path,
    s: &Service,
    scope: &Scope,
    platform: &str,
    toolchain: &str,
) -> Result<(), Failed> {
    let entries = load_mappings(log, outputs)?;
    let descrs = output_descrs(&entries).or_else(|e| fail(log, &e))?;
    let mut paths = Vec::new();
    let mut missing = false;
    for rel in &descrs {
        let art = art_dir.join(rel);
        if !art.exists() {
            log.error(&format!("artifact not found in cache: {}", art.display()));
            missing = true;
        }
        paths.push(art);
    }
    if missing {
        return Err(Failed);
    }
    upload_artifacts(log, &descrs, &paths, s, scope)?;
    let url = s3_revision_url(rev, s, scope, platform, toolchain);
    log.info(&format!(
        "{scope}: uploading build outputs for revision {rev}\n  local path: {}\n  remote URL: {url}",
        outputs.display()
    ));
    upload_s3(log, outputs, MAP_CONTENT_TYPE, &url, &s.key)
}

/// `computePackageRev`: the package's `HEAD` (a warning first when it has changes).
pub fn package_rev(log: &mut Log, dir: &Path, fail_on_warning: bool) -> Result<String, Failed> {
    if has_diff(dir) {
        log.warning("package has changes; artifacts will be uploaded for the most recent commit");
        if fail_on_warning {
            return Err(Failed);
        }
    }
    match git(dir, &["rev-parse", "--verify", "--end-of-options", "HEAD"]) {
        Some(r) => Ok(r),
        None => fail(
            log,
            &format!(
                "{}: could not resolve 'HEAD' to a commit; the repository may be corrupt, so you may need to remove it and try again",
                dir.display()
            ),
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR44: a toolchain option as `normalizeToolchain` reads it.
    #[test]
    fn toolchains_normalize_as_lakes() {
        assert_eq!(normalize_toolchain("bar"), "bar");
        assert_eq!(normalize_toolchain("v4.36.0"), "leanprover/lean4:v4.36.0");
        assert_eq!(normalize_toolchain("4.36.0"), "leanprover/lean4:v4.36.0");
        assert_eq!(
            normalize_toolchain("leanprover/lean4:v4.36.0-rc1"),
            "leanprover/lean4:v4.36.0-rc1"
        );
        assert_eq!(
            normalize_toolchain("nightly-2026-03-17"),
            "leanprover/lean4:nightly-2026-03-17"
        );
        assert_eq!(
            normalize_toolchain("leanprover/lean4-nightly:nightly-2026-03-17-rev2"),
            "leanprover/lean4:nightly-2026-03-17-rev2"
        );
        assert_eq!(
            normalize_toolchain("pr-release-123"),
            "leanprover/lean4-pr-releases:pr-release-123"
        );
        assert_eq!(
            normalize_toolchain("fork/lean4:v4.36.0"),
            "fork/lean4:v4.36.0"
        );
        assert_eq!(normalize_toolchain("vX"), "vX");
    }

    /// spec 031 FR44: the URLs of an artifact and a revision, on Reservoir and an S3 bucket, as
    /// Lake's `artifactUrl` and `revisionUrl` build them.
    #[test]
    fn service_urls_are_lakes() {
        let h = Hash(0xcda4_5dc6_78e2_f48a);
        let s3 = Service::download("http://h/ok/a0", "http://h/ok/r0", Some("ok"));
        assert_eq!(
            artifact_url(h, &s3, &Scope::Str("test".into())),
            "http://h/ok/a0/test/cda45dc678e2f48a.art"
        );
        assert_eq!(
            revision_url(
                "abc",
                &s3,
                &Scope::Repo("leanprover/test".into()),
                "foo",
                "bar"
            ),
            "http://h/ok/r0/leanprover/test/pt/foo/tc/bar/abc.jsonl"
        );
        assert_eq!(
            revision_url(
                "abc",
                &s3,
                &Scope::Repo("o/r".into()),
                "",
                "leanprover/lean4:v4.36.0"
            ),
            "http://h/ok/r0/o/r/tc/leanprover--lean4---v4.36.0/abc.jsonl"
        );
        let res = Service::reservoir("http://h/api/v1", Some("reservoir"));
        assert_eq!(
            artifact_url(h, &res, &Scope::Str("o/p".into())),
            "http://h/api/v1/packages/o/p/artifacts/cda45dc678e2f48a.art"
        );
        assert_eq!(
            revision_url("abc", &res, &Scope::Repo("o/r".into()), "x86_64", ""),
            "http://h/api/v1/repositories/o/r/build-outputs?rev=abc&platform=x86_64"
        );
    }
}
