use crate::urls::{Public, safe_display, source_repo};
use scraper::{Html, Selector};
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{BufRead, BufReader, Read},
    process::{Command, Stdio},
    sync::{Arc, Mutex},
    thread,
    time::Duration,
};

const HTML_LIMIT: usize = 384 * 1024;
const PDF_LIMIT: usize = 16 * 1024;
const MAX_HOPS: usize = 6;
#[derive(Debug, Clone, Serialize)]
pub struct Hop {
    pub url: String,
    pub status: Option<u16>,
    pub location: Option<String>,
    pub content_type: String,
    pub bytes_sampled: usize,
    pub sample_truncated: bool,
    pub attempts: usize,
    pub error: Option<String>,
}
#[derive(Clone)]
struct Response {
    hop: Hop,
    body: Vec<u8>,
    retry_after: Option<String>,
    denied: bool,
}
fn fail(u: &Public, why: &str) -> Response {
    Response {
        hop: Hop {
            url: u.fetch_url(),
            status: None,
            location: None,
            content_type: String::new(),
            bytes_sampled: 0,
            sample_truncated: false,
            attempts: 0,
            error: Some(why.into()),
        },
        body: vec![],
        retry_after: None,
        denied: false,
    }
}
fn request(u: &Public, proxy: &str) -> Response {
    let mut result = fail(u, "incomplete response");
    result.hop.attempts = 1;
    // -q first: no curlrc, no cookies/netrc, no auth. No --location: validate every hop ourselves.
    let child = Command::new("curl")
        .env("https_proxy", proxy)
        .env("http_proxy", proxy)
        .env("HTTPS_PROXY", proxy)
        .args([
            "-q",
            "--silent",
            "--show-error",
            "--globoff",
            "--proto",
            "=https",
            "--connect-timeout",
            "4",
            "--max-time",
            "14",
            "--max-redirs",
            "0",
            "--noproxy",
            "",
            "--proxy",
            proxy,
            "--include",
            "--suppress-connect-headers",
            "--user-agent",
            "slean-book-citation-check/1.0",
            "--url",
            &u.fetch_url(),
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn();
    let mut child = match child {
        Ok(c) => c,
        Err(_) => {
            result.hop.error = Some("curl unavailable".into());
            return result;
        }
    };
    let mut reader = BufReader::new(child.stdout.take().unwrap());
    let mut header_size = 0usize;
    let mut stop_early = false;
    let parsed = (|| -> Result<(), String> {
        loop {
            let mut headers = BTreeMap::new();
            let mut status = None;
            let mut n = 0;
            loop {
                let mut bytes = Vec::new();
                let got = (&mut reader)
                    .take(65537)
                    .read_until(b'\n', &mut bytes)
                    .map_err(|_| "HTTP header read failed")?;
                header_size += got;
                if got == 0 || header_size > 65536 {
                    return Err("missing or oversized HTTP headers".into());
                }
                let s = String::from_utf8_lossy(&bytes);
                let s = s.trim_end_matches(['\r', '\n']);
                if s.is_empty() {
                    break;
                }
                if n == 0 {
                    let mut parts = s.split_ascii_whitespace();
                    if !parts.next().is_some_and(|p| p.starts_with("HTTP/")) {
                        return Err("unexpected HTTP status line".into());
                    }
                    status = parts.next().and_then(|v| v.parse::<u16>().ok())
                } else if let Some((k, v)) = s.split_once(':') {
                    headers.insert(k.to_ascii_lowercase(), v.trim().to_string());
                }
                n += 1;
            }
            let status = status.ok_or("missing HTTP status")?;
            if (100..200).contains(&status) {
                continue;
            }
            result.hop.status = Some(status);
            result.hop.location = headers.remove("location");
            result.hop.content_type = headers.remove("content-type").unwrap_or_default();
            result.retry_after = headers.remove("retry-after");
            result.denied = matches!(status, 401 | 403 | 407 | 451);
            let limit = if !(200..300).contains(&status) {
                4096
            } else if result.hop.content_type.to_ascii_lowercase().contains("pdf")
                || u.path.to_ascii_lowercase().ends_with(".pdf")
            {
                PDF_LIMIT
            } else {
                HTML_LIMIT
            };
            (&mut reader)
                .take(limit as u64 + 1)
                .read_to_end(&mut result.body)
                .map_err(|_| "body read failed")?;
            if result.body.len() > limit {
                result.body.truncate(limit);
                result.hop.sample_truncated = true;
                stop_early = true;
            }
            result.hop.bytes_sampled = result.body.len();
            return Ok(());
        }
    })();
    drop(reader);
    if stop_early {
        let _ = child.kill();
    }
    let output = child.wait_with_output();
    result.hop.error = parsed.err();
    if let Ok(o) = output {
        if !o.status.success() && !stop_early {
            let diagnostic = String::from_utf8_lossy(&o.stderr).to_lowercase();
            let code = o.status.code();
            result.denied |= diagnostic.contains("403")
                || diagnostic.contains("407")
                || diagnostic.contains("denied")
                || diagnostic.contains("not allowed");
            if result.denied && result.hop.status.is_none() {
                for s in [403u16, 407, 401] {
                    if diagnostic.contains(&s.to_string()) {
                        result.hop.status = Some(s);
                        break;
                    }
                }
            }
            result.hop.error = Some(if result.denied {
                "network or remote access refused; no alternate route".into()
            } else {
                format!("curl failed (exit {code:?}); timeout, DNS, TLS or transport not verified")
            });
        }
    } else {
        result.hop.error = Some("unable to reap curl".into())
    }
    result
}
#[derive(Default)]
struct Host {
    blocked: Option<String>,
    cache: BTreeMap<String, Arc<Response>>,
}
#[derive(Default)]
pub struct Client {
    hosts: Mutex<BTreeMap<String, Arc<Mutex<Host>>>>,
}
impl Client {
    fn get(&self, u: &Public) -> Arc<Response> {
        let slot = self
            .hosts
            .lock()
            .unwrap()
            .entry(u.host.clone())
            .or_default()
            .clone();
        let mut h = slot.lock().unwrap();
        let url = u.fetch_url();
        if let Some(r) = h.cache.get(&url) {
            return r.clone();
        }
        if let Some(why) = &h.blocked {
            return Arc::new(fail(u, why));
        }
        let proxy = std::env::var("https_proxy")
            .or_else(|_| std::env::var("HTTPS_PROXY"))
            .unwrap_or_default();
        if proxy.is_empty()
            || proxy.contains('@')
            || !proxy.starts_with("http://") && !proxy.starts_with("https://")
        {
            return Arc::new(fail(
                u,
                "no explicit credential-free approved HTTPS proxy configured; direct access disabled",
            ));
        }
        // Refuse rather than override a configured proxy bypass for this destination.
        if ["NO_PROXY", "no_proxy"]
            .iter()
            .filter_map(|k| std::env::var(k).ok())
            .flat_map(|s| {
                s.split(',')
                    .map(|v| v.trim().trim_start_matches('.').to_ascii_lowercase())
                    .collect::<Vec<_>>()
            })
            .any(|v| v == "*" || u.host == v || !v.is_empty() && u.host.ends_with(&format!(".{v}")))
        {
            return Arc::new(fail(
                u,
                "destination excluded by configured proxy; direct access disabled",
            ));
        }
        let mut r = request(u, &proxy);
        if !r.denied && matches!(r.hop.status, Some(408 | 429 | 500 | 502 | 503 | 504)) {
            let wait = r
                .retry_after
                .as_deref()
                .map_or(Some(1), |x| x.parse::<u64>().ok());
            if let Some(s) = wait.filter(|s| *s <= 2) {
                thread::sleep(Duration::from_millis(s * 1000));
                r = request(u, &proxy);
                r.hop.attempts = 2;
            }
        }
        if r.denied {
            h.blocked =
                Some("host refused an earlier request; remaining destinations not contacted".into())
        } else if r.hop.status == Some(429) {
            h.blocked = Some("host is rate limited; no more requests this run".into())
        }
        let r = Arc::new(r);
        h.cache.insert(url, r.clone());
        r
    }
}
#[derive(Debug, Serialize)]
pub struct Web {
    pub status: String,
    pub detail: String,
    pub final_url: Option<String>,
    pub final_status: Option<u16>,
    pub title: Option<String>,
    pub hops: Vec<Hop>,
    /// For an allowed named GitHub ref, the immutable commit identified in the served page itself.
    pub git_oid: Option<String>,
}
impl Web {
    fn finish(
        status: &str,
        detail: String,
        u: &Public,
        title: Option<String>,
        hops: Vec<Hop>,
    ) -> Self {
        Self {
            status: status.into(),
            detail,
            final_url: Some(u.display()),
            final_status: hops.last().and_then(|h| h.status),
            title,
            hops,
            git_oid: None,
        }
    }
    pub fn skipped(detail: String) -> Self {
        Self {
            status: "unverified".into(),
            detail,
            final_url: None,
            final_status: None,
            title: None,
            hops: vec![],
            git_oid: None,
        }
    }
}
fn no_generic(u: &Public) -> bool {
    if u.host == "tdop.github.io" && u.path == "/" && u.query.is_none() {
        return true;
    } // Reviewed single-work reprint; identity still checked against the actual title/body.
    !matches!(
        u.path.trim_matches('/').to_ascii_lowercase().as_str(),
        "" | "home" | "index.html" | "search" | "publications" | "en-us" | "en"
    )
}
fn acceptable_redirect(a: &Public, b: &Public) -> bool {
    if a.host == crate::crossref::HOST
        || b.host == crate::crossref::HOST
        || a.host == "tdop.github.io" && a.path == "/"
    {
        return a == b;
    }
    if !no_generic(b) {
        return false;
    }
    if let Some((o, r, k, v, p)) = a.github() {
        let Some((bo, br, bk, bv, bp)) = b.github() else {
            return false;
        };
        return o.eq_ignore_ascii_case(bo)
            && r.eq_ignore_ascii_case(br)
            && k == bk
            && p == bp
            && (v == bv || v.len() >= 7 && bv.len() == 40 && bv.starts_with(v));
    }
    if let (Some(original), Some(final_id)) = (a.doi(), b.doi())
        && original != final_id
    {
        return false;
    }
    if a.host == "peps.python.org" {
        return b.host == a.host && b.path.trim_end_matches('/') == a.path.trim_end_matches('/');
    }
    true
}
fn evidence(
    original: &Public,
    u: &Public,
    r: &Response,
    source_item: bool,
) -> Result<(String, Option<String>), String> {
    if !no_generic(u) {
        return Err("generic landing page, not a source document".into());
    }
    let data = &r.body;
    let ty = r.hop.content_type.to_ascii_lowercase();
    if original.host == crate::crossref::HOST {
        if u != original
            || r.hop.status != Some(200)
            || r.hop.sample_truncated
            || ty.split(';').next() != Some("application/json")
        {
            return Err("expected complete direct 200 JSON for cited Crossref record".into());
        }
        return crate::crossref::record(
            data,
            crate::crossref::id(&original.path).ok_or("invalid work id")?,
        );
    }
    let is_pdf = data.starts_with(b"%PDF-");
    if u.path.to_ascii_lowercase().ends_with(".pdf") || ty.contains("application/pdf") || is_pdf {
        if !is_pdf {
            return Err("PDF destination lacks the PDF signature".into());
        }
        if let Some(doi) = original.doi() {
            return Err(format!(
                "PDF signature alone does not establish requested DOI {doi}; separate publication identity required"
            ));
        }
        if original.github().is_some() {
            return Err("GitHub object resolved to an unrelated PDF".into());
        }
        if let Some(f) = &original.fragment {
            if !f.is_empty() {
                return Err("PDF fragment not independently verified".into());
            }
        }
        return Ok((
            "public GET; PDF header verified in bounded prefix (not a full PDF integrity check)"
                .into(),
            None,
        ));
    }
    if !ty.contains("html") {
        return Err(format!("unsupported response content type: {ty}"));
    }
    let s = String::from_utf8_lossy(data);
    let doc = Html::parse_document(&s);
    let sel = |s| Selector::parse(s).unwrap();
    let title = doc
        .select(&sel("title"))
        .next()
        .map(|e| e.text().collect::<String>().trim().to_string())
        .filter(|s| !s.is_empty())
        .ok_or("no HTML title in bounded response")?;
    let t = title.to_lowercase();
    if [
        "404",
        "page not found",
        "access denied",
        "access forbidden",
        "just a moment",
        "are you a robot",
        "verify you are human",
        "security check",
        "security checkpoint",
        "checking your browser",
        "service unavailable",
        "bad gateway",
        "robot check",
        "sign in to",
        "sign in ·",
        "log in to",
        "attention required",
    ]
    .iter()
    .any(|n| t.contains(n))
        || t == "login"
        || t == "error"
    {
        return Err(format!(
            "error, challenge, or sign-in title: {}",
            &title.chars().take(180).collect::<String>()
        ));
    }
    if let Some((a, b, _, _, _)) = original.github() {
        let expected = format!("{a}/{b}").to_lowercase();
        let repo = doc
            .select(&sel("meta[name='octolytics-dimension-repository_nwo']"))
            .any(|m| {
                m.value()
                    .attr("content")
                    .is_some_and(|s| s.eq_ignore_ascii_case(&expected))
            });
        if !repo && !t.contains(&expected) {
            return Err("GitHub response does not identify the requested repository".into());
        }
    }
    // Third-party files have no book-owned local Git database. A SHA-shaped URL is
    // not by itself a proof that GitHub served the right file and commit. Full
    // file path is case-sensitive, even when the repository spelling is not.
    if source_item
        && source_repo(original).is_none()
        && let Some((owner, repo, kind @ ("blob" | "tree"), revision, raw_path)) = original.github()
    {
        let path = percent_encoding::percent_decode_str(raw_path)
            .decode_utf8()
            .map_err(|_| "invalid UTF-8 in project file path")?;
        let oid = resolved_oid(data, revision)
            .ok_or("third-party file/tree response lacks the requested ref's OID")?;
        let root_tree = path.is_empty()
            && kind == "tree"
            && revision.len() == 40
            && revision.eq_ignore_ascii_case(&oid)
            && original.query.is_none()
            && original.fragment.is_none()
            && doc
                .select(&sel("meta[name='octolytics-dimension-repository_nwo']"))
                .any(|m| m.attr("content") == Some(format!("{owner}/{repo}").as_str()))
            && s.contains("\"path\":\"/\"")
            && s.contains("\"tree\":{\"items\":");
        let expected = if root_tree {
            format!("GitHub - {owner}/{repo} at {revision} · GitHub")
        } else {
            format!("{repo}/{path} at {revision} · {owner}/{repo} · GitHub")
        };
        if (path.is_empty() && !root_tree)
            || title != expected
            || (revision.len() == 40
                && revision.bytes().all(|c| c.is_ascii_hexdigit())
                && !revision.eq_ignore_ascii_case(&oid))
        {
            return Err(format!(
                "GitHub {kind} does not identify this exact project, path and revision"
            ));
        }
    }
    if let Some(n) = original.issue_number() {
        let (owner, repo, _, _, _) = original.github().expect("numbered GitHub issue");
        let suffix = format!(" · issue #{n} · {owner}/{repo} · github").to_lowercase();
        if !t.ends_with(&suffix) || t.trim_end_matches(&suffix).trim().is_empty() {
            return Err(
                "GitHub title does not identify the requested numbered issue in this repo".into(),
            );
        }
    }
    if let Some(n) = original.pull_number()
        && (!t.contains(&format!("pull request #{n} ·")) || pull_oid(&r.body, n).is_none())
    {
        return Err("GitHub page does not identify the requested pull request and head".into());
    }
    if original.host == "peps.python.org" {
        let n = original
            .path
            .trim_matches('/')
            .strip_prefix("pep-")
            .and_then(|v| v.parse::<u32>().ok())
            .ok_or("not a numbered PEP URL")?;
        if !t.contains(&format!("pep {n} ")) && !t.starts_with(&format!("pep {n}–")) {
            return Err("PEP number does not match destination title".into());
        }
    }
    if let Some(doi) = original.doi() {
        let ids = doc.select(&sel("meta[name='citation_doi'],meta[name='DC.Identifier'],meta[name='dc.identifier'],meta[name='dc.Identifier'],meta[name='prism.doi']")).filter_map(|m| m.attr("content")).map(|v| v.trim().to_ascii_lowercase()).collect::<Vec<_>>();
        let exact = ids.into_iter().any(|v| {
            [
                doi.clone(),
                format!("doi:{doi}"),
                format!("https://doi.org/{doi}"),
            ]
            .contains(&v)
        });
        let titled = doc
            .select(&sel(
                "meta[name='citation_title'],meta[name='dc.title'],meta[name='DC.Title']",
            ))
            .any(|m| m.attr("content").is_some_and(|v| !v.trim().is_empty()));
        if !doi.starts_with("10.") || !doi.contains('/') || !exact || !titled {
            return Err(
                "published article lacks the exact requested DOI and scholarly title metadata"
                    .into(),
            );
        }
    }
    if source_item
        && original.github().is_none()
        && original.doi().is_none()
        && original.host != "peps.python.org"
    {
        let citation_title = doc
            .select(&sel(
                "meta[name='citation_title'],meta[name='dc.title'],meta[name='DC.Title']",
            ))
            .any(|e| {
                e.value()
                    .attr("content")
                    .is_some_and(|t| !t.trim().is_empty())
            });
        let article = doc.select(&sel("meta[property='og:type']")).any(|e| {
            e.value()
                .attr("content")
                .is_some_and(|t| t.eq_ignore_ascii_case("article"))
        }) && doc.select(&sel("h1")).next().is_some();
        let named_reprint = original.host == "tdop.github.io"
            && original.path == "/"
            && u.host == original.host
            && u.path == "/"
            && t.contains("top down operator precedence")
            && s.to_lowercase().contains("pratt");
        if !citation_title && !article && !named_reprint {
            return Err("HTML Sources destination has no scholarly title or article metadata; citation identity unverified".into());
        }
    }
    if let Some(f) = original.fragment.as_deref().filter(|s| !s.is_empty()) {
        if source_repo(original).is_none() {
            let f = percent_encoding::percent_decode_str(f).decode_utf8_lossy();
            if !doc.select(&sel("[id],a[name]")).any(|e| {
                e.value().id() == Some(f.as_ref()) || e.value().attr("name") == Some(f.as_ref())
            }) {
                return Err("fragment not found in sampled HTML".into());
            }
        }
    }
    Ok((
        "public GET, destination and non-error HTML title verified".into(),
        Some(title.chars().take(300).collect()),
    ))
}
fn pull_oid(raw: &[u8], number: u64) -> Option<String> {
    let s = String::from_utf8_lossy(raw);
    let mut result = None;
    for (at, _) in s.match_indices("\"pullRequest\":") {
        let text = &s[at + "\"pullRequest\":".len()..];
        let Some(Ok(v)) = serde_json::Deserializer::from_str(text)
            .into_iter::<serde_json::Value>()
            .next()
        else {
            continue;
        };
        if v["number"].as_u64() != Some(number) {
            continue;
        }
        let Some(oid) = v["headSha"]
            .as_str()
            .filter(|h| h.len() == 40 && h.bytes().all(|c| c.is_ascii_hexdigit()))
        else {
            continue;
        };
        if result.as_ref().is_some_and(|r| r != oid) {
            return None;
        }
        result = Some(oid.to_ascii_lowercase());
    }
    result
}
/// GitHub's branch/tag page contains its resolved refInfo object. Identify the named ref, not an unrelated 40-character link in page chrome.
fn resolved_oid(raw: &[u8], name: &str) -> Option<String> {
    let s = std::str::from_utf8(raw)
        .unwrap_or_else(|e| std::str::from_utf8(&raw[..e.valid_up_to()]).unwrap_or(""));
    for (at, _) in s.match_indices("\"refInfo\":") {
        let t = &s[at + "\"refInfo\":".len()..];
        let Some(Ok(v)) = serde_json::Deserializer::from_str(t)
            .into_iter::<serde_json::Value>()
            .next()
        else {
            continue;
        };
        if v["name"] == name
            && let Some(o) = v["currentOid"].as_str()
            && o.len() == 40
            && o.bytes().all(|c| c.is_ascii_hexdigit())
        {
            return Some(o.to_ascii_lowercase());
        }
    }
    None
}
pub fn check(client: &Client, start: &Public, source_item: bool) -> Web {
    let mut hops = Vec::new();
    let mut seen = BTreeSet::new();
    let mut u = start.clone();
    loop {
        if !seen.insert(u.fetch_url()) || hops.len() > MAX_HOPS {
            return Web::finish("fail", "redirect loop or hop limit".into(), &u, None, hops);
        }
        let r = client.get(&u);
        let mut h = r.hop.clone();
        h.location = h.location.as_deref().map(safe_display);
        hops.push(h);
        if r.denied || r.hop.error.is_some() {
            return Web::finish(
                "unverified",
                r.hop
                    .error
                    .clone()
                    .unwrap_or_else(|| "access refused; no alternate route".into()),
                &u,
                None,
                hops,
            );
        }
        match r.hop.status.unwrap_or(0) {
            301 | 302 | 303 | 307 | 308 => {
                let Some(loc) = &r.hop.location else {
                    return Web::finish("fail", "redirect missing Location".into(), &u, None, hops);
                };
                let mut v = match u.redirect(loc) {
                    Ok(v) => v,
                    Err(e) => {
                        return Web::finish(
                            "unverified",
                            format!("redirect not followed: {e}"),
                            &u,
                            None,
                            hops,
                        );
                    }
                };
                if !acceptable_redirect(start, &v)
                    || v.fragment.is_some()
                        && start.fragment.is_some()
                        && v.fragment != start.fragment
                {
                    return Web::finish(
                        "fail",
                        "redirect changes the requested object or leads to a generic root".into(),
                        &u,
                        None,
                        hops,
                    );
                }
                if v.fragment.is_none() {
                    v.fragment = u.fragment.clone()
                }
                u = v;
            }
            200 | 206 => {
                return match evidence(start, &u, &r, source_item) {
                    Ok((s, t)) => {
                        let mut w = Web::finish("pass", s, &u, t, hops);
                        if let Some((_, _, kind, ref_name, _)) = start.github()
                            && matches!(kind, "blob" | "tree")
                        {
                            w.git_oid = resolved_oid(&r.body, ref_name);
                        } else if let Some(n) = start.pull_number() {
                            w.git_oid = pull_oid(&r.body, n);
                        }
                        w
                    }
                    Err(e) => Web::finish("unverified", e, &u, None, hops),
                };
            }
            408 | 429 | 500..=599 => {
                return Web::finish(
                    "unverified",
                    "remote service unavailable or rate limited".into(),
                    &u,
                    None,
                    hops,
                );
            }
            _ => {
                return Web::finish(
                    "fail",
                    "not a successful public document response".into(),
                    &u,
                    None,
                    hops,
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn outside_project_file_binds_its_path_and_commit() {
        let good = "0123456789abcdef0123456789abcdef01234567";
        let other = "1123456789abcdef0123456789abcdef01234567";
        let u = Public::parse(&format!(
            "https://github.com/project/compiler/blob/{good}/c%2B%2B/Terms.h"
        ))
        .unwrap();
        for (file, oid, pass) in [
            ("c++/Terms.h", good, true),
            ("c++/terms.h", good, false),
            ("c++/Terms.h", other, false),
        ] {
            let mut r = fail(&u, "");
            r.hop.content_type = "text/html".into();
            r.body=format!(r#"<title>compiler/{file} at {good} · project/compiler · GitHub</title><script type="application/json">{{"refInfo":{{"name":"{good}","currentOid":"{oid}"}}}}</script>"#).into_bytes();
            assert_eq!(evidence(&u, &u, &r, true).is_ok(), pass);
        }
    }
    #[test]
    fn root_tree_is_not_a_project_homepage_or_a_generic_directory() {
        let h = "0123456789abcdef0123456789abcdef01234567";
        let u = Public::parse(&format!("https://github.com/owner/proj/tree/{h}")).unwrap();
        for (path, tree, oid, ok) in [
            ("/", true, h, true),
            ("/sub", true, h, false),
            ("/", false, h, false),
            ("/", true, "1123456789abcdef0123456789abcdef01234567", false),
        ] {
            let mut r = fail(&u, "");
            r.hop.content_type = "text/html".into();
            let d = if tree { "tree" } else { "irrelevant" };
            r.body=format!(r#"<title>GitHub - owner/proj at {h} · GitHub</title><meta name="octolytics-dimension-repository_nwo" content="owner/proj"><script type="application/json">{{"path":"{path}","{d}":{{"items":[]}},"refInfo":{{"name":"{h}","currentOid":"{oid}"}}}}</script>"#).into_bytes();
            assert_eq!(evidence(&u, &u, &r, true).is_ok(), ok);
        }
    }
    #[test]
    fn pull_page_must_bind_number_and_its_own_head() {
        let h = "0123456789abcdef0123456789abcdef01234567";
        let b = format!(
            r#"{{"unrelated":{{"headSha":"{h}"}},"pullRequest":{{"number":24,"headSha":"{h}"}}}}"#
        );
        assert_eq!(pull_oid(b.as_bytes(), 24).as_deref(), Some(h));
        assert_eq!(pull_oid(b.as_bytes(), 23), None);
        assert_eq!(
            Public::parse("https://github.com/leanprover/lean4/pull/0")
                .unwrap()
                .pull_number(),
            None
        );
        assert_eq!(
            Public::parse("https://github.com/leanprover/lean4/pull/24/not-the-pr")
                .unwrap()
                .pull_number(),
            None
        );
    }
    #[test]
    fn issue_is_not_a_source_object_or_a_pull_request() {
        let u = Public::parse("https://github.com/leanprover/lean4/issues/16928").unwrap();
        for (title, wanted) in [
            (
                "Slow FunInfo · Issue #16928 · leanprover/lean4 · GitHub",
                true,
            ),
            (
                "Slow FunInfo · Issue #16929 · leanprover/lean4 · GitHub",
                false,
            ),
            (
                "Slow FunInfo · Pull Request #16928 · leanprover/lean4 · GitHub",
                false,
            ),
            ("Slow FunInfo · Issue #16928 · other/lean4 · GitHub", false),
        ] {
            let mut r = fail(&u, "");
            r.hop.content_type = "text/html".into();
            r.body = format!("<title>{title}</title>").into_bytes();
            assert_eq!(evidence(&u, &u, &r, true).is_ok(), wanted);
        }
        for bad in [
            "issues/016928",
            "issues/16928/edit",
            "issues/16928?state=open",
            "issues/16928#comment",
        ] {
            assert!(
                Public::parse(&format!("https://github.com/leanprover/lean4/{bad}"))
                    .unwrap()
                    .issue_number()
                    .is_none()
            );
        }
    }
    #[test]
    fn redirect_identity() {
        let a = Public::parse("https://github.com/vjeux/slean/blob/2eeb24446/a.rs").unwrap();
        for b in [
            "/",
            "/vjeux/slean/blob/main/a.rs",
            "/vjeux/slean/blob/2eeb24446/b.rs",
            "https://doi.org/10.9/test",
        ] {
            assert!(!acceptable_redirect(&a, &a.redirect(b).unwrap()));
        }
        assert!(acceptable_redirect(
            &a,
            &a.redirect(&format!(
                "/vjeux/slean/blob/{}/a.rs",
                crate::urls::OBJECTS_SYNTAX_PIN
            ))
            .unwrap()
        ));
    }
    #[test]
    fn redirect_receipt_and_refusals() {
        let c = Client::default();
        let src = Public::parse("https://doi.org/10.1000/item").unwrap();
        let dest = Public::parse("https://dl.acm.org/doi/10.1000/item").unwrap();
        let seed = |u: &Public, code: u16, loc: Option<&str>, body: &[u8]| {
            let mut v = fail(u, "");
            v.hop.status = Some(code);
            v.hop.location = loc.map(str::to_string);
            v.hop.error = None;
            v.hop.content_type = "text/html".into();
            v.hop.bytes_sampled = body.len();
            v.hop.attempts = 1;
            v.body = body.to_vec();
            v.denied = code == 403;
            let h = c
                .hosts
                .lock()
                .unwrap()
                .entry(u.host.clone())
                .or_default()
                .clone();
            let mut h = h.lock().unwrap();
            h.cache.insert(u.fetch_url(), Arc::new(v));
            h.blocked = Some("offline test; no network".into());
        };
        seed(&src, 302, Some(&dest.display()), b"");
        let article=b"<title>Paper title</title><meta name='citation_title' content='Paper title'><meta name='citation_doi' content='10.1000/item'>";
        seed(&dest, 200, None, article);
        let w = check(&c, &src, true);
        assert_eq!(w.status, "pass");
        assert_eq!(w.hops.len(), 2);
        assert_eq!(w.final_status, Some(200));
        assert_eq!(w.final_url, Some(dest.display()));
        let spring = Public::parse("https://link.springer.com/article/10.1000/item").unwrap();
        seed(&src, 303, Some(&spring.display()), b"");
        seed(&spring,200,None,b"<title>Home</title><meta name='citation_title' content='Other'><meta name='citation_doi' content='10.1000/item2'>");
        assert_eq!(check(&c, &src, true).status, "unverified");
        seed(&spring, 200, None, article);
        assert_eq!(check(&c, &src, true).status, "pass");
        assert!(!acceptable_redirect(
            &src,
            &Public::parse("https://link.springer.com/article/10.1000/another").unwrap()
        ));
        seed(
            &spring,
            303,
            Some("https://idp.springer.com/authorize?response_type=cookie"),
            b"",
        );
        assert_eq!(check(&c, &spring, true).status, "unverified");
        seed(&src, 302, Some("https://dl.acm.org/login"), b"");
        assert_eq!(check(&c, &src, true).status, "unverified");
        seed(&src, 303, Some("https://dl.acm.org/"), b"");
        assert_eq!(check(&c, &src, true).status, "fail");
        seed(&src, 403, None, b"");
        assert_eq!(check(&c, &src, true).final_status, Some(403));
        assert_eq!(check(&c, &src, true).status, "unverified");
    }
    #[test]
    fn soft_error_and_pdf() {
        let u = Public::parse("https://arxiv.org/pdf/test.pdf").unwrap();
        let mut r = fail(&u, "");
        r.hop.content_type = "application/pdf".into();
        r.body = b"<title>Login</title>".to_vec();
        assert!(evidence(&u, &u, &r, true).is_err());
        r.body = b"%PDF-1.7".to_vec();
        assert!(evidence(&u, &u, &r, true).is_ok());
        let u = Public::parse("https://peps.python.org/pep-0683/").unwrap();
        r.hop.content_type = "text/html".into();
        for t in ["Sign in to visit", "404", "Just a moment…", "PEP 7 – Other"] {
            r.body = format!("<title>{t}</title>").into_bytes();
            assert!(evidence(&u, &u, &r, true).is_err());
        }
        r.body = b"<title>PEP 683 - Immortal Objects</title>".to_vec();
        assert!(evidence(&u, &u, &r, true).is_ok());
    }
}
