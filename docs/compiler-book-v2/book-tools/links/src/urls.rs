use http::Uri;
use percent_encoding::percent_decode_str;
use serde::Serialize;
use std::{
    path::{Path, PathBuf},
    process::Command,
};

pub const SLEAN: &str = "51656a2522f9b296d463147f7927536ad4e64415";
pub const OBJECTS_SYNTAX_PIN: &str = "2eeb24446a0d3c615e3f5a52de9c7bfd017ff85b";
pub const LEAN: &str = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9";
// Never derive permissions from manuscript content, redirects, DNS suffixes, or page HTML.
const HOSTS: &[&str] = &[
    crate::crossref::HOST,
    "arxiv.org",
    "bford.info",
    "cs.ru.nl",
    "dl.acm.org",
    "doi.org",
    "drops.dagstuhl.de",
    "dx.doi.org",
    "experts.illinois.edu",
    "github.com",
    "hal.science",
    "iacoma.cs.illinois.edu",
    "iacoma.cs.uiuc.edu",
    "ieeexplore.ieee.org",
    "inria.hal.science",
    "lean-lang.org",
    "leanprover.github.io",
    "leanprover-community.github.io",
    "link.springer.com",
    "link.springernature.com",
    "microsoft.com",
    "microsoft.github.io",
    "peps.python.org",
    "research.microsoft.com",
    "tdop.github.io",
    "users.cs.utah.edu",
    "www.arxiv.org",
    "www.cs.cmu.edu",
    "www.cs.kent.ac.uk",
    "www.cs.ru.nl",
    "www.math.lmu.de",
    "www.microsoft.com",
    "www.python.org",
    "www.semanticscholar.org",
    "www.usenix.org",
    "xavierleroy.org",
];
#[derive(Clone, Debug, PartialEq)]
pub struct Public {
    pub host: String,
    pub path: String,
    pub query: Option<String>,
    pub fragment: Option<String>,
}
fn sensitive(q: &str) -> bool {
    q.split('&').any(|s| {
        let k = s.split('=').next().unwrap_or("").to_ascii_lowercase();
        [
            "password",
            "passwd",
            "token",
            "signature",
            "session",
            "api_key",
            "api-key",
            "authorization",
            "x-amz-credential",
            "access_key",
            "authkey",
            "email",
        ]
        .iter()
        .any(|t| k.contains(t))
            || k == "key"
            || k == "sig"
    })
}
pub fn safe_display(s: &str) -> String {
    if s.contains('@')
        || s.split_once('?')
            .is_some_and(|(_, q)| sensitive(&percent_decode_str(q).decode_utf8_lossy()))
    {
        "[redacted URL]".into()
    } else {
        s.chars().take(2000).collect()
    }
}
impl Public {
    pub fn parse(raw: &str) -> Result<Self, String> {
        if raw.len() > 4096
            || !raw.is_ascii()
            || raw.bytes().any(|b| b <= 32 || b == 127 || b == b'\\')
        {
            return Err("malformed or non-ASCII public citation URL".into());
        }
        let (url, frag) = raw
            .split_once('#')
            .map_or((raw, None), |(u, f)| (u, Some(f.to_owned())));
        let u: Uri = url.parse().map_err(|_| "invalid URI")?;
        if u.scheme_str() != Some("https") {
            return Err("only explicit HTTPS is permitted".into());
        }
        let a = u
            .authority()
            .ok_or("missing HTTPS authority")?
            .as_str()
            .to_ascii_lowercase();
        if !HOSTS.contains(&a.as_str()) {
            return Err("host is not on the public citation allowlist (no request sent)".into());
        }
        let p = percent_decode_str(u.path())
            .decode_utf8()
            .map_err(|_| "invalid path encoding")?;
        if p.split('/').any(|s| s == "." || s == "..")
            || p.contains(['\\', '\0'])
            || p.chars().any(char::is_control)
        {
            return Err("ambiguous path".into());
        }
        if u.query()
            .is_some_and(|q| sensitive(&percent_decode_str(q).decode_utf8_lossy()))
        {
            return Err("credential-like URL parameters are not allowed".into());
        }
        let dest = Self {
            host: a,
            path: u.path().to_string(),
            query: u.query().map(str::to_owned),
            fragment: frag,
        };
        if dest.host == crate::crossref::HOST
            && (crate::crossref::id(&dest.path).is_none()
                || dest.query.is_some()
                || dest.fragment.is_some())
        {
            return Err("only an exact, public, query-free Crossref /works/DOI bibliographic record is supported".into());
        }
        if dest.login() {
            return Err("authentication/error destination (no request sent)".into());
        }
        Ok(dest)
    }
    pub fn fetch_url(&self) -> String {
        format!(
            "https://{}{}{}",
            self.host,
            self.path,
            self.query
                .as_ref()
                .map_or(String::new(), |s| format!("?{s}"))
        )
    }
    pub fn display(&self) -> String {
        format!(
            "{}{}",
            self.fetch_url(),
            self.fragment
                .as_ref()
                .map_or(String::new(), |s| format!("#{s}"))
        )
    }
    fn login(&self) -> bool {
        let p = percent_decode_str(&self.path)
            .decode_utf8_lossy()
            .to_ascii_lowercase();
        p.split('/').any(|s| {
            matches!(
                s,
                "login"
                    | "signin"
                    | "sign-in"
                    | "sign_in"
                    | "auth"
                    | "authorize"
                    | "authenticate"
                    | "oauth"
                    | "oauth2"
                    | "saml"
                    | "sso"
                    | "captcha"
                    | "error"
                    | "errors"
                    | "access-denied"
                    | "challenge"
            )
        })
    }
    pub fn redirect(&self, location: &str) -> Result<Self, String> {
        let loc = location.trim();
        if loc.is_empty() || loc.bytes().any(|b| b <= 32 || b == b'\\') {
            return Err("empty or malformed redirect".into());
        }
        let u = if loc.starts_with("//") {
            format!("https:{loc}")
        } else if loc.starts_with('/') {
            format!("https://{}{loc}", self.host)
        } else if loc.starts_with('#') {
            format!("{}{loc}", self.fetch_url())
        } else if loc.starts_with('?') {
            format!("https://{}{}{loc}", self.host, self.path)
        } else if loc
            .split(['/', '?', '#'])
            .next()
            .is_some_and(|s| s.contains(':'))
        {
            loc.to_owned()
        } else {
            let base = self.path.rsplit_once('/').unwrap_or(("", "")).0;
            let (part, suffix) = loc.find(['?', '#']).map_or((loc, ""), |i| loc.split_at(i));
            let path = format!("{base}/{part}");
            let mut parts = Vec::new();
            for p in path.split('/') {
                match p {
                    "." | "" => (),
                    ".." => {
                        parts.pop();
                    }
                    _ => parts.push(p),
                }
            }
            format!(
                "https://{}/{}{}{suffix}",
                self.host,
                parts.join("/"),
                if part.ends_with('/') { "/" } else { "" }
            )
        };
        Self::parse(&u)
    }
    pub fn github(&self) -> Option<(&str, &str, &str, &str, &str)> {
        if self.host != "github.com" {
            return None;
        }
        let mut i = self.path.trim_start_matches('/').splitn(5, '/');
        Some((
            i.next()?,
            i.next()?,
            i.next().unwrap_or(""),
            i.next().unwrap_or(""),
            i.next().unwrap_or(""),
        ))
    }
    pub fn pull_number(&self) -> Option<u64> {
        self.numbered("pull")
    }
    pub fn issue_number(&self) -> Option<u64> {
        self.numbered("issues")
    }
    fn numbered(&self, requested: &str) -> Option<u64> {
        let (_, _, kind, v, path) = self.github()?;
        if kind != requested
            || !path.is_empty()
            || self.query.is_some()
            || self.fragment.is_some()
            || v.starts_with('0')
            || v.len() > 14
            || !v.bytes().all(|b| b.is_ascii_digit())
        {
            return None;
        }
        v.parse::<u64>().ok().filter(|n| *n > 0)
    }
    pub fn doi(&self) -> Option<String> {
        let path = self.path.trim_start_matches('/');
        let id = match self.host.as_str() {
            "doi.org" | "dx.doi.org" => path,
            "link.springer.com" | "link.springernature.com" => path
                .strip_prefix("article/")
                .or_else(|| path.strip_prefix("chapter/"))?
                .trim_end_matches('/'),
            _ => return None,
        };
        Some(percent_decode_str(id).decode_utf8_lossy().to_lowercase())
    }
}
#[derive(Debug, Serialize, Clone)]
pub struct GitProof {
    pub repository: String,
    pub citation_ref: String,
    pub pin: String,
    pub historical_justification: Option<String>,
    pub commit: String,
    pub kind: String,
    pub path: String,
    pub object_id: String,
    pub total_lines: Option<usize>,
    pub lines: Option<(usize, usize)>,
}
pub fn range(f: &str) -> Result<(usize, usize), String> {
    fn n(s: &str) -> Option<usize> {
        let d = s.strip_prefix('L')?;
        if d.is_empty() || d.starts_with('0') || !d.bytes().all(|c| c.is_ascii_digit()) {
            None
        } else {
            d.parse().ok()
        }
    }
    let (a, b) = f.split_once('-').unwrap_or((f, f));
    let a = n(a).ok_or("malformed GitHub line anchor")?;
    let b = n(b).ok_or("malformed GitHub line anchor")?;
    if b < a {
        return Err("reversed GitHub line range".into());
    }
    Ok((a, b))
}
fn sha(s: &str) -> bool {
    (7..=40).contains(&s.len()) && s.bytes().all(|c| c.is_ascii_hexdigit())
}
fn run_git(d: &Path, args: &[&str]) -> Option<Vec<u8>> {
    let o = Command::new("git")
        .env("GIT_NO_LAZY_FETCH", "1")
        .env("GIT_ALLOW_PROTOCOL", "")
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_OPTIONAL_LOCKS", "0")
        .args(["--no-replace-objects", "-C"])
        .arg(d)
        .args(args)
        .output()
        .ok()?;
    o.status.success().then_some(o.stdout)
}
fn git_text(d: &Path, args: &[&str]) -> Option<String> {
    Some(String::from_utf8(run_git(d, args)?).ok()?.trim().into())
}
#[derive(Clone, Copy, PartialEq)]
pub enum Repo {
    Slean,
    Lean,
}
pub fn source_repo(u: &Public) -> Option<Repo> {
    let (a, b, _, _, _) = u.github()?;
    if a.eq_ignore_ascii_case("vjeux") && b.eq_ignore_ascii_case("slean") {
        Some(Repo::Slean)
    } else if a.eq_ignore_ascii_case("leanprover") && b.eq_ignore_ascii_case("lean4") {
        Some(Repo::Lean)
    } else {
        None
    }
}
#[cfg(test)]
pub fn prove(
    u: &Public,
    raw_url: &str,
    home: &Path,
    policy: &crate::policy::Policy,
) -> Result<Option<GitProof>, String> {
    prove_seen(u, raw_url, home, policy, None)
}
pub fn prove_seen(
    u: &Public,
    raw_url: &str,
    home: &Path,
    policy: &crate::policy::Policy,
    observed_oid: Option<&str>,
) -> Result<Option<GitProof>, String> {
    let Some(source) = source_repo(u) else {
        return Ok(None);
    };
    let pin = policy.pin(source);
    let historical = policy.historical.get(raw_url);
    let allowed = historical.map_or(pin, |entry| entry.revision.as_str());
    let (owner, repo, kind, citation_ref, path) = u.github().unwrap();
    if (kind.is_empty() && citation_ref.is_empty() && path.is_empty()) || u.issue_number().is_some()
    {
        // Issues have no source object: web::evidence verifies the canonical repository, number and document kind.
        return Ok(None);
    }
    if let Some(number) = u.pull_number() {
        // A PR is a discussion/proposal, not evidence that its head is in the book's release.
        // Match the OID in this numbered PR's public GET to its independently fetched official ref.
        let oid = observed_oid
            .filter(|o| o.len() == 40 && sha(o))
            .ok_or("numbered PR lacks a verified head object in its public page")?;
        let repo_dir = if source == Repo::Lean {
            "lean4.git"
        } else {
            "slean.git"
        };
        let cache = std::env::var_os("BOOK_LINKS_GIT_ROOT")
            .map(PathBuf::from)
            .unwrap_or_else(|| home.join("slean-book-v2/book-tools/.build/git"))
            .join(repo_dir);
        let r = format!("refs/book-pr/{number}/head^{{commit}}");
        if git_text(&cache, &["rev-parse", "--verify", &r]).as_deref() != Some(oid)
            || git_text(&cache, &["cat-file", "-t", oid]).as_deref() != Some("commit")
        {
            return Err("PR head in public page does not match the reviewed local PR ref".into());
        }
        return Ok(Some(GitProof {
            repository: format!("{owner}/{repo}"),
            citation_ref: format!("refs/pull/{number}/head"),
            pin: pin.into(),
            historical_justification: Some(
                "Proposal cited separately from the pinned release; no claim of inclusion".into(),
            ),
            commit: oid.into(),
            kind: "pull".into(),
            path: String::new(),
            object_id: oid.into(),
            total_lines: None,
            lines: None,
        }));
    }
    let named = matches!(kind, "blob" | "tree")
        && (source == Repo::Slean && citation_ref == "main"
            || source == Repo::Lean && citation_ref == "v4.36.0" && pin == LEAN);
    let r = if named {
        observed_oid
            .filter(|v| v.len() == 40 && sha(v))
            .ok_or("named reference lacks an immutable currentOid in its public GET response")?
    } else {
        citation_ref
    };
    if named && source == Repo::Lean && r != pin {
        return Err("public release tag does not match the verified stock toolchain commit".into());
    }
    if !matches!(kind, "blob" | "tree" | "commit") || !sha(r) {
        return Err("source URL requires blob/tree/commit and immutable commit SHA".into());
    }
    if !named && kind != "commit" && !allowed.starts_with(&r.to_ascii_lowercase()) {
        return Err(format!("source file/tree is not at chapter pin {pin}"));
    }
    if (kind == "commit" && !path.is_empty()) || (kind == "blob" && path.is_empty()) {
        return Err("invalid GitHub object path".into());
    }
    let path = percent_decode_str(path)
        .decode_utf8()
        .map_err(|_| "invalid UTF-8 Git path")?
        .into_owned();
    if path.contains([':', '\\'])
        || path
            .split('/')
            .any(|s| s == "." || s == ".." || s == ".git")
    {
        return Err("invalid Git path".into());
    }
    let lines = match &u.fragment {
        None => None,
        Some(f) if kind == "blob" => Some(range(f)?),
        Some(_) => return Err("unsupported fragment for commit/tree (cannot prove)".into()),
    };
    let source_cache = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("book-tools directory")
        .join(".build/git");
    let private_cache = std::env::var_os("BOOK_LINKS_GIT_ROOT")
        .map(PathBuf::from)
        .unwrap_or(source_cache);
    let dirs: Vec<PathBuf> = if source == Repo::Slean {
        vec![private_cache.join("slean.git")]
    } else {
        vec![private_cache.join("lean4.git")]
    };
    let (dir,commit) = dirs.iter().find_map(|d| {
        let h=git_text(d,&["rev-parse","--verify",&format!("{r}^{{commit}}")])?;
        let legal=if named { h==r && run_git(d,&["merge-base","--is-ancestor",pin,&h]).is_some() }else{(kind=="commit"||h==allowed)&&run_git(d,&["merge-base","--is-ancestor",&h,pin]).is_some()};
        if !h.starts_with(&r.to_ascii_lowercase()) || !legal {None}else{Some((d,h))}
    }).ok_or("commit unavailable, ambiguous, not the reviewer-selected revision, or not reachable from chapter pin in local object database")?;
    let obj = if kind == "commit" {
        commit.clone()
    } else {
        format!("{commit}:{path}")
    };
    let typ =
        git_text(dir, &["cat-file", "-t", &obj]).ok_or("path not found in immutable Git tree")?;
    if typ != kind {
        return Err(format!("Git object is {typ}, URL asks for {kind}"));
    }
    let mut total = None;
    if let Some((_, last)) = lines {
        let size = git_text(dir, &["cat-file", "-s", &obj])
            .and_then(|s| s.parse::<usize>().ok())
            .ok_or("unknown blob size")?;
        if size > 32 << 20 {
            return Err("blob too large for bounded line check".into());
        }
        let bytes = run_git(dir, &["cat-file", "blob", &obj]).ok_or("could not read Git blob")?;
        if bytes.contains(&0) {
            return Err("line anchor on non-text blob".into());
        }
        let n = bytes.iter().filter(|b| **b == b'\n').count()
            + usize::from(!bytes.is_empty() && !bytes.ends_with(b"\n"));
        total = Some(n);
        if last > n {
            return Err(format!("line anchor exceeds blob's {n} lines"));
        }
    }
    Ok(Some(GitProof {
        repository: format!("{owner}/{repo}"),
        citation_ref: citation_ref.into(),
        pin: pin.into(),
        historical_justification: historical.map(|e| e.reason.clone()),
        commit,
        kind: kind.into(),
        path,
        object_id: git_text(dir, &["rev-parse", "--verify", &obj])
            .ok_or("unknown Git object id")?,
        total_lines: total,
        lines,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    #[ignore = "uses existing local Git object databases, no network"]
    fn chapter_object_proofs() {
        let home = PathBuf::from(std::env::var_os("HOME").unwrap());
        let policy = crate::policy::Policy::load("01-objects", None, None, None).unwrap();
        let p = |s: &str| prove(&Public::parse(s).unwrap(), s, &home, &policy);
        let a = format!(
            "https://github.com/vjeux/slean/blob/{OBJECTS_SYNTAX_PIN}/crates/slean-rt-core/src/alloc.rs"
        );
        let ok = p(&format!("{a}#L171-L186")).unwrap().unwrap();
        assert_eq!(ok.lines, Some((171, 186)));
        assert_eq!(ok.total_lines, Some(1627));
        assert!(p(&format!("{a}#L1628")).is_err());
        assert!(p(&a.replace(OBJECTS_SYNTAX_PIN, "main")).is_err());
        assert!(p(&a.replace("/alloc.rs", "/not_a_file.rs")).is_err());
        assert!(p(&a.replace("/blob/", "/tree/")).is_err());
        let h = p("https://github.com/vjeux/slean/commit/a8178fa7e")
            .unwrap()
            .unwrap();
        assert!(h.commit.starts_with("a8178fa7e") && h.commit.len() == 40);
        let stock = p(&format!(
            "https://github.com/leanprover/lean4/blob/{LEAN}/src/runtime/mimalloc.cpp#L39-L52"
        ))
        .unwrap()
        .unwrap();
        assert_eq!(stock.total_lines, Some(52));
    }
    #[test]
    fn anchors() {
        assert_eq!(range("L12-L123").unwrap(), (12, 123));
        assert_eq!(range("L1").unwrap(), (1, 1));
        for f in [
            "L0", "L3-L2", "L2-4", "LL1", "L2-L4-5", "L1-L03", "L+1", "L41x",
        ] {
            assert!(range(f).is_err(), "{f}")
        }
    }
    #[test]
    fn curated_research_hosts_are_exact_and_anonymous() {
        for host in [
            "doi.org",
            "link.springer.com",
            "www.math.lmu.de",
            "xavierleroy.org",
            "inria.hal.science",
            "hal.science",
            "dl.acm.org",
            "arxiv.org",
            "bford.info",
            "users.cs.utah.edu",
            "tdop.github.io",
        ] {
            assert!(Public::parse(&format!("https://{host}/paper")).is_ok());
            for bad in [
                format!("https://{host}.example.org/paper"),
                format!("http://{host}/paper"),
                format!("https://{host}/login"),
                format!("https://{host}/p?access_token=abc"),
            ] {
                assert!(Public::parse(&bad).is_err(), "{bad}");
            }
        }
        assert!(Public::parse("https://idp.springer.com/authorize?response_type=cookie").is_err());
    }
    #[test]
    fn reject_bad_destinations() {
        let p = Public::parse("https://doi.org/10.1000/abc").unwrap();
        for u in [
            "http://doi.org/b",
            "https://localhost/a",
            "//10.0.0.1/",
            "https://doi.org@anything.example/",
            "https://github.com:80/x",
            "https://github.com/login?return_to=a",
            "https://github.com/%2e%2e/foo",
            "https://doi.org/?access_token=x",
            "https://github.com.example.net/a",
        ] {
            assert!(p.redirect(u).is_err(), "{u}")
        }
        assert_eq!(p.redirect("../other").unwrap().path, "/other");
    }
}
