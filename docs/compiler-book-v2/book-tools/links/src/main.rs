//! Validate the actual chapter, not an independently maintained link list.
mod crossref;
mod objects;
mod policy;
mod scan;
mod urls;
mod web;
use scan::Issue;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    io::{self, Write},
    path::{Component, Path, PathBuf},
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    thread,
    time::{SystemTime, UNIX_EPOCH},
};
use urls::{GitProof, Public};
use web::Web;
const USAGE: &str = "book-links --chapter NAME --source-dir CHAPTER_SUBDIR --root BOOK_ROOT --output RECEIPT.json [--slean-pin FULL40] [--lean-pin FULL40] [--history-allowlist REVIEWER.json]\nValidates actual HTTPS links; incomplete research or network checks fail the receipt. Requires an explicit approved anonymous HTTPS proxy (https_proxy); no direct fallback.";
struct Args {
    chapter: String,
    source: PathBuf,
    root: PathBuf,
    output: PathBuf,
    policy: policy::Policy,
}
fn args() -> Result<Args, String> {
    let mut a = env::args().skip(1);
    let mut opts = BTreeMap::new();
    while let Some(k) = a.next() {
        if k == "--help" || k == "-h" {
            println!("{USAGE}");
            std::process::exit(0)
        }
        if ![
            "--chapter",
            "--source-dir",
            "--root",
            "--output",
            "--slean-pin",
            "--lean-pin",
            "--history-allowlist",
        ]
        .contains(&k.as_str())
        {
            return Err(format!("unknown argument {k}\n{USAGE}"));
        }
        let v = a
            .next()
            .filter(|v| !v.starts_with("--"))
            .ok_or_else(|| format!("missing {k} value"))?;
        if opts.insert(k.clone(), v).is_some() {
            return Err(format!("repeated {k}"));
        }
    }
    let mut get = |k| {
        opts.remove(k)
            .ok_or_else(|| format!("missing {k}\n{USAGE}"))
    };
    let chapter = get("--chapter")?;
    let source = PathBuf::from(get("--source-dir")?);
    if source.as_os_str().is_empty()
        || !source
            .components()
            .all(|c| matches!(c, Component::Normal(_)))
    {
        return Err("--source-dir must be a chapter-relative subdirectory".into());
    }
    let root = get("--root")?.into();
    let output = get("--output")?.into();
    let policy = policy::Policy::load(
        &chapter,
        opts.get("--slean-pin").map(String::as_str),
        opts.get("--lean-pin").map(String::as_str),
        opts.get("--history-allowlist").map(Path::new),
    )?;
    Ok(Args {
        chapter,
        source,
        root,
        output,
        policy,
    })
}
fn pages(dir: &Path, out: &mut Vec<PathBuf>) -> io::Result<()> {
    let mut es = fs::read_dir(dir)?.collect::<io::Result<Vec<_>>>()?;
    es.sort_by_key(|e| e.file_name());
    for e in es {
        let t = e.file_type()?;
        if t.is_symlink() {
            return Err(io::Error::other(
                "symlinks are not chapter pages or subdirectories",
            ));
        }
        if t.is_dir() {
            pages(&e.path(), out)?
        } else if t.is_file() && e.path().extension() == Some("md".as_ref()) {
            out.push(e.path())
        }
    }
    Ok(())
}
#[derive(Debug, Serialize)]
struct Check {
    destination: String,
    status: String,
    local_evidence: Option<GitProof>,
    local_error: Option<String>,
    web: Web,
}
fn check(
    raw: &str,
    source_item: bool,
    client: &web::Client,
    home: &Path,
    policy: &policy::Policy,
) -> Check {
    let display = urls::safe_display(raw);
    let u = match Public::parse(raw) {
        Ok(v) => v,
        Err(e) => {
            return Check {
                destination: display,
                status: "unverified".into(),
                local_evidence: None,
                local_error: None,
                web: Web::skipped(e),
            };
        }
    };
    let w = web::check(client, &u, source_item);
    let local = urls::prove_seen(&u, raw, home, policy, w.git_oid.as_deref());
    let (local_evidence, mut local_error) = match local {
        Ok(v) => (v, None),
        Err(e) => (None, Some(e)),
    };
    if source_item
        && let Some((_, _, k, r, path)) = u.github()
        && urls::source_repo(&u).is_none()
        && !(k.is_empty() && r.is_empty() && path.is_empty())
        && (!matches!(k, "blob" | "tree" | "commit")
            || !(7..=40).contains(&r.len())
            || !r.bytes().all(|c| c.is_ascii_hexdigit()))
    {
        local_error = Some("GitHub reference in Sources is not a pinned source/commit".into())
    }
    Check {
        destination: display,
        status: if local_error.is_some() {
            "fail".into()
        } else {
            w.status.clone()
        },
        local_evidence,
        local_error,
        web: w,
    }
}
fn persist(path: &Path, data: &[u8]) -> io::Result<()> {
    if path.extension() != Some("json".as_ref()) {
        return Err(io::Error::other("--output must name a JSON receipt"));
    }
    if fs::symlink_metadata(path).is_ok_and(|m| !m.file_type().is_file()) {
        return Err(io::Error::other("receipt path is not a regular file"));
    }
    let dir = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(dir)?;
    let tmp = dir.join(format!(".book-links-{}.tmp", std::process::id()));
    let mut f = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(&tmp)?;
    let result = (|| {
        f.write_all(data)?;
        f.write_all(b"\n")?;
        f.sync_all()?;
        drop(f);
        fs::rename(&tmp, path)
    })();
    if result.is_err() {
        let _ = fs::remove_file(tmp);
    }
    result
}
fn validate(a: Args) -> Result<bool, String> {
    let base = a
        .root
        .join("chapters")
        .canonicalize()
        .map_err(|e| format!("chapters directory: {e}"))?;
    let dir = base
        .join(&a.source)
        .canonicalize()
        .map_err(|e| format!("source directory: {e}"))?;
    if !dir.starts_with(&base) || dir == base {
        return Err("source directory escapes chapters".into());
    }
    let mut files = vec![];
    pages(&dir, &mut files).map_err(|e| e.to_string())?;
    let mut hashes = BTreeMap::new();
    let mut locations = vec![];
    let mut issues = vec![];
    let mut destinations = BTreeMap::new();
    let mut index = false;
    for file in files {
        let path = file
            .strip_prefix(&dir)
            .unwrap()
            .to_str()
            .ok_or("invalid page filename")?;
        index |= path == "index.md";
        let bytes = fs::read(&file).map_err(|e| e.to_string())?;
        hashes.insert(
            path.trim_end_matches(".md").to_owned(),
            format!("{:x}", Sha256::digest(&bytes)),
        );
        let md = std::str::from_utf8(&bytes).map_err(|_| "Markdown is not UTF-8")?;
        let (o, i) = scan::scan(path, md);
        issues.extend(i);
        let lines: Vec<_> = md.lines().collect();
        for mut loc in o {
            let id = locations.len() + 1;
            let url = loc.destination.clone();
            *destinations.entry(url.clone()).or_insert(false) |= loc.in_sources;
            let display = urls::safe_display(&url);
            let sensitive = display != url;
            loc.destination = display;
            if sensitive {
                loc.markup = "[redacted]".into();
            }
            locations.push(serde_json::json!({"occurrence":id,"source_line":if sensitive{"[redacted]"}else{lines[loc.line-1]},"page":loc.page,"line":loc.line,"end_line":loc.end_line,"section":loc.section,"in_sources":loc.in_sources,"kind":loc.kind,"markup":loc.markup,"destination":loc.destination}));
        }
    }
    if !index {
        issues.push(Issue {
            page: "index.md".into(),
            line: 1,
            message: "chapter has no index.md".into(),
        });
    }
    if destinations.is_empty() {
        issues.push(Issue {
            page: "(chapter)".into(),
            line: 1,
            message: "no public HTTPS links in any chapter page".into(),
        });
    }
    let d: Vec<_> = destinations.into_iter().collect();
    let next = AtomicUsize::new(0);
    let checks = Mutex::new(Vec::new());
    let client = web::Client::default();
    let home = PathBuf::from(env::var_os("HOME").ok_or("HOME missing")?);
    thread::scope(|s| {
        for _ in 0..3.min(d.len()) {
            s.spawn(|| {
                loop {
                    let n = next.fetch_add(1, Ordering::Relaxed);
                    let Some((u, source)) = d.get(n) else { break };
                    let result = check(u, *source, &client, &home, &a.policy);
                    checks.lock().unwrap().push(result);
                }
            });
        }
    });
    let mut checks = checks.into_inner().unwrap();
    objects::finish(&mut checks, &home, &a.root, &a.policy);
    checks.sort_by(|a, b| a.destination.cmp(&b.destination));
    let bad: BTreeSet<_> = checks
        .iter()
        .filter(|c| c.status != "pass")
        .map(|c| c.destination.as_str())
        .collect();
    let pass = issues.is_empty() && bad.is_empty();
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_secs();
    let result = serde_json::json!({"schema":1,"chapter":a.chapter,"source_dir":a.source,"status":if pass{"pass"}else{"fail"},"checked_at_unix":ts,"source_hashes":hashes,"unique_urls":d.len(),"occurrences":locations.len(),"issues":issues,"failed_or_unverified_urls":bad,"url_checks":checks,"links":locations,"slean_pin":a.policy.slean_pin,"lean_pin":a.policy.lean_pin,"reviewer_policy":a.policy});
    persist(
        &a.output,
        &serde_json::to_vec_pretty(&result).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    println!(
        "{}: {} pages, {} occurrences, {} unique URLs, {} nonpassing URLs, {} structural issues; {}",
        if pass { "pass" } else { "fail" },
        hashes.len(),
        locations.len(),
        d.len(),
        bad.len(),
        issues.len(),
        a.output.display()
    );
    Ok(pass)
}
fn main() {
    match args().and_then(validate) {
        Ok(true) => (),
        Ok(false) => std::process::exit(1),
        Err(e) => {
            eprintln!("book-links: {e}");
            std::process::exit(2)
        }
    }
}
