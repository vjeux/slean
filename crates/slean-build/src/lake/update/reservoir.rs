//! `Lake.Reservoir.fetchPkg?` (Lake/Reservoir.lean, with `ReservoirResp` from
//! Lake/Util/Reservoir.lean and `getUrl` from Lake/Util/Url.lean; Copyright Microsoft
//! Corporation, Apache 2.0, author Mac Malone): a package's metadata on Reservoir, which
//! `Dependency.materialize` reads for a requirement with a scope and no source (spec 031 FR53).

use super::git::{Failed, Log};

/// `RegistrySrc.git`: a Git source's URL, its GitHub URL (`repoUrl` when `host` is `github`), its
/// default branch and its subdirectory.
#[derive(Clone, Debug, PartialEq)]
pub struct GitSrc {
    pub url: String,
    pub github_url: Option<String>,
    pub default_branch: Option<String>,
    pub sub_dir: Option<String>,
}

/// `RegistryPkg`: the package's name and full name, and its first Git source (`gitSrc?`).
#[derive(Clone, Debug, PartialEq)]
pub struct RegistryPkg {
    pub name: String,
    pub full_name: String,
    pub git_src: Option<GitSrc>,
}

/// `getUrl url Reservoir.lakeHeaders` (`captureProc`, `quiet`): `curl -s -L --retry 3` with
/// Reservoir's headers, its standard output trimmed; a failure logged as Lake logs it (the
/// command at trace level, its output at info level, then the exit code as an error).
fn get_url(url: &str, log: &dyn Log) -> Result<String, Failed> {
    let curl = std::env::var("CURL").unwrap_or_else(|_| "curl".into());
    let mut args: Vec<String> = ["-s", "-L", "--retry", "3"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    for h in crate::lake::build_cache::RESERVOIR_HEADERS {
        args.push("-H".into());
        args.push(h.into());
    }
    args.push(url.into());
    let out = match std::process::Command::new(&curl).args(&args).output() {
        Ok(out) => out,
        Err(e) => {
            log.log(3, &format!("failed to execute '{curl}': {e}"));
            return Err(Failed);
        }
    };
    if out.status.success() {
        let text = String::from_utf8_lossy(&out.stdout);
        return Ok(text
            .trim_matches(|c: char| c.is_ascii_whitespace())
            .to_string());
    }
    log.trace(&format!(".> {curl} {}", args.join(" ")));
    for (what, bytes) in [("stdout", &out.stdout), ("stderr", &out.stderr)] {
        let text = String::from_utf8_lossy(bytes);
        if !text.is_empty() {
            let t = text.trim_matches(|c: char| c.is_ascii_whitespace());
            log.info(&format!("{what}:\n{t}"));
        }
    }
    log.log(
        3,
        &format!(
            "external command '{curl}' exited with code {}",
            out.status.code().unwrap_or(1)
        ),
    );
    Err(Failed)
}

/// A JSON object as Lake's `JsonObject` reads it: `JsonObject.fromJson?` (`object expected`).
type Obj = serde_json::Map<String, serde_json::Value>;

fn object(v: &serde_json::Value) -> Result<&Obj, String> {
    v.as_object().ok_or_else(|| "object expected".to_string())
}

/// `FromJson String` (`Json.getStr?`).
fn string(v: &serde_json::Value) -> Result<String, String> {
    v.as_str()
        .map(str::to_string)
        .ok_or_else(|| "String expected".to_string())
}

/// `JsonObject.get obj prop`: the property, decoded, its errors prefixed by its name.
fn get<T>(
    o: &Obj,
    prop: &str,
    dec: impl Fn(&serde_json::Value) -> Result<T, String>,
) -> Result<T, String> {
    match o.get(prop) {
        None => Err(format!("property not found: {prop}")),
        Some(v) => dec(v).map_err(|e| format!("{prop}: {e}")),
    }
}

/// `JsonObject.get? obj prop` at an `Option` type: absent or `null`, `None`.
fn get_opt<T>(
    o: &Obj,
    prop: &str,
    dec: impl Fn(&serde_json::Value) -> Result<T, String>,
) -> Result<Option<T>, String> {
    match o.get(prop) {
        None | Some(serde_json::Value::Null) => Ok(None),
        Some(v) => dec(v).map(Some).map_err(|e| format!("{prop}: {e}")),
    }
}

/// `RegistrySrc.fromJson?`: a source with a `gitUrl` (its GitHub URL, `repoUrl`, only for the
/// `github` host), `None` for another kind of source; Lake's error otherwise.
fn git_src(v: &serde_json::Value) -> Result<Option<GitSrc>, String> {
    (|| {
        let o = object(v)?;
        let Some(url) = get_opt(o, "gitUrl", string)? else {
            return Ok(None);
        };
        let github_url = match get_opt(o, "host", string)? {
            Some(h) if h == "github" => get_opt(o, "repoUrl", string)?,
            _ => None,
        };
        Ok(Some(GitSrc {
            url,
            github_url,
            default_branch: get_opt(o, "defaultBranch", string)?,
            sub_dir: get_opt(o, "subDir", string)?,
        }))
    })()
    .map_err(|e: String| format!("invalid registry source: {e}"))
}

/// `RegistryPkg.fromJson?`: its name, full name and first Git source (`gitSrc?`).
fn registry_pkg(v: &serde_json::Value) -> Result<RegistryPkg, String> {
    (|| {
        let o = object(v)?;
        let name = get(o, "name", string)?;
        let full_name = get(o, "fullName", string)?;
        // `(← obj.getD "sources" #[]).mapM fromJson?`: an `Array Json` (absent, the default; `null`
        // is not an array), then each source decoded.
        let sources: Vec<serde_json::Value> = match o.get("sources") {
            None => Vec::new(),
            Some(s) => match s.as_array() {
                Some(a) => a.clone(),
                None => {
                    return Err(format!(
                        "sources: expected JSON array, got '{}'",
                        crate::lake::lean_json::compress(s)
                    ));
                }
            },
        };
        let sources: Vec<Option<GitSrc>> = sources.iter().map(git_src).collect::<Result<_, _>>()?;
        Ok(RegistryPkg {
            name,
            full_name,
            git_src: sources.into_iter().flatten().next(),
        })
    })()
    .map_err(|e: String| format!("invalid registry package: {e}"))
}

/// `ReservoirResp RegistryPkg`'s decoding (`ReservoirResp.fromJson?`): `Ok(Ok(pkg))` for its data
/// (`data`, else the object itself), `Ok(Err((status, message)))` for an `error` object; Lake's
/// error for JSON that is neither.
fn decode(json: &serde_json::Value) -> Result<Result<RegistryPkg, (u64, String)>, String> {
    resp(json, registry_pkg)
}

/// `ReservoirResp.fromJson?` at the type `data` decodes: `Ok(Ok(a))` for its data (`data`, else
/// the JSON itself), `Ok(Err((status, message)))` for an `error` object.
fn resp<T>(
    json: &serde_json::Value,
    data: impl Fn(&serde_json::Value) -> Result<T, String>,
) -> Result<Result<T, (u64, String)>, String> {
    if let Some(o) = json.as_object() {
        let err = get_opt(o, "error", |v| object(v).cloned())?;
        if let Some(e) = err {
            let status = get(&e, "status", |v| {
                v.as_u64()
                    .ok_or_else(|| "Natural number expected".to_string())
            })?;
            let message = get(&e, "message", string)?;
            return Ok(Err((status, message)));
        }
        if let Some(d) = o.get("data").filter(|d| !d.is_null()) {
            return data(d).map(Ok);
        }
    }
    data(json).map(Ok)
}

/// `RegistryVer`: a version Reservoir lists, and its Git revision.
#[derive(Clone, Debug, PartialEq)]
pub struct RegistryVer {
    pub version: super::StdVer,
    pub revision: String,
}

/// `Array RegistryVer`'s decoding (`Array.fromJson?`, `RegistryVer.fromJson?`: `FromJson StdVer`
/// parses the version with `StdVer.parse`).
fn registry_vers(v: &serde_json::Value) -> Result<Vec<RegistryVer>, String> {
    let Some(a) = v.as_array() else {
        return Err(format!(
            "expected JSON array, got '{}'",
            crate::lake::lean_json::compress(v)
        ));
    };
    a.iter()
        .map(|v| {
            (|| {
                let o = object(v)?;
                let version = get(o, "version", |v| {
                    let s = string(v)?;
                    crate::lake::toml::decode::parse_std_ver(&s)?;
                    super::StdVer::parse(&s).ok_or_else(|| format!("invalid version: {s}"))
                })?;
                let revision = get(o, "revision", string)?;
                Ok(RegistryVer { version, revision })
            })()
            .map_err(|e: String| format!("invalid registry version: {e}"))
        })
        .collect()
}

/// `Reservoir.fetchPkg? lakeEnv owner pkg`: the package's metadata from Reservoir's API
/// (`Lake.Env.reservoirApiUrl`), `None` when Reservoir does not know it (status 404); `Err` after
/// Lake's errors for a failed lookup.
pub fn fetch_pkg(owner: &str, pkg: &str, log: &dyn Log) -> Result<Option<RegistryPkg>, Failed> {
    use crate::lake::build_cache::{reservoir_api_url, uri_encode};
    let url = format!(
        "{}/packages/{}/{}",
        reservoir_api_url(),
        uri_encode(owner),
        uri_encode(pkg)
    );
    let Ok(out) = get_url(&url, log) else {
        log.log(3, &format!("{owner}/{pkg}: Reservoir lookup failed"));
        return Err(Failed);
    };
    let invalid = |what: &str, e: &str| {
        log.log(
            3,
            &format!("{owner}/{pkg}: Reservoir lookup failed; server returned {what}: {e}"),
        );
        log.trace(&format!("{owner}/{pkg}: Reservoir responded with:\n{out}"));
        Failed
    };
    let json = match crate::lake::lean_json_parse::parse(&out) {
        Ok(j) => j,
        Err(e) => return Err(invalid("invalid JSON", &e)),
    };
    match decode(&json) {
        Ok(Ok(p)) => Ok(Some(p)),
        Ok(Err((404, _))) => Ok(None),
        Ok(Err((_, msg))) => {
            log.log(3, &format!("{owner}/{pkg}: Reservoir lookup failed: {msg}"));
            Err(Failed)
        }
        Err(e) => Err(invalid("unsupported JSON", &e)),
    }
}

/// `Reservoir.fetchPkgVersions lakeEnv owner pkg`: the versions Reservoir lists for the package, in
/// its order; `Err` after Lake's errors for a failed lookup (any `error` status included).
pub fn fetch_pkg_versions(
    owner: &str,
    pkg: &str,
    log: &dyn Log,
) -> Result<Vec<RegistryVer>, Failed> {
    use crate::lake::build_cache::{reservoir_api_url, uri_encode};
    let url = format!(
        "{}/packages/{}/{}/versions",
        reservoir_api_url(),
        uri_encode(owner),
        uri_encode(pkg)
    );
    let Ok(out) = get_url(&url, log) else {
        log.log(3, &format!("{owner}/{pkg}: Reservoir lookup failed"));
        return Err(Failed);
    };
    let invalid = |what: &str, e: &str| {
        log.log(
            3,
            &format!("{owner}/{pkg}: Reservoir lookup failed; server returned {what}: {e}"),
        );
        log.trace(&format!("{owner}/{pkg}: Reservoir responded with:\n{out}"));
        Failed
    };
    let json = match crate::lake::lean_json_parse::parse(&out) {
        Ok(j) => j,
        Err(e) => return Err(invalid("invalid JSON", &e)),
    };
    match resp(&json, registry_vers) {
        Ok(Ok(vers)) => Ok(vers),
        Ok(Err((status, msg))) => {
            log.log(
                3,
                &format!("{owner}/{pkg}: Reservoir lookup failed (code: {status}): {msg}"),
            );
            Err(Failed)
        }
        Err(e) => Err(invalid("unsupported JSON", &e)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR53: Reservoir's answers decode as `ReservoirResp RegistryPkg` does: its `data`
    /// (or the object itself), the first source with a `gitUrl` (its GitHub URL only for a
    /// `github` host), and an `error` object's status.
    #[test]
    fn reservoir_answers_decode_as_lakes() {
        let pkg = serde_json::json!({"data": {
            "name": "batteries",
            "fullName": "leanprover-community/batteries",
            "sources": [
                {"type": "other"},
                {"gitUrl": "https://github.com/leanprover-community/batteries.git",
                 "host": "github", "repoUrl": "https://github.com/leanprover-community/batteries",
                 "defaultBranch": "main"},
                {"gitUrl": "https://example.com/second.git"}
            ]
        }});
        assert_eq!(
            decode(&pkg),
            Ok(Ok(RegistryPkg {
                name: "batteries".into(),
                full_name: "leanprover-community/batteries".into(),
                git_src: Some(GitSrc {
                    url: "https://github.com/leanprover-community/batteries.git".into(),
                    github_url: Some("https://github.com/leanprover-community/batteries".into()),
                    default_branch: Some("main".into()),
                    sub_dir: None,
                }),
            }))
        );
        let bare = serde_json::json!({"name": "p", "fullName": "o/p",
            "sources": [{"gitUrl": "u", "host": "gitlab", "repoUrl": "r", "subDir": "s"}]});
        let Ok(Ok(p)) = decode(&bare) else {
            panic!("a bare package")
        };
        assert_eq!(p.git_src.as_ref().map(|g| g.github_url.clone()), Some(None));
        assert_eq!(p.git_src.and_then(|g| g.sub_dir), Some("s".to_string()));
        let missing = serde_json::json!({"error": {"status": 404, "message": "not found"}});
        assert_eq!(decode(&missing), Ok(Err((404, "not found".into()))));
        assert_eq!(
            decode(&serde_json::json!({"data": {"name": 1}})),
            Err("invalid registry package: name: String expected".into())
        );
        assert_eq!(
            decode(&serde_json::json!({"name": "p", "fullName": "o/p", "sources": null})),
            Err("invalid registry package: sources: expected JSON array, got 'null'".into())
        );
        assert_eq!(
            decode(&serde_json::json!({"name": "p", "fullName": "o/p", "sources": [1]})),
            Err("invalid registry package: invalid registry source: object expected".into())
        );
        assert_eq!(
            decode(&serde_json::json!({"error": {"status": "x"}})),
            Err("status: Natural number expected".into())
        );
    }
}
