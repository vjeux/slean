//! Port of Lake's `Lake.Reservoir` (`src/lake/Lake/Reservoir.lean`, Copyright Mac Malone; Apache
//! 2.0): package and version metadata fetched from a Lake registry (Reservoir): the JSON decoders
//! of `RegistrySrc`, `RegistryPkg` and `RegistryVer`, the instances over them, the URLs and the
//! fetches.

use crate::util::elog::{ERROR, Failed, Log, TRACE, error_with_log};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use slean_base::chars::trim_ascii;

lean_obj::import! {
    pap fn registry_src_to_json_pap() -> Closure = "l_Lake_RegistrySrc_toJson" / 1;
    pap fn registry_src_from_json_q_pap() -> Closure = "l_Lake_RegistrySrc_fromJson_x3f" / 1;
    pap fn registry_pkg_from_json_q_pap() -> Closure = "l_Lake_RegistryPkg_fromJson_x3f" / 1;
    pap fn registry_ver_from_json_q_pap() -> Closure = "l_Lake_RegistryVer_fromJson_x3f" / 1;
}

/// `instance : ToJson RegistrySrc := ⟨RegistrySrc.toJson⟩`.
#[lean_obj::lean_export("Lake.RegistrySrc.instToJson", module = "Lake.Reservoir")]
pub fn registry_src_inst_to_json() -> Obj {
    registry_src_to_json_pap().into_obj()
}

/// `instance : FromJson RegistrySrc := ⟨RegistrySrc.fromJson?⟩`.
#[lean_obj::lean_export("Lake.RegistrySrc.instFromJson", module = "Lake.Reservoir")]
pub fn registry_src_inst_from_json() -> Obj {
    registry_src_from_json_q_pap().into_obj()
}

/// `instance : FromJson RegistryPkg := ⟨RegistryPkg.fromJson?⟩`.
#[lean_obj::lean_export("Lake.RegistryPkg.instFromJson", module = "Lake.Reservoir")]
pub fn registry_pkg_inst_from_json() -> Obj {
    registry_pkg_from_json_q_pap().into_obj()
}

/// `instance : FromJson RegistryVer := ⟨RegistryVer.fromJson?⟩`.
#[lean_obj::lean_export("Lake.instFromJsonRegistryVer", module = "Lake.Reservoir")]
pub fn inst_from_json_registry_ver() -> Obj {
    registry_ver_from_json_q_pap().into_obj()
}

/// `RegistryPkg.gitSrc? pkg`: the package's first Git source (`pkg.sources.find? (·.isGit)`).
#[lean_obj::lean_export("Lake.RegistryPkg.gitSrc?", boxed)]
pub fn registry_pkg_git_src_q(pkg: &Obj) -> Obj {
    let sources = LArray::<Obj>::cast_ref(pkg.ctor().expect("a RegistryPkg").field(2));
    match sources
        .iter()
        .find(|s| s.ctor().is_some_and(|c| c.tag() == 0))
    {
        Some(s) => Obj::new_ctor(1, [s.clone()], 0).finish(),
        None => Obj::boxed(0),
    }
}

/// `lakeEnv.reservoirApiUrl` (`Lake.Env`'s field 3).
fn reservoir_api_url(lake_env: &Obj) -> String {
    LString::cast_ref(lake_env.ctor().expect("a Lake.Env").field(3))
        .as_str()
        .to_string()
}

/// `{lakeEnv.reservoirApiUrl}/packages/{uriEncode owner}/{uriEncode pkg}`.
fn pkg_url(lake_env: &Obj, owner: &LString, pkg: &LString) -> String {
    let enc = |s: &LString| {
        crate::util::url::uri_encode(s, LString::new(""))
            .as_str()
            .to_string()
    };
    format!(
        "{}/packages/{}/{}",
        reservoir_api_url(lake_env),
        enc(owner),
        enc(pkg)
    )
}

/// `Reservoir.pkgApiUrl lakeEnv owner pkg`: the package's Reservoir API endpoint.
#[lean_obj::lean_export("Lake.Reservoir.pkgApiUrl", boxed)]
pub fn pkg_api_url(lake_env: Obj, owner: &LString, pkg: &LString) -> LString {
    LString::new(&pkg_url(&lake_env, owner, pkg))
}

/// `Reservoir.pkgVersionsApiUrl lakeEnv owner pkg`: the endpoint of the package's versions.
#[lean_obj::lean_export("Lake.Reservoir.pkgVersionsApiUrl", boxed)]
pub fn pkg_versions_api_url(lake_env: Obj, owner: &LString, pkg: &LString) -> LString {
    LString::new(&format!("{}/versions", pkg_url(&lake_env, owner, pkg)))
}

/// A Reservoir lookup's response body: `getUrl url Reservoir.lakeHeaders`, its failure logged as
/// `{owner}/{pkg}: Reservoir lookup failed` and rethrown.
fn lookup(log: &mut Log, url: LString, owner: &str, pkg: &str) -> Result<String, Failed> {
    let r = crate::util::url::get_url(url, &crate::util::reservoir::lake_headers(), log.take());
    let c = r.ctor().expect("an EResult");
    *log = Log::of(c.field(1).clone());
    if c.tag() == 0 {
        return Ok(LString::cast_ref(c.field(0)).as_str().to_string());
    }
    let pos = lean_obj::Nat::cast_ref(c.field(0))
        .to_u64()
        .unwrap_or(u64::MAX) as usize;
    log.push(ERROR, &format!("{owner}/{pkg}: Reservoir lookup failed"));
    Err(Failed(pos))
}

/// The decoded response (`.data` or `.error status msg`) of a lookup's body `out` by `decode`
/// (`ReservoirResp.fromJson?` at the response type); invalid or unsupported JSON logged with the
/// body (`errorWithLog`).
fn decode_resp(
    log: &mut Log,
    out: &str,
    owner: &str,
    pkg: &str,
    decode: fn(Obj) -> Obj,
) -> Result<Obj, Failed> {
    let fail = |log: &mut Log, what: &str, e: &str| {
        error_with_log(log, |log| {
            log.push(
                ERROR,
                &format!("{owner}/{pkg}: Reservoir lookup failed; server returned {what}: {e}"),
            );
            log.push(
                TRACE,
                &format!(
                    "{owner}/{pkg}: Reservoir responded with:\n{}",
                    trim_ascii(out)
                ),
            );
        })
    };
    let json = slean_lean::data::data::json_parse::parse(LString::new(out)).into_obj();
    let jc = json.ctor().expect("an Except");
    if jc.tag() == 0 {
        return fail(log, "invalid JSON", LString::cast_ref(jc.field(0)).as_str());
    }
    let resp = decode(jc.field(0).clone());
    let rc = resp.ctor().expect("an Except");
    if rc.tag() == 0 {
        return fail(
            log,
            "unsupported JSON",
            LString::cast_ref(rc.field(0)).as_str(),
        );
    }
    Ok(rc.field(0).clone())
}

/// `Reservoir.fetchPkg? lakeEnv owner pkg : LogIO (Option RegistryPkg)`: the package's Reservoir
/// metadata, `none` when Reservoir does not know it (404).
#[lean_obj::lean_export("Lake.Reservoir.fetchPkg?", world, boxed)]
pub fn fetch_pkg_q(lake_env: Obj, owner: LString, pkg: &LString, log: Obj) -> Obj {
    let mut log = Log::of(log);
    let r = (|| {
        let url = pkg_api_url(lake_env, &owner, pkg);
        let out = lookup(&mut log, url, owner.as_str(), pkg.as_str())?;
        let resp = decode_resp(
            &mut log,
            &out,
            owner.as_str(),
            pkg.as_str(),
            reservoir_resp_from_json_q_pkg,
        )?;
        let c = resp.ctor().expect("a ReservoirResp");
        if c.tag() == 0 {
            return Ok(Obj::new_ctor(1, [c.field(0).clone()], 0).finish());
        }
        // `.error status msg`.
        if lean_obj::Nat::cast_ref(c.field(0)).to_u64() == Some(404) {
            return Ok(Obj::boxed(0));
        }
        let msg = LString::cast_ref(c.field(1)).as_str().to_string();
        Err(log.error(&format!(
            "{}/{}: Reservoir lookup failed: {msg}",
            owner.as_str(),
            pkg.as_str()
        )))
    })();
    log.finish(r)
}

/// `Reservoir.fetchPkgVersions lakeEnv owner pkg : LogIO (Array RegistryVer)`: the package's
/// versions on Reservoir.
#[lean_obj::lean_export("Lake.Reservoir.fetchPkgVersions", world, boxed)]
pub fn fetch_pkg_versions(lake_env: Obj, owner: LString, pkg: &LString, log: Obj) -> Obj {
    let mut log = Log::of(log);
    let r = (|| {
        let url = pkg_versions_api_url(lake_env, &owner, pkg);
        let out = lookup(&mut log, url, owner.as_str(), pkg.as_str())?;
        let resp = decode_resp(
            &mut log,
            &out,
            owner.as_str(),
            pkg.as_str(),
            reservoir_resp_from_json_q_vers,
        )?;
        let c = resp.ctor().expect("a ReservoirResp");
        if c.tag() == 0 {
            return Ok(c.field(0).clone());
        }
        let status = lean_obj::Nat::cast_ref(c.field(0)).clone();
        let msg = LString::cast_ref(c.field(1)).as_str().to_string();
        Err(log.error(&format!(
            "{}/{}: Reservoir lookup failed (code: {status}): {msg}",
            owner.as_str(),
            pkg.as_str()
        )))
    })();
    log.finish(r)
}

/// `ReservoirResp.fromJson? json` at `ReservoirResp RegistryPkg` (the decoder of `fetchPkg?`).
fn reservoir_resp_from_json_q_pkg(json: Obj) -> Obj {
    use lean_types::lean::data::json::basic::Json;
    crate::util::reservoir::reservoir_resp_from_json_q(
        lean_obj::Value::from_obj(registry_pkg_inst_from_json()),
        Json::from_obj(json),
    )
    .into_obj()
}

/// `ReservoirResp.fromJson? json` at `ReservoirResp (Array RegistryVer)` (the decoder of
/// `fetchPkgVersions`): the data an array of versions (`Array.fromJson?` over
/// `RegistryVer.fromJson?`).
fn reservoir_resp_from_json_q_vers(json: Obj) -> Obj {
    use lean_types::lean::data::json::basic::Json;
    let vers = Closure::from_fn_with(vec![], 1, |_, mut args| {
        slean_lean::data::data::json_from_to::array_from_json_q(
            lean_obj::Value::from_obj(inst_from_json_registry_ver()),
            Json::from_obj(args.remove(0)),
        )
        .into_obj()
    });
    crate::util::reservoir::reservoir_resp_from_json_q(
        lean_obj::Value::from_obj(vers.into_obj()),
        Json::from_obj(json),
    )
    .into_obj()
}

// ----- The JSON codecs of `RegistrySrc`, `RegistryPkg` and `RegistryVer` (their typed lookups
// inlined, as compiled Lean has them).

use crate::util::json_object as jo;
use lean_types::Option as LOption;
use lean_types::containers::OptionApi as _;
use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
use lean_types::lean::data::json::basic::Json;
use lean_types::lean_std::data::tree_map::raw::basic::Raw;

/// `try … catch e => throw s!"{what}: {e}"` around a decoder.
fn caught(what: &str, r: Result<Obj, String>) -> Except<LString, Obj> {
    match r {
        Ok(v) => Except::ok(v),
        Err(e) => Except::error(LString::new(&format!("{what}: {e}"))),
    }
}

fn str_obj(j: &Obj) -> Result<Obj, String> {
    jo::json_str(j).map(|s| s.into_obj())
}

fn opt(o: Option<Obj>) -> Obj {
    LOption::from_option(o).into_obj()
}

/// `RegistrySrc.toJson src`: the source's data (`Json.obj`).
#[lean_obj::lean_export("Lake.RegistrySrc.toJson")]
pub fn registry_src_to_json(src: Obj) -> Json {
    let data = src.ctor().expect("a RegistrySrc").field(0).clone();
    jo::to_json(Raw::from_obj(data))
}

/// `RegistrySrc.fromJson?` past the error context.
fn decode_src(val: &Json) -> Result<Obj, String> {
    let obj = jo::json_object(val)?;
    let Some(url) = jo::get_q_with(&obj, "gitUrl", str_obj)? else {
        return Ok(Obj::new_ctor(1, [obj], 0).finish());
    };
    let github_url = match jo::get_q_with(&obj, "host", jo::json_str)? {
        Some(host) if host.as_str() == "github" => jo::get_q_with(&obj, "repoUrl", str_obj)?,
        _ => None,
    };
    let default_branch = jo::get_q_with(&obj, "defaultBranch", str_obj)?;
    // `FromJson FilePath`: `FilePath.mk <$> Json.getStr?`.
    let sub_dir = jo::get_q_with(&obj, "subDir", str_obj)?;
    let fields = [obj, url, opt(github_url), opt(default_branch), opt(sub_dir)];
    Ok(Obj::new_ctor(0, fields, 0).finish())
}

/// `RegistrySrc.fromJson? val`: a Git source when `gitUrl` is set (with `repoUrl` as its GitHub
/// URL when `host` is `github`, its default branch and subdirectory), another source otherwise.
#[lean_obj::lean_export("Lake.RegistrySrc.fromJson?")]
pub fn registry_src_from_json_q(val: Json) -> Except<LString, Obj> {
    caught("invalid registry source", decode_src(&val))
}

/// `fromJson? j` at `Array Json` (`Array.fromJson?`, whose error renders `j`).
fn json_array(j: &Obj) -> Result<Obj, String> {
    match slean_lean::data::data::json_from_to::array_from_json_q(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            slean_lean::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON
                .get()
                .clone(),
        )),
        Json::from_obj(j.clone()),
    )
    .view()
    {
        ExceptView::Ok { a0 } => Ok(a0.clone().into_obj()),
        ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
        _ => unreachable!("an Except is `error` or `ok`"),
    }
}

/// `RegistryPkg.fromJson? val`: the package's `name`, `fullName` and `sources` (none when
/// missing), its data the whole object.
#[lean_obj::lean_export("Lake.RegistryPkg.fromJson?")]
pub fn registry_pkg_from_json_q(val: Json) -> Except<LString, Obj> {
    let decode = || {
        let obj = jo::json_object(&val)?;
        let name = jo::get_with(&obj, "name", str_obj)?;
        let full_name = jo::get_with(&obj, "fullName", str_obj)?;
        let jsons = jo::get_q_with(&obj, "sources", json_array)?
            .unwrap_or_else(|| LArray::<Obj>::new().into_obj());
        let mut sources = Vec::new();
        for s in LArray::<Obj>::cast_ref(&jsons).iter() {
            let src = decode_src(Json::cast_ref(s))
                .map_err(|e| format!("invalid registry source: {e}"))?;
            sources.push(src);
        }
        let data = jo::to_json(Raw::from_obj(obj)).into_obj();
        let fields = [name, full_name, LArray::from_vec(sources).into_obj(), data];
        Ok(Obj::new_ctor(0, fields, 0).finish())
    };
    caught("invalid registry package", decode())
}

/// `RegistryVer.fromJson? val`: the version's `version` (a `StdVer`, `StdVer.parse` of a string)
/// and `revision`.
#[lean_obj::lean_export("Lake.RegistryVer.fromJson?")]
pub fn registry_ver_from_json_q(val: Json) -> Except<LString, Obj> {
    let decode = || {
        let obj = jo::json_object(&val)?;
        let version = jo::get_with(&obj, "version", |j| {
            let s = jo::json_str(j)?;
            match crate::util::version::std_ver_parse(s).view() {
                ExceptView::Ok { a0 } => Ok(a0.clone().into_obj()),
                ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
                _ => unreachable!("an Except is `error` or `ok`"),
            }
        })?;
        let revision = jo::get_with(&obj, "revision", str_obj)?;
        Ok(Obj::new_ctor(0, [version, revision], 0).finish())
    };
    caught("invalid registry version", decode())
}
