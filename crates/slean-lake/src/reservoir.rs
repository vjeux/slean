//! Port of Lake's `Lake.Reservoir` (`src/lake/Lake/Reservoir.lean`, Copyright Mac Malone; Apache
//! 2.0): package and version metadata fetched from a Lake registry (Reservoir). The JSON decoders
//! of `RegistrySrc`, `RegistryPkg` and `RegistryVer` stay compiled (evidenced unreferenced in
//! ports.txt); the instances over them, the URLs and the fetches are here.

use crate::util::elog::{ERROR, Failed, Log, TRACE, error_with_log, trim_ascii};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};

lean_obj::import! {
    pap fn registry_src_to_json_pap() -> Closure = "l_Lake_RegistrySrc_toJson" / 1;
    pap fn registry_src_from_json_q_pap() -> Closure = "l_Lake_RegistrySrc_fromJson_x3f" / 1;
    pap fn registry_pkg_from_json_q_pap() -> Closure = "l_Lake_RegistryPkg_fromJson_x3f" / 1;
    pap fn registry_ver_from_json_q_pap() -> Closure = "l_Lake_RegistryVer_fromJson_x3f" / 1;
}

/// `instance : ToJson RegistrySrc := ⟨RegistrySrc.toJson⟩`.
pub fn registry_src_inst_to_json() -> Obj {
    registry_src_to_json_pap().into_obj()
}

/// `instance : FromJson RegistrySrc := ⟨RegistrySrc.fromJson?⟩`.
pub fn registry_src_inst_from_json() -> Obj {
    registry_src_from_json_q_pap().into_obj()
}

/// `instance : FromJson RegistryPkg := ⟨RegistryPkg.fromJson?⟩`.
pub fn registry_pkg_inst_from_json() -> Obj {
    registry_pkg_from_json_q_pap().into_obj()
}

/// `instance : FromJson RegistryVer := ⟨RegistryVer.fromJson?⟩`.
pub fn inst_from_json_registry_ver() -> Obj {
    registry_ver_from_json_q_pap().into_obj()
}

/// `RegistryPkg.gitSrc? pkg`: the package's first Git source (`pkg.sources.find? (·.isGit)`).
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
pub fn pkg_api_url(lake_env: Obj, owner: &LString, pkg: &LString) -> LString {
    LString::new(&pkg_url(&lake_env, owner, pkg))
}

/// `Reservoir.pkgVersionsApiUrl lakeEnv owner pkg`: the endpoint of the package's versions.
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
    let json = lean_calls::lean::data::json::parser::parse(LString::new(out)).into_obj();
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
        lean_calls::lean::data::json::from_to_json::basic::array_from_json_q::<Obj>(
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
