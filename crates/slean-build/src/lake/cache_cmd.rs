//! spec 031 FR31: `lake cache stage`, `lake cache unstage` and `lake cache add` natively
//! (Lake/CLI/Main.lean `cache.stage`, `cache.unstage`, `cache.add`; Lake/Config/Cache.lean
//! `CacheMap.load`, `CacheMap.collectOutputDescrs`, `Cache.writeMap`). What Lake would warn
//! about or report (a mapping file it would not read cleanly, an output it does not support, a
//! cache service, a remote scope) is `Err`: Lake runs the command then.

use serde_json::Value;
use std::path::{Path, PathBuf};

/// `CacheMap.schemaVersion`: the oldest mapping file format read without a warning.
const MAP_SCHEMA_VERSION: &str = "2026-03-17";

/// `CacheOutput`'s schema version, as `CacheOutput.toJson` writes it.
const OUTPUT_SCHEMA_VERSION: &str = "2026-02-25";

/// One input-to-output mapping: the input hash (16 hexadecimal digits) and the output's JSON.
#[derive(Clone, Debug, PartialEq)]
pub struct Entry {
    pub input: String,
    pub out: Value,
}

/// Whether `s` is a hash as `Hash.fromJson?` reads one: 16 hexadecimal digits.
fn is_hash(s: &str) -> bool {
    s.len() == 16 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

/// `CacheMap.load`: the mapping file's entries, a later one replacing an earlier one for the same
/// input hash. `Err` for anything Lake would warn about or fail on: no schema version, an older
/// or unreadable one, a line that is not `[<hash>, <output>]`.
/// Lean's `IO.Error.toString` of an I/O error on `file` (`fopenErrorToString`): the kinds a file
/// open gives; `None` for another, which Lake reports its own way.
pub fn lean_io_error(e: &std::io::Error, file: &str) -> Option<String> {
    let code = e.raw_os_error()?;
    let gist = match e.kind() {
        std::io::ErrorKind::NotFound => {
            "no such file or directory (error code: {code})".to_string()
        }
        std::io::ErrorKind::PermissionDenied => {
            "permission denied (error code: {code})".to_string()
        }
        _ if code == 21 => "inappropriate type (error code: {code}, is a directory)".to_string(),
        _ => return None,
    };
    Some(format!(
        "{}\n  file: {file}",
        gist.replace("{code}", &code.to_string())
    ))
}

/// Why a mappings file did not load: Lake's error (`CacheMap.load`'s), or a file Lake would read
/// differently (warning about it: its messages are Lean's JSON parser's).
pub enum MapError {
    Lake(String),
    Other(String),
}

impl std::fmt::Display for MapError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            MapError::Lake(m) | MapError::Other(m) => f.write_str(m),
        }
    }
}

/// [`load_map`] with Lake's errors told apart: a file that does not open ("failed to open
/// file") and one with no first line ("expected schema version on line 1").
pub fn load_map_lake(file: &Path) -> Result<Vec<Entry>, MapError> {
    match std::fs::read_to_string(file) {
        Err(e) => {
            let name = file.display().to_string();
            Err(match lean_io_error(&e, &name) {
                Some(io) => MapError::Lake(format!("{name}: failed to open file: {io}")),
                None => MapError::Other(format!("{name}: {e}")),
            })
        }
        Ok(text) if text.is_empty() => Err(MapError::Lake(format!(
            "{}: expected schema version on line 1",
            file.display()
        ))),
        Ok(_) => load_map(file).map_err(MapError::Other),
    }
}

pub fn load_map(file: &Path) -> Result<Vec<Entry>, String> {
    let text = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut lines = text.split_inclusive('\n');
    let header = lines
        .next()
        .unwrap_or("")
        .trim_matches(|c: char| c.is_ascii_whitespace());
    match serde_json::from_str::<Value>(header) {
        Ok(Value::String(v))
            if v.len() == 10 && v.as_str() >= MAP_SCHEMA_VERSION && v.as_bytes()[4] == b'-' => {}
        _ => return Err(format!("{}: schema version", file.display())),
    }
    let mut entries: Vec<Entry> = Vec::new();
    for line in lines {
        let v: Value = serde_json::from_str(line.trim_end_matches('\n'))
            .map_err(|e| format!("{}: {e}", file.display()))?;
        let Some([Value::String(input), out]) = v.as_array().map(|a| a.as_slice()) else {
            return Err(format!("{}: not a mapping line", file.display()));
        };
        if !is_hash(input) {
            return Err(format!("{}: not a hash", file.display()));
        }
        let e = Entry {
            input: input.clone(),
            out: out.clone(),
        };
        match entries.iter_mut().find(|x| x.input == e.input) {
            Some(x) => *x = e,
            None => entries.push(e),
        }
    }
    Ok(entries)
}

/// `CacheMap.collectOutputDescrs`: each artifact an output names, as its path in a cache's
/// `artifacts` directory (`ArtifactDescr.relPath`): a number is a hash (`<hash>.art`), a string a
/// file name (`<hash>` or `<hash>.<ext>`), arrays and objects (by key, in Lean's order) hold more;
/// `null` and booleans name none. `Err` for an output Lake does not support.
pub fn output_descrs(entries: &[Entry]) -> Result<Vec<String>, String> {
    fn go(v: &Value, out: &mut Vec<String>) -> Result<(), String> {
        match v {
            Value::Null | Value::Bool(_) => Ok(()),
            Value::Number(n) => {
                let h = n
                    .as_u64()
                    .ok_or("unsupported output: a number that is no hash")?;
                out.push(format!("{h:016x}.art"));
                Ok(())
            }
            Value::String(s) => {
                let hash = s.split_once('.').map_or(s.as_str(), |(h, _)| h);
                if !is_hash(hash) || hash.bytes().any(|b| b.is_ascii_uppercase()) {
                    return Err(format!("unsupported output: {s}"));
                }
                out.push(s.clone());
                Ok(())
            }
            Value::Array(a) => a.iter().try_for_each(|x| go(x, out)),
            Value::Object(o) => {
                let mut keys: Vec<&String> = o.keys().collect();
                keys.sort();
                keys.into_iter().try_for_each(|k| go(&o[k], out))
            }
        }
    }
    let mut out = Vec::new();
    for e in entries {
        go(&e.out, &mut out)?;
    }
    Ok(out)
}

/// How a copy between a cache and a staging directory went: Lake's error for a missing source.
pub enum Copied {
    Ok,
    Missing,
    Failed(String),
}

/// Lake's `copyFile src dst`: the bytes read, then written.
pub fn copy_file(src: &Path, dst: &Path) -> Copied {
    match std::fs::read(src) {
        Ok(bytes) => match std::fs::write(dst, bytes) {
            Ok(()) => Copied::Ok,
            Err(e) => Copied::Failed(e.to_string()),
        },
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Copied::Missing,
        Err(e) => Copied::Failed(e.to_string()),
    }
}

/// `Cache.writeMap cache scope map` without a service or a remote scope: each entry's output
/// written to `outputs/<scope>/<input>.json` as `CacheOutput.toJson` gives it, pretty-printed;
/// without `overwrite`, a file that exists is left as it is (`writeFileIfNew`).
pub fn write_map(
    cache_dir: &Path,
    scope: &str,
    entries: &[Entry],
    overwrite: bool,
) -> std::io::Result<()> {
    write_map_as(cache_dir, scope, entries, None, None, overwrite)
}

/// `Cache.writeMap cache scope map service? remoteScope?`: as [`write_map`], each output
/// recording the service's name (`service`, else null) and the remote scope (`repo` for a
/// repository's, else `scope`).
pub fn write_map_as(
    cache_dir: &Path,
    scope: &str,
    entries: &[Entry],
    service: Option<&str>,
    remote: Option<&super::cache_service::Scope>,
    overwrite: bool,
) -> std::io::Result<()> {
    for e in entries {
        let file: PathBuf = cache_dir
            .join("outputs")
            .join(scope)
            .join(format!("{}.json", e.input));
        if let Some(d) = file.parent() {
            std::fs::create_dir_all(d)?;
        }
        let mut obj = serde_json::Map::new();
        obj.insert(
            "schemaVersion".into(),
            Value::String(OUTPUT_SCHEMA_VERSION.into()),
        );
        obj.insert(
            "service".into(),
            service.map_or(Value::Null, |s| Value::String(s.into())),
        );
        if let Some(r) = remote {
            let key = if r.is_repo() { "repo" } else { "scope" };
            obj.insert(key.into(), Value::String(r.as_str().into()));
        }
        obj.insert("data".into(), e.out.clone());
        let contents = super::lean_json::pretty(&Value::Object(obj));
        if overwrite || !file.exists() {
            std::fs::write(&file, contents)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR31: a mapping file reads as Lake's `CacheMap.load` reads it (its schema version
    /// first, a later mapping replacing an earlier one), its outputs name their artifacts as
    /// `collectOutputDescrs` does, and anything Lake would warn about is not read here.
    #[test]
    fn mapping_files_read_as_lakes() {
        let d = std::env::temp_dir().join(format!("slean-cache-map-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let f = d.join("outputs.jsonl");
        std::fs::write(
            &f,
            "\"2026-03-17\"\n[\"758ee28f2478e97c\",\"01ddf23ea923d9e0.ltar\"]\n[\"0000000000000001\",{\"b\":12,\"a\":[null,true,\"00000000000000ff\"]}]\n[\"758ee28f2478e97c\",\"01ddf23ea923d9e1.ltar\"]\n",
        )
        .unwrap();
        let m = load_map(&f).unwrap();
        assert_eq!(m.len(), 2);
        assert_eq!(m[0].out, Value::String("01ddf23ea923d9e1.ltar".into()));
        assert_eq!(
            output_descrs(&m).unwrap(),
            [
                "01ddf23ea923d9e1.ltar",
                "00000000000000ff",
                "000000000000000c.art"
            ]
        );
        std::fs::write(&f, "\"2025-01-01\"\n").unwrap();
        assert!(load_map(&f).is_err(), "an older schema version: Lake warns");
        std::fs::write(&f, "\"2026-03-17\"\n[\"xyz\",1]\n").unwrap();
        assert!(load_map(&f).is_err(), "not a hash: Lake warns");
        let _ = std::fs::remove_dir_all(&d);
    }
}
