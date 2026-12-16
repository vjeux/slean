//! Lake's manifest (spec 031 FR34), as `lake update` reads and writes it.
//!
//! Port of `Lake.Load.Manifest` (src/lake/Lake/Load/Manifest.lean; Copyright Mac Malone, Gabriel
//! Ebner; Apache 2.0): `Manifest.toJson`/`fromJson?` and `save` (`Json.pretty`, then a newline).

use crate::lake::hash::Name;
use serde_json::{Value, json};

/// `PackageEntrySrc`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EntrySrc {
    Path {
        dir: String,
        copy: bool,
    },
    Git {
        url: String,
        rev: String,
        input_rev: Option<String>,
        sub_dir: Option<String>,
    },
}

/// `PackageEntry`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub name: Name,
    pub scope: String,
    pub inherited: bool,
    pub config_file: String,
    pub manifest_file: Option<String>,
    pub src: EntrySrc,
}

/// `Lake.Manifest`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Manifest {
    pub name: Name,
    pub lake_dir: String,
    pub packages_dir: Option<String>,
    pub packages: Vec<Entry>,
    pub fixed_toolchain: bool,
}

fn name_json(n: &Name) -> Value {
    // `ToJson Name`: `Name.toString` (escaped).
    Value::String(n.to_string())
}

impl Entry {
    /// `PackageEntry.toJson`.
    pub fn to_json(&self) -> Value {
        let mut fields = serde_json::Map::new();
        let ty = match &self.src {
            EntrySrc::Path { .. } => "path",
            EntrySrc::Git { .. } => "git",
        };
        fields.insert("type".into(), json!(ty));
        fields.insert("name".into(), name_json(&self.name));
        fields.insert("scope".into(), json!(self.scope));
        fields.insert("configFile".into(), json!(self.config_file));
        fields.insert(
            "manifestFile".into(),
            self.manifest_file
                .clone()
                .map_or(Value::Null, Value::String),
        );
        fields.insert("inherited".into(), json!(self.inherited));
        match &self.src {
            EntrySrc::Path { dir, copy } => {
                fields.insert("dir".into(), json!(dir));
                fields.insert("copy".into(), json!(copy));
            }
            EntrySrc::Git {
                url,
                rev,
                input_rev,
                sub_dir,
            } => {
                fields.insert("url".into(), json!(url));
                fields.insert("rev".into(), json!(rev));
                fields.insert(
                    "inputRev".into(),
                    input_rev.clone().map_or(Value::Null, Value::String),
                );
                fields.insert(
                    "subDir".into(),
                    sub_dir.clone().map_or(Value::Null, Value::String),
                );
            }
        }
        Value::Object(fields)
    }
}

impl Manifest {
    /// `Manifest.save`'s text: `Json.pretty` of `Manifest.toJson`, then a newline.
    pub fn to_text(&self) -> String {
        let v = json!({
            "version": "1.3.0",
            "fixedToolchain": self.fixed_toolchain,
            "name": name_json(&self.name),
            "lakeDir": self.lake_dir,
            "packagesDir": self.packages_dir.clone().map_or(Value::Null, Value::String),
            "packages": self.packages.iter().map(Entry::to_json).collect::<Vec<_>>(),
        });
        crate::lake::lean_json::pretty(&v) + "\n"
    }
}

/// Why a manifest is left to Lake: one this port does not read exactly as Lake does (invalid JSON,
/// whose message is Lean's parser's, a version before 0.7 or after 1.x, a malformed entry).
#[derive(Debug)]
pub struct Unread(pub String);

/// `Manifest.load?` of `file`: `None` when it does not exist.
pub fn load(file: &std::path::Path) -> Result<Option<Manifest>, Unread> {
    let text = match std::fs::read_to_string(file) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(Unread(format!("{}: {e}", file.display()))),
    };
    parse(&text).map(Some)
}

/// `Manifest.tryLoadEntries file` (`decodeEntries`: a partial manifest's version and packages):
/// `None` when the file does not exist.
pub fn load_entries(file: &std::path::Path) -> Result<Option<Vec<Entry>>, Unread> {
    Ok(load(file)?.map(|m| m.packages))
}

/// `Manifest.parse` for the manifests this port reads (versions 0.7 to 1.x).
pub fn parse(text: &str) -> Result<Manifest, Unread> {
    let v: Value = serde_json::from_str(text).map_err(|e| Unread(format!("invalid JSON: {e}")))?;
    let obj = v
        .as_object()
        .ok_or_else(|| Unread("not an object".into()))?;
    let ver = obj
        .get("version")
        .or_else(|| obj.get("schemaVersion"))
        .ok_or_else(|| Unread("no version".into()))?;
    let (major, minor) = match ver {
        Value::Number(n) => (0, n.as_u64().ok_or_else(|| Unread("version".into()))?),
        Value::String(s) => {
            let core = s.split('-').next().unwrap_or("");
            let parts: Vec<&str> = core.split('.').collect();
            match parts.as_slice() {
                [a, b, _] => (
                    a.parse::<u64>().map_err(|_| Unread("version".into()))?,
                    b.parse::<u64>().map_err(|_| Unread("version".into()))?,
                ),
                _ => return Err(Unread(format!("version {s}"))),
            }
        }
        _ => return Err(Unread("version".into())),
    };
    if major > 1 || (major == 0 && minor < 7) {
        return Err(Unread(format!("version {major}.{minor}")));
    }
    let str_field =
        |o: &serde_json::Map<String, Value>, k: &str| -> Result<Option<String>, Unread> {
            match o.get(k) {
                None | Some(Value::Null) => Ok(None),
                Some(Value::String(s)) => Ok(Some(s.clone())),
                Some(_) => Err(Unread(format!("field {k}"))),
            }
        };
    let bool_field =
        |o: &serde_json::Map<String, Value>, k: &str| -> Result<Option<bool>, Unread> {
            match o.get(k) {
                None | Some(Value::Null) => Ok(None),
                Some(Value::Bool(b)) => Ok(Some(*b)),
                Some(_) => Err(Unread(format!("field {k}"))),
            }
        };
    let name = str_field(obj, "name")?
        .map(|s| crate::lake::config::string_to_name(&s))
        .unwrap_or_else(Name::anonymous);
    let mut packages = Vec::new();
    if let Some(ps) = obj.get("packages") {
        for p in ps.as_array().ok_or_else(|| Unread("packages".into()))? {
            let o = p
                .as_object()
                .ok_or_else(|| Unread("package entry".into()))?;
            let name = str_field(o, "name")?.ok_or_else(|| Unread("entry name".into()))?;
            let src = match str_field(o, "type")?.as_deref() {
                Some("path") => EntrySrc::Path {
                    dir: str_field(o, "dir")?.ok_or_else(|| Unread("entry dir".into()))?,
                    copy: bool_field(o, "copy")?.unwrap_or(false),
                },
                Some("git") => EntrySrc::Git {
                    url: str_field(o, "url")?.ok_or_else(|| Unread("entry url".into()))?,
                    rev: str_field(o, "rev")?.ok_or_else(|| Unread("entry rev".into()))?,
                    input_rev: str_field(o, "inputRev")?,
                    sub_dir: str_field(o, "subDir")?,
                },
                _ => return Err(Unread("entry type".into())),
            };
            packages.push(Entry {
                name: crate::lake::config::string_to_name(&name),
                scope: str_field(o, "scope")?.unwrap_or_default(),
                inherited: bool_field(o, "inherited")?.ok_or_else(|| Unread("inherited".into()))?,
                config_file: str_field(o, "configFile")?.unwrap_or_else(|| "lakefile".into()),
                manifest_file: Some(
                    str_field(o, "manifestFile")?.unwrap_or_else(|| "lake-manifest.json".into()),
                ),
                src,
            });
        }
    }
    Ok(Manifest {
        name,
        lake_dir: str_field(obj, "lakeDir")?.unwrap_or_else(|| ".lake".into()),
        packages_dir: str_field(obj, "packagesDir")?,
        packages,
        fixed_toolchain: bool_field(obj, "fixedToolchain")?.unwrap_or(false),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR34: a manifest as Lake writes it (Lake v4.36.0's own `lake-manifest.json`:
    /// `Json.pretty`, keys as Lean's `RBNode` lists them, nulls kept) reads back and is written
    /// byte for byte.
    #[test]
    fn manifests_round_trip_as_lake_writes_them() {
        let text = r#"{"version": "1.3.0",
 "packagesDir": ".lake/packages",
 "packages":
 [{"url": "https://github.com/leanprover-community/batteries",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "0123456789abcdef0123456789abcdef01234567",
   "name": "batteries",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"type": "path",
   "scope": "",
   "name": "local",
   "manifestFile": "lake-manifest.json",
   "inherited": false,
   "dir": "../local",
   "copy": false,
   "configFile": "lakefile.lean"}],
 "name": "w",
 "lakeDir": ".lake",
 "fixedToolchain": false}
"#;
        let m = parse(text).unwrap();
        assert_eq!(m.packages.len(), 2);
        assert_eq!(
            m.packages[0].src,
            EntrySrc::Git {
                url: "https://github.com/leanprover-community/batteries".into(),
                rev: "0123456789abcdef0123456789abcdef01234567".into(),
                input_rev: Some("main".into()),
                sub_dir: None,
            }
        );
        assert_eq!(m.to_text(), text);
    }
}
