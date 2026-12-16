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

/// Why a manifest cannot be read: Lake's own error (`lake`: `Manifest.parse`'s message, which
/// [`load`] names the file in: invalid JSON, a version Lake refuses), or one this port does not
/// read exactly as Lake does (a malformed entry), left to Lake.
#[derive(Debug)]
pub struct Unread {
    pub msg: String,
    pub lake: bool,
}

impl Unread {
    fn port(msg: impl Into<String>) -> Unread {
        Unread {
            msg: msg.into(),
            lake: false,
        }
    }

    fn lake(msg: impl Into<String>) -> Unread {
        Unread {
            msg: msg.into(),
            lake: true,
        }
    }
}

/// `Manifest.load?` of `file`: `None` when it does not exist.
pub fn load(file: &std::path::Path) -> Result<Option<Manifest>, Unread> {
    let text = match std::fs::read_to_string(file) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(Unread::port(format!("{}: {e}", file.display()))),
    };
    // `Manifest.load`: Lake's error names the file.
    parse(&text).map(Some).map_err(|e| match e.lake {
        true => Unread::lake(format!("{}: {}", file.display(), e.msg)),
        false => e,
    })
}

/// `Manifest.tryLoadEntries file` (`decodeEntries`: a partial manifest's version and packages):
/// `None` when the file does not exist.
pub fn load_entries(file: &std::path::Path) -> Result<Option<Vec<Entry>>, Unread> {
    Ok(load(file)?.map(|m| m.packages))
}

/// `Manifest.parse` (spec 031 FR59): Lean's `Json.parse`, then `getVersion` (a natural number `n`
/// is version 0.n.0; a string a `StdVer`): a major version above 1 or a version before 0.5 is Lake's
/// error; before 0.7 the packages are version 0.6 entries (`PackageEntry.ofV6`).
pub fn parse(text: &str) -> Result<Manifest, Unread> {
    let v = crate::lake::lean_json_parse::parse(text)
        .map_err(|e| Unread::lake(format!("invalid JSON: {e}")))?;
    let obj = v.as_object().ok_or_else(|| Unread::port("not an object"))?;
    let ver = obj
        .get("version")
        .or_else(|| obj.get("schemaVersion"))
        .ok_or_else(|| Unread::port("no version"))?;
    let core: (u64, u64, u64) = match ver {
        Value::Number(n) if n.as_u64().is_some() => (0, n.as_u64().unwrap_or(0), 0),
        Value::String(s) => {
            crate::lake::toml::decode::parse_std_ver(s).map_err(Unread::lake)?;
            super::StdVer::parse(s)
                .ok_or_else(|| Unread::port(format!("version {s}")))?
                .core
        }
        other => {
            return Err(Unread::lake(format!(
                "invalid version '{}'; you may need to update your 'lean-toolchain'",
                crate::lake::lean_json::compress(other)
            )));
        }
    };
    let shown = format!("{}.{}.{}", core.0, core.1, core.2);
    if core.0 > 1 {
        return Err(Unread::lake(format!(
            "schema version '{shown}' is of a higher major version than this Lake's '1.3.0'; you may need to update your 'lean-toolchain'"
        )));
    }
    if core < (0, 5, 0) {
        return Err(Unread::lake(format!(
            "incompatible manifest version '{shown}'"
        )));
    }
    let v6 = core < (0, 7, 0);
    let str_field =
        |o: &serde_json::Map<String, Value>, k: &str| -> Result<Option<String>, Unread> {
            match o.get(k) {
                None | Some(Value::Null) => Ok(None),
                Some(Value::String(s)) => Ok(Some(s.clone())),
                Some(_) => Err(Unread::port(format!("field {k}"))),
            }
        };
    let bool_field =
        |o: &serde_json::Map<String, Value>, k: &str| -> Result<Option<bool>, Unread> {
            match o.get(k) {
                None | Some(Value::Null) => Ok(None),
                Some(Value::Bool(b)) => Ok(Some(*b)),
                Some(_) => Err(Unread::port(format!("field {k}"))),
            }
        };
    let name = str_field(obj, "name")?
        .map(|s| crate::lake::config::string_to_name(&s))
        .unwrap_or_else(Name::anonymous);
    let mut packages = Vec::new();
    if let Some(ps) = obj.get("packages") {
        for p in ps.as_array().ok_or_else(|| Unread::port("packages"))? {
            if v6 {
                packages.push(v6_entry(p)?);
                continue;
            }
            let o = p.as_object().ok_or_else(|| Unread::port("package entry"))?;
            let name = str_field(o, "name")?.ok_or_else(|| Unread::port("entry name"))?;
            let src = match str_field(o, "type")?.as_deref() {
                Some("path") => EntrySrc::Path {
                    dir: str_field(o, "dir")?.ok_or_else(|| Unread::port("entry dir"))?,
                    copy: bool_field(o, "copy")?.unwrap_or(false),
                },
                Some("git") => EntrySrc::Git {
                    url: str_field(o, "url")?.ok_or_else(|| Unread::port("entry url"))?,
                    rev: str_field(o, "rev")?.ok_or_else(|| Unread::port("entry rev"))?,
                    input_rev: str_field(o, "inputRev")?,
                    sub_dir: str_field(o, "subDir")?,
                },
                _ => return Err(Unread::port("entry type")),
            };
            packages.push(Entry {
                name: crate::lake::config::string_to_name(&name),
                scope: str_field(o, "scope")?.unwrap_or_default(),
                inherited: bool_field(o, "inherited")?.ok_or_else(|| Unread::port("inherited"))?,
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

/// `PackageEntryV6` (its derived `FromJson`: `{"path": {...}}` or `{"git": {...}}`, every field
/// given, `inputRev?`/`subDir?` possibly null) as `PackageEntry.ofV6` converts it.
fn v6_entry(p: &Value) -> Result<Entry, Unread> {
    let bad = || Unread::port("version 0.6 package entry");
    let o = p.as_object().filter(|o| o.len() == 1).ok_or_else(bad)?;
    let (ctor, fields) = o.iter().next().ok_or_else(bad)?;
    let f = fields.as_object().ok_or_else(bad)?;
    let string = |k: &str| f.get(k).and_then(Value::as_str).map(str::to_string);
    let opt = |k: &str| -> Result<Option<String>, Unread> {
        match f.get(k) {
            Some(Value::Null) => Ok(None),
            Some(Value::String(s)) => Ok(Some(s.clone())),
            _ => Err(bad()),
        }
    };
    let name = string("name").ok_or_else(bad)?;
    let inherited = f
        .get("inherited")
        .and_then(Value::as_bool)
        .ok_or_else(bad)?;
    let src = match ctor.as_str() {
        "path" => EntrySrc::Path {
            dir: string("dir").ok_or_else(bad)?,
            copy: false,
        },
        "git" => EntrySrc::Git {
            url: string("url").ok_or_else(bad)?,
            rev: string("rev").ok_or_else(bad)?,
            input_rev: opt("inputRev?")?,
            sub_dir: opt("subDir?")?,
        },
        _ => return Err(bad()),
    };
    Ok(Entry {
        name: crate::lake::config::string_to_name(&name),
        scope: String::new(),
        inherited,
        config_file: "lakefile".into(),
        manifest_file: None,
        src,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR59: Lake's errors for the manifests it refuses, as stock Lake v4.36.0's `lake
    /// resolve-deps` prints them (after the file's name), and a version 0.5 manifest (Lean's
    /// tests/lake/tests/manifest/lake-manifest-v5.json) read as `PackageEntry.ofV6` converts it.
    #[test]
    fn manifest_versions_read_as_lakes() {
        let err = |t: &str| parse(t).err().map(|e| (e.lake, e.msg));
        let lake = |m: &str| Some((true, m.to_string()));
        let update = "; you may need to update your 'lean-toolchain'";
        assert_eq!(
            err(r#"{"version": 4, "packages": []}"#),
            lake("incompatible manifest version '0.4.0'")
        );
        assert_eq!(
            err(r#"{"version": "2.0.0", "packages": []}"#),
            lake(&format!(
                "schema version '2.0.0' is of a higher major version than this Lake's '1.3.0'{update}"
            ))
        );
        assert_eq!(
            err(r#"{"version": true}"#),
            lake(&format!("invalid version 'true'{update}"))
        );
        assert_eq!(
            err(r#"{"version": 3.5}"#),
            lake(&format!("invalid version '3.5'{update}"))
        );
        assert_eq!(
            err(r#"{"version": "1.3"}"#),
            lake("invalid version core: incorrect number of components: got 2, expected 3")
        );
        assert_eq!(
            err(r#"{"version":"#),
            lake("invalid JSON: offset 11: unexpected end of input")
        );
        assert!(parse(r#"{"version": "1.3.0-rc1", "packages": []}"#).is_ok());
        let v5 = parse(
            r#"{"version": 5,
 "packagesDir": "lake-packages",
 "packages":
 [{"git":
   {"url": "bar",
    "subDir?": null,
    "rev": "0538596b94a0510f55dc820cabd3bde41ad93c3e",
    "opts": {},
    "name": "bar",
    "inputRev?": null,
    "inherited": false}},
  {"path": {"opts": {}, "name": "foo", "inherited": false, "dir": "./foo"}}]}"#,
        )
        .expect("a version 0.5 manifest");
        assert_eq!(v5.packages_dir.as_deref(), Some("lake-packages"));
        assert_eq!(
            v5.packages,
            vec![
                Entry {
                    name: Name::from_dotted("bar"),
                    scope: String::new(),
                    inherited: false,
                    config_file: "lakefile".into(),
                    manifest_file: None,
                    src: EntrySrc::Git {
                        url: "bar".into(),
                        rev: "0538596b94a0510f55dc820cabd3bde41ad93c3e".into(),
                        input_rev: None,
                        sub_dir: None,
                    },
                },
                Entry {
                    name: Name::from_dotted("foo"),
                    scope: String::new(),
                    inherited: false,
                    config_file: "lakefile".into(),
                    manifest_file: None,
                    src: EntrySrc::Path {
                        dir: "./foo".into(),
                        copy: false,
                    },
                },
            ]
        );
    }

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
