//! Lake's build traces (`Lake.BuildTrace`, `lake/Lake/Build/Trace.lean`) and trace files
//! (`Lake.BuildMetadata`, `lake/Lake/Build/Common.lean`).

use super::hash::Hash;
use serde_json::{Map, Value, json};
use std::path::Path;

/// A trace: a hash, with the caption and inputs Lake records for debugging. Only `hash` takes
/// part in up-to-date checks; inputs are written to trace files so that a difference with Lake
/// can be located.
#[derive(Clone, Debug)]
pub struct BuildTrace {
    pub caption: String,
    pub inputs: Vec<BuildTrace>,
    pub hash: Hash,
}

impl BuildTrace {
    /// `BuildTrace.nil`.
    pub fn nil(caption: impl Into<String>) -> BuildTrace {
        BuildTrace {
            caption: caption.into(),
            inputs: Vec::new(),
            hash: Hash::NIL,
        }
    }

    /// `BuildTrace.ofHash`.
    pub fn of_hash(hash: Hash, caption: impl Into<String>) -> BuildTrace {
        BuildTrace {
            caption: caption.into(),
            inputs: Vec::new(),
            hash,
        }
    }

    /// `BuildTrace.mix`: keeps this caption, appends `other` to the inputs, mixes the hashes.
    pub fn mix(mut self, other: BuildTrace) -> BuildTrace {
        self.hash = self.hash.mix(other.hash);
        self.inputs.push(other);
        self
    }

    /// `BuildTrace.withoutInputs`.
    pub fn without_inputs(&self) -> BuildTrace {
        BuildTrace {
            caption: self.caption.clone(),
            inputs: Vec::new(),
            hash: self.hash,
        }
    }

    pub fn with_caption(mut self, caption: impl Into<String>) -> BuildTrace {
        self.caption = caption.into();
        self
    }

    /// `serializeInputs`: `[caption, hash]` for a leaf, `[caption, [...]]` otherwise.
    pub fn inputs_json(&self) -> Value {
        Value::Array(
            self.inputs
                .iter()
                .map(|t| {
                    let v = if t.inputs.is_empty() {
                        Value::String(t.hash.hex())
                    } else {
                        t.inputs_json()
                    };
                    json!([t.caption, v])
                })
                .collect(),
        )
    }
}

/// The current trace file format (`BuildMetadata.schemaVersion`).
pub const SCHEMA_VERSION: &str = "2025-09-10";

/// A log entry as stored in trace files (`Lake.LogEntry`).
#[derive(Clone, Debug, PartialEq)]
pub struct LogEntry {
    pub level: String,
    pub message: String,
}

/// The contents of a `.trace` file (`Lake.BuildMetadata`).
#[derive(Clone, Debug)]
pub struct TraceFile {
    pub dep_hash: Hash,
    pub inputs: Value,
    pub outputs: Option<Value>,
    pub log: Vec<LogEntry>,
    pub synthetic: bool,
}

impl TraceFile {
    /// Parses a trace file, accepting the formats `BuildMetadata.fromJson?` accepts: the current
    /// schema, objects from before the schema version (decimal `depHash`), and bare numbers.
    pub fn parse(contents: &str) -> Result<TraceFile, String> {
        let json: Value = serde_json::from_str(contents).map_err(|e| e.to_string())?;
        match json {
            Value::Number(n) => {
                let h = n
                    .as_u64()
                    .ok_or("invalid trace stub: number is not a natural")?;
                Ok(TraceFile {
                    dep_hash: Hash(h),
                    inputs: Value::Array(Vec::new()),
                    outputs: None,
                    log: Vec::new(),
                    synthetic: false,
                })
            }
            Value::Object(obj) => {
                let dep_hash = match (obj.get("schemaVersion"), obj.get("depHash")) {
                    (None, Some(Value::String(s))) => Hash(s.parse::<u64>().map_err(
                        |_| "invalid trace: expected string 'depHash' of decimal digits",
                    )?),
                    (Some(_), Some(Value::String(s))) => Hash::from_hex(s)
                        .ok_or("invalid hash: expected hexadecimal string of length 16")?,
                    (Some(_), Some(Value::Number(n))) => {
                        Hash(n.as_u64().ok_or("invalid hash: number is not a natural")?)
                    }
                    _ => return Err("invalid trace: missing 'depHash'".to_string()),
                };
                let log = match obj.get("log") {
                    Some(Value::Array(entries)) => entries
                        .iter()
                        .filter_map(|e| {
                            Some(LogEntry {
                                level: e.get("level")?.as_str()?.to_string(),
                                message: e.get("message")?.as_str()?.to_string(),
                            })
                        })
                        .collect(),
                    _ => Vec::new(),
                };
                Ok(TraceFile {
                    dep_hash,
                    inputs: obj
                        .get("inputs")
                        .cloned()
                        .unwrap_or(Value::Array(Vec::new())),
                    outputs: obj.get("outputs").cloned().filter(|v| !v.is_null()),
                    log,
                    synthetic: obj
                        .get("synthetic")
                        .and_then(Value::as_bool)
                        .unwrap_or(false),
                })
            }
            _ => Err("unknown trace format: expected JSON number or object".to_string()),
        }
    }

    /// Reads a trace file: `Ok(None)` when it does not exist, `Err` when it cannot be parsed
    /// (Lake then treats the module as out of date).
    pub fn read(path: &Path) -> std::io::Result<Option<Result<TraceFile, String>>> {
        match std::fs::read_to_string(path) {
            Ok(s) => Ok(Some(TraceFile::parse(&s))),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e),
        }
    }

    pub fn to_json(&self) -> Value {
        let mut obj = Map::new();
        obj.insert("schemaVersion".into(), json!(SCHEMA_VERSION));
        obj.insert("depHash".into(), json!(self.dep_hash.hex()));
        obj.insert("inputs".into(), self.inputs.clone());
        obj.insert(
            "outputs".into(),
            self.outputs.clone().unwrap_or(Value::Null),
        );
        obj.insert(
            "log".into(),
            Value::Array(
                self.log
                    .iter()
                    .map(|e| json!({"level": e.level, "message": e.message}))
                    .collect(),
            ),
        );
        obj.insert("synthetic".into(), json!(self.synthetic));
        Value::Object(obj)
    }

    /// Writes the trace file atomically (write to a temporary file, then rename), so that a
    /// crash never leaves a truncated trace that claims a stale build is up to date.
    pub fn write(&self, path: &Path) -> std::io::Result<()> {
        if let Some(dir) = path.parent() {
            std::fs::create_dir_all(dir)?;
        }
        let tmp = path.with_extension(format!("trace.tmp.{}", std::process::id()));
        // Lake writes `(toJson trace).pretty`.
        std::fs::write(&tmp, super::lean_json::pretty(&self.to_json()))?;
        std::fs::rename(&tmp, path)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mix_and_serialize() {
        let t = BuildTrace::nil("deps")
            .mix(BuildTrace::nil("a").mix(BuildTrace::nil("b")))
            .mix(BuildTrace::nil("imports"));
        assert_eq!(
            t.inputs_json(),
            json!([
                ["a", [["b", "00000000000006bb"]]],
                ["imports", "00000000000006bb"]
            ])
        );
        assert_eq!(
            t.hash,
            Hash::NIL.mix(Hash::NIL.mix(Hash::NIL)).mix(Hash::NIL)
        );
    }

    #[test]
    fn parse_formats() {
        let t = TraceFile::parse(
            r#"{"schemaVersion":"2025-09-10","depHash":"ff98ae7c804aa560","outputs":{"m":true}}"#,
        )
        .unwrap();
        assert_eq!(t.dep_hash.hex(), "ff98ae7c804aa560");
        assert!(t.outputs.is_some());
        assert_eq!(TraceFile::parse("1723").unwrap().dep_hash, Hash::NIL);
        assert_eq!(
            TraceFile::parse(r#"{"depHash":"1723"}"#).unwrap().dep_hash,
            Hash::NIL
        );
        assert!(TraceFile::parse("[]").is_err());
    }
}
