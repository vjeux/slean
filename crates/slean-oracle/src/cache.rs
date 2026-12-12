//! A content-addressed store of results: `<dir>/<namespace>/<key>.json`, written atomically.
//! Keys are hashes of everything a result depends on (the tool's identity and every input
//! file), so a hit is always valid and nothing needs to be invalidated by hand.

use serde::Serialize;
use serde::de::DeserializeOwned;
use std::path::{Path, PathBuf};

pub struct Cache {
    dir: PathBuf,
    /// Ignore stored results (they are still written).
    pub rerun: bool,
    /// Per namespace: results found, results stored (computed).
    stats: std::sync::Mutex<std::collections::BTreeMap<String, (usize, usize)>>,
}

impl Cache {
    pub fn new(dir: PathBuf, rerun: bool) -> Cache {
        Cache {
            dir,
            rerun,
            stats: Default::default(),
        }
    }

    fn path(&self, namespace: &str, key: &str) -> PathBuf {
        self.dir
            .join(namespace)
            .join(&key[..2.min(key.len())])
            .join(format!("{key}.json"))
    }

    pub fn get<T: DeserializeOwned>(&self, namespace: &str, key: &str) -> Option<T> {
        if self.rerun {
            return None;
        }
        let text = std::fs::read(self.path(namespace, key)).ok()?;
        let v = serde_json::from_slice(&text).ok()?;
        self.stats
            .lock()
            .unwrap()
            .entry(namespace.to_string())
            .or_default()
            .0 += 1;
        Some(v)
    }

    pub fn put<T: Serialize>(&self, namespace: &str, key: &str, value: &T) -> Result<(), String> {
        let path = self.path(namespace, key);
        self.stats
            .lock()
            .unwrap()
            .entry(namespace.to_string())
            .or_default()
            .1 += 1;
        write_atomic(
            &path,
            &serde_json::to_vec(value).map_err(|e| e.to_string())?,
        )
    }

    /// (results found, results computed) of the namespaces starting with `prefix`.
    pub fn stats(&self, prefix: &str) -> (usize, usize) {
        self.stats
            .lock()
            .unwrap()
            .iter()
            .filter(|(k, _)| k.starts_with(prefix))
            .fold((0, 0), |a, (_, v)| (a.0 + v.0, a.1 + v.1))
    }
}

/// Writes a file through a temporary name in the same directory and a rename, so that a
/// reader never sees a partial file.
pub fn write_atomic(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let dir = path.parent().ok_or("a path without a parent")?;
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let tmp = dir.join(format!(
        ".{}.tmp.{}.{:?}",
        path.file_name().unwrap().to_string_lossy(),
        std::process::id(),
        std::thread::current().id()
    ));
    std::fs::write(&tmp, bytes).map_err(|e| format!("{}: {e}", tmp.display()))?;
    std::fs::rename(&tmp, path).map_err(|e| format!("{}: {e}", path.display()))
}
