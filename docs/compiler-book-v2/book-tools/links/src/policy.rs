//! Reviewer inputs. Markdown and HTTP responses can never change this policy.
use crate::urls::{LEAN, Public, Repo, SLEAN, range};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs::File, io::Read, path::Path};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Historical {
    pub url: String,
    pub revision: String,
    pub reason: String,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    schema: u32,
    chapter: String,
    entries: Vec<Historical>,
}
#[derive(Debug, Serialize)]
pub struct Policy {
    pub slean_pin: String,
    pub lean_pin: String,
    pub allowlist_sha256: Option<String>,
    pub historical: BTreeMap<String, Historical>,
}
fn full(v: &str) -> Result<String, String> {
    if v.len() != 40 || !v.bytes().all(|c| c.is_ascii_hexdigit()) {
        return Err("reviewer pin must be exactly 40 hexadecimal digits".into());
    }
    Ok(v.to_ascii_lowercase())
}
impl Policy {
    pub fn load(
        chapter: &str,
        slean: Option<&str>,
        lean: Option<&str>,
        file: Option<&Path>,
    ) -> Result<Self, String> {
        let mut policy = Self {
            slean_pin: full(slean.unwrap_or(match chapter {
                "01-objects" | "02-syntax" => crate::urls::OBJECTS_SYNTAX_PIN,
                _ => SLEAN,
            }))?,
            lean_pin: full(lean.unwrap_or(LEAN))?,
            allowlist_sha256: None,
            historical: BTreeMap::new(),
        };
        if let Some(path) = file {
            let mut bytes = Vec::new();
            File::open(path)
                .and_then(|f| f.take(262_145).read_to_end(&mut bytes))
                .map_err(|e| format!("cannot read reviewer allowlist: {e}"))?;
            if bytes.len() > 262_144 {
                return Err("reviewer allowlist exceeds 256 KiB".into());
            }
            policy.apply(chapter, &bytes)?;
        }
        Ok(policy)
    }
    fn apply(&mut self, chapter: &str, bytes: &[u8]) -> Result<(), String> {
        let file: Manifest = serde_json::from_slice(bytes)
            .map_err(|e| format!("invalid reviewer allowlist: {e}"))?;
        if file.schema != 1 || file.chapter != chapter {
            return Err("allowlist schema or chapter mismatch".into());
        }
        for mut e in file.entries {
            e.revision = full(&e.revision)?;
            let u = Public::parse(&e.url)?;
            let repo = crate::urls::source_repo(&u)
                .ok_or("historical override requires a known source repository")?;
            let (_, _, kind, r, path) = u.github().unwrap();
            if !matches!(kind, "blob" | "tree")
                || path.is_empty()
                || u.query.is_some()
                || u.display() != e.url
                || r != full(&e.revision)?
                || r == self.pin(repo)
                || e.reason.trim().is_empty()
            {
                return Err("historical entry requires exact canonical blob/tree path, matching full historical revision and justification".into());
            }
            if let Some(anchor) = &u.fragment {
                if kind != "blob" {
                    return Err("historical tree entry may not have a fragment".into());
                }
                range(anchor)?;
            }
            if self.historical.insert(e.url.clone(), e).is_some() {
                return Err("duplicate historical URL".into());
            }
        }
        self.allowlist_sha256 = Some(format!("{:x}", Sha256::digest(bytes)));
        Ok(())
    }
    pub fn pin(&self, repo: Repo) -> &str {
        match repo {
            Repo::Slean => &self.slean_pin,
            Repo::Lean => &self.lean_pin,
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn later_chapters_advance_without_repinning_earlier_technical_reviews() {
        assert_eq!(
            Policy::load("01-objects", None, None, None)
                .unwrap()
                .slean_pin,
            crate::urls::OBJECTS_SYNTAX_PIN
        );
        assert_eq!(
            Policy::load("02-syntax", None, None, None)
                .unwrap()
                .slean_pin,
            crate::urls::OBJECTS_SYNTAX_PIN
        );
        assert_eq!(
            Policy::load("06-kernel", None, None, None)
                .unwrap()
                .slean_pin,
            SLEAN
        );
    }
    #[test]
    fn binds_full_pin_and_exact_url() {
        let alt = "1234567890abcdef1234567890abcdef12345678";
        let mut p = Policy::load("c", Some(alt), None, None).unwrap();
        assert_eq!(p.pin(Repo::Slean), alt);
        assert_eq!(p.pin(Repo::Lean), LEAN);
        for s in [
            "",
            "1234567",
            "main",
            "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx",
        ] {
            assert!(Policy::load("c", Some(s), None, None).is_err());
        }
        let url = format!("https://github.com/vjeux/slean/blob/{SLEAN}/Cargo.toml#L1-L2");
        let entry =
            serde_json::json!({"url":url,"revision":SLEAN,"reason":"Compare the prior package"});
        let manifest = |entry: &serde_json::Value| {
            serde_json::to_vec(&serde_json::json!({"schema":1,"chapter":"c","entries":[entry]}))
                .unwrap()
        };
        p.apply("c", &manifest(&entry)).unwrap();
        assert!(p.historical.contains_key(&url));
        assert!(!p.historical.contains_key(&url.replace("L1-L2", "L1-L3")));
        assert!(p.apply("c", &manifest(&entry)).is_err());
        assert!(p.apply("other", &manifest(&entry)).is_err());
        for (field, bad) in [
            ("url", "https://internal.invalid/"),
            ("url", "https://github.com/other/repo/blob/abc/a"),
            ("revision", alt),
            ("reason", ""),
        ] {
            let mut row = entry.clone();
            row[field] = serde_json::json!(bad);
            assert!(p.apply("c", &manifest(&row)).is_err(), "{row}");
        }
    }
}
