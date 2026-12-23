//! spec 031 FR60: the hashes slean's Lake compares and stores for a module it keeps as a `.slean`: one
//! part's and the whole module's, two types, so that a part's hash never stands for its module
//! (the artifact cache named a module's file by its public part, and gave back another version of
//! it whose private part differed). Made here alone, from Lake's hashes.

use serde_json::Value;
use slean_base::part::Part;

/// Lake's hash of one part of a module (`.olean`, `.olean.server`, `.olean.private`, `.ir.sig`,
/// `.ir`) or of its `.ilean`. Two versions of a module may share it: what stands for the module is
/// its [`ModuleHash`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PartHash(u64);

impl PartHash {
    /// Lake's hash `h` of a part's bytes.
    pub fn new(h: u64) -> Self {
        Self(h)
    }

    /// The hash as Lake's artifact description of that part holds it.
    pub fn lake(self) -> u64 {
        self.0
    }

    /// The part an outputs record names: `<hash>.<extension>`.
    pub fn of_record(v: &Value) -> Option<(Self, Part)> {
        let (hash, part) = Part::split(v.as_str()?)?;
        let hash = crate::build::trace::of_hex_opt(hash.as_bytes())?;
        Some((Self(hash), part))
    }
}

/// The hash of a whole module: of each part it has and of its `.ilean`, made only from all of them
/// ([`ModuleHash::of_outputs`]). Two versions of a module that differ in any have another one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleHash([Option<PartHash>; 6]);

impl ModuleHash {
    /// The part whose hash each place holds.
    const PARTS: [Part; 6] = [
        Part::Olean,
        Part::Server,
        Part::Private,
        Part::IrSig,
        Part::Ir,
        Part::Ilean,
    ];

    /// The module whose build Lake recorded as `outputs` (`ModuleOutputDescrs`: `m`, `o`, `rs`,
    /// `r`, `i`); `None` unless the record lists the `.olean`, the `.ilean` and, for a module of the
    /// module system, the `.olean.server` and `.olean.private`.
    pub fn of_outputs(outputs: &Value) -> Option<Self> {
        let oleans = outputs.get("o")?.as_array()?;
        let others = ["rs", "r", "i"].iter().filter_map(|k| outputs.get(*k));
        let mut parts = [None; 6];
        for v in oleans.iter().chain(others) {
            let (hash, part) = PartHash::of_record(v)?;
            parts[Self::PARTS.iter().position(|p| *p == part)?] = Some(hash);
        }
        let is_module = outputs
            .get("m")
            .map_or(oleans.len() > 1, |m| *m == Value::Bool(true));
        let all = parts[0].is_some()
            && parts[5].is_some()
            && (!is_module || (parts[1].is_some() && parts[2].is_some()));
        all.then_some(Self(parts))
    }
}

/// Each part's hash as Lake writes it, `0` for a part the module does not have, joined by `-`.
impl std::fmt::Display for ModuleHash {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (i, part) in self.0.iter().enumerate() {
            let sep = if i == 0 { "" } else { "-" };
            match part {
                Some(PartHash(h)) => write!(f, "{sep}{h:016x}")?,
                None => write!(f, "{sep}0")?,
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hash(n: u64, ext: &str) -> Value {
        serde_json::json!(format!("{n:016x}.{ext}"))
    }

    /// spec 031 FR60: a module's hash is every part's and its `.ilean`'s: a version that differs in
    /// any one of them (another private part, compiled code or index under one public part) has
    /// another, and so does one that lacks a part.
    #[test]
    fn a_modules_hash_is_of_all_its_parts() {
        let record = |p: [u64; 6]| {
            serde_json::json!({
                "m": true,
                "o": [hash(p[0], "olean"), hash(p[1], "olean.server"), hash(p[2], "olean.private")],
                "rs": hash(p[3], "ir.sig"),
                "r": hash(p[4], "ir"),
                "i": hash(p[5], "ilean"),
                "c": hash(7, "c"),
            })
        };
        let base = [0x0546_9c2b_3dd9_b5fc, 2, 3, 4, 5, 6];
        let of = |p| ModuleHash::of_outputs(&record(p)).unwrap();
        assert_eq!(
            of(base).to_string(),
            "05469c2b3dd9b5fc-0000000000000002-0000000000000003-0000000000000004-\
             0000000000000005-0000000000000006"
        );
        for i in 0..base.len() {
            let mut other = base;
            other[i] = 9;
            assert_ne!(of(other), of(base), "part {i}");
            assert_ne!(of(other).to_string(), of(base).to_string(), "part {i}");
        }
        let mut no_code = record(base);
        for k in ["rs", "r"] {
            no_code.as_object_mut().unwrap().remove(k);
        }
        assert_ne!(ModuleHash::of_outputs(&no_code).unwrap(), of(base));
        // A module outside the module system: one `.olean`.
        let plain = serde_json::json!({"m": false, "o": [hash(1, "olean")], "i": hash(6, "ilean")});
        assert_eq!(
            ModuleHash::of_outputs(&plain).unwrap().to_string(),
            "0000000000000001-0-0-0-0-0000000000000006"
        );
    }

    /// spec 031 FR60: no module's hash is made from some of its parts, nor from what names none.
    #[test]
    fn a_modules_hash_needs_all_its_parts() {
        for v in [
            serde_json::json!({"m": false, "o": [hash(1, "olean")]}),
            serde_json::json!({"m": false, "o": [], "i": hash(6, "ilean")}),
            serde_json::json!({"m": true, "o": [hash(1, "olean")], "i": hash(6, "ilean")}),
            serde_json::json!({"o": [hash(1, "olean"), hash(2, "olean.server")], "i": hash(6, "ilean")}),
            serde_json::json!({"m": false, "o": ["../x.olean"], "i": hash(6, "ilean")}),
            hash(1, "ltar"),
        ] {
            assert_eq!(ModuleHash::of_outputs(&v), None, "{v}");
        }
    }
}
