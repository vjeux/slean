//! spec 031 FR60: the hashes slean's Lake compares and stores for a module it keeps as a `.slean`: one
//! part's and the whole module's, two types, so that a part's hash never stands for its module
//! (the artifact cache named a module's file by its public part, and gave back another version of
//! it whose private part differed). Made here alone, from Lake's hashes.

use lean_types::lean::data::json::basic::{Json, JsonView};
use slean_base::part::Part;
use slean_lean::data::data::json::{as_text, field};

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
    fn of_record(v: &Json) -> Option<(Part, Self)> {
        let (hash, part) = Part::split(as_text(v)?)?;
        let hash = crate::build::trace::of_hex_opt(hash.as_bytes())?;
        Some((part, Self(hash)))
    }

    /// The parts that Lake recorded among a module's `outputs`: its data (`o`), and what stands under `others`.
    pub fn of_outputs(outputs: &Json, others: &[&str]) -> Option<Vec<(Part, Self)>> {
        let data = field(outputs, "o")?;
        let JsonView::Arr { elems } = data.view() else {
            return None;
        };
        let others = others.iter().filter_map(|k| field(outputs, k));
        let all = elems.iter().cloned().chain(others);
        all.map(|v| Self::of_record(&v)).collect()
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
    pub fn of_outputs(outputs: &Json) -> Option<Self> {
        let mut parts = [None; 6];
        for (part, hash) in PartHash::of_outputs(outputs, &["rs", "r", "i"])? {
            parts[Self::PARTS.iter().position(|p| *p == part)?] = Some(hash);
        }
        let is_module = match field(outputs, "m") {
            Some(m) => matches!(m.view(), JsonView::Bool { b: true }),
            None => parts[1].is_some() || parts[2].is_some(),
        };
        let all = parts[0].is_some()
            && parts[5].is_some()
            && (!is_module || (parts[1].is_some() && parts[2].is_some()));
        all.then_some(Self(parts))
    }

    /// The hash of its part `part`, if it has that one.
    pub fn hash_of(&self, part: Part) -> Option<u64> {
        let at = Self::PARTS.iter().position(|p| *p == part)?;
        self.0[at].map(PartHash::lake)
    }

    /// Whether the pack whose parts have the hashes `parts`, and its `.ilean` the hash `ilean`, has each part of the module.
    pub fn is_of(&self, parts: &[(Part, u64)], ilean: u64) -> bool {
        let has = |part| match part {
            Part::Ilean => Some(ilean),
            _ => parts.iter().find(|(p, _)| *p == part).map(|(_, h)| *h),
        };
        let its = Self::PARTS.iter().zip(&self.0);
        its.filter_map(|(part, hash)| Some((*part, (*hash)?)))
            .all(|(part, hash)| has(part) == Some(hash.lake()))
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

    /// The hash of the module that Lake recorded as `outputs`.
    fn of(outputs: &str) -> Option<ModuleHash> {
        ModuleHash::of_outputs(&crate::build::common::json_of(outputs)?)
    }

    /// spec 017 FR88: what a build saves in the artifact cache under a module's hash has each of its parts, and no other one.
    #[test]
    fn a_pack_is_the_module_only_with_each_of_its_parts() {
        let module = r#"{"m":true,"o":["0000000000000001.olean","0000000000000002.olean.server","0000000000000003.olean.private"],"rs":"0000000000000004.ir.sig","r":"0000000000000005.ir","i":"0000000000000006.ilean"}"#;
        let module = of(module).unwrap();
        let parts: Vec<(Part, u64)> = Part::LEVELS.into_iter().zip(1..).collect();
        assert!(module.is_of(&parts, 6));
        assert!(!module.is_of(&parts, 7), "another .ilean");
        for i in 0..parts.len() {
            let mut other = parts.clone();
            other[i].1 = 9;
            assert!(!module.is_of(&other, 6), "another {:?}", parts[i].0);
            other.remove(i);
            assert!(!module.is_of(&other, 6), "no {:?}", parts[i].0);
        }
    }

    /// spec 031 FR60: a module's hash is every part's and its `.ilean`'s: a version that differs in
    /// any one of them (another private part, compiled code or index under one public part) has
    /// another, and so does one that lacks a part.
    #[test]
    fn a_modules_hash_is_of_all_its_parts() {
        let record = |p: [u64; 6], ir: bool| {
            let [olean, server, private, sig, ir_, ilean] = p.map(|h| format!("{h:016x}"));
            let ir = match ir {
                true => format!(r#""rs":"{sig}.ir.sig","r":"{ir_}.ir","#),
                false => String::new(),
            };
            format!(
                r#"{{"m":true,"o":["{olean}.olean","{server}.olean.server","{private}.olean.private"],{ir}"i":"{ilean}.ilean","c":"0000000000000007.c"}}"#
            )
        };
        let base = [0x0546_9c2b_3dd9_b5fc, 2, 3, 4, 5, 6];
        let whole = |p| of(&record(p, true)).unwrap();
        assert_eq!(
            whole(base).to_string(),
            "05469c2b3dd9b5fc-0000000000000002-0000000000000003-0000000000000004-\
             0000000000000005-0000000000000006"
        );
        for i in 0..base.len() {
            let mut other = base;
            other[i] = 9;
            assert_ne!(whole(other), whole(base), "part {i}");
            assert_ne!(
                whole(other).to_string(),
                whole(base).to_string(),
                "part {i}"
            );
        }
        assert_ne!(of(&record(base, false)).unwrap(), whole(base));
        // A module outside the module system: one `.olean`.
        let plain = r#"{"m":false,"o":["0000000000000001.olean"],"i":"0000000000000006.ilean"}"#;
        assert_eq!(
            of(plain).unwrap().to_string(),
            "0000000000000001-0-0-0-0-0000000000000006"
        );
    }

    /// spec 031 FR60: no module's hash is made from some of its parts, nor from what names none.
    #[test]
    fn a_modules_hash_needs_all_its_parts() {
        for v in [
            r#"{"m":false,"o":["0000000000000001.olean"]}"#,
            r#"{"m":false,"o":[],"i":"0000000000000006.ilean"}"#,
            r#"{"m":true,"o":["0000000000000001.olean"],"i":"0000000000000006.ilean"}"#,
            r#"{"o":["0000000000000001.olean","0000000000000002.olean.server"],"i":"0000000000000006.ilean"}"#,
            r#"{"m":false,"o":["../x.olean"],"i":"0000000000000006.ilean"}"#,
            r#""0000000000000001.ltar""#,
        ] {
            assert_eq!(of(v), None, "{v}");
        }
    }
}
