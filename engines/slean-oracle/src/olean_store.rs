//! spec 001 DEC-8, spec 040 FR58: build outputs whose `.olean` parts differ in bytes from the
//! reference's are compared as modules (`slean_olean::equiv`): the same module but for the order
//! and sharing of its objects and theorem proofs within DEC-7's guardrails. An `.ir` is compared as its
//! module's IR (spec 001 DEC-9, `crate::ir_equiv`); `.ilean` and
//! every other output stay compared byte for byte.
//!
//! Collecting a run's outputs keeps a copy of each `.olean` part under its hash in the oracle's
//! store, so a cached reference run's parts can still be opened when a later slean run differs.

use slean_base::part::Part;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// The store's directory (`<oracle work>/olean-store`), set once per process by the oracle.
static DIR: OnceLock<PathBuf> = OnceLock::new();

/// Sets the store's directory (the first call wins).
pub fn set_dir(dir: PathBuf) {
    let _ = DIR.set(dir);
}

/// spec 001 DEC-9: whether an output is a module's IR (`.ir`) or its signatures (`.ir.sig`), also kept
/// so that an `.ir` whose bytes differ can be decoded on both sides (`crate::ir_equiv`).
pub fn is_ir(path: &str) -> bool {
    Part::split(path).is_some_and(|(_, part)| Part::CODE.contains(&part))
}

/// The module (the output path without its part suffix) of an `.olean` part's path.
pub fn module_of(path: &str) -> Option<&str> {
    let (module, part) = Part::split(path)?;
    Part::DATA.contains(&part).then_some(module)
}

fn file_of(dir: &Path, hash: &str) -> PathBuf {
    dir.join(hash.get(..2).unwrap_or("00")).join(hash)
}

/// Keeps `bytes` (an `.olean` part's, as hashed) under `hash`, unless already kept.
pub fn put(hash: &str, bytes: &[u8]) {
    let Some(dir) = DIR.get() else { return };
    let f = file_of(dir, hash);
    if f.exists() {
        return;
    }
    let Some(parent) = f.parent() else { return };
    if std::fs::create_dir_all(parent).is_err() {
        return;
    }
    let tmp = parent.join(format!(".{hash}.{}", std::process::id()));
    if std::fs::write(&tmp, bytes).is_ok() {
        let _ = std::fs::rename(&tmp, &f);
    }
    let _ = std::fs::remove_file(&tmp);
}

/// The store this process keeps parts in, once set.
pub fn dir() -> Option<&'static Path> {
    DIR.get().map(PathBuf::as_path)
}

/// The kept copy (in `store`) of the part with this hash, if any.
pub fn get(store: &Path, hash: &str) -> Option<PathBuf> {
    let f = file_of(store, hash);
    f.is_file().then_some(f)
}

/// What two compilations of one module differ in that are the same module.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Same {
    /// Its theorems with another proof (spec 001 DEC-7).
    pub proofs: Vec<String>,
    /// What explains its other differences, if there are any (spec 028 DEC-9).
    pub explained: Option<String>,
}

/// What comparing one module's differing parts found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The same module (`slean_olean::equiv`), but for what's named.
    Equivalent(Same),
    /// Not the same module: the first difference.
    Different(String),
    /// A side's part is not in the store (a run collected before it, or a store elsewhere).
    Unknown,
}

/// How two modules are compared, opened from their parts, the reference's first: what they differ in where
/// they're the same module, else the first difference. [`equivalent_parts`], but for tests.
pub type Compare<'a> = &'a dyn Fn(&[(Part, PathBuf)], &[(Part, PathBuf)]) -> Result<Same, String>;

/// The modules one of whose `.olean` parts differs between the two sides' outputs (both sides
/// wrote every part the other did), each with its verdict (`open` opens a module from its
/// parts: a seam for tests).
pub fn compare_modules(
    reference: &BTreeMap<String, String>,
    slean: &BTreeMap<String, String>,
    store: &Path,
    open: Compare<'_>,
) -> BTreeMap<String, Verdict> {
    let mut modules = BTreeSet::new();
    for (path, hash) in slean {
        if let (Some(m), Some(r)) = (module_of(path), reference.get(path))
            && r != hash
        {
            modules.insert(m.to_string());
        }
    }
    let mut out = BTreeMap::new();
    for m in modules {
        let parts = |side: &BTreeMap<String, String>| -> Option<Vec<(Part, PathBuf)>> {
            Part::DATA
                .into_iter()
                .filter_map(|part| side.get(&part.name(&m)).map(|h| (part, h)))
                .map(|(part, h)| get(store, h).map(|p| (part, p)))
                .collect()
        };
        let same_parts = Part::DATA.iter().all(|part| {
            let p = part.name(&m);
            reference.contains_key(&p) == slean.contains_key(&p)
        });
        if !same_parts {
            continue;
        }
        let verdict = match (parts(reference), parts(slean)) {
            (Some(r), Some(s)) => match open(&r, &s) {
                Ok(same) => Verdict::Equivalent(same),
                Err(e) => Verdict::Different(e),
            },
            _ => Verdict::Unknown,
        };
        out.insert(m, verdict);
    }
    out
}

/// spec 001 DEC-9: two modules' IR declarations, decoded from their `.olean` (`Lean.IR.declMapExt`,
/// where a module without the module system keeps them), the same up to the renumbering
/// (`crate::ir_equiv`).
pub fn ir_same(a: &slean_olean::image::Image, b: &slean_olean::image::Image) -> bool {
    match (
        slean_ir::load::decode_module(a),
        slean_ir::load::decode_module(b),
    ) {
        (Ok(x), Ok(y)) => crate::ir_equiv::equivalent(&x, &y).is_ok(),
        _ => false,
    }
}

/// Opens both sides' modules from their kept parts and checks them with `slean_olean::equiv`.
pub fn equivalent_parts(
    reference: &[(Part, PathBuf)],
    slean: &[(Part, PathBuf)],
) -> Result<Same, String> {
    let tmp = std::env::temp_dir().join(format!(
        "slean-oracle-equiv-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let open = |side: &str, parts: &[(Part, PathBuf)]| {
        let d = tmp.join(side);
        std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
        for (part, src) in parts {
            let dst = part.at(d.join("M"));
            let _ = std::fs::remove_file(&dst);
            if std::fs::hard_link(src, &dst).is_err() {
                std::fs::copy(src, &dst).map_err(|e| e.to_string())?;
            }
        }
        slean_olean::image::Image::open_module(&d.join("M.olean")).map_err(|e| e.to_string())
    };
    let verdict = open("reference", reference).and_then(|a| {
        let b = open("slean", slean)?;
        slean_olean::equiv::equivalent_with(&a, &b, &ir_same)
            .map(|e| Same {
                explained: e.explained(),
                proofs: e.proofs_differ.iter().map(ToString::to_string).collect(),
            })
            .map_err(|e| e.to_string())
    });
    let _ = std::fs::remove_dir_all(&tmp);
    verdict
}

#[cfg(test)]
mod tests {
    use super::*;

    fn store() -> PathBuf {
        let d =
            std::env::temp_dir().join(format!("slean-oracle-olean-store-{}", std::process::id()));
        set_dir(d.clone());
        DIR.get().cloned().unwrap_or(d)
    }

    fn map(entries: &[(&str, &str)]) -> BTreeMap<String, String> {
        entries
            .iter()
            .map(|(p, h)| (p.to_string(), h.to_string()))
            .collect()
    }

    /// spec 040 FR58: an `.olean` part whose bytes differ is no difference when the module opens
    /// as the reference's, a difference naming why when it does not, and one asking for another
    /// run when a side's parts were not kept; `.ilean` and other outputs still compare byte for
    /// byte (positive control: identical outputs differ nowhere).
    #[test]
    fn differing_olean_parts_are_compared_as_modules() {
        let st = store();
        for h in ["aa01", "aa02", "aa03", "aa04"] {
            put(h, h.as_bytes());
        }
        let reference = map(&[
            ("lib/A.olean", "aa01"),
            ("lib/A.olean.server", "aa03"),
            ("lib/A.ilean", "i1"),
        ]);
        let slean = map(&[
            ("lib/A.olean", "aa02"),
            ("lib/A.olean.server", "aa04"),
            ("lib/A.ilean", "i2"),
        ]);
        let same = |_: &[(Part, PathBuf)], _: &[(Part, PathBuf)]| Ok(Same::default());
        let other = |_: &[(Part, PathBuf)], _: &[(Part, PathBuf)]| Err("decl x's type".to_string());
        let d =
            crate::corpus::artifact_differences_with(&reference, &slean, Some(&st), &same).differ;
        assert_eq!(d, ["lib/A.ilean: bytes differ"]);
        // spec 028 DEC-9: an explained module is no difference, and its explanation is kept.
        let explained = |_: &[(Part, PathBuf)], _: &[(Part, PathBuf)]| {
            Ok(Same {
                explained: Some("certificates".into()),
                ..Same::default()
            })
        };
        let e = crate::corpus::artifact_differences_with(&reference, &slean, Some(&st), &explained);
        assert_eq!(e.differ, ["lib/A.ilean: bytes differ"]);
        assert_eq!(e.explained, ["lib/A: certificates"]);
        let d =
            crate::corpus::artifact_differences_with(&reference, &slean, Some(&st), &other).differ;
        assert!(
            d.iter().any(|l| l.starts_with(
                "lib/A.olean: bytes differ, and the module is not the reference's: decl x's type"
            )),
            "{d:?}"
        );
        let unkept = map(&[
            ("lib/A.olean", "ffff"),
            ("lib/A.olean.server", "aa04"),
            ("lib/A.ilean", "i1"),
        ]);
        let d =
            crate::corpus::artifact_differences_with(&reference, &unkept, Some(&st), &same).differ;
        assert_eq!(d.len(), 2, "{d:?}");
        assert!(
            d.iter().all(|l| l.ends_with(crate::corpus::NOT_COMPARED)),
            "{d:?}"
        );
        // An `.ir` whose copy was not kept asks for another run too; its `.ir.sig` is bytes alone.
        let ir = |h: &str| map(&[("lib/A.ir", h), ("lib/A.ir.sig", "aa01")]);
        let d =
            crate::corpus::artifact_differences_with(&ir("fffe"), &ir("aa02"), Some(&st), &same)
                .differ;
        assert_eq!(
            d,
            [format!(
                "lib/A.ir: bytes differ {}",
                crate::corpus::NOT_COMPARED
            )]
        );
        assert!(
            crate::corpus::artifact_differences_with(&reference, &reference, Some(&st), &other)
                .differ
                .is_empty()
        );
    }

    /// spec 028 DEC-9, spec 040 FR58: a module whose only difference is a bv_decide certificate's
    /// literal is explained (the explanation names it), and a module with any other change, also
    /// next to that one, still differs (slean-olean's tests/data/equiv/Cert.lean.txt).
    #[test]
    fn certificate_literals_are_explained_other_changes_still_differ() {
        let data =
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../slean-olean/tests/data/equiv");
        let dir = std::env::temp_dir().join(format!("slean-oracle-cert-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        // (files of its own release for every branch's tests: spec 017 FR2)
        let part = |name: &str| {
            let mut bytes = std::fs::read(data.join(name)).unwrap();
            bytes[40..80].copy_from_slice(slean_base::lean_release::GITHASH.as_bytes());
            let to = dir.join(name);
            std::fs::write(&to, bytes).unwrap();
            vec![(Part::Olean, to)]
        };
        let v = equivalent_parts(&part("cert_a.olean"), &part("cert_b.olean"));
        assert!(
            matches!(&v, Ok(Same { explained: Some(why), .. }) if why.contains("t._cert_def_1_2") && why.contains("DEC-9")),
            "{v:?}"
        );
        assert_eq!(
            equivalent_parts(&part("cert_a.olean"), &part("cert_a.olean")),
            Ok(Same::default())
        );
        for (other, why) in [
            ("cert_other.olean", "declaration t"),
            ("cert_both.olean", "declaration t"),
            ("cert_type.olean", "the modules differ"),
        ] {
            let v = equivalent_parts(&part("cert_a.olean"), &part(other));
            assert!(matches!(&v, Err(e) if e.contains(why)), "{other}: {v:?}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR58: the kept parts of a module open as one (positive control: a stock module
    /// against itself is equivalent).
    #[test]
    fn kept_parts_open_as_a_module() {
        let Some(sysroot) = slean_test_env::stock_lean() else {
            return;
        };
        let base = sysroot.join("lib/lean/Init/Prelude");
        let parts: Vec<(Part, PathBuf)> = Part::DATA
            .iter()
            .map(|part| (*part, part.at(&base)))
            .filter(|(_, p)| p.is_file())
            .collect();
        assert!(parts.len() > 1, "{parts:?}");
        assert_eq!(equivalent_parts(&parts, &parts), Ok(Same::default()));
    }
}
