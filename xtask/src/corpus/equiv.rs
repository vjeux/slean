//! Equivalent modules (spec 041 FR22, spec 001 DEC-7): a module's `.olean`, `.olean.server` and
//! `.olean.private` need not be byte-identical to the reference's, only the same module but for
//! theorem proofs (`slean_olean::equiv`). Their bytes are compared first; a module whose parts
//! differ is opened on both sides and accepted when equivalent, together with its parts' `.hash`
//! files and its `.trace`, which record those bytes. `.ilean`, `.ir` and the rest stay compared
//! byte for byte.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// A module's files that record its `.olean` parts' bytes, by suffix after the module's path.
const PART_FILES: &[&str] = &[
    ".olean",
    ".olean.server",
    ".olean.private",
    ".olean.hash",
    ".olean.server.hash",
    ".olean.private.hash",
    ".trace",
];

/// What [`accept_equivalent`] found: slean's outputs with the accepted modules' part files set
/// to the reference's hashes, the accepted modules (with how many theorem proofs differ), and
/// the modules that are not equivalent (with the first difference).
pub struct Accepted {
    pub outputs: BTreeMap<String, String>,
    pub equivalent: Vec<(String, usize)>,
    pub not_equivalent: Vec<(String, String)>,
}

/// The modules (output paths without `.olean`) one of whose `.olean` parts differs.
fn differing_modules(
    reference: &BTreeMap<String, String>,
    slean: &BTreeMap<String, String>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for (path, hash) in slean {
        if reference.get(path).is_none_or(|h| h == hash) {
            continue;
        }
        if let Some(m) = [".olean", ".olean.server", ".olean.private"]
            .iter()
            .find_map(|ext| path.strip_suffix(ext))
        {
            out.insert(m.to_string());
        }
    }
    out
}

/// Accepts the byte differences of the modules whose `.olean` parts are equivalent, reading both
/// sides' parts from their kept trees (`None`, or a tree that is gone, accepts nothing).
pub fn accept_equivalent(
    reference: &BTreeMap<String, String>,
    slean: &BTreeMap<String, String>,
    reference_tree: Option<&Path>,
    slean_tree: Option<&Path>,
) -> Accepted {
    let mut out = Accepted {
        outputs: slean.clone(),
        equivalent: vec![],
        not_equivalent: vec![],
    };
    let (Some(rt), Some(st)) = (
        reference_tree.filter(|t| t.is_dir()),
        slean_tree.filter(|t| t.is_dir()),
    ) else {
        return out;
    };
    for module in differing_modules(reference, slean) {
        let olean = format!("{module}.olean");
        let open = |tree: &Path| {
            slean_olean::image::Image::open_module(&tree.join(&olean)).map_err(|e| e.to_string())
        };
        let verdict = open(rt).and_then(|a| {
            let b = open(st)?;
            slean_olean::equiv::equivalent(&a, &b).map_err(|e| e.to_string())
        });
        match verdict {
            Ok(e) => {
                for suffix in PART_FILES {
                    let path = format!("{module}{suffix}");
                    if let (Some(h), Some(mine)) =
                        (reference.get(&path), out.outputs.get_mut(&path))
                    {
                        *mine = h.clone();
                    }
                }
                out.equivalent.push((module, e.proofs_differ.len()));
            }
            Err(e) => out.not_equivalent.push((module, e)),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 041 FR22: only modules whose `.olean` parts differ are opened; a tree that is gone
    /// accepts nothing, and a module that cannot be read is reported, never accepted.
    #[test]
    fn only_modules_with_differing_parts_are_checked() {
        let map = |v: &[(&str, &str)]| -> BTreeMap<String, String> {
            v.iter()
                .map(|(k, h)| (k.to_string(), h.to_string()))
                .collect()
        };
        let r = map(&[
            ("lib/A.olean", "1"),
            ("lib/A.olean.private", "2"),
            ("lib/A.trace", "3"),
            ("lib/A.ilean", "4"),
            ("lib/B.olean", "5"),
            ("lib/C.ilean", "6"),
        ]);
        let s = map(&[
            ("lib/A.olean", "1"),
            ("lib/A.olean.private", "9"),
            ("lib/A.trace", "8"),
            ("lib/A.ilean", "4"),
            ("lib/B.olean", "5"),
            ("lib/C.ilean", "7"),
        ]);
        let mods: Vec<String> = differing_modules(&r, &s).into_iter().collect();
        assert_eq!(mods, ["lib/A"]);
        // No trees: nothing is accepted, the outputs come back as they were.
        let a = accept_equivalent(&r, &s, None, None);
        assert_eq!(a.outputs, s);
        assert!(a.equivalent.is_empty() && a.not_equivalent.is_empty());
        // Trees without the module's files: reported as not equivalent, not accepted.
        let dir = std::env::temp_dir().join(format!("corpus-equiv-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("r")).unwrap();
        std::fs::create_dir_all(dir.join("s")).unwrap();
        let a = accept_equivalent(&r, &s, Some(&dir.join("r")), Some(&dir.join("s")));
        assert_eq!(a.outputs, s);
        assert_eq!(a.not_equivalent.len(), 1);
        assert_eq!(a.not_equivalent[0].0, "lib/A");
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
