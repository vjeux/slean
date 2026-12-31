//! spec 040 FR7: what a run wrote, as it's put down to be compared and kept: the build outputs of a directory, each by its hash, those that a
//! `.slean` holds among them.
//!
//! The text of this file is part of the key of every kept run ([`crate::corpus::harness_key`]): one put down in another way is made again, and never
//! compared with one of today's. (Dec 23 to 27, 2026: a number stood for it, to be raised by hand, and three changes hadn't raised it.) So nothing else
//! stands here, and its tests are corpus.rs' own.

use slean_base::part::Part;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// The build outputs compared byte for byte (the .olean bytes the writer produces are part of the results
/// bar).
const COMPARED: [Part; 6] = [
    Part::Olean,
    Part::Server,
    Part::Private,
    Part::Ilean,
    Part::Ir,
    Part::IrSig,
];

/// When each build output of a directory was written, and its size. Asked before a step runs, it says what the
/// step writes ([`collect_artifacts`]), however shortly before it another one wrote.
pub type Written = std::collections::HashMap<PathBuf, (std::time::SystemTime, u64)>;

/// The build outputs that are under `dir` now, of those whose file name starts with `stem` (all of them when
/// `stem` is empty).
pub fn written(dir: &Path, stem: &str) -> Written {
    let mut out = Written::new();
    each_output(dir, stem, &mut |p, at| {
        out.insert(p, at);
    });
    out
}

/// Every build output under `dir` whose file name starts with `stem`, with when it was written and its size.
/// Directories named `.git` are skipped.
fn each_output(
    dir: &Path,
    stem: &str,
    each: &mut dyn FnMut(PathBuf, (std::time::SystemTime, u64)),
) {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let p = e.path();
        let Ok(ft) = e.file_type() else { continue };
        if ft.is_dir() {
            if e.file_name() != ".git" {
                each_output(&p, stem, each);
            }
            continue;
        }
        let name = e.file_name().to_string_lossy().to_string();
        let output = Part::split(&name)
            .is_some_and(|(_, part)| part == Part::Slean || COMPARED.contains(&part));
        if output
            && name.starts_with(stem)
            && let Ok(m) = e.metadata()
            && let Ok(at) = m.modified()
        {
            each(p, (at, m.len()));
        }
    }
}

/// The build outputs under `dir` written since it had those of `before` ([`written`]), of those whose file name
/// starts with `stem` (all of them when `stem` is empty): relative path → hash of the bytes, each
/// occurrence of `rewrite.0` replaced by `rewrite.1` (the same length) first. A module's native `.slean` file
/// counts as the part files it holds (spec 040 FR52).
pub fn collect_artifacts(
    dir: &Path,
    before: &Written,
    stem: &str,
    rewrite: Option<(&[u8], &[u8])>,
) -> BTreeMap<String, String> {
    collect_artifacts_with(dir, before, stem, rewrite, &slean_parts)
}

/// The part files a module's own `.slean` file holds, a module pack, each with its bytes (spec 017 FR45).
fn slean_parts(path: &Path) -> Result<Vec<(Part, Vec<u8>)>, String> {
    let held = slean_pack::held::Held::Own(path.to_path_buf());
    let mut parts = slean_pack::held::module_files(&held)?;
    // spec 017 FR62: and its `.ilean`, which a native build keeps in it.
    if let Some(ilean) = slean_pack::ilean::of_module_pack(path) {
        parts.push((Part::Ilean, ilean));
    }
    Ok(parts)
}

/// What stands for the bytes of a `.slean` that this oracle cannot read: one that a slean of another commit
/// wrote, as a rule. Every part it holds is then "written by the reference only".
pub(crate) const UNREADABLE: &str = "unreadable .slean";

/// [`collect_artifacts`] with the `.slean` expander given.
pub(crate) fn collect_artifacts_with(
    dir: &Path,
    before: &Written,
    stem: &str,
    rewrite: Option<(&[u8], &[u8])>,
    expand: &dyn Fn(&Path) -> Result<Vec<(Part, Vec<u8>)>, String>,
) -> BTreeMap<String, String> {
    // spec 040 FR58: an `.olean` part is also kept under its hash, to be opened as a module
    // when the other side's bytes differ.
    let hash = |key: &str, mut bytes: Vec<u8>| {
        if let Some((from, to)) = rewrite {
            replace_bytes(&mut bytes, from, to);
        }
        let hex = crate::hash::bytes(&bytes).hex();
        if crate::olean_store::module_of(key).is_some() || crate::olean_store::is_ir(key) {
            crate::olean_store::put(&hex, &bytes);
        }
        hex
    };
    let mut out = BTreeMap::new();
    each_output(dir, stem, &mut |p, at| {
        if before.get(&p) == Some(&at) {
            return;
        }
        let rel = p.strip_prefix(dir).unwrap_or(&p);
        let rel = rel.to_string_lossy().to_string();
        let Some((base, Part::Slean)) = Part::split(&rel) else {
            // (spec 017 FR46: a pack that `leanir` wrote counts as the file it stands for)
            let bytes = match slean_pack::adapter::holds_code(&p) {
                true => slean_pack::adapter::held_part_file(&p),
                false => std::fs::read(&p).ok(),
            };
            if let Some(bytes) = bytes {
                let h = hash(&rel, bytes);
                out.insert(rel, h);
            }
            return;
        };
        // spec 040 FR52: the parts the reference writes as files of their own, compared
        // as if slean had written them; the `.slean` itself is no output of the reference, and one that
        // says that there's no such module stands for no file.
        if slean_pack::held::says_none(&p) {
            return;
        }
        match expand(&p) {
            Ok(parts) => {
                for (part, bytes) in parts {
                    if COMPARED.contains(&part) {
                        let key = part.name(base);
                        let h = hash(&key, bytes);
                        out.insert(key, h);
                    }
                }
            }
            Err(why) => {
                out.insert(rel, format!("{UNREADABLE}: {why}"));
            }
        }
    });
    out
}

/// Replaces each occurrence of `from` by `to` (the same length) in place.
fn replace_bytes(bytes: &mut [u8], from: &[u8], to: &[u8]) {
    if from.is_empty() || from.len() != to.len() || from == to {
        return;
    }
    let mut i = 0;
    while i + from.len() <= bytes.len() {
        if &bytes[i..i + from.len()] == from {
            bytes[i..i + from.len()].copy_from_slice(to);
            i += from.len();
        } else {
            i += 1;
        }
    }
}
