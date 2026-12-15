//! spec 010 FR32: the object core's `#[inline]` attributes sit on the functions they were written
//! for. An attribute line followed by a doc comment means an item was inserted between an attribute
//! and its function, which then lost it: `Obj::freeze_persistent` was inserted between
//! `#[inline(always)]` and `Obj::is_scalar` (Dec 14), and `is_scalar`, out of line, took 4% of
//! `lean`'s startup (+6% instructions). Reads the sources of lean-obj and slean-rt-core.

use std::path::{Path, PathBuf};

/// The `.rs` files under `dir`, recursively.
fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() {
            rust_files(&p, out);
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

/// spec 010 FR32: no `#[inline]` attribute line is followed by a doc comment, in lean-obj's and
/// slean-rt-core's sources (doc comments come first, then attributes, then the function).
#[test]
fn inline_attributes_sit_on_their_functions() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = vec![];
    rust_files(&root.join("src"), &mut files);
    rust_files(&root.join("../slean-rt-core/src"), &mut files);
    assert!(files.len() > 10, "the sources were found");
    let mut bad = vec![];
    for f in &files {
        let text = std::fs::read_to_string(f).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        for (i, w) in lines.windows(2).enumerate() {
            if w[0].trim_start().starts_with("#[inline") && w[1].trim_start().starts_with("///") {
                bad.push(format!("{}:{}", f.display(), i + 1));
            }
        }
    }
    assert!(
        bad.is_empty(),
        "an #[inline] attribute followed by a doc comment (an item inserted between the attribute and its function): {}",
        bad.join(", ")
    );
}
