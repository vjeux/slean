//! spec 036 FR4: v4.37's per-module constant tries (`ModuleData.constTrie?`/`extraConstTrie?`,
//! built by Lean's `ModuleData.setupTries` when it wrote the files) as lean-containers walks them:
//! every module of the reference toolchain's `Init`, read with slean-olean-abi's format-4 reader
//! through slean-env's `readModuleDataParts`, finds each of its constants (the same object as
//! `constants[i]`) and each extra constant name, and misses a name it does not declare. Runs on a
//! v4.37 build with LEAN_SYSROOT on the v4.37 toolchain; elsewhere it is compiled out.

use lean_obj::{LArray, LString, Value};
use lean_types::ProdApi as _;
use lean_types::containers::OptionApi as _;
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::lean::environment::ModuleDataApi as _;
use slean_rt::lean::*;
use std::ffi::CStr;
use std::path::{Path, PathBuf};
use std::sync::Once;

fn init() {
    static INIT: Once = Once::new();
    // SAFETY: initializes slean-rt once for the test process.
    INIT.call_once(|| unsafe { lean_initialize_runtime_module() });
}

fn lib_lean() -> PathBuf {
    let root = match std::env::var_os("LEAN_SYSROOT") {
        Some(p) => PathBuf::from(p),
        None => {
            let out = std::process::Command::new("lean")
                .arg("--print-prefix")
                .output()
                .expect("Lean toolchain not found: set LEAN_SYSROOT or put `lean` on PATH");
            PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
        }
    };
    root.join("lib").join("lean")
}

/// The `.olean` files under `dir`, recursively, sorted.
fn oleans(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            oleans(&p, out);
        } else if p.extension().is_some_and(|e| e == "olean") {
            out.push(p);
        }
    }
}

/// The part files of a module, in chain order.
fn parts(base: &Path) -> Vec<PathBuf> {
    let mut v = vec![base.to_path_buf()];
    for ext in ["olean.server", "olean.private"] {
        let p = base.with_extension(ext);
        if p.exists() {
            v.push(p);
        }
    }
    v
}

#[test]
fn v4_37_const_tries_find_every_constant() {
    use slean_rt::containers::const_trie::trie_find;
    init();
    let mut files = Vec::new();
    oleans(&lib_lean().join("Init"), &mut files);
    assert!(!files.is_empty(), "no Init .olean files under LEAN_SYSROOT");
    let (mut found, mut extra, mut parts_read, mut missed) = (0usize, 0usize, 0usize, 0usize);
    let mut other_module_name: Option<Name> = None;
    // Keep the region readers linked (the test refers to them only through slean-env).
    let _ = slean_olean_abi::externs::lean_compacted_region_read;
    for f in &files {
        let names: Vec<FilePath> = parts(f)
            .iter()
            .map(|p| FilePath::mk(LString::new(p.to_str().unwrap())))
            .collect();
        let mut next_other: Option<Name> = None;
        let read = slean_lean::env::module_data::read_module_data_parts(&LArray::from_vec(names))
            .unwrap_or_else(|e| panic!("{}: {:?}", f.display(), e.as_obj()));
        for part in read.iter() {
            let md = part.fst();
            parts_read += 1;
            let trie = md
                .const_trie_q()
                .get()
                .unwrap_or_else(|| panic!("{}: a part without its constTrie?", f.display()));
            for (n, c) in md.const_names().iter().zip(md.constants().iter()) {
                let v = trie_find(trie.as_obj(), n)
                    .unwrap_or_else(|| panic!("{}: {n:?} not in its trie", f.display()));
                assert!(
                    v.ptr_eq(c.as_obj()),
                    "{}: {n:?} found another constant",
                    f.display()
                );
                found += 1;
            }
            let etrie = md
                .extra_const_trie_q()
                .get()
                .unwrap_or_else(|| panic!("{}: a part without its extraConstTrie?", f.display()));
            for n in md.extra_const_names().iter() {
                assert!(
                    trie_find(etrie.as_obj(), n).is_some(),
                    "{}: extra {n:?}",
                    f.display()
                );
                extra += 1;
            }
            // A name the module does not declare, another module's constant (positive control
            // for the hits).
            if let Some(other) = &other_module_name {
                assert!(
                    trie_find(trie.as_obj(), other).is_none(),
                    "{}: found {other:?}, declared elsewhere",
                    f.display()
                );
                missed += 1;
            }
            if let Some(n) = md.const_names().iter().next() {
                next_other = Some(n.clone());
            }
        }
        if next_other.is_some() {
            other_module_name = next_other;
        }
    }
    eprintln!(
        "{} modules, {parts_read} parts: {found} constants and {extra} extra names found in their tries, {missed} other modules' names missed",
        files.len()
    );
    assert!(found > 10_000, "only {found} constants checked");
}

/// Whether two constant prefix trees (`ConstTrie α` objects) are the same tree: each node's
/// shape (`leaf`, `inner`, `node`), key (`Name` equality), value (the same object) and children,
/// in order.
fn same_trie(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
    use slean_rt::containers::key::Key as _;
    let children = |t: &lean_obj::Obj| -> Vec<lean_obj::Obj> {
        let c = t.ctor().expect("a ConstTrie");
        match c.tag() {
            0 => Vec::new(),
            1 => LArray::<lean_obj::Obj>::cast_ref(c.field(1))
                .as_slice()
                .to_vec(),
            _ => LArray::<lean_obj::Obj>::cast_ref(c.field(2))
                .as_slice()
                .to_vec(),
        }
    };
    let (ca, cb) = (
        a.ctor().expect("a ConstTrie"),
        b.ctor().expect("a ConstTrie"),
    );
    let (xs, ys) = (children(a), children(b));
    ca.tag() == cb.tag()
        && Name::cast_ref(ca.field(0)).key_eq(Name::cast_ref(cb.field(0)))
        && (ca.tag() == 1 || ca.field(1).ptr_eq(cb.field(1)))
        && xs.len() == ys.len()
        && xs.iter().zip(&ys).all(|(x, y)| same_trie(x, y))
}

/// spec 017 FR2: slean's `ConstTrie.ofArrays` and `ofNames` build, from a part's constant names
/// and constants, the very trees stock Lean v4.37 stored in it (`ModuleData.setupTries`): the same
/// nodes, keys and values, each node's children in the same order (Lean's `qsort` by key hash,
/// equal hashes included), for every part of every `Init` module.
#[test]
fn v4_37_const_tries_are_built_as_lean_builds_them() {
    use slean_lean::env::const_trie::{of_arrays, of_names};
    init();
    let mut files = Vec::new();
    oleans(&lib_lean().join("Init"), &mut files);
    assert!(!files.is_empty(), "no Init .olean files under LEAN_SYSROOT");
    let mut parts_checked = 0usize;
    for f in &files {
        let names: Vec<FilePath> = parts(f)
            .iter()
            .map(|p| FilePath::mk(LString::new(p.to_str().unwrap())))
            .collect();
        let read = slean_lean::env::module_data::read_module_data_parts(&LArray::from_vec(names))
            .unwrap_or_else(|e| panic!("{}: {:?}", f.display(), e.as_obj()));
        for part in read.iter() {
            let md = part.fst();
            let objs = |a: &lean_obj::Obj| LArray::<lean_obj::Obj>::cast_ref(a).as_slice().to_vec();
            let built = of_arrays(
                &objs(md.const_names().as_obj()),
                &objs(md.constants().as_obj()),
            );
            let stored = md.const_trie_q().get().expect("constTrie?");
            assert!(
                same_trie(&built, stored.as_obj()),
                "{}: constTrie?",
                f.display()
            );
            let built = of_names(&objs(md.extra_const_names().as_obj()));
            let stored = md.extra_const_trie_q().get().expect("extraConstTrie?");
            assert!(
                same_trie(&built, stored.as_obj()),
                "{}: extraConstTrie?",
                f.display()
            );
            parts_checked += 1;
        }
    }
    assert!(parts_checked > 100, "only {parts_checked} parts checked");
}
