//! Integration tests against the reference Lean toolchain's own .olean files
//! (`$LEAN_SYSROOT`, else `lean --print-prefix`; CI installs Lean v4.36.0).

use slean_olean::closure::{SearchPath, find_oleans, mod_name, mod_name_string, open_closure};
use slean_olean::decode::{ConstantInfo, Decoder};
use slean_olean::image::check_child;
use slean_olean::term::TermsSink;
use slean_olean::{Image, ModuleData, Ptr};
use slean_term::{Store, Terms};
use std::path::PathBuf;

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
    let lib = root.join("lib").join("lean");
    assert!(
        lib.join("Init.olean").is_file(),
        "no Init.olean in {}",
        lib.display()
    );
    lib
}

#[test]
fn headers_are_lean_4_36_0() {
    let img = Image::open_module(&lib_lean().join("Init/Prelude.olean")).unwrap();
    assert_eq!(
        img.parts().len(),
        3,
        ".olean, .olean.server, .olean.private"
    );
    for p in img.parts() {
        assert_eq!(p.header().lean_version, "4.36.0");
        assert!(p.header().gmp());
    }
}

/// Walk every object of a module chain in address order: sizes add up to each part's end and
/// every pointer goes backwards to an object start.
#[test]
fn object_walk_invariants() {
    let lib = lib_lean();
    for m in ["Init/Prelude.olean", "Init/Core.olean", "Lean/Expr.olean"] {
        let img = Image::open_module(&lib.join(m)).unwrap();
        let mut starts = std::collections::HashSet::new();
        for part in img.parts() {
            let range = part.object_range();
            let mut addr = range.start;
            while addr < range.end {
                let o = img.obj(Ptr(addr)).unwrap();
                for c in o.children() {
                    check_child(o.ptr, c).unwrap();
                    assert!(c.is_scalar() || starts.contains(&c.0), "{m}: {c:?}");
                }
                starts.insert(addr);
                addr += o.aligned_size() as u64;
            }
            assert_eq!(addr, range.end, "{m}: objects end at the part's end");
            img.obj(part.root()).unwrap();
        }
    }
}

/// Every module under `Init/Data/Nat` decodes (all constants, into one shared store). The whole
/// library and Mathlib are checked with `slean-olean bench` at milestones (debug builds are
/// too slow for all of it in CI).
#[test]
fn decode_init_data_nat() {
    let lib = lib_lean();
    let files = find_oleans(&lib.join("Init/Data/Nat")).unwrap();
    assert!(files.len() > 20, "{} modules", files.len());
    let store = Store::new();
    let mut b = store.builder();
    let mut consts = 0;
    for f in &files {
        let img = Image::open_module(f).unwrap();
        let md = ModuleData::read(&img, img.root()).unwrap();
        let mut sink = TermsSink(&mut b);
        let mut dec = Decoder::new(&img, &mut sink);
        for &c in &md.constants {
            dec.constant(c)
                .unwrap_or_else(|e| panic!("{}: {e}", f.display()));
            consts += 1;
        }
    }
    assert!(consts > 3_000, "{consts} constants");
}

#[test]
fn prelude_contents() {
    let img = Image::open_module(&lib_lean().join("Init/Prelude.olean")).unwrap();
    let md = ModuleData::read(&img, img.root()).unwrap();
    assert!(md.is_module);
    assert!(md.imports.is_empty());
    assert!(md.entries_of(&img, "Lean.IR.declMapExt").unwrap().is_some());
    let store = Store::new();
    let mut b = store.builder();
    let mut sink = TermsSink(&mut b);
    let mut dec = Decoder::new(&img, &mut sink);
    let mut found = 0;
    for &c in &md.constants {
        let ci = dec.constant(c).unwrap();
        match ci {
            ConstantInfo::Induct {
                ref cv,
                num_params,
                ref ctors,
                is_rec,
                ..
            } if dec.sink.0.name_to_string(cv.name) == "Nat" => {
                assert_eq!(num_params, 0);
                assert!(is_rec);
                let ctors: Vec<_> = ctors
                    .iter()
                    .map(|n| dec.sink.0.name_to_string(*n))
                    .collect();
                assert_eq!(ctors, ["Nat.zero", "Nat.succ"]);
                found += 1;
            }
            ConstantInfo::Quot { ref cv, .. } if dec.sink.0.name_to_string(cv.name) == "Quot" => {
                found += 1;
            }
            _ => {}
        }
    }
    assert_eq!(found, 2);
}

/// Lean orders a closure depth-first, each module after its imports.
#[test]
fn closure_order() {
    let lib = lib_lean();
    let closure = open_closure(&SearchPath::new(vec![lib]), &[mod_name("Init")]).unwrap();
    let names: Vec<String> = closure.iter().map(|m| mod_name_string(&m.name)).collect();
    assert_eq!(names.first().map(String::as_str), Some("Init.Prelude"));
    assert_eq!(names.last().map(String::as_str), Some("Init"));
    let pos: std::collections::HashMap<&str, usize> = names
        .iter()
        .enumerate()
        .map(|(i, n)| (n.as_str(), i))
        .collect();
    for (i, m) in closure.iter().enumerate() {
        for imp in slean_olean::closure::imports_of(&m.image, &m.data).unwrap() {
            assert!(
                pos[mod_name_string(&imp).as_str()] < i,
                "{} imports later module",
                names[i]
            );
        }
    }
}

/// Re-compacting a module chain with slean's writer reproduces the files byte for byte.
#[test]
fn recompact_is_byte_identical() {
    let lib = lib_lean();
    for m in [
        "Init/Prelude.olean",
        "Init/Core.olean",
        "Init/Data/Nat/Basic.olean",
    ] {
        let img = Image::open_module(&lib.join(m)).unwrap();
        let out = slean_olean::writer::recompact(&img).unwrap();
        for (part, new) in img.parts().iter().zip(&out) {
            assert!(part.bytes() == new.as_slice(), "{}", part.path().display());
        }
    }
}

/// Decoding every constant into slean-term and encoding it back (computed fields included)
/// reproduces the files, up to the identity of equal bignums, which hash-consing erases.
#[test]
fn typed_round_trip_is_byte_identical() {
    let lib = lib_lean();
    for m in [
        "Init/Prelude.olean",
        "Init/Core.olean",
        "Init/GrindInstances/Ring/UInt.olean",
        "Lean/Expr.olean",
    ] {
        let img = Image::open_module(&lib.join(m)).unwrap();
        let out = slean_olean::encode::roundtrip_constants(&img).unwrap();
        let reference = slean_olean::writer::recompact_with(&img, true).unwrap();
        for ((part, new), r) in img.parts().iter().zip(&out).zip(&reference) {
            assert!(r == new, "{}", part.path().display());
        }
    }
}
