//! The proof tier's layouts (spec 017 FR37): proofs inline, in a companion file, compressed in
//! blocks, or left out, from the reference toolchain's .olean files.

use slean_db::proofs::kind;
use slean_db::{BuildOptions, Built, Db, Error, ProofsMode, build_with, format, relayout};
use slean_olean::closure::{SearchPath, mod_name};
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
    root.join("lib").join("lean")
}

fn built(root: &str, proofs: ProofsMode, block_size: usize) -> Built {
    let search = SearchPath::new(vec![lib_lean()]);
    build_with(
        &search,
        &[mod_name(root)],
        BuildOptions {
            proofs,
            block_size,
            values: false,
        },
    )
    .unwrap()
}

/// Write `b` to a fresh directory as `db.sleandb` (and its companion), returning the path.
fn write(b: &Built, name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "slean-db-proof-tiers-{}-{name}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("db.sleandb");
    std::fs::write(&path, &b.main).unwrap();
    if let Some(p) = &b.proofs {
        std::fs::write(Db::companion_path(&path), p).unwrap();
    }
    path
}

/// The sections of the interface tier (everything but the proof tier's), as their ids, sizes and
/// hashes.
fn interface_sections(db: &Db) -> Vec<(&'static str, usize, String)> {
    let proof = [
        format::sec::PROOF_META,
        format::sec::PROOF_OFFSETS,
        format::sec::PROOFS,
        format::sec::PROOF_BLOCKS,
        format::sec::PROOFS_Z,
    ];
    let mut v: Vec<(u32, &'static str, usize, String)> = db
        .sections()
        .iter()
        .filter(|(id, _)| !proof.contains(id))
        .map(|(id, _)| {
            let b = db.section_bytes(*id).unwrap();
            (
                *id,
                format::section_name(*id),
                b.len(),
                blake3::hash(b).to_hex().to_string(),
            )
        })
        .collect();
    v.sort_by_key(|s| s.0);
    v.into_iter().map(|(_, n, l, h)| (n, l, h)).collect()
}

/// Every proof's blob.
fn blobs(db: &Db) -> Vec<Vec<u8>> {
    (0..db.num_proofs() as u32)
        .map(|i| db.proof_blob(i).unwrap().to_vec())
        .collect()
}

/// spec 017 FR37: one build laid out every way (interface only, companion file plain or in zstd
/// blocks, inline in zstd blocks): the interface sections are byte-identical to the full
/// database's and every lookup agrees; a proof asked of an interface-only database, or of one
/// whose companion file is not attached, is the typed `Error::NoProofs`; attached, the companion
/// file gives every proof's blob byte for byte; and the companion file of another build (or of
/// another closure) is refused, as is any companion file for an interface-only database.
#[test]
fn interface_and_proof_tiers_resolve_like_one_database() {
    let full = built("Init.Core", ProofsMode::Inline, 0);
    let full_db = Db::from_vec(full.main.clone()).unwrap();
    assert_eq!(full_db.proof_meta.kind, kind::INLINE);
    assert!(full_db.num_proofs() > 100);
    let expected = interface_sections(&full_db);
    let full_blobs = blobs(&full_db);
    let full_env = full_db.env(&full_db.roots());
    let thm = full_db.name_id("Nat.lt_irrefl").unwrap();
    let c = full_env.find(&full_db, thm).unwrap().unwrap();
    let layouts = [
        ("omit", ProofsMode::Omit, 0),
        ("companion", ProofsMode::Companion, 0),
        ("companion-zstd", ProofsMode::Companion, 16 * 1024),
        ("inline-zstd", ProofsMode::Inline, 16 * 1024),
    ];
    let mut paths = Vec::new();
    for (name, mode, block_size) in layouts {
        let b = relayout(
            &full_db,
            BuildOptions {
                proofs: mode,
                block_size,
                values: false,
            },
        )
        .unwrap();
        assert_eq!(b.proofs.is_some(), mode == ProofsMode::Companion, "{name}");
        let path = write(&b, name);
        let db = Db::open(&path).unwrap();
        assert_eq!(
            interface_sections(&db),
            expected,
            "{name}: interface sections"
        );
        db.validate().unwrap();
        assert_eq!(db.num_proofs(), full_db.num_proofs());
        let env = db.env(&db.roots());
        assert_eq!(env.order, full_env.order);
        assert_eq!(env.find(&db, thm).unwrap(), Some(c));
        assert_eq!(
            format!("{:?}", db.constant(c).unwrap()),
            format!("{:?}", full_db.constant(c).unwrap())
        );
        if mode == ProofsMode::Inline {
            assert_eq!(blobs(&db), full_blobs, "{name}: inline proofs");
        } else {
            let mut local = db.terms().local();
            assert!(
                matches!(db.load_proof(c, &mut local), Err(Error::NoProofs)),
                "{name}: a proof without a proof store"
            );
            assert!(matches!(db.proof_blob(0), Err(Error::NoProofs)));
        }
        if mode == ProofsMode::Companion {
            let db = Db::open_with_proofs(&path, &Db::companion_path(&path)).unwrap();
            assert_eq!(
                blobs(&db),
                full_blobs,
                "{name}: proofs through the companion file"
            );
            let mut local = db.terms().local();
            db.load_proof(c, &mut local).unwrap();
        }
        paths.push(path);
    }
    // Another build of the same closure is the same database (its term ids are canonical, spec 017
    // FR2): its companion file attaches. Another closure's is refused.
    let other_build = write(&built("Init.Core", ProofsMode::Companion, 0), "other-build");
    let other_closure = write(
        &built("Init.Prelude", ProofsMode::Companion, 0),
        "other-closure",
    );
    Db::open(&paths[1])
        .unwrap()
        .attach_proofs(&Db::companion_path(&other_build))
        .unwrap();
    let mut db = Db::open(&paths[1]).unwrap();
    assert!(matches!(
        db.attach_proofs(&Db::companion_path(&other_closure)),
        Err(Error::ProofsMismatch(_))
    ));
    // Its own companion file attaches (a build writes the pair together).
    Db::open_with_proofs(&other_build, &Db::companion_path(&other_build)).unwrap();
    // An interface-only database takes no companion file.
    let mut db = Db::open(&paths[0]).unwrap();
    assert!(matches!(
        db.attach_proofs(&Db::companion_path(&paths[1])),
        Err(Error::ProofsMismatch(_))
    ));
}

/// spec 017 FR37: reading every proof of a database with zstd blocks through a small cache keeps
/// the cache within its budget (at most one block over it while a block is inserted), and the
/// blobs are the uncompressed database's.
#[test]
fn compressed_proofs_stay_within_the_cache_budget() {
    let plain = Db::from_vec(built("Init.Core", ProofsMode::Inline, 0).main).unwrap();
    let opts = BuildOptions {
        proofs: ProofsMode::Inline,
        block_size: 8 * 1024,
        values: false,
    };
    let mut db = Db::from_vec(relayout(&plain, opts).unwrap().main).unwrap();
    assert_eq!(db.proof_meta.compressed, 1);
    let budget = 32 * 1024;
    db.proof_store_mut().unwrap().set_cache_budget(budget);
    // A block holds at least 8 KiB and at most 8 KiB plus one blob.
    let n = db.num_proofs() as u32;
    let biggest = (0..n)
        .map(|i| plain.proof_blob(i).unwrap().len())
        .max()
        .unwrap();
    let bound = budget + 8 * 1024 + biggest;
    // Twice in order, then backwards: hits, then evictions.
    let mut order: Vec<u32> = (0..n).chain(0..n).collect();
    order.extend((0..n).rev());
    for &i in &order {
        let b = db.proof_blob(i).unwrap();
        assert!(*b == *plain.proof_blob(i).unwrap(), "proof {i}");
        let s = db.proof_store().unwrap().cache_stats();
        assert!(s.bytes <= bound, "{s:?}");
    }
    let s = db.proof_store().unwrap().cache_stats();
    assert!(s.hits > 0 && s.misses > 0, "{s:?}");
    assert!(s.peak <= bound, "{s:?}");
    db.proof_store().unwrap().release_all();
    assert_eq!(db.proof_store().unwrap().cache_stats().bytes, 0);
}

/// spec 017 FR43: building the same closure twice gives the same database file, byte for byte,
/// however the threads ran (term ids are canonical; the value store is in closure order): two
/// builds of Init.Core with every tier (proofs inline, the value store), the second on a
/// one-thread pool, are the same bytes, companion layouts included.
#[test]
fn a_database_builds_to_the_same_file_twice() {
    let search = SearchPath::new(vec![lib_lean()]);
    let opts = |proofs| BuildOptions {
        proofs,
        block_size: 0,
        values: true,
    };
    let a = build_with(&search, &[mod_name("Init.Core")], opts(ProofsMode::Inline)).unwrap();
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(1)
        .build()
        .unwrap();
    let b = pool
        .install(|| build_with(&search, &[mod_name("Init.Core")], opts(ProofsMode::Inline)))
        .unwrap();
    assert!(a.main == b.main, "two builds of Init.Core differ");
    let c = build_with(
        &search,
        &[mod_name("Init.Core")],
        opts(ProofsMode::Companion),
    )
    .unwrap();
    let d = build_with(
        &search,
        &[mod_name("Init.Core")],
        opts(ProofsMode::Companion),
    )
    .unwrap();
    assert!(c.main == d.main && c.proofs == d.proofs);
}
