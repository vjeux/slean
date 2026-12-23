//! spec 017 DEC-13: local package pack compaction, module-override deduplication, record
//! preservation (`PartHashes`, `LakeTraces`; no `ProofCache`), which file of a module is the module,
//! incremental tiny-overlay flushing, and memory-budget spilling.

use slean_olean::image::{Image, Part};
use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
use slean_pack::lake_traces::{self, Record, Records};
use slean_pack::local_pack;
use slean_pack::mem_store::{FlushOutcome, MemPackStore};
use slean_pack::raw::Pack;
use slean_pack::{adapter, records};
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("slean-dec13-{tag}-{}-{seq}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Minimal `ModuleData` (Lean v4.36: imports, constNames, constants, extraConstNames, entries,
/// then `isModule`).
struct EmptyModule;

impl ObjGraph for EmptyModule {
    type Id = usize;
    fn node(&self, id: usize) -> slean_olean::Result<Node<'_, usize>> {
        Ok(match id {
            0 => Node::Ctor {
                tag: 0,
                fields: vec![Child::Obj(1); 5],
                scalars: &[0; 8],
            },
            _ => Node::Array(vec![]),
        })
    }
}

fn make_module_pack(
    dotted: &str,
    tag: u8,
    proof_key: Option<([u8; 32], Vec<u8>)>,
    trace_val: Option<&[u8]>,
) -> (Vec<u8>, u64) {
    let version = format!("4.0.{}", tag);
    let bytes = Compactor::new(0x1000_0000)
        .write_part(
            &EmptyModule,
            Child::Obj(0),
            &version,
            slean_base::lean_release::GITHASH,
            slean_olean::header::FLAG_GMP,
            2,
        )
        .unwrap();
    let hash = records::lake_hash(&bytes);
    let img = Image::from_parts(vec![
        Part::from_vec(PathBuf::from(format!("{dotted}.olean")), bytes.clone()).unwrap(),
    ])
    .unwrap();
    let mut extra = vec![adapter::part_hashes_section(records::part_hashes_record(
        &[(".olean".to_string(), bytes)],
    ))];
    if let Some((k, blob)) = proof_key {
        extra.push(adapter::proof_cache_section(records::proof_cache_record(
            vec![(k, blob)],
        )));
    }
    let raw = adapter::module_pack(dotted, &img, None, extra).unwrap();
    if let Some(tv) = trace_val {
        let dir = tmp_dir("slot");
        let p = dir.join("m.slean");
        std::fs::write(&p, &raw).unwrap();
        let mut recs = Records::new();
        let rel = format!("lib/lean/{}.trace", dotted.replace('.', "/"));
        recs.insert(
            rel,
            Record {
                data: tv.to_vec(),
                mtime: (100, 0),
            },
        );
        lake_traces::fill_pack(&p, &recs).unwrap();
        let filled = std::fs::read(&p).unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        return (filled, hash);
    }
    (raw, hash)
}

/// spec 017 DEC-13: cold merge produces one `<Pkg>.package.slean` holding all modules, their
/// `PartHashes` and `LakeTraces` (no `ProofCache`); a subsequent overlay compaction replaces
/// the shadowed module without duplicating it and prunes loose overlays + empty subdirectories.
#[test]
fn local_pack_compacts_overlays_with_override_dedup_and_preserves_records() {
    let lib = tmp_dir("compact");
    let k1 = [1u8; 32];
    let k2 = [2u8; 32];
    let (a_bytes, a_hash) = make_module_pack("Pkg.A", 1, Some((k1, b"p1".to_vec())), Some(b"ta"));
    let (b_v1, b_v1_hash) = make_module_pack("Pkg.B", 2, Some((k2, b"old".to_vec())), Some(b"tb1"));
    let p_a = Pack::open(Arc::new(a_bytes)).unwrap();
    let p_b1 = Pack::open(Arc::new(b_v1)).unwrap();

    // 1. Cold flush -> `<Pkg>.package.slean` with Pkg.A and Pkg.B (v1).
    let stats = local_pack::compact_package(&lib, "Pkg", &[&p_a, &p_b1], &Records::new()).unwrap();
    assert_eq!(stats.in_memory_merged, 2);
    assert_eq!(stats.overlays_compacted, 0);
    assert!(stats.pack_path.is_file());

    let pkg1 = adapter::open_mapped(&stats.pack_path).unwrap();
    assert_eq!(
        adapter::module_names(&pkg1).unwrap(),
        vec!["Pkg.A", "Pkg.B"]
    );
    assert_eq!(
        adapter::part_hashes_of(&pkg1, 0).unwrap(),
        vec![(".olean", a_hash)]
    );
    assert_eq!(
        adapter::part_hashes_of(&pkg1, 1).unwrap(),
        vec![(".olean", b_v1_hash)]
    );
    let traces1 = lake_traces::read_pack(&stats.pack_path).unwrap();
    assert_eq!(traces1["Pkg/lib/lean/Pkg/A.trace"].data, b"ta");
    assert_eq!(traces1["Pkg/lib/lean/Pkg/B.trace"].data, b"tb1");
    drop(pkg1);

    // 2. Write loose overlays for Pkg.B (v2, overriding v1!) and Pkg.Sub.C (new module in subdir).
    let (b_v2, b_v2_hash) = make_module_pack("Pkg.B", 9, Some((k2, b"new".to_vec())), Some(b"tb2"));
    let (c_bytes, c_hash) = make_module_pack("Pkg.Sub.C", 4, None, Some(b"tc"));
    std::fs::create_dir_all(lib.join("Pkg/Sub")).unwrap();
    let b_overlay = lib.join("Pkg/B.slean");
    let c_overlay = lib.join("Pkg/Sub/C.slean");
    std::fs::write(&b_overlay, &b_v2).unwrap();
    std::fs::write(&c_overlay, &c_bytes).unwrap();

    // 3. Compact overlays into Pkg.package.slean.
    let stats2 = local_pack::compact_package(&lib, "Pkg", &[], &Records::new()).unwrap();
    assert_eq!(stats2.overlays_compacted, 2);
    assert!(!b_overlay.exists(), "overlay removed after compaction");
    assert!(!c_overlay.exists(), "overlay removed after compaction");
    assert!(
        !lib.join("Pkg").exists(),
        "empty subdirectories pruned so DEC-12 sparse readdir sees 0 subdirs"
    );

    let pkg2 = adapter::open_mapped(&stats2.pack_path).unwrap();
    let names = adapter::module_names(&pkg2).unwrap();
    assert_eq!(names.len(), 3, "Pkg.B must not be duplicated");
    assert!(names.contains(&"Pkg.A".to_string()));
    assert!(names.contains(&"Pkg.B".to_string()));
    assert!(names.contains(&"Pkg.Sub.C".to_string()));

    let row_a = adapter::module_row_in(&pkg2, "Pkg.A").unwrap();
    let row_b = adapter::module_row_in(&pkg2, "Pkg.B").unwrap();
    let row_c = adapter::module_row_in(&pkg2, "Pkg.Sub.C").unwrap();
    assert_eq!(
        adapter::part_hashes_of(&pkg2, row_a).unwrap(),
        vec![(".olean", a_hash)]
    );
    assert_eq!(
        adapter::part_hashes_of(&pkg2, row_b).unwrap(),
        vec![(".olean", b_v2_hash)]
    );
    assert_eq!(
        adapter::part_hashes_of(&pkg2, row_c).unwrap(),
        vec![(".olean", c_hash)]
    );
    // spec 017 FR61: no proof-term cache entry, which the modules' packs held, in the package
    // pack (the cache's entries are the machine's local cache's).
    assert!(adapter::proof_cache(&pkg2).is_none());
    assert!(
        adapter::proof_cache(&p_a).is_some_and(|pc| records::proof_cache_find(pc, &k1).is_some())
    );
    // Verify LakeTraces updated cleanly.
    let traces2 = lake_traces::read_pack(&stats2.pack_path).unwrap();
    assert_eq!(traces2["Pkg/lib/lean/Pkg/A.trace"].data, b"ta");
    assert_eq!(traces2["Pkg/lib/lean/Pkg/B.trace"].data, b"tb2");
    assert_eq!(traces2["Pkg/lib/lean/Pkg/Sub/C.trace"].data, b"tc");
    // Verify adapter::module_files_of decodes every surviving module cleanly.
    for row in [row_a, row_b, row_c] {
        let files = adapter::module_files_of(&pkg2, row).unwrap();
        assert_eq!(files.len(), 1);
    }

    let _ = std::fs::remove_dir_all(&lib);
}

/// spec 017 DEC-13 item 1 & 2: `MemPackStore` buffers cold builds in RAM (zero disk writes during
/// build), flushes once into `<Pkg>.package.slean`, and on a small subsequent incremental edit
/// writes only the tiny `<Mod>.slean` overlay file beside `<Pkg>.package.slean`.
#[test]
fn mem_store_cold_build_flushes_package_pack_and_small_edit_writes_overlay() {
    let lib = tmp_dir("memstore");
    let store = MemPackStore::with_budget(64 * 1024 * 1024);

    // Cold build of 2 modules: nothing written to disk while buffered in RAM.
    let (a_raw, a_hash) = make_module_pack("Demo.A", 1, None, None);
    let (b_raw, b_hash) = make_module_pack("Demo.B", 2, None, None);
    store.put_module(&lib, "Demo", "Demo.A", a_raw).unwrap();
    store.put_module(&lib, "Demo", "Demo.B", b_raw).unwrap();
    assert!(store.put_trace(
        &lib,
        "Demo.A",
        "lib/lean/Demo/A.trace",
        Record {
            data: b"trace-a".to_vec(),
            mtime: (1, 0),
        }
    ));
    assert!(store.total_bytes() > 0);
    assert!(
        !local_pack::package_pack_path(&lib, "Demo").exists(),
        "no disk write before flush"
    );
    assert!(
        local_pack::list_loose_overlays(&lib).is_empty(),
        "no loose files before flush"
    );
    // Downstream modules can read from RAM with zero disk I/O!
    assert_eq!(
        store.get_part_hashes(&lib, "Demo.A").unwrap(),
        vec![(".olean", a_hash)]
    );
    assert_eq!(
        store.get_part_hashes(&lib, "Demo.B").unwrap(),
        vec![(".olean", b_hash)]
    );
    assert_eq!(
        store
            .get_trace(&lib, "Demo.A", "lib/lean/Demo/A.trace")
            .unwrap()
            .data,
        b"trace-a"
    );

    // Single flush on exit -> Demo.package.slean.
    let outcomes = store.flush_all().unwrap();
    assert_eq!(store.total_bytes(), 0);
    assert_eq!(outcomes.len(), 1);
    assert!(matches!(outcomes[0], FlushOutcome::Compacted(_)));
    let pkg_path = local_pack::package_pack_path(&lib, "Demo");
    assert!(pkg_path.is_file());
    let traces = lake_traces::read_pack(&pkg_path).unwrap();
    assert_eq!(traces["Demo/lib/lean/Demo/A.trace"].data, b"trace-a");

    // Small incremental edit (1 module) on top of existing Demo.package.slean -> writes tiny overlay.
    let (a2_raw, _) = make_module_pack("Demo.A", 9, None, None);
    store.put_module(&lib, "Demo", "Demo.A", a2_raw).unwrap();
    assert!(store.put_trace(
        &lib,
        "Demo.A",
        "lib/lean/Demo/A.trace",
        Record {
            data: b"trace-a2".to_vec(),
            mtime: (2, 0),
        }
    ));
    let outcomes2 = store.flush_all().unwrap();
    assert!(matches!(
        outcomes2[0],
        FlushOutcome::WroteOverlays {
            overlays_written: 1,
            ..
        }
    ));
    let overlay = lib.join("Demo/A.slean");
    assert!(overlay.is_file());
    assert_eq!(
        lake_traces::read_pack(&overlay).unwrap()["lib/lean/Demo/A.trace"].data,
        b"trace-a2"
    );

    let _ = std::fs::remove_dir_all(&lib);
}

/// spec 017 DEC-13 item 1: exceeding the memory cap spills the largest buffered package early to
/// `<Pkg>.package.slean` and reclaims its RAM.
#[test]
fn mem_store_spills_largest_package_above_memory_cap() {
    let lib = tmp_dir("spill");
    let (raw, _) = make_module_pack("Big.M", 1, None, None);
    let tiny_budget = raw.len().saturating_sub(1);
    let store = MemPackStore::with_budget(tiny_budget);

    store.put_module(&lib, "Big", "Big.M", raw).unwrap();
    assert_eq!(store.total_bytes(), 0, "spilled immediately past budget");
    assert!(
        local_pack::package_pack_path(&lib, "Big").is_file(),
        "spilled into Big.package.slean"
    );

    let _ = std::fs::remove_dir_all(&lib);
}

/// spec 017 FR61, DEC-13: `compact_package` tolerates an unreadable or truncated loose overlay
/// without losing healthy modules.
#[test]
fn compact_skips_unreadable_overlays() {
    let lib = tmp_dir("cdn-and-corrupt");
    std::fs::create_dir_all(lib.join("P")).unwrap();
    let (raw, _) = make_module_pack("P.Good", 1, None, None);
    std::fs::write(lib.join("P/Good.slean"), &raw).unwrap();
    std::fs::write(lib.join("P/Truncated.slean"), b"not a valid pack").unwrap();

    // Direct compaction merges the healthy module and skips (without deleting) the corrupt overlay.
    let stats = local_pack::compact_package(&lib, "P", &[], &Records::new()).unwrap();
    assert_eq!(stats.overlays_compacted, 1);
    assert!(!lib.join("P/Good.slean").exists());
    assert!(lib.join("P/Truncated.slean").is_file());
    let pkg = adapter::open_mapped(&stats.pack_path).unwrap();
    assert_eq!(adapter::module_names(&pkg).unwrap(), vec!["P.Good"]);

    let _ = std::fs::remove_dir_all(&lib);
}

/// spec 017 FR61, FR62, DEC-13: `compact_package` merges `SectionKind::Ilean` alongside
/// `LakeTraces` in trailing `[Ilean, LakeTraces]` order, drops shadowed modules' `.ilean`s on
/// re-compaction, and serves both `.ilean` and `.trace` reads directly from `<Pkg>.package.slean`
/// (with loose `<Mod>.slean` overlays taking precedence over `<Pkg>.package.slean`), those of a module
/// whose name holds a `.` (`MyPkg.«B.1»`, FR45) under its own file names.
#[test]
fn compact_package_preserves_ilean_and_lake_traces_and_serves_both() {
    let ws = tmp_dir("ilean-merge");
    let pkg_root = ws.join("MyPkg");
    let lib = pkg_root.join(".lake/build/lib/lean");
    std::fs::create_dir_all(lib.join("MyPkg")).unwrap();

    let write_mod_with_ilean_and_trace =
        |dotted: &str, tag: u8, ilean_json: &[u8], trace_bytes: &[u8]| {
            let version = format!("4.0.{}", tag);
            let bytes = Compactor::new(0x1000_0000)
                .write_part(
                    &EmptyModule,
                    Child::Obj(0),
                    &version,
                    slean_base::lean_release::GITHASH,
                    slean_olean::header::FLAG_GMP,
                    2,
                )
                .unwrap();
            let img = Image::from_parts(vec![
                Part::from_vec(PathBuf::from(format!("{dotted}.olean")), bytes.clone()).unwrap(),
            ])
            .unwrap();
            let extra = vec![
                adapter::part_hashes_section(records::part_hashes_record(&[(
                    ".olean".to_string(),
                    bytes,
                )])),
                slean_pack::ilean::module_section(dotted, ilean_json),
            ];
            let raw = adapter::module_pack(dotted, &img, None, extra).unwrap();
            let rel = slean_base::modname::stem(dotted);
            let dst = lib.join(format!("{rel}.slean"));
            std::fs::create_dir_all(dst.parent().unwrap()).unwrap();
            std::fs::write(&dst, &raw).unwrap();
            let mut recs = Records::new();
            recs.insert(
                format!("lib/lean/{rel}.trace"),
                Record {
                    data: trace_bytes.to_vec(),
                    mtime: (1_700_000_000 + i64::from(tag), 0),
                },
            );
            lake_traces::fill_pack(&dst, &recs).unwrap();
            let opened = Pack::open(Arc::new(std::fs::read(&dst).unwrap()));
            assert!(
                opened.is_ok(),
                "Pack::open failed on {}: {:?}",
                dst.display(),
                opened.err()
            );
        };

    let ilean_a_v1 = br#"{"version":4,"module":"MyPkg.A","references":{}}"#;
    let ilean_b = br#"{"version":4,"module":"MyPkg.B.1","references":{}}"#;
    write_mod_with_ilean_and_trace("MyPkg.A", 1, ilean_a_v1, b"trace-a-v1");
    write_mod_with_ilean_and_trace("MyPkg.«B.1»", 2, ilean_b, b"trace-b");

    // Compact into MyPkg.package.slean: loose overlays are deleted, both .ilean and .trace are
    // served directly from MyPkg.package.slean!
    let stats = local_pack::compact_package(&lib, "MyPkg", &[], &Records::new()).unwrap();
    assert_eq!(stats.overlays_compacted, 2);
    assert!(local_pack::list_loose_overlays(&lib).is_empty());

    let path_a_ilean = lib.join("MyPkg/A.ilean");
    let path_b_ilean = lib.join("MyPkg/B.1.ilean");
    let path_a_trace = lib.join("MyPkg/A.trace");
    let path_b_trace = lib.join("MyPkg/B.1.trace");

    assert_eq!(
        slean_pack::ilean::get(&path_a_ilean).as_deref(),
        Some(ilean_a_v1.as_slice())
    );
    assert_eq!(
        slean_pack::ilean::get(&path_b_ilean).as_deref(),
        Some(ilean_b.as_slice())
    );
    assert_eq!(lake_traces::get(&path_a_trace).unwrap().data, b"trace-a-v1");
    assert_eq!(lake_traces::get(&path_b_trace).unwrap().data, b"trace-b");

    let listed_ileans = slean_pack::ilean::under(&lib);
    assert!(listed_ileans.contains(&path_a_ilean));
    assert!(listed_ileans.contains(&path_b_ilean));
    let listed_recs = lake_traces::records_under(&lib);
    assert_eq!(listed_recs[&path_a_trace].data, b"trace-a-v1");
    assert_eq!(listed_recs[&path_b_trace].data, b"trace-b");

    // Edit MyPkg.A -> tiny overlay takes precedence over MyPkg.package.slean, then re-compacts
    // replacing A while preserving B byte for byte!
    let ilean_a_v2 = br#"{"version":4,"module":"MyPkg.A","references":{"x":[]}}"#;
    write_mod_with_ilean_and_trace("MyPkg.A", 3, ilean_a_v2, b"trace-a-v2");
    assert_eq!(
        slean_pack::ilean::get(&path_a_ilean).as_deref(),
        Some(ilean_a_v2.as_slice())
    );
    assert_eq!(
        slean_pack::ilean::get(&path_b_ilean).as_deref(),
        Some(ilean_b.as_slice())
    );

    let stats2 = local_pack::compact_package(&lib, "MyPkg", &[], &Records::new()).unwrap();
    assert_eq!(stats2.overlays_compacted, 1);
    assert_eq!(
        slean_pack::ilean::get(&path_a_ilean).as_deref(),
        Some(ilean_a_v2.as_slice())
    );
    assert_eq!(
        slean_pack::ilean::get(&path_b_ilean).as_deref(),
        Some(ilean_b.as_slice())
    );
    assert_eq!(lake_traces::get(&path_a_trace).unwrap().data, b"trace-a-v2");
    assert_eq!(lake_traces::get(&path_b_trace).unwrap().data, b"trace-b");

    let _ = std::fs::remove_dir_all(&ws);
}

/// spec 017 FR61, DEC-13: mixed `/` and `\` Windows separators match `package_of_slean`, and
/// `compact_package` drops the packs `adapter` opened before renaming `<Pkg>.package.slean`
/// so cached mapped handles never block atomic replacement or overlay deletion on Windows.
#[test]
fn windows_mixed_separators_and_cached_dir_packs_compact_cleanly() {
    let mixed = PathBuf::from(r"C:\work\projc\.lake\build/lib/lean\SmokeCompact/M65.slean");
    let (lib_dir, pkg_name) = local_pack::package_of_slean(&mixed).expect("mixed separators");
    assert_eq!(pkg_name, "projc");
    assert_eq!(
        lib_dir,
        PathBuf::from(r"C:\work\projc\.lake\build/lib/lean")
    );

    let win = PathBuf::from(r"C:\work\projc\.lake\build\lib\lean\SmokeCompact\M65.slean");
    let (win_lib, win_pkg) = local_pack::package_of_slean(&win).expect("windows separators");
    assert_eq!(win_pkg, "projc");
    assert_eq!(
        win_lib,
        PathBuf::from(r"C:\work\projc\.lake\build\lib\lean")
    );

    let ws = tmp_dir("cached-compact");
    let lib = ws.join("Proj/.lake/build/lib/lean");
    std::fs::create_dir_all(&lib).unwrap();
    let (b1, _) = make_module_pack("Proj.A", 1, None, None);
    let p1 = Pack::open(Arc::new(b1)).unwrap();
    let s1 = local_pack::compact_package(&lib, "Proj", &[&p1], &Records::new()).unwrap();
    assert_eq!(s1.in_memory_merged, 1);

    // Have `adapter` map `Proj.package.slean`.
    assert!(adapter::held_part_file(&lib.join("Proj/A.olean")).is_some());

    // Now write an overlay and re-compact: `compact_package` must evict cached mapped handles
    // before `atomic_write` / `remove_file`, and the fresh pack must serve the updated module.
    let (b2, _) = make_module_pack("Proj.A", 2, None, None);
    let overlay = lib.join("Proj/A.slean");
    std::fs::create_dir_all(overlay.parent().unwrap()).unwrap();
    std::fs::write(&overlay, &b2).unwrap();
    let s2 = local_pack::compact_package(&lib, "Proj", &[], &Records::new()).unwrap();
    assert_eq!(s2.overlays_compacted, 1);
    assert!(local_pack::list_loose_overlays(&lib).is_empty());
    assert!(adapter::held_part_file(&lib.join("Proj/A.olean")).is_some());

    let _ = std::fs::remove_dir_all(&ws);
}

/// The version of module `dotted` a reader is served from `lib` (`Own > Package`): its overlay's
/// `.olean` hash, else the package pack's.
fn served_hash(lib: &std::path::Path, pkg: &str, dotted: &str) -> Option<u64> {
    let overlay = lib.join(format!("{}.slean", dotted.replace('.', "/")));
    if let Some(p) = adapter::open_mapped(&overlay) {
        return adapter::part_hashes_of(&p, 0)?.first().map(|(_, h)| *h);
    }
    let pack = adapter::open_mapped(&local_pack::package_pack_path(lib, pkg))?;
    let row = adapter::module_row_in(&pack, dotted)?;
    adapter::part_hashes_of(&pack, row)?
        .first()
        .map(|(_, h)| *h)
}

/// spec 017 FR61: a compaction with nothing to merge (no overlay, no in-memory module, no records:
/// another process's compaction merged and removed them first) leaves the package pack as it is,
/// rather than writing the same pack again.
#[test]
fn a_compaction_with_nothing_to_merge_leaves_the_package_pack() {
    let lib = tmp_dir("nothing");
    let (a_bytes, _) = make_module_pack("Pkg.A", 1, None, Some(b"ta"));
    let p_a = Pack::open(Arc::new(a_bytes)).unwrap();
    let first = local_pack::compact_package(&lib, "Pkg", &[&p_a], &Records::new()).unwrap();
    let before = std::fs::metadata(&first.pack_path).unwrap();
    let again = local_pack::compact_package(&lib, "Pkg", &[], &Records::new()).unwrap();
    let after = std::fs::metadata(&again.pack_path).unwrap();
    assert_eq!(again.bytes_written, 0);
    assert_eq!(again.overlays_compacted, 0);
    assert_eq!(
        (before.len(), before.modified().ok()),
        (after.len(), after.modified().ok()),
        "the same file, untouched"
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        assert_eq!(
            before.ino(),
            after.ino(),
            "not written again under the same name"
        );
    }
    let _ = std::fs::remove_dir_all(&lib);
}

/// spec 017 FR61: a module overlay of a Lake package is renamed into place under its package's
/// compaction lock, held shared: while a compaction holds it (exclusive, from its listing to its
/// removal of the overlays it merged), the rename waits, so the compaction never removes a rebuild
/// renamed in after its check; the write completes once the compaction lets go.
#[test]
fn an_overlay_write_waits_for_a_compaction_s_removals() {
    let ws = tmp_dir("overlay-lock");
    let lib = ws.join("P/.lake/build/lib/lean");
    std::fs::create_dir_all(lib.join("P")).unwrap();
    let overlay = lib.join("P/M.slean");
    std::fs::write(&overlay, b"v1").unwrap();
    // A compaction's lock (`lock_package`'s file beside `P.package.slean`), held exclusive.
    let lock = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(lib.join("P.package.slean.lock"))
        .unwrap();
    lock.lock().unwrap();
    let writer = {
        let overlay = overlay.clone();
        std::thread::spawn(move || slean_pack::local_pack::atomic_write(&overlay, b"v2"))
    };
    std::thread::sleep(std::time::Duration::from_millis(300));
    assert_eq!(
        std::fs::read(&overlay).unwrap(),
        b"v1",
        "the rename waits for the compaction"
    );
    lock.unlock().unwrap();
    writer.join().unwrap().unwrap();
    assert_eq!(std::fs::read(&overlay).unwrap(), b"v2");
    let _ = std::fs::remove_dir_all(&ws);
}

/// spec 017 FR61: compactions of one package running at once (two Lake processes, each past the
/// threshold) while its modules are rebuilt into overlays (`atomic_write`, as `lean` writes them,
/// into a directory the compactions prune when empty) lose no build: afterwards each module is
/// served its newest build, and no temporary pack is left behind.
#[test]
fn concurrent_compactions_and_rebuilds_lose_no_build() {
    let lib = tmp_dir("race");
    std::fs::create_dir_all(lib.join("P")).unwrap();
    let (mods, rounds) = (8usize, 24usize);
    let dotted = |i: usize| format!("P.M{i}");
    // Each module's builds, the newest last.
    let builds: Vec<Vec<(Vec<u8>, u64)>> = (0..mods)
        .map(|i| {
            (0..=rounds)
                .map(|r| make_module_pack(&dotted(i), (r * mods + i) as u8, None, None))
                .collect()
        })
        .collect();
    let base: Vec<Pack> = (0..mods)
        .map(|i| Pack::open(Arc::new(builds[i][0].0.clone())).unwrap())
        .collect();
    let refs: Vec<&Pack> = base.iter().collect();
    local_pack::compact_package(&lib, "P", &refs, &Records::new()).unwrap();
    let done = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|s| {
        for _ in 0..3 {
            s.spawn(|| {
                while !done.load(Ordering::Acquire) {
                    local_pack::compact_package(&lib, "P", &[], &Records::new()).unwrap();
                }
            });
        }
        s.spawn(|| {
            for r in 1..=rounds {
                for (i, b) in builds.iter().enumerate() {
                    let dst = lib.join(format!("P/M{i}.slean"));
                    local_pack::atomic_write(&dst, &b[r].0).unwrap();
                }
            }
            done.store(true, Ordering::Release);
        });
    });
    for (i, b) in builds.iter().enumerate() {
        assert_eq!(
            served_hash(&lib, "P", &dotted(i)),
            Some(b[rounds].1),
            "{}: its newest build is lost",
            dotted(i)
        );
    }
    local_pack::compact_package(&lib, "P", &[], &Records::new()).unwrap();
    for (i, b) in builds.iter().enumerate() {
        assert_eq!(served_hash(&lib, "P", &dotted(i)), Some(b[rounds].1));
    }
    let left: Vec<_> = std::fs::read_dir(&lib)
        .unwrap()
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.ends_with(".part"))
        .collect();
    assert!(left.is_empty(), "temporary packs left: {left:?}");
    let _ = std::fs::remove_dir_all(&lib);
}

/// spec 017 FR61: a compaction killed at any point (`SIGKILL`: its process ends with no clean-up)
/// loses no build: each module is served its newest build afterwards, and the next compaction
/// removes the temporary pack a kill left. The test runs itself again as the killed process
/// (`SLEAN_TEST_COMPACT_LIB` names the package's directory it compacts), killed at points spread
/// over the time a whole run takes.
#[test]
fn a_compaction_killed_at_any_point_loses_no_build() {
    if let Some(lib) = std::env::var_os("SLEAN_TEST_COMPACT_LIB") {
        local_pack::compact_package(std::path::Path::new(&lib), "K", &[], &Records::new()).unwrap();
        return;
    }
    let lib = tmp_dir("kill");
    let (mods, rounds) = (32usize, 16usize);
    let dotted = |i: usize| format!("K.M{i}");
    let builds: Vec<Vec<(Vec<u8>, u64)>> = (0..mods)
        .map(|i| {
            (0..=rounds + 1)
                .map(|r| make_module_pack(&dotted(i), (r * mods + i) as u8, None, None))
                .collect()
        })
        .collect();
    let base: Vec<Pack> = (0..mods)
        .map(|i| Pack::open(Arc::new(builds[i][0].0.clone())).unwrap())
        .collect();
    let refs: Vec<&Pack> = base.iter().collect();
    local_pack::compact_package(&lib, "K", &refs, &Records::new()).unwrap();
    let exe = std::env::current_exe().unwrap();
    let rebuild_all = |r: usize| {
        std::fs::create_dir_all(lib.join("K")).unwrap();
        for (i, b) in builds.iter().enumerate() {
            std::fs::write(lib.join(format!("K/M{i}.slean")), &b[r].0).unwrap();
        }
    };
    let compactor = || {
        std::process::Command::new(&exe)
            .args(["--exact", "a_compaction_killed_at_any_point_loses_no_build"])
            .env("SLEAN_TEST_COMPACT_LIB", &lib)
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .spawn()
            .unwrap()
    };
    // How long a whole run takes, its start included.
    rebuild_all(rounds + 1);
    let t = std::time::Instant::now();
    assert!(compactor().wait().unwrap().success());
    let whole = t.elapsed();
    for r in 1..=rounds {
        rebuild_all(r);
        let mut child = compactor();
        std::thread::sleep(whole * r as u32 / (rounds as u32 + 1));
        let _ = child.kill();
        let _ = child.wait();
        for (i, b) in builds.iter().enumerate() {
            assert_eq!(
                served_hash(&lib, "K", &dotted(i)),
                Some(b[r].1),
                "{}: its newest build is lost after a kill",
                dotted(i)
            );
        }
    }
    // A temporary pack of a compaction killed before its rename goes with the next compaction.
    let stale = lib.join("K.package.slean.4000000.0.part");
    std::fs::write(&stale, b"cut short").unwrap();
    local_pack::compact_package(&lib, "K", &[], &Records::new()).unwrap();
    for (i, b) in builds.iter().enumerate() {
        assert_eq!(served_hash(&lib, "K", &dotted(i)), Some(b[rounds].1));
    }
    let left: Vec<_> = std::fs::read_dir(&lib)
        .unwrap()
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.ends_with(".part"))
        .collect();
    assert!(left.is_empty(), "temporary packs left: {left:?}");
    let _ = std::fs::remove_dir_all(&lib);
}

/// spec 017 FR61: a module written (`atomic_write`, as `lean` writes its module pack) into a
/// directory that a compaction pruned as empty while the module compiled (Lake made it before
/// running `lean`) is written: its directory is made again.
#[test]
fn a_module_written_into_a_directory_a_compaction_pruned_is_written() {
    let lib = tmp_dir("pruned");
    let (a, a_hash) = make_module_pack("Q.A", 1, None, None);
    let pa = Pack::open(Arc::new(a)).unwrap();
    local_pack::compact_package(&lib, "Q", &[&pa], &Records::new()).unwrap();
    std::fs::create_dir_all(lib.join("Q/Sub")).unwrap();
    let (b, b_hash) = make_module_pack("Q.Sub.B", 2, None, None);
    std::fs::write(
        lib.join("Q/B.slean"),
        make_module_pack("Q.B", 3, None, None).0,
    )
    .unwrap();
    local_pack::compact_package(&lib, "Q", &[], &Records::new()).unwrap();
    assert!(
        !lib.join("Q").exists(),
        "the emptied directories are pruned"
    );
    local_pack::atomic_write(&lib.join("Q/Sub/B.slean"), &b).unwrap();
    assert_eq!(served_hash(&lib, "Q", "Q.Sub.B"), Some(b_hash));
    assert_eq!(served_hash(&lib, "Q", "Q.A"), Some(a_hash));
    let _ = std::fs::remove_dir_all(&lib);
}

/// spec 015 FR18, spec 017 FR54: what identifies a module part that a pack holds (`held_part_identity`)
/// changes when the module's own pack is compacted into its package pack.
#[test]
fn a_held_part_is_another_once_its_pack_is_compacted() {
    let lib = tmp_dir("held-part");
    std::fs::create_dir_all(lib.join("Pkg")).unwrap();
    for (name, n) in [("A", 1), ("B", 2)] {
        let (bytes, _) = make_module_pack(&format!("Pkg.{name}"), n, None, None);
        std::fs::write(lib.join(format!("Pkg/{name}.slean")), &bytes).unwrap();
    }
    let identities =
        || ["A", "B"].map(|m| adapter::held_part_identity(&lib.join(format!("Pkg/{m}.olean"))));
    let loose = identities();
    let stats = local_pack::compact_package(&lib, "Pkg", &[], &Records::new()).unwrap();
    assert_eq!(stats.overlays_compacted, 2);
    let compacted = identities();
    let all: std::collections::BTreeSet<_> = loose.iter().chain(&compacted).flatten().collect();
    assert_eq!(all.len(), 4, "{loose:?} {compacted:?}");
    let _ = std::fs::remove_dir_all(&lib);
}

/// spec 017 FR45: modules whose names have a component with a `.` (`Fc.Arxiv.«2607.27197»`) or
/// of digits only (`Fc.ErdosProblems.«103»`) keep their names through module packs, their
/// overlays' paths, sequential subset builds' flushes and the compaction that merges them: the
/// package pack holds every module built, each found by its key in either spelling (a key split
/// at every `.` wrote `Fc/Arxiv/2607.slean` and found no `Fc.Arxiv.«2607.27197»`; a module pack
/// stored `103` as a number, which no reader asking for the string found).
#[test]
fn modules_with_dots_and_digits_in_their_names_survive_packs_and_compaction() {
    use slean_base::modname;
    let lib = tmp_dir("guillemets");
    let store = MemPackStore::with_budget(64 * 1024 * 1024);
    let dotted = modname::join(&["Fc", "Arxiv", "2607.27197"]);
    let digits = modname::join(&["Fc", "ErdosProblems", "103"]);
    assert_eq!(dotted, "Fc.Arxiv.«2607.27197»");
    // A first subset build: `Fc.Base` and the module of digits, flushed as the package pack.
    for (key, tag) in [("Fc.Base", 1u8), (digits.as_str(), 2)] {
        let (raw, _) = make_module_pack(key, tag, None, None);
        store.put_module(&lib, "fc", key, raw).unwrap();
    }
    store.flush_all().unwrap();
    let pkg = local_pack::package_pack_path(&lib, "fc");
    assert!(pkg.is_file());
    // A second subset build of the dotted module alone: a small edit, an overlay at its path.
    let (raw, _) = make_module_pack(&dotted, 3, None, None);
    store.put_module(&lib, "fc", &dotted, raw).unwrap();
    store.flush_all().unwrap();
    let overlay = lib.join("Fc").join("Arxiv").join("2607.27197.slean");
    assert!(overlay.is_file(), "the overlay at the module's own path");
    assert_eq!(
        slean_pack::mem_store::module_slean_path(&lib, &dotted),
        overlay
    );
    assert!(matches!(
        slean_pack::held::find(&lib, &dotted),
        Some(slean_pack::held::Held::Own(p)) if p == overlay
    ));
    // Compacted: every module of both builds, by its key and by Lean's spelling of its name.
    local_pack::compact_package(&lib, "fc", &[], &Records::new()).unwrap();
    assert!(!overlay.exists(), "merged and removed");
    let pack = adapter::open_mapped(&pkg).unwrap();
    let mut names = adapter::module_names(&pack).unwrap();
    names.sort();
    assert_eq!(
        names,
        ["Fc.Arxiv.«2607.27197»", "Fc.Base", "Fc.ErdosProblems.103"]
    );
    for key in [
        dotted.as_str(),
        digits.as_str(),
        "Fc.ErdosProblems.«103»",
        "Fc.Base",
    ] {
        assert!(adapter::module_row_in(&pack, key).is_some(), "{key}");
        assert!(
            matches!(
                slean_pack::held::find(&lib, key),
                Some(slean_pack::held::Held::Package(p)) if p == pkg
            ),
            "{key}"
        );
    }
    assert!(adapter::module_row_in(&pack, "Fc.Arxiv.2607.27197").is_none());
    let _ = std::fs::remove_dir_all(&lib);
}

/// spec 017 FR48: a module is named by the same content (Lake's hashes of its part files,
/// `held::contents`: what a proof-term cache entry names each of its imports by) in its own module
/// pack and in the package pack a merge puts it in, whose file is another; a file that is no pack
/// names none, nor one that is another pack than the one read there (spec 017 FR74: by its file, not by its
/// content id, which another's file may have).
#[test]
fn a_module_s_contents_outlive_the_merge_into_a_package_pack() {
    use slean_pack::held::{self, Contents};
    let dir = tmp_dir("contents");
    let (a_bytes, _) = make_module_pack("Pkg.A", 1, None, None);
    let (b_bytes, _) = make_module_pack("Pkg.B", 2, None, None);
    let a_path = dir.join("A.slean");
    std::fs::write(&a_path, &a_bytes).unwrap();
    let mut b_bytes = b_bytes;
    b_bytes[48..80].copy_from_slice(&a_bytes[48..80]);
    let b_path = dir.join("B.slean");
    std::fs::write(&b_path, &b_bytes).unwrap();
    let p_a = Pack::open(Arc::new(a_bytes)).unwrap();
    let p_b = Pack::open(Arc::new(b_bytes)).unwrap();
    let key = |path: &std::path::Path| adapter::open_mapped(path).unwrap().key();
    assert_eq!(p_a.content_id, p_b.content_id);
    assert!(held::contents(&a_path, key(&b_path)).is_none());
    let Some(Contents::Module { name, hashes }) = held::contents(&a_path, key(&a_path)) else {
        panic!("a module pack's contents");
    };
    assert_eq!(name, "Pkg.A");
    assert!(!hashes.is_empty());

    let lib = tmp_dir("contents-lib");
    let stats = local_pack::compact_package(&lib, "Pkg", &[&p_a, &p_b], &Records::new()).unwrap();
    let package = key(&stats.pack_path);
    let Some(Contents::Package(map)) = held::contents(&stats.pack_path, package) else {
        panic!("a package pack's contents");
    };
    assert_eq!(map.len(), 2);
    assert_eq!(map.get("Pkg.A"), Some(&hashes));
    assert!(map.get("Pkg.B").is_some_and(|b| *b != hashes));

    let other = dir.join("other.slean");
    std::fs::write(&other, b"not a pack").unwrap();
    assert!(held::contents(&other, key(&b_path)).is_none());
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&lib);
}

/// spec 017 DEC-12: of the files holding a module, the last written is the module, for every reader:
/// its `.olean` files, else its own `.slean`, else its package's pack; and once its outputs are
/// removed to build it again, none is, its version in the package's pack neither.
#[test]
fn the_last_written_of_a_module_s_files_is_the_module() {
    use slean_pack::held::{self, Held};
    let lib = tmp_dir("order");
    std::fs::create_dir_all(lib.join("P")).unwrap();
    for (dotted, file) in [("P.M", "P/M.slean"), ("P.N", "P/N.slean")] {
        let (raw, _) = make_module_pack(dotted, 1, None, None);
        std::fs::write(lib.join(file), raw).unwrap();
    }
    let stats = local_pack::compact_package(&lib, "P", &[], &Records::new()).unwrap();
    let (olean, own) = (lib.join("P/M.olean"), lib.join("P/M.slean"));
    let found = |want: Option<Held>| {
        assert_eq!(held::find(&lib, "P.M"), want);
        assert_eq!(held::find_unobserved(&lib, "P.M"), want);
        assert_eq!(
            adapter::held_part_identity(&olean).is_some(),
            want.is_some()
        );
    };
    let package = Held::Package(stats.pack_path);
    found(Some(package.clone()));
    held::hide(&lib, "P.M").unwrap();
    found(None);
    assert_eq!(held::find(&lib, "P.N"), Some(package));
    let (again, _) = make_module_pack("P.M", 2, None, None);
    std::fs::write(&own, again).unwrap();
    found(Some(Held::Own(own)));
    std::fs::write(&olean, b"stock Lean's").unwrap();
    found(None);
    // Nothing is left for a module no package pack holds.
    held::hide(&lib, "P.Q").unwrap();
    assert!(!lib.join("P/Q.slean").exists());
    let _ = std::fs::remove_dir_all(&lib);
}

/// spec 017 FR80: what an install brought holds the modules of several packages and lies in the directory of each: there it
/// stands for that one's modules, and for no other's; for none where it doesn't say whose they are, and in a directory that's
/// no package's. A package's pack of another name is all of its directory.
#[test]
fn an_installed_pack_stands_for_the_modules_of_its_directory_s_package() {
    use slean_pack::cdn::install::PACK_FILE;
    use slean_pack::held::{self, Held};
    use slean_pack::merge;
    let root = tmp_dir("several");
    let lib = |package: &str| root.join(package).join(".lake/build/lib/lean");
    let of = [("a", "A"), ("a", "A.M"), ("b", "B.M")];
    let packs =
        of.map(|(_, m)| Pack::open(Arc::new(make_module_pack(m, 1, None, None).0)).unwrap());
    let raw = merge::packages_of(of.iter().map(|(package, _)| *package).zip(&packs)).unwrap();
    let unnamed = merge::package_of(packs.iter()).unwrap();
    let found = |dir: &std::path::Path| -> Vec<&str> {
        let there = |m: &&str| {
            let held = held::find(dir, m);
            assert_eq!(held::find_unobserved(dir, m), held);
            let olean = slean_base::modname::path(dir, m, "olean");
            assert_eq!(
                adapter::held_part_identity(&olean).is_some(),
                held.is_some()
            );
            let pack = Held::Package(dir.join(PACK_FILE));
            assert!(held.is_none() || held == Some(pack), "{held:?}");
            held.is_some()
        };
        of.iter().map(|(_, m)| *m).filter(there).collect()
    };
    let plain = root.join("plain");
    for (dir, want) in [
        (lib("a"), &["A", "A.M"][..]),
        (lib("b"), &["B.M"]),
        (lib("c"), &[]),
        (plain.clone(), &[]),
    ] {
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join(PACK_FILE), &raw).unwrap();
        assert_eq!(found(&dir), want, "{}", dir.display());
    }
    // (by a link to the directory)
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(lib("b"), root.join("link")).unwrap();
        assert_eq!(found(&root.join("link")), ["B.M"]);
    }
    // Only its own are hidden while they're built again.
    held::hide(&lib("b"), "A.M").unwrap();
    assert!(!lib("b").join("A/M.slean").exists());
    held::hide(&lib("b"), "B.M").unwrap();
    assert!(lib("b").join("B/M.slean").exists());
    for dir in [lib("c"), plain.clone()] {
        std::fs::write(dir.join(PACK_FILE), &unnamed).unwrap();
        assert!(found(&dir).is_empty(), "whose, it doesn't say");
    }
    std::fs::remove_file(plain.join(PACK_FILE)).unwrap();
    let whole = plain.join("P.package.slean");
    std::fs::write(&whole, &unnamed).unwrap();
    assert_eq!(held::find(&plain, "B.M"), Some(Held::Package(whole)));
    let _ = std::fs::remove_dir_all(&root);
}

/// `raw`, as if a slean with another number had made it (spec 017 FR73).
fn as_another(raw: &[u8]) -> Vec<u8> {
    let mut b = raw.to_vec();
    b[slean_pack::format::MADE_AT] ^= 1;
    b
}

/// spec 017 FR73: a module that a slean with another number made is none to Lake, its records included,
/// and one that can't be read to every reader, until it is built again; a package's pack of another number
/// holds no module.
#[test]
fn a_module_of_another_number_is_built_again() {
    use slean_pack::held::{self, Held, Own};
    let build = tmp_dir("another").join(".lake/build");
    let lib = build.join("lib/lean");
    std::fs::create_dir_all(lib.join("P")).unwrap();
    let (own, trace) = (lib.join("P/M.slean"), lib.join("P/M.trace"));
    let (raw, _) = make_module_pack("P.M", 1, None, None);
    std::fs::write(&own, &raw).unwrap();
    assert!(lake_traces::put(&trace, b"{}"));
    let ours = std::fs::read(&own).unwrap();
    std::fs::write(&own, as_another(&ours)).unwrap();
    assert_eq!(held::find(&lib, "P.M"), None);
    let there = Some(Held::Own(own.clone()));
    assert_eq!(held::find_unobserved(&lib, "P.M"), there);
    let says = held::own_by(&lib.join("P/M.olean"), |p| p.exists(), held::is);
    assert_eq!(says, Own::Other(own.clone()));
    assert!(adapter::open_mapped(&own).is_none());
    assert!(!local_pack::is_loose_module_pack(&own));
    assert!(!lake_traces::put(&trace, b"{}"));
    assert!(lake_traces::another_s(&trace) && lake_traces::get(&trace).is_none());
    assert!(lake_traces::get_now(&trace).is_none());
    // Built again.
    std::fs::write(&own, &ours).unwrap();
    assert!(lake_traces::put(&trace, b"{}") && !lake_traces::another_s(&trace));
    assert_eq!(held::find(&lib, "P.M"), there);
    // In a package's pack: no module, and nothing of it in the next one.
    let stats = local_pack::compact_package(&lib, "P", &[], &Records::new()).unwrap();
    let package = Some(Held::Package(stats.pack_path.clone()));
    assert_eq!(held::find(&lib, "P.M"), package);
    let merged = std::fs::read(&stats.pack_path).unwrap();
    std::fs::write(&stats.pack_path, as_another(&merged)).unwrap();
    assert_eq!(held::find(&lib, "P.M"), None);
    let (raw, _) = make_module_pack("P.N", 1, None, None);
    // (its directory went with its last module's file)
    std::fs::create_dir_all(lib.join("P")).unwrap();
    std::fs::write(lib.join("P/N.slean"), raw).unwrap();
    local_pack::compact_package(&lib, "P", &[], &Records::new()).unwrap();
    assert_eq!(held::find(&lib, "P.N"), package);
    assert_eq!(held::find(&lib, "P.M"), None);
    let _ = std::fs::remove_dir_all(build);
}

/// spec 017 FR73: a package's build directory is out of date when the pack an install left there is
/// another slean's, else when the first module is; one that stock Lean built never is.
#[test]
fn a_package_of_another_number_is_out_of_date() {
    use slean_pack::cdn::install::{PACK_FILE, outdated};
    let build = tmp_dir("outdated");
    let lib = build.join("lib/lean");
    assert!(!outdated(&build), "nothing there");
    std::fs::create_dir_all(lib.join("P/Q")).unwrap();
    assert!(!outdated(&build), "no module");
    let (raw, _) = make_module_pack("P.Q.M", 1, None, None);
    let own = lib.join("P/Q/M.slean");
    std::fs::write(&own, &raw).unwrap();
    assert!(!outdated(&build));
    std::fs::write(&own, as_another(&raw)).unwrap();
    assert!(outdated(&build));
    // (hidden, and the next one decides)
    std::fs::write(lib.join("P/Q/L.slean"), b"").unwrap();
    assert!(outdated(&build));
    let (olean, trace) = (lib.join("P/Q/A.olean"), lib.join("P/Q/A.trace"));
    std::fs::write(&olean, b"olean").unwrap();
    assert!(!outdated(&build), "an .olean without a trace");
    std::fs::write(&trace, "{\"depHash\": \"0\"}").unwrap();
    assert!(!outdated(&build), "stock Lean's");
    let ours = slean_base::made::trace_start();
    std::fs::write(&trace, format!("{ours}\"depHash\": \"0\"}}")).unwrap();
    assert!(!outdated(&build));
    let another = ours.replace(&slean_base::made::hex(), "0");
    std::fs::write(&trace, format!("{another}\"depHash\": \"0\"}}")).unwrap();
    assert!(outdated(&build));
    let installed = lib.join(PACK_FILE);
    std::fs::write(&installed, &raw).unwrap();
    assert!(!outdated(&build));
    std::fs::write(&installed, as_another(&raw)).unwrap();
    assert!(outdated(&build));
    let _ = std::fs::remove_dir_all(&build);
}

/// spec 017 DEC-12: a build of stock Lake's that failed on a module a pack holds is told by the
/// setup file it wrote, newer than the pack, until a build finds the pack's version up to date. An
/// installed setup file, as old as the publisher's build, tells nothing.
#[test]
fn a_build_stock_lake_failed_is_told_by_its_setup_file() {
    use slean_pack::held::{settle, tried_since};
    let build = tmp_dir("tried");
    let (olean, pack) = (
        build.join("lib/lean/P/M.olean"),
        build.join("lib/lean/P/M.slean"),
    );
    let setup = build.join("ir/P/M.setup.json");
    for f in [&pack, &setup] {
        std::fs::create_dir_all(f.parent().unwrap()).unwrap();
    }
    std::fs::write(&pack, make_module_pack("P.M", 1, None, None).0).unwrap();
    assert!(!tried_since(&olean, &pack), "no setup file");
    std::fs::write(&setup, "{}").unwrap();
    let written = std::fs::metadata(&pack).unwrap().modified().unwrap();
    let wrote_setup = |at| {
        let f = std::fs::File::options().append(true).open(&setup).unwrap();
        f.set_modified(at).unwrap();
    };
    let day = std::time::Duration::from_secs(86400);
    wrote_setup(written - day);
    assert!(!tried_since(&olean, &pack), "an install's");
    wrote_setup(written + day);
    assert!(tried_since(&olean, &pack));
    settle(&olean, &pack).unwrap();
    assert!(!tried_since(&olean, &pack), "settled");
    assert_eq!(std::fs::read(&setup).unwrap(), b"{}");
    let _ = std::fs::remove_dir_all(&build);
}
