//! Build a database from the reference toolchain's .olean files and check it against them.

use slean_db::{Db, build};
use slean_olean::closure::{SearchPath, mod_name};
use slean_olean::decode::ConstantInfo;
use slean_term::Terms;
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

/// spec 017 FR30: the module order of an environment is Lean's (Init.Prelude first, the root last).
#[test]
fn build_open_and_look_up() {
    let search = SearchPath::new(vec![lib_lean()]);
    let (bytes, stats) = build(&search, &[mod_name("Init.Core")]).unwrap();
    assert!(stats.modules > 5 && stats.proofs > 100, "{stats:?}");
    let db = Db::from_vec(bytes).unwrap();
    db.validate().unwrap();
    assert_eq!(db.module_name(db.roots()[0]), "Init.Core");
    // Module order: Init.Prelude first, the root last.
    let env = db.env(&db.roots());
    assert_eq!(db.module_name(env.order[0]), "Init.Prelude");
    assert_eq!(db.module_name(*env.order.last().unwrap()), "Init.Core");

    let nat = db.name_id("Nat").unwrap();
    let c = env.find(&db, nat).unwrap().unwrap();
    match db.constant(c).unwrap() {
        ConstantInfo::Induct { ctors, .. } => {
            let names: Vec<String> = ctors
                .iter()
                .map(|n| db.terms().name_to_string(*n))
                .collect();
            assert_eq!(names, ["Nat.zero", "Nat.succ"]);
        }
        other => panic!("Nat is {}", other.kind_str()),
    }

    // A theorem: its private version resolves, and its proof decodes into an overlay.
    let thm = db.name_id("Nat.lt_irrefl").unwrap();
    let recs = db.records_named(thm);
    let c = env.find(&db, thm).unwrap().unwrap();
    assert!(recs.contains(&c));
    let mut local = db.terms().local();
    let proof = db.load_proof(c, &mut local).unwrap();
    assert!(!proof.is_none());
    assert!(db.name_id("Not.A.Name.Anywhere").is_none());
}

/// spec 017 FR38: a database whose record and index sections are stored under the zstd codec
/// opens to the same database (decoded once at open: modules, constants, lookups, indexes and
/// the full reference check all agree), its relayout keeps each section's codec, and a term store
/// or proof section stored under a codec is refused (they are read in place).
#[test]
fn coded_sections_open_to_the_same_database() {
    use slean_db::format::{self, codec, sec};
    let search = SearchPath::new(vec![lib_lean()]);
    let (bytes, _) = build(&search, &[mod_name("Init.Core")]).unwrap();
    let raw = Db::from_vec(bytes).unwrap();
    let in_place = [
        sec::TERMS,
        sec::PROOF_OFFSETS,
        sec::PROOFS,
        sec::PROOF_META,
        sec::PROOF_BLOCKS,
        sec::PROOFS_Z,
    ];
    let coded: Vec<(u32, u32, Vec<u8>)> = raw
        .sections()
        .iter()
        .map(|(id, _)| {
            let b = raw.section_bytes(*id).unwrap();
            if in_place.contains(id) {
                (*id, codec::RAW, b.to_vec())
            } else {
                (*id, codec::ZSTD, format::encode_section(codec::ZSTD, b))
            }
        })
        .collect();
    let stored: Vec<(u32, u32, &[u8])> = coded.iter().map(|(i, c, b)| (*i, *c, &b[..])).collect();
    let file = format::assemble_coded(&raw.lean_version, &raw.githash, &stored);
    let db = Db::from_vec(file).unwrap();
    db.validate().unwrap();
    assert_eq!(db.stored_section(sec::CONSTS).unwrap().0, codec::ZSTD);
    for (id, _) in raw.sections() {
        assert_eq!(
            raw.section_bytes(*id),
            db.section_bytes(*id),
            "section {id}"
        );
    }
    assert_eq!(db.modules().len(), raw.modules().len());
    let env = db.env(&db.roots());
    let nat = db.name_id("Nat").unwrap();
    assert_eq!(
        env.find(&db, nat).unwrap(),
        raw.env(&raw.roots()).find(&raw, nat).unwrap()
    );
    // A relayout keeps the codecs.
    let relaid = slean_db::build::relayout(&db, Default::default()).unwrap();
    let again = Db::from_vec(relaid.main).unwrap();
    assert_eq!(again.stored_section(sec::CONSTS).unwrap().0, codec::ZSTD);
    // The term store is read in place: stored under a codec, the database is refused.
    let bad: Vec<(u32, u32, &[u8])> = stored
        .iter()
        .map(|&(i, c, b)| {
            if i == sec::TERMS {
                (i, codec::ZSTD, b)
            } else {
                (i, c, b)
            }
        })
        .collect();
    let file = format::assemble_coded(&raw.lean_version, &raw.githash, &bad);
    assert!(Db::from_vec(file).is_err());
}

/// spec 017 FR39: Init.Core's database packs to a compact database several times smaller, which
/// unpacks to the same database: every section the same but the term store, which is the same
/// store (the two compact forms agree), with the name fingerprints recomputed; lookups agree.
/// Opened from a file, the unpacked form is kept in the cache directory and mapped from there.
#[test]
fn compact_database_unpacks_to_the_same_database() {
    use slean_db::format::sec;
    let search = SearchPath::new(vec![lib_lean()]);
    let (bytes, _) = build(&search, &[mod_name("Init.Core")]).unwrap();
    let raw = Db::from_vec(bytes).unwrap();
    let c = slean_db::compact::pack(&raw).unwrap();
    assert!(slean_db::compact::is_compact(&c));
    // spec 017 FR39: the term store's compact form, and the records, under brotli.
    {
        use slean_db::format::{self, codec};
        let h = format::parse_header(&c).unwrap();
        let codec_of = |s: u32| {
            h.sections
                .iter()
                .zip(&h.codecs)
                .find(|((id, _), _)| *id == s)
                .map(|(_, c)| *c)
        };
        assert_eq!(codec_of(sec::TERMS), Some(codec::COMPACT_TERMS));
        assert_eq!(codec_of(sec::CONSTS), Some(codec::ZSTD));
        // A term store cut short, or whose frame is damaged, is refused.
        let with_terms = |f: &dyn Fn(&mut Vec<u8>)| {
            let parts: Vec<(u32, u32, Vec<u8>)> = h
                .sections
                .iter()
                .zip(&h.codecs)
                .map(|((id, r), k)| {
                    let mut b = c[r.clone()].to_vec();
                    if *id == sec::TERMS {
                        f(&mut b);
                    }
                    (*id, *k, b)
                })
                .collect();
            let refs: Vec<(u32, u32, &[u8])> =
                parts.iter().map(|(i, k, b)| (*i, *k, &b[..])).collect();
            format::assemble_coded(&h.lean_version, &h.githash, &refs)
        };
        let cut = with_terms(&|b| b.truncate(b.len() - 1));
        assert!(slean_db::compact::unpack(&cut).is_err(), "a cut frame");
        let damaged = with_terms(&|b| b[0..4].copy_from_slice(&u32::MAX.to_le_bytes()));
        assert!(
            slean_db::compact::unpack(&damaged).is_err(),
            "a frame without its magic"
        );
        assert!(slean_db::compact::unpack(&with_terms(&|_| ())).is_ok());
    }
    assert!(
        c.len() * 3 < raw.file_len(),
        "{} vs {}",
        c.len(),
        raw.file_len()
    );
    let db = Db::from_vec(c.clone()).unwrap();
    db.validate().unwrap();
    for (id, _) in raw.sections() {
        if *id == sec::TERMS {
            assert_eq!(raw.terms().to_compact(), db.terms().to_compact());
        } else {
            assert_eq!(
                raw.section_bytes(*id),
                db.section_bytes(*id),
                "section {id}"
            );
        }
    }
    let env = db.env(&db.roots());
    let thm = db.name_id("Nat.lt_irrefl").unwrap();
    assert_eq!(
        env.find(&db, thm).unwrap(),
        raw.env(&raw.roots()).find(&raw, thm).unwrap()
    );
    // From a file: unpacked once into the cache directory, mapped from there.
    let dir = std::env::temp_dir().join(format!("slean-db-compact-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // SAFETY: no other test of this process sets or depends on `SLEAN_TUNE` (its `db-cache-dir` is
    // this test's alone).
    unsafe {
        std::env::set_var(
            "SLEAN_TUNE",
            format!("db-cache-dir={}", dir.join("cache").display()),
        )
    };
    let path = dir.join("init.sleandb");
    std::fs::write(&path, &c).unwrap();
    let opened = Db::open(&path).unwrap();
    assert_eq!(opened.modules().len(), raw.modules().len());
    let cached = slean_db::compact::cache_path(&path).unwrap();
    assert!(cached.is_file());
    assert!(!slean_db::compact::is_compact(
        &std::fs::read(&cached).unwrap()
    ));
    let again = Db::open(&path).unwrap();
    assert_eq!(again.consts().len(), raw.consts().len());
    std::fs::remove_dir_all(&dir).unwrap();
}
