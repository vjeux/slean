//! spec 003 FR14, FR18: a database file (slean-db's `Db`, spec 018) cut short, or with any of its
//! bytes changed, is refused when it opens or read safely: every accessor answers, with a value or
//! an error, on whatever opened (no panic, no loop, no allocation a field sized).

use slean_db::format::{self, kind};
use slean_db::{BuildOptions, Db, ProofsMode, build_with};
use slean_olean::closure::{SearchPath, mod_name};
use slean_term::NameId;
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

/// Every accessor a reader of a database uses, over everything it holds.
fn read_all(db: &Db) {
    let nmods = db.modules().len() as u32;
    for m in 0..nmods {
        let _ = db.module_name(m);
        let _ = db.imports(m);
        for a in db.ext_arrays(m) {
            let _ = db.ext_name(a.ext);
            let _ = db.ext_entry_fps(a);
        }
    }
    let env = db.env(&db.roots());
    let mut overlay = db.terms().local();
    for c in 0..db.consts().len() as u32 {
        let _ = db.constant(c);
        let _ = db.const_fps(c);
        let r = db.consts()[c as usize];
        let _ = db.records_named(NameId(r.name));
        let _ = env.find(db, NameId(r.name));
        if r.kind == kind::THM {
            let _ = db.load_proof(c, &mut overlay);
        }
    }
    let mut out = Vec::new();
    let inst = db.instances();
    for e in 0..inst.entries.len() as u32 {
        let _ = inst.keys(e);
        let _ = inst.synth_order(e);
    }
    let _ = inst.dump(&env, &mut out);
    let _ = inst.merkle(&env);
    let simp = db.simp();
    for s in 0..simp.sets.len() as u32 {
        let _ = simp.dump(s, &env, &mut out);
        let _ = simp.merkle(s, false, &env);
        let _ = simp.merkle(s, true, &env);
    }
    let _ = slean_db::summary(db);
}

/// spec 003 FR14, FR18: the databases of `Init.Prelude`, proofs inline plain and in small zstd
/// blocks, cut short at every section boundary and through each section, and with bytes changed
/// through every section (each record table, the proof offsets and blocks, the term store): each
/// is refused when it opens, or every accessor reads it without a panic. A database whose ids it
/// read from disk unchecked (`Db::open` did not run `Db::validate`; a proof block's size sized
/// its buffer) panicked or aborted here.
#[test]
fn every_cut_and_change_of_a_database_is_refused_or_read_safely() {
    let search = SearchPath::new(vec![lib_lean()]);
    let (mut refused, mut read) = (0usize, 0usize);
    for block_size in [0, 4096] {
        let built = build_with(
            &search,
            &[mod_name("Init.Prelude")],
            BuildOptions {
                proofs: ProofsMode::Inline,
                block_size,
                values: false,
            },
        )
        .unwrap();
        let bytes = built.main;
        // The whole database opens and reads (the positive control).
        read_all(&Db::from_vec(bytes.clone()).unwrap());
        let header = format::parse_header(&bytes).unwrap();
        let mut cases: Vec<Vec<u8>> = Vec::new();
        for (_, r) in &header.sections {
            for cut in [r.start, r.start + 1, (r.start + r.end) / 2, r.end - 1] {
                if cut < bytes.len() {
                    cases.push(bytes[..cut].to_vec());
                }
            }
            // Up to 24 places through the section, each word's bytes set to 0xff, cleared, and
            // its low byte nudged up.
            let step = ((r.end - r.start) / 24).max(4) & !3;
            let mut at = r.start;
            while at + 4 <= r.end {
                for change in 0..3u8 {
                    let mut b = bytes.clone();
                    match change {
                        0 => b[at..at + 4].fill(0xff),
                        1 => b[at..at + 4].fill(0),
                        _ => b[at] = b[at].wrapping_add(1),
                    }
                    cases.push(b);
                }
                at += step;
            }
        }
        for case in cases {
            match Db::from_vec(case) {
                Ok(db) => {
                    read_all(&db);
                    read += 1;
                }
                Err(_) => refused += 1,
            }
        }
    }
    assert!(refused > 0 && read > 0, "{refused} refused, {read} read");
}
