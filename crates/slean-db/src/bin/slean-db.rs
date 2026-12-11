//! Development tool for slean-db: `slean-db <command> ...`.
//!
//! - `build --out <file> --roots=A,B <search dir>...`  build a database from .olean files
//! - `stats <file>`                                     open (timed) and summarize
//! - `find <file> <name>`                              constant records with that name
//! - `verify <file> <search dir>...`                   compare every record and proof with the
//!                                                      .olean files it was built from

use rayon::prelude::*;
use slean_db::{Db, build, format, summary};
use slean_olean::ModuleData;
use slean_olean::closure::{SearchPath, mod_name, open_closure};
use slean_olean::decode::Decoder;
use slean_olean::print::expr_string;
use slean_olean::term::TermsSink;
use slean_term::{ExprId, Terms};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let r = match args.first().map(String::as_str) {
        Some("build") => cmd_build(&args[1..]),
        Some("stats") => cmd_stats(&args[1..]),
        Some("find") => cmd_find(&args[1..]),
        Some("verify") => cmd_verify(&args[1..]),
        Some("instances") => cmd_instances(&args[1..]),
        Some("simp") => cmd_simp(&args[1..]),
        _ => {
            eprintln!("usage: slean-db build|stats|find|verify ...");
            return ExitCode::from(2);
        }
    };
    match r {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

fn opt<'a>(args: &'a [String], key: &str) -> Option<&'a str> {
    args.iter().find_map(|a| a.strip_prefix(key))
}

fn search_path(args: &[String]) -> SearchPath {
    SearchPath::new(
        args.iter()
            .filter(|a| !a.starts_with("--"))
            .map(PathBuf::from)
            .collect(),
    )
}

fn cmd_build(args: &[String]) -> slean_db::Result<()> {
    let out = opt(args, "--out=").expect("--out=<file>");
    let roots: Vec<_> = opt(args, "--roots=")
        .expect("--roots=A,B")
        .split(',')
        .map(mod_name)
        .collect();
    let t = Instant::now();
    let (bytes, s) = build(&search_path(args), &roots)?;
    std::fs::write(out, &bytes).map_err(|e| slean_db::Error::Io(out.into(), e))?;
    println!(
        "{} modules, {} constant records, {} proofs: {} MB (terms {} MB, proofs {} MB) in {:.2?}",
        s.modules,
        s.constants,
        s.proofs,
        s.total_bytes / 1_000_000,
        s.term_bytes / 1_000_000,
        s.proof_bytes / 1_000_000,
        t.elapsed()
    );
    println!(
        "  open closure {:.2?}, decode interfaces {:.2?}, freeze {:.2?}, fingerprints {:.2?}, encode proofs {:.2?}, assemble {:.2?}",
        s.open_closure, s.decode_interfaces, s.freeze, s.fingerprints, s.encode_proofs, s.assemble
    );
    Ok(())
}

fn cmd_stats(args: &[String]) -> slean_db::Result<()> {
    let t = Instant::now();
    let db = Db::open(Path::new(&args[0]))?;
    let opened = t.elapsed();
    println!("opened in {opened:.2?}");
    println!("{}", summary(&db));
    if args.iter().any(|a| a == "--validate") {
        let t = Instant::now();
        db.validate()?;
        println!("validated in {:.2?}", t.elapsed());
    }
    Ok(())
}

fn cmd_find(args: &[String]) -> slean_db::Result<()> {
    let t = Instant::now();
    let db = Db::open(Path::new(&args[0]))?;
    let Some(n) = db.name_id(&args[1]) else {
        println!("no name {} in the database", args[1]);
        return Ok(());
    };
    let env = db.env(&db.roots());
    let resolved = env.find(&db, n)?;
    for c in db.records_named(n) {
        let r = db.consts()[c as usize];
        let ci = db.constant(c)?;
        println!(
            "#{c} {} {} in {} (vis {}){}: {}",
            ci.kind_str(),
            db.terms().name_to_string(n),
            db.module_name(r.module),
            r.vis,
            if Some(c) == resolved {
                " [resolved]"
            } else {
                ""
            },
            expr_string(db.terms(), ci.cv().ty, 60)
        );
    }
    println!("in {:.2?} (including open)", t.elapsed());
    Ok(())
}

/// Every record and proof of the database equals the olean decode of the same closure:
/// oleans are decoded into overlays on the database's own store, so equal terms have equal ids.
fn cmd_verify(args: &[String]) -> slean_db::Result<()> {
    let t = Instant::now();
    let db = Db::open(Path::new(&args[0]))?;
    let roots: Vec<_> = db
        .roots()
        .iter()
        .map(|&r| mod_name(&db.module_name(r)))
        .collect();
    let closure = open_closure(&search_path(&args[1..]), &roots)?;
    if closure.len() != db.modules().len() {
        return Err(slean_db::Error::Corrupt(format!(
            "{} modules in the closure, {} in the database",
            closure.len(),
            db.modules().len()
        )));
    }
    let consts = AtomicUsize::new(0);
    let proofs = AtomicUsize::new(0);
    let errors: Vec<String> = closure
        .par_iter()
        .enumerate()
        .map_init(
            || db.terms().local(),
            |local, (mi, m)| -> Vec<String> {
                let mut errs = Vec::new();
                let rec = db.modules()[mi];
                if db.module_name(mi as u32) != slean_olean::closure::mod_name_string(&m.name) {
                    errs.push(format!("module {mi} name differs"));
                    return errs;
                }
                let mut ptrs: Vec<slean_olean::Ptr> = m.data.constants.clone();
                if m.image.parts().len() > 1 {
                    let public = match ModuleData::read(&m.image, m.image.parts()[0].root()) {
                        Ok(p) => p,
                        Err(e) => return vec![e.to_string()],
                    };
                    let private: rustc_hash::FxHashSet<u64> =
                        m.data.constants.iter().map(|p| p.0).collect();
                    ptrs.extend(public.constants.iter().filter(|p| !private.contains(&p.0)));
                }
                if ptrs.len() != rec.consts_len as usize {
                    errs.push(format!(
                        "{}: {} constants, {} records",
                        m.path.display(),
                        ptrs.len(),
                        rec.consts_len
                    ));
                    return errs;
                }
                for (k, &p) in ptrs.iter().enumerate() {
                    let c = rec.consts_off + k as u32;
                    let r = (|| -> slean_db::Result<Option<String>> {
                        let mut sink = TermsSink(&mut *local);
                        let mut dec = Decoder::new(&m.image, &mut sink);
                        let (mut ci, proof) = dec.constant_opts(p, true)?;
                        drop(dec);
                        let mut stored = db.constant(c)?;
                        if let Some(_) = proof {
                            unreachable!("values are decoded");
                        }
                        let ok_value =
                            if let slean_olean::decode::ConstantInfo::Thm { value, .. } = &mut ci {
                                let v = *value;
                                let w = db.load_proof(c, &mut *local)?;
                                *value = ExprId::NONE;
                                proofs.fetch_add(1, Ordering::Relaxed);
                                if v != w {
                                    Some(format!(
                                        "proof differs: {} vs {}",
                                        expr_string(&*local, v, 30),
                                        expr_string(&*local, w, 30)
                                    ))
                                } else {
                                    None
                                }
                            } else {
                                None
                            };
                        if let Some(m) = ok_value {
                            return Ok(Some(m));
                        }
                        // The database's base ids must be what the olean decode interns to.
                        if let slean_olean::decode::ConstantInfo::Thm { value, .. } = &mut stored {
                            *value = ExprId::NONE;
                        }
                        Ok((ci != stored).then(|| format!("record differs: {ci:?} vs {stored:?}")))
                    })();
                    consts.fetch_add(1, Ordering::Relaxed);
                    match r {
                        Ok(None) => {}
                        Ok(Some(msg)) => errs.push(format!(
                            "{} #{c} {}: {msg}",
                            m.path.display(),
                            db.terms()
                                .name_to_string(slean_term::NameId(db.consts()[c as usize].name))
                        )),
                        Err(e) => errs.push(format!("{} #{c}: {e}", m.path.display())),
                    }
                    local.clear();
                }
                errs
            },
        )
        .flatten()
        .collect();
    for e in errors.iter().take(10) {
        eprintln!("{e}");
    }
    println!(
        "{} records and {} proofs checked against the oleans: {} differ, {:.2?}",
        consts.load(Ordering::Relaxed),
        proofs.load(Ordering::Relaxed),
        errors.len(),
        t.elapsed()
    );
    let _ = format::NONE;
    if errors.is_empty() {
        Ok(())
    } else {
        Err(slean_db::Error::Corrupt(format!(
            "{} differences",
            errors.len()
        )))
    }
}

/// `instances <file> [--env=A,B]`: the instance tree of the environment importing A, B (default:
/// the database's roots), in the format of the instance-tree oracle.
fn cmd_instances(args: &[String]) -> slean_db::Result<()> {
    let db = Db::open(Path::new(&args[0]))?;
    let roots: Vec<u32> = match opt(args, "--env=") {
        Some(list) => list
            .split(',')
            .map(|m| {
                db.module_index(m).ok_or_else(|| {
                    slean_db::Error::Corrupt(format!("no module {m} in the database"))
                })
            })
            .collect::<slean_db::Result<_>>()?,
        None => db.roots(),
    };
    let env = db.env(&roots);
    let idx = db.instances();
    if args.iter().any(|a| a == "--debug-roots") {
        let mut seen = std::collections::HashSet::new();
        for e in idx.global_entries(&env) {
            let k = idx.keys(e)[0];
            if seen.insert(k) {
                let r = &idx.entries[e as usize];
                println!(
                    "{} {:016x} {} #{} pos {}",
                    idx.key_string(&k),
                    slean_db::dtree::key_hash(db.terms(), &k),
                    db.module_name(r.module),
                    r.index,
                    env.position(r.module).unwrap()
                );
            }
        }
        return Ok(());
    }
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    idx.dump(&env, &mut out)
        .map_err(|e| slean_db::Error::Io("stdout".into(), e))?;
    Ok(())
}

/// `simp <file> [--set=NAME] [--env=A,B]`: the pre and post tries of every simp set (or one), in
/// the format of the simp oracle (`SET name`, `PRE`, `POST`).
fn cmd_simp(args: &[String]) -> slean_db::Result<()> {
    let db = Db::open(Path::new(&args[0]))?;
    let roots: Vec<u32> = match opt(args, "--env=") {
        Some(list) => list
            .split(',')
            .map(|m| {
                db.module_index(m).ok_or_else(|| {
                    slean_db::Error::Corrupt(format!("no module {m} in the database"))
                })
            })
            .collect::<slean_db::Result<_>>()?,
        None => db.roots(),
    };
    let env = db.env(&roots);
    let simp = db.simp();
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    let io = |e| slean_db::Error::Io("stdout".into(), e);
    for s in 0..simp.sets.len() as u32 {
        let name = db
            .terms()
            .name_to_string(slean_term::NameId(simp.sets[s as usize].name));
        if opt(args, "--set=").is_some_and(|n| n != name) {
            continue;
        }
        use std::io::Write;
        writeln!(out, "SET {name}").map_err(io)?;
        simp.dump(s, &env, &mut out).map_err(io)?;
    }
    Ok(())
}
