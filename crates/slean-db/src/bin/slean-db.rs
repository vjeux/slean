//! Development tool for slean-db: `slean-db <command> ...`.
//!
//! - `build --out=<file> --roots=A,B [--layout=inline|companion|omit] [--compress[=BYTES]]
//!   <search dir>...`                                build a database from .olean files (a
//!                                                      companion proofs file next to it)
//! - `relayout <file> --out=<file> [--layout=...] [--compress[=BYTES]]`
//!                                                      the same database, proofs laid out anew
//! - `pack <file> --out=<file>`                       the compact form of a database (spec 018
//!                                                      FR11): compact term store, zstd sections
//! - `unpack <file> --out=<file>`                     the database a compact file stands for
//! - `stats <file> [--sections]`                       open (timed) and summarize
//! - `find <file> <name>`                              constant records with that name
//! - `verify <file> <search dir>...`                   compare every record and proof with the
//!                                                      .olean files it was built from
//! - `proofs <file> [--cache-mb=N] [--release]`        decode every proof (parallel), reporting
//!                                                      time, the block cache and peak memory
//!
//! Commands that read proofs attach `--proofs=<file>`, or the database's companion proofs file.

use rayon::prelude::*;
use slean_db::{BuildOptions, Db, ProofsMode, build_with, format, summary};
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
        Some("proofs") => cmd_proofs(&args[1..]),
        Some("relayout") => cmd_relayout(&args[1..]),
        Some("pack") => cmd_pack(&args[1..]),
        Some("unpack") => cmd_unpack(&args[1..]),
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
    let layout = layout_options(args)?;
    let t = Instant::now();
    let built = build_with(&search_path(args), &roots, layout)?;
    let s = &built.stats;
    write_built(out, &built)?;
    println!(
        "{} modules, {} constant records, {} proofs: {} MB (terms {} MB, proofs {} MB, stored {} MB) in {:.2?}",
        s.modules,
        s.constants,
        s.proofs,
        s.total_bytes / 1_000_000,
        s.term_bytes / 1_000_000,
        s.proof_bytes / 1_000_000,
        s.proof_stored_bytes / 1_000_000,
        t.elapsed()
    );
    println!(
        "  open closure {:.2?}, decode interfaces {:.2?}, freeze {:.2?}, fingerprints {:.2?}, encode proofs {:.2?}, assemble {:.2?}",
        s.open_closure, s.decode_interfaces, s.freeze, s.fingerprints, s.encode_proofs, s.assemble
    );
    Ok(())
}

/// The proof layout of `build` and `relayout`: `--layout=inline|companion|omit` (default inline)
/// and `--compress[=BYTES]` (zstd blocks of at least BYTES, default 256 KiB; none without it).
fn layout_options(args: &[String]) -> slean_db::Result<BuildOptions> {
    let proofs = match opt(args, "--layout=").unwrap_or("inline") {
        "inline" => ProofsMode::Inline,
        "companion" => ProofsMode::Companion,
        "omit" => ProofsMode::Omit,
        p => {
            return Err(slean_db::Error::Unsupported(format!(
                "--layout={p}: inline, companion or omit"
            )));
        }
    };
    let block_size = match (
        args.iter().any(|a| a == "--compress"),
        opt(args, "--compress="),
    ) {
        (_, Some(n)) => n
            .parse()
            .map_err(|_| slean_db::Error::Unsupported(format!("--compress={n}")))?,
        (true, None) => slean_db::proofs::DEFAULT_BLOCK,
        (false, None) => 0,
    };
    Ok(BuildOptions { proofs, block_size })
}

/// Write a build's database file, and its companion proofs file next to it.
fn write_built(out: &str, built: &slean_db::Built) -> slean_db::Result<()> {
    std::fs::write(out, &built.main).map_err(|e| slean_db::Error::Io(out.into(), e))?;
    let path = Db::companion_path(Path::new(out));
    match &built.proofs {
        Some(p) => {
            std::fs::write(&path, p).map_err(|e| slean_db::Error::Io(path.clone(), e))?;
            println!("proofs: {} ({} bytes)", path.display(), p.len());
        }
        // A stale companion file would not attach anyway; don't leave one behind.
        None => {
            let _ = std::fs::remove_file(&path);
        }
    }
    Ok(())
}

/// `relayout <file> --out=<file> [--layout=...] [--compress[=BYTES]]`: the same database with its
/// proofs laid out anew (spec 018 FR8), every other section copied.
fn cmd_relayout(args: &[String]) -> slean_db::Result<()> {
    let out = opt(args, "--out=").expect("--out=<file>");
    let db = open_db(args)?;
    let t = Instant::now();
    let built = slean_db::relayout(&db, layout_options(args)?)?;
    write_built(out, &built)?;
    println!(
        "{out}: {} bytes (proof tier {} bytes, {} proofs) in {:.2?}",
        built.main.len(),
        built.stats.proof_stored_bytes,
        built.stats.proofs,
        t.elapsed()
    );
    Ok(())
}

/// `pack <file> --out=<file>`: the compact form of a database (spec 018 FR11).
fn cmd_pack(args: &[String]) -> slean_db::Result<()> {
    let out = opt(args, "--out=").expect("--out=<file>");
    let db = Db::open(Path::new(&args[0]))?;
    let t = Instant::now();
    let c = slean_db::compact::pack(&db)?;
    std::fs::write(out, &c).map_err(|e| slean_db::Error::Io(out.into(), e))?;
    println!(
        "{out}: {} bytes (from {} bytes) in {:.2?}",
        c.len(),
        db.file_len(),
        t.elapsed()
    );
    Ok(())
}

/// `unpack <file> --out=<file>`: the database a compact file stands for (spec 018 FR11).
fn cmd_unpack(args: &[String]) -> slean_db::Result<()> {
    let out = opt(args, "--out=").expect("--out=<file>");
    let b = std::fs::read(&args[0]).map_err(|e| slean_db::Error::Io(args[0].clone().into(), e))?;
    let t = Instant::now();
    let raw = slean_db::compact::unpack(&b)?;
    std::fs::write(out, &raw).map_err(|e| slean_db::Error::Io(out.into(), e))?;
    println!(
        "{out}: {} bytes (from {} bytes) in {:.2?}",
        raw.len(),
        b.len(),
        t.elapsed()
    );
    Ok(())
}

/// Open a database, attaching `--proofs=<file>` or its companion proofs file when there is one.
fn open_db(args: &[String]) -> slean_db::Result<Db> {
    let path = Path::new(&args[0]);
    let mut db = Db::open(path)?;
    if db.proof_meta.kind == slean_db::proofs::kind::COMPANION {
        let p = opt(args, "--proofs=")
            .map(PathBuf::from)
            .unwrap_or_else(|| Db::companion_path(path));
        if p.exists() {
            db.attach_proofs(&p)?;
        }
    }
    Ok(db)
}

fn cmd_stats(args: &[String]) -> slean_db::Result<()> {
    if args.iter().any(|a| a == "--stored") {
        // The sections as the file stores them (a compact file's, without unpacking it).
        let b =
            std::fs::read(&args[0]).map_err(|e| slean_db::Error::Io(args[0].clone().into(), e))?;
        let h = format::parse_header(&b)?;
        let mut v: Vec<_> = h.sections.iter().zip(&h.codecs).collect();
        v.sort_by_key(|((_, r), _)| std::cmp::Reverse(r.len()));
        println!("{}: {} bytes", args[0], b.len());
        for ((id, r), c) in v {
            println!(
                "  section {id:>2} {:<14} {:>12} bytes, codec {c}",
                format::section_name(*id),
                r.len()
            );
        }
        return Ok(());
    }
    let t = Instant::now();
    let db = open_db(args)?;
    let opened = t.elapsed();
    println!("opened in {opened:.2?}");
    println!("{}", summary(&db));
    let m = db.proof_meta;
    println!(
        "proofs: {} ({}{}), store {}",
        m.count,
        match m.kind {
            slean_db::proofs::kind::INLINE => "inline",
            slean_db::proofs::kind::COMPANION => "companion file",
            _ => "omitted",
        },
        if m.compressed != 0 {
            ", zstd blocks"
        } else {
            ""
        },
        match db.proof_store() {
            Some(s) => format!("attached, {} bytes", s.stored_bytes()),
            None => "not attached".into(),
        }
    );
    if args.iter().any(|a| a == "--sections") {
        for (id, r) in db.sections() {
            let codec = db.stored_section(*id).map_or(0, |s| s.0);
            let decoded = db.section_bytes(*id).map_or(0, |b| b.len());
            println!(
                "  section {id:>2} {:<14} {:>12} bytes at {}{}",
                format::section_name(*id),
                r.len(),
                r.start,
                if codec == format::codec::RAW {
                    String::new()
                } else {
                    format!(" (codec {codec}, {decoded} bytes decoded)")
                }
            );
        }
    }
    if args.iter().any(|a| a == "--validate") {
        let t = Instant::now();
        db.validate()?;
        println!("validated in {:.2?}", t.elapsed());
    }
    Ok(())
}

/// The peak resident memory of this process (`VmHWM`), in bytes.
fn peak_rss() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("VmHWM:"))
                .and_then(|l| l.split_whitespace().nth(1))
                .and_then(|kb| kb.parse::<u64>().ok())
        })
        .map_or(0, |kb| kb * 1024)
}

/// Decode every proof, in parallel, each into a worker's overlay that is cleared after it (as a
/// checker drops a proof once it is checked), with the block cache bounded by `--cache-mb`;
/// `--release` also drops the proof tier's resident pages after each module's proofs.
fn cmd_proofs(args: &[String]) -> slean_db::Result<()> {
    let mut db = open_db(args)?;
    if let Some(mb) = opt(args, "--cache-mb=") {
        let mb: usize = mb
            .parse()
            .map_err(|_| slean_db::Error::Unsupported(format!("--cache-mb={mb}")))?;
        db.proof_store_mut()
            .ok_or(slean_db::Error::NoProofs)?
            .set_cache_budget(mb << 20);
    }
    let release = args.iter().any(|a| a == "--release");
    let t = Instant::now();
    let nodes = AtomicUsize::new(0);
    let thms: Vec<Vec<u32>> = {
        let mut by_module = vec![Vec::new(); db.modules().len()];
        for (i, r) in db.consts().iter().enumerate() {
            if r.kind == format::kind::THM {
                by_module[r.module as usize].push(i as u32);
            }
        }
        by_module
    };
    thms.par_iter().try_for_each_init(
        || db.terms().local(),
        |local, cs| -> slean_db::Result<()> {
            for &c in cs {
                db.load_proof(c, &mut *local)?;
                nodes.fetch_add(local.num_local_exprs(), Ordering::Relaxed);
                local.clear();
            }
            if release && let Some(s) = db.proof_store() {
                s.release_pages();
            }
            Ok(())
        },
    )?;
    let store = db.proof_store().ok_or(slean_db::Error::NoProofs)?;
    println!(
        "{} proofs ({} local expressions) decoded in {:.2?}; cache {:?}; peak RSS {} MB",
        db.num_proofs(),
        nodes.load(Ordering::Relaxed),
        t.elapsed(),
        store.cache_stats(),
        peak_rss() >> 20
    );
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
    let db = open_db(args)?;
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
