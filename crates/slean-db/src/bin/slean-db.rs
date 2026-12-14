//! Development tool for slean-db: `slean-db <command> ...`.
//!
//! - `build --out=<file> --roots=A,B [--layout=inline|companion|omit] [--compress[=BYTES]] [--values]
//!   <search dir>...`                                build a database from .olean files (a
//!                                                      companion proofs file next to it)
//! - `relayout <file> --out=<file> [--layout=...] [--compress[=BYTES]]`
//!                                                      the same database, proofs laid out anew
//! - `pack <file> --out=<file>`                       the compact form of a database (spec 018
//!                                                      FR11): compact term store, zstd sections
//! - `unpack <file> --out=<file>`                     the database a compact file stands for
//! - `values --roots=A,B [--dump-refs=<file>] <dir>...` how a closure's module parts hash-cons:
//!                                                      objects, distinct ones, and a pointer-free
//!                                                      encoding's size (raw, zstd)
//! - `store --roots=A,B [--check] <dir>...`          encode a closure's value store (spec 018 FR12),
//!                                                      decode it, and with `--check` compare every
//!                                                      part compacted from it with its file
//! - `hydrate <file> --out=<dir>`                    write every module file of the database's value
//!                                                      store under a directory (spec 018 FR13)
//! - `stats <file> [--sections]`                       open (timed) and summarize
//! - `find <file> <name>`                              constant records with that name
//! - `verify <file> <search dir>...`                   compare every record and proof with the
//!                                                      .olean files it was built from
//! - `proofs <file> [--cache-mb=N] [--release]`        decode every proof (parallel), reporting
//!                                                      time, the block cache and peak memory
//!
//! Commands that read proofs attach `--proofs=<file>`, or the database's companion proofs file.

mod values_par;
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
        Some("values") => cmd_values(&args[1..]),
        Some("values-par") => values_par::cmd_values_par(&args[1..]),
        Some("store") => cmd_store(&args[1..]),
        Some("hydrate") => cmd_hydrate(&args[1..]),
        Some("lazy-probe") => cmd_lazy_probe(&args[1..]),
        Some("columns") => cmd_columns(&args[1..]),
        Some("to-slean") => cmd_to_slean(&args[1..]),
        Some("decode-info") => cmd_decode_info(&args[1..]),
        Some("fill-cache") => cmd_fill_cache(&args[1..]),
        Some("gc-cache") => cmd_gc_cache(&args[1..]),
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

/// spec 038 FR3: the search directories, `.slean` modules found as `lean` finds them.
fn search_path(args: &[String]) -> SearchPath {
    slean_db::native::search_path(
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
        "  open closure {:.2?}, decode interfaces {:.2?}, freeze {:.2?}, renumber {:.2?}, fingerprints {:.2?}, encode proofs {:.2?}, assemble {:.2?}",
        s.open_closure,
        s.decode_interfaces,
        s.freeze,
        s.renumber,
        s.fingerprints,
        s.encode_proofs,
        s.assemble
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
    Ok(BuildOptions {
        proofs,
        block_size,
        values: args.iter().any(|a| a == "--values"),
    })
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
fn put_var(out: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        out.push((v as u8) | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}

/// `values --roots=A,B <dir>...`: every object of every part of a closure's modules (imports
/// first, each part's objects in address order: children first), hash-consed by content (its
/// bytes with its pointer fields blanked, and its children's ids): how many objects there are,
/// how many are distinct, and the size of their pointer-free encoding (each distinct object once:
/// its bytes without the pointer fields, then its children as distances back from its own id),
/// raw and in zstd.
fn cmd_values(args: &[String]) -> slean_db::Result<()> {
    use slean_olean::Ptr;
    use slean_olean::closure::{mod_name, open_closure};
    use slean_olean::image::{TAG_ARRAY, TAG_MAX_CTOR, TAG_MPZ, TAG_STRING};
    let roots: Vec<_> = args
        .iter()
        .find_map(|a| a.strip_prefix("--roots="))
        .unwrap_or("Init")
        .split(',')
        .map(mod_name)
        .collect();
    let search = slean_db::native::search_path(
        args.iter()
            .filter(|a| !a.starts_with("--"))
            .map(PathBuf::from)
            .collect(),
    );
    let t0 = Instant::now();
    let closure = open_closure(&search, &roots)?;
    let mut canon: rustc_hash::FxHashMap<u64, u32> = Default::default();
    let mut table: rustc_hash::FxHashMap<Vec<u8>, u32> = Default::default();
    let mut stream: Vec<u8> = Vec::new();
    // The same encoding in three columns: lengths and formulas, bodies, references.
    let mut cols: [Vec<u8>; 3] = Default::default();
    // Every reference (from, to or MAX for a scalar, the scalar), and each object's in-degree.
    let mut refs: Vec<(u32, u64, u64)> = Vec::new();
    // Per reference: the referencing object's tag, the field's index, its formula (a context for
    // entropy coders; `--dump-refs`).
    let mut ctx: Vec<[u8; 3]> = Vec::new();
    // `--check`: keep every distinct object, and compact each module's parts from them.
    let check = args.iter().any(|a| a == "--check");
    let mut nodes: Vec<ValueNode> = Vec::new();
    let (mut same_parts, mut differ) = (0usize, Vec::<String>::new());
    let dump = args
        .iter()
        .find_map(|a| a.strip_prefix("--dump-refs="))
        .map(PathBuf::from);
    let mut indeg: Vec<u32> = Vec::new();
    let (mut objects, mut bytes, mut part_bytes) = (0usize, 0usize, 0usize);
    let mut derived = 0usize;
    let mut next: u32 = 0;
    let mut key = Vec::new();
    let mut body = Vec::new();
    let mut kids: Vec<Ptr> = Vec::new();
    for m in &closure {
        let img = &m.image;
        for part in img.parts() {
            part_bytes += part.len();
            let range = part.object_range();
            let mut addr = range.start;
            while addr < range.end {
                let o = img.obj(Ptr(addr))?;
                let size = o.aligned_size();
                objects += 1;
                bytes += size;
                // The object's bytes without its pointers (and an MPZ's digits pointer).
                body.clear();
                body.extend_from_slice(o.bytes());
                let slots: Vec<usize> = match o.tag() {
                    0..=TAG_MAX_CTOR => (0..o.num_objs()).map(|i| 8 + 8 * i).collect(),
                    TAG_ARRAY => (0..o.array_len()?).map(|i| 24 + 8 * i).collect(),
                    TAG_MPZ => vec![16],
                    _ => Vec::new(),
                };
                for &s in slots.iter().rev() {
                    if s + 8 <= body.len() {
                        body.drain(s..s + 8);
                    }
                }
                kids.clear();
                kids.extend(o.children());
                key.clear();
                key.extend_from_slice(&body);
                let mut ids = Vec::with_capacity(kids.len());
                for c in &kids {
                    if c.is_scalar() {
                        ids.push((true, c.0));
                    } else {
                        let id = *canon.get(&c.0).ok_or_else(|| {
                            slean_db::Error::Corrupt(format!("{c:?}: not an earlier object"))
                        })?;
                        ids.push((false, u64::from(id)));
                    }
                }
                for &(s, v) in &ids {
                    key.push(u8::from(s));
                    key.extend_from_slice(&v.to_le_bytes());
                }
                // A bignum is never shared by Lean's compactor: each one stays its own object.
                if o.tag() == TAG_MPZ {
                    key.extend_from_slice(&addr.to_le_bytes());
                }
                let id = match table.get(&key) {
                    Some(&id) => id,
                    None => {
                        let id = next;
                        next += 1;
                        // A cached field Lean computes from the children (a Name's hash, a Level's
                        // or an Expr's data) is left out, its formula noted instead.
                        let mut code = 0u8;
                        // The object without what its layout implies: a constructor's tag, field
                        // count and scalars; an array's length; a string's bytes.
                        let mut enc: Vec<u8> = vec![o.tag()];
                        match o.tag() {
                            0..=TAG_MAX_CTOR => {
                                enc.push(o.other());
                                let s = o.scalars();
                                let mut from = 0;
                                if s.len() >= 8 {
                                    let w = u64::from_le_bytes(s[..8].try_into().unwrap());
                                    if let Some(&(c, _)) =
                                        derivable(img, &o).iter().find(|(_, v)| *v == w)
                                    {
                                        code = c;
                                        from = 8;
                                        derived += 1;
                                    }
                                }
                                enc.extend_from_slice(&s[from..]);
                            }
                            TAG_ARRAY => put_var(&mut enc, o.array_len()? as u64),
                            TAG_STRING => enc.extend_from_slice(o.str()?.as_bytes()),
                            _ => enc.extend_from_slice(&body[8.min(body.len())..]),
                        }
                        put_var(&mut stream, (enc.len() as u64) << 5 | u64::from(code));
                        stream.extend_from_slice(&enc);
                        put_var(&mut cols[0], (enc.len() as u64) << 5 | u64::from(code));
                        cols[1].extend_from_slice(&enc);
                        for (fi, &(s, v)) in ids.iter().enumerate() {
                            ctx.push([o.tag(), fi.min(255) as u8, code]);
                            if s {
                                put_var(&mut stream, v << 1 | 1);
                                put_var(&mut cols[2], v << 1 | 1);
                                refs.push((id, u64::MAX, v));
                            } else {
                                put_var(&mut stream, (u64::from(id) - v) << 1);
                                put_var(&mut cols[2], (u64::from(id) - v) << 1);
                                refs.push((id, v, 0));
                                indeg[v as usize] += 1;
                            }
                        }
                        indeg.push(0);
                        table.insert(key.clone(), id);
                        if check {
                            nodes.push(value_node(img, &o, &canon)?);
                        }
                        id
                    }
                };
                canon.insert(addr, id);
                addr += size as u64;
            }
        }
        // `--check`: the module's parts, compacted from the value store, are its files.
        if check {
            let g = ValueGraph(&nodes);
            let h = img.parts()[0].header().clone();
            let mut c = slean_olean::writer::Compactor::new(h.base_addr);
            for part in img.parts() {
                let root = part.root();
                let root = if root.is_scalar() {
                    slean_olean::writer::Child::Scalar(root.0)
                } else {
                    slean_olean::writer::Child::Obj(canon[&root.0])
                };
                let bytes =
                    c.write_part(&g, root, &h.lean_version, &h.githash, h.flags, h.version)?;
                let file = std::fs::read(part.path())
                    .map_err(|e| slean_db::Error::Io(part.path().to_path_buf(), e))?;
                if bytes == file {
                    same_parts += 1;
                } else {
                    differ.push(part.path().display().to_string());
                }
            }
        }
    }
    if check {
        println!(
            "check: {same_parts} parts compacted from the value store are their files, {} differ{}",
            differ.len(),
            differ
                .iter()
                .take(5)
                .map(|d| format!("\n  {d}"))
                .collect::<String>()
        );
    }
    let t1 = t0.elapsed();
    let z =
        ruzstd::encoding::compress_to_vec(&stream[..], ruzstd::encoding::CompressionLevel::Fastest);
    println!(
        "{} modules: {} part bytes; {objects} objects ({bytes} bytes), {next} distinct ({:.1}%), {derived} with a derived field",
        closure.len(),
        part_bytes,
        100.0 * f64::from(next) / objects as f64
    );
    let zc: Vec<usize> = cols
        .iter()
        .map(|c| {
            ruzstd::encoding::compress_to_vec(&c[..], ruzstd::encoding::CompressionLevel::Fastest)
                .len()
        })
        .collect();
    // References by rank: a near child (at most 127 back) as its distance, any other by its
    // target's rank among all targets by in-degree (popular objects small).
    let mut order: Vec<u32> = (0..next).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(indeg[i as usize]));
    let mut rank = vec![0u32; next as usize];
    for (r, &i) in order.iter().enumerate() {
        rank[i as usize] = r as u32;
    }
    let mut ranked = Vec::new();
    for &(from, to, sc) in &refs {
        if to == u64::MAX {
            put_var(&mut ranked, sc << 2 | 3);
        } else if u64::from(from) - to <= 127 {
            put_var(&mut ranked, (u64::from(from) - to) << 2);
        } else {
            put_var(&mut ranked, u64::from(rank[to as usize]) << 2 | 1);
        }
    }
    let zr =
        ruzstd::encoding::compress_to_vec(&ranked[..], ruzstd::encoding::CompressionLevel::Fastest)
            .len();
    println!(
        "references by rank: {} bytes raw, {zr} bytes zstd",
        ranked.len()
    );
    // References by recency: each reference is how many distinct objects were created or
    // referenced since its target last was (move-to-front over a Fenwick tree of time slots;
    // the decoder keeps the same tree), so recent and popular targets are small.
    {
        let total = next as usize + refs.iter().filter(|r| r.1 != u64::MAX).count() + 1;
        let mut fen = vec![0i32; total + 1];
        fn add(fen: &mut [i32], i: usize, v: i32) {
            let mut i = i + 1;
            while i < fen.len() {
                fen[i] += v;
                i += i & i.wrapping_neg();
            }
        }
        fn sum(fen: &[i32], i: usize) -> i64 {
            // the sum of slots 0..i
            let mut i = i;
            let mut s = 0i64;
            while i > 0 {
                s += i64::from(fen[i]);
                i -= i & i.wrapping_neg();
            }
            s
        }
        let mut last = vec![0usize; next as usize];
        let mut now = 0usize;
        let mut mtf = Vec::new();
        // `--dump-refs=<file>`: 12 bytes per reference, in order: the referencing object's tag, the
        // field's index, the object's formula, 0 (an object: then its recency rank) or 1 (a scalar:
        // then its boxed value), and that u64, little-endian.
        let mut dumped: Vec<u8> = Vec::new();
        let mut k = 0;
        for id in 0..next {
            while k < refs.len() && refs[k].0 == id {
                let (_, to, sc) = refs[k];
                if to == u64::MAX {
                    put_var(&mut mtf, sc << 1 | 1);
                    if dump.is_some() {
                        dumped.extend_from_slice(&ctx[k]);
                        dumped.push(1);
                        dumped.extend_from_slice(&sc.to_le_bytes());
                    }
                } else {
                    let t = last[to as usize];
                    let rank = sum(&fen, now) - sum(&fen, t + 1);
                    put_var(&mut mtf, (rank as u64) << 1);
                    if dump.is_some() {
                        dumped.extend_from_slice(&ctx[k]);
                        dumped.push(0);
                        dumped.extend_from_slice(&(rank as u64).to_le_bytes());
                    }
                    add(&mut fen, t, -1);
                    add(&mut fen, now, 1);
                    last[to as usize] = now;
                    now += 1;
                }
                k += 1;
            }
            add(&mut fen, now, 1);
            last[id as usize] = now;
            now += 1;
        }
        if let Some(p) = &dump {
            std::fs::write(p, &dumped).map_err(|e| slean_db::Error::Io(p.clone(), e))?;
            println!("{}: {} references dumped", p.display(), dumped.len() / 12);
        }
        let zm = ruzstd::encoding::compress_to_vec(
            &mtf[..],
            ruzstd::encoding::CompressionLevel::Fastest,
        )
        .len();
        println!(
            "references by recency: {} bytes raw, {zm} bytes zstd (total with the other columns: {})",
            mtf.len(),
            zm + zc[0] + zc[1]
        );
    }
    println!(
        "in columns (lengths, bodies, references): {} + {} + {} = {} bytes zstd",
        zc[0],
        zc[1],
        zc[2],
        zc.iter().sum::<usize>()
    );
    println!(
        "pointer-free encoding: {} bytes raw, {} bytes zstd ({:.2} bytes per distinct object, {:.1}% of the parts), hashed in {t1:.2?}",
        stream.len(),
        z.len(),
        z.len() as f64 / f64::from(next),
        100.0 * z.len() as f64 / part_bytes as f64
    );
    Ok(())
}

/// The first scalar word of the object at `p` (a `Name`'s hash, a `Level`'s or an `Expr`'s data).
fn word0(img: &slean_olean::Image, p: slean_olean::Ptr) -> Option<u64> {
    let o = img.obj(p).ok()?;
    let s = o.scalars();
    (s.len() >= 8).then(|| u64::from_le_bytes(s[..8].try_into().unwrap()))
}

/// A `Name`'s hash: `anonymous` is box(0).
fn name_hash_of(img: &slean_olean::Image, p: slean_olean::Ptr) -> Option<u64> {
    if p.unbox() == Some(0) {
        return Some(slean_term::hash::ANONYMOUS_NAME_HASH);
    }
    word0(img, p)
}

/// A `Level`'s data: `zero` is box(0).
fn level_data_of(img: &slean_olean::Image, p: slean_olean::Ptr) -> Option<u64> {
    if p.unbox() == Some(0) {
        return slean_olean::encode::level_mk_data(2221, 0, false, false).ok();
    }
    word0(img, p)
}

/// The values the first scalar word of `o` takes when it is the cached field Lean computes from
/// its children (a `Name`'s hash, a `Level`'s or an `Expr`'s data), each under the layouts its
/// tag, field count and scalar size allow: (formula code, value).
fn derivable(img: &slean_olean::Image, o: &slean_olean::image::Obj) -> Vec<(u8, u64)> {
    use slean_olean::encode::{expr_mk_app_data, expr_mk_data, level_mk_data};
    use slean_term::hash::{lean_mix_hash as mix, lean_string_hash, name_num_hash, name_str_hash};
    let f: Vec<slean_olean::Ptr> = o.fields().collect();
    let sl = o.scalars().len();
    let h = |d: u64| d as u32 as u64;
    let dep = |d: u64| ((d >> 32) & 255) as u32;
    let rng = |d: u64| d >> 44;
    let fl = |d: u64, b: u32| (d >> b) & 1 == 1;
    let ldep = |d: u64| d >> 40;
    let mut out = Vec::new();
    let mut push = |code: u8, v: Option<u64>| {
        if let Some(v) = v {
            out.push((code, v));
        }
    };
    match (o.tag(), f.len(), sl) {
        (1, 2, 8) => {
            // Name.str p s
            push(
                1,
                (|| {
                    Some(name_str_hash(
                        name_hash_of(img, f[0])?,
                        lean_string_hash(img.str(f[1]).ok()?),
                    ))
                })(),
            );
            // Level.max? no: max is tag 2. Expr.app is tag 5.
        }
        (2, 2, 8) => {
            // Name.num p n
            push(
                2,
                (|| {
                    Some(name_num_hash(
                        name_hash_of(img, f[0])?,
                        img.small_nat(f[1]).ok()?,
                    ))
                })(),
            );
            // Level.max u v
            push(
                3,
                (|| {
                    let (du, dv) = (level_data_of(img, f[0])?, level_data_of(img, f[1])?);
                    level_mk_data(
                        mix(2251, mix(h(du), h(dv))),
                        ldep(du).max(ldep(dv)) + 1,
                        fl(du, 32) || fl(dv, 32),
                        fl(du, 33) || fl(dv, 33),
                    )
                    .ok()
                })(),
            );
        }
        (3, 2, 8) => push(
            4,
            (|| {
                // Level.imax u v
                let (du, dv) = (level_data_of(img, f[0])?, level_data_of(img, f[1])?);
                level_mk_data(
                    mix(2267, mix(h(du), h(dv))),
                    ldep(du).max(ldep(dv)) + 1,
                    fl(du, 32) || fl(dv, 32),
                    fl(du, 33) || fl(dv, 33),
                )
                .ok()
            })(),
        ),
        (1, 1, 8) => {
            // Level.succ u
            push(
                5,
                (|| {
                    let du = level_data_of(img, f[0])?;
                    level_mk_data(mix(2243, h(du)), ldep(du) + 1, fl(du, 32), fl(du, 33)).ok()
                })(),
            );
            // Expr.fvar (name)
            push(
                6,
                (|| {
                    let hn = mix(13, mix(0, name_hash_of(img, f[0])?));
                    expr_mk_data(hn, 0, 0, true, false, false, false).ok()
                })(),
            );
        }
        (4, 1, 8) => push(
            7,
            (|| {
                // Level.param n
                level_mk_data(mix(2239, name_hash_of(img, f[0])?), 0, false, true).ok()
            })(),
        ),
        (5, 1, 8) => push(
            8,
            (|| {
                // Level.mvar n
                level_mk_data(mix(2237, mix(0, name_hash_of(img, f[0])?)), 0, true, false).ok()
            })(),
        ),
        (0, 1, 8) => push(
            9,
            (|| {
                // Expr.bvar i
                let i = img.small_nat(f[0]).ok()?;
                expr_mk_data(mix(7, i), i + 1, 0, false, false, false, false).ok()
            })(),
        ),
        (2, 1, 8) => push(
            10,
            (|| {
                // Expr.mvar n
                let hn = mix(17, mix(0, name_hash_of(img, f[0])?));
                expr_mk_data(hn, 0, 0, false, true, false, false).ok()
            })(),
        ),
        (3, 1, 8) => push(
            11,
            (|| {
                // Expr.sort u
                let dl = level_data_of(img, f[0])?;
                expr_mk_data(mix(11, h(dl)), 0, 0, false, false, fl(dl, 32), fl(dl, 33)).ok()
            })(),
        ),
        (4, 2, 8) => push(
            12,
            (|| {
                // Expr.const n ls
                let (mut lh, mut mv, mut pa) = (7u64, false, false);
                for l in img.list(f[1]).ok()? {
                    let dl = level_data_of(img, l)?;
                    lh = mix(lh, h(dl));
                    mv |= fl(dl, 32);
                    pa |= fl(dl, 33);
                }
                let hc = mix(5, mix(name_hash_of(img, f[0])?, lh));
                expr_mk_data(hc, 0, 0, false, false, mv, pa).ok()
            })(),
        ),
        (5, 2, 8) => push(
            13,
            (|| Some(expr_mk_app_data(word0(img, f[0])?, word0(img, f[1])?)))(),
        ),
        (6 | 7, 3, 16) => push(
            14,
            (|| {
                // Expr.lam / forallE n t b bi
                let (dt, db) = (word0(img, f[1])?, word0(img, f[2])?);
                let d = dep(dt).max(dep(db)) + 1;
                expr_mk_data(
                    mix(d as u64, mix(h(dt), h(db))),
                    rng(dt).max(rng(db).saturating_sub(1)),
                    d,
                    fl(dt, 40) || fl(db, 40),
                    fl(dt, 41) || fl(db, 41),
                    fl(dt, 42) || fl(db, 42),
                    fl(dt, 43) || fl(db, 43),
                )
                .ok()
            })(),
        ),
        (8, 4, 16) => push(
            15,
            (|| {
                // Expr.letE n t v b nonDep
                let (dt, dv, db) = (word0(img, f[1])?, word0(img, f[2])?, word0(img, f[3])?);
                let d = dep(dt).max(dep(dv)).max(dep(db)) + 1;
                expr_mk_data(
                    mix(d as u64, mix(h(dt), mix(h(dv), h(db)))),
                    rng(dt).max(rng(dv)).max(rng(db).saturating_sub(1)),
                    d,
                    fl(dt, 40) || fl(dv, 40) || fl(db, 40),
                    fl(dt, 41) || fl(dv, 41) || fl(db, 41),
                    fl(dt, 42) || fl(dv, 42) || fl(db, 42),
                    fl(dt, 43) || fl(dv, 43) || fl(db, 43),
                )
                .ok()
            })(),
        ),
        (9, 1, 8) => push(
            16,
            (|| {
                // Expr.lit (natVal n | strVal s)
                let lit = img.obj(f[0]).ok()?;
                let lf: Vec<_> = lit.fields().collect();
                let hv = match lit.tag() {
                    0 => match img.nat(*lf.first()?).ok()? {
                        slean_olean::image::Nat::Small(n) => n,
                        slean_olean::image::Nat::Big(l) => l.first().copied().unwrap_or(0),
                    },
                    1 => lean_string_hash(img.str(*lf.first()?).ok()?),
                    _ => return None,
                };
                expr_mk_data(mix(3, hv), 0, 0, false, false, false, false).ok()
            })(),
        ),
        (10, 2, 8) => push(
            17,
            (|| {
                // Expr.mdata m e
                let db = word0(img, f[1])?;
                let d = dep(db) + 1;
                expr_mk_data(
                    mix(d as u64, h(db)),
                    rng(db),
                    d,
                    fl(db, 40),
                    fl(db, 41),
                    fl(db, 42),
                    fl(db, 43),
                )
                .ok()
            })(),
        ),
        (11, 3, 8) => push(
            18,
            (|| {
                // Expr.proj s i e
                let (hs, i, db) = (
                    name_hash_of(img, f[0])?,
                    img.small_nat(f[1]).ok()?,
                    word0(img, f[2])?,
                );
                let d = dep(db) + 1;
                expr_mk_data(
                    mix(d as u64, mix(hs, mix(i, h(db)))),
                    rng(db),
                    d,
                    fl(db, 40),
                    fl(db, 41),
                    fl(db, 42),
                    fl(db, 43),
                )
                .ok()
            })(),
        ),
        _ => {}
    }
    out
}

/// A distinct object of the value store, its children as value ids (`values --check`).
enum ValueNode {
    Ctor {
        tag: u8,
        fields: Vec<slean_olean::writer::Child<u32>>,
        scalars: Vec<u8>,
    },
    Array(Vec<slean_olean::writer::Child<u32>>),
    ScalarArray(u8, Vec<u8>),
    String(Vec<u8>, u64),
    Mpz(bool, Vec<u64>),
    Thunk(slean_olean::writer::Child<u32>),
}

/// The value store as a graph for slean-olean's compactor.
struct ValueGraph<'a>(&'a [ValueNode]);

impl slean_olean::writer::ObjGraph for ValueGraph<'_> {
    type Id = u32;
    fn node(&self, id: u32) -> slean_olean::Result<slean_olean::writer::Node<'_, u32>> {
        use slean_olean::writer::Node;
        Ok(match &self.0[id as usize] {
            ValueNode::Ctor {
                tag,
                fields,
                scalars,
            } => Node::Ctor {
                tag: *tag,
                fields: fields.clone(),
                scalars,
            },
            ValueNode::Array(f) => Node::Array(f.clone()),
            ValueNode::ScalarArray(e, d) => Node::ScalarArray(*e, d),
            ValueNode::String(b, n) => Node::String(b, *n),
            ValueNode::Mpz(neg, l) => Node::Mpz(*neg, l.clone()),
            ValueNode::Thunk(c) => Node::Thunk(*c),
        })
    }
}

/// The value node of `o`, its children mapped to value ids by `canon`.
fn value_node(
    img: &slean_olean::Image,
    o: &slean_olean::image::Obj,
    canon: &rustc_hash::FxHashMap<u64, u32>,
) -> slean_db::Result<ValueNode> {
    use slean_olean::writer::{Child, Node, ObjGraph};
    let g = slean_olean::writer::ImageGraph { img };
    let map = |c: Child<slean_olean::Ptr>| -> slean_db::Result<Child<u32>> {
        Ok(match c {
            Child::Scalar(s) => Child::Scalar(s),
            Child::Obj(p) => Child::Obj(*canon.get(&p.0).ok_or_else(|| {
                slean_db::Error::Corrupt(format!("{p:?}: not an earlier object"))
            })?),
        })
    };
    let maps = |v: Vec<Child<slean_olean::Ptr>>| -> slean_db::Result<Vec<Child<u32>>> {
        v.into_iter().map(map).collect()
    };
    Ok(match g.node(o.ptr)? {
        Node::Ctor {
            tag,
            fields,
            scalars,
        } => ValueNode::Ctor {
            tag,
            fields: maps(fields)?,
            scalars: scalars.to_vec(),
        },
        Node::Array(f) => ValueNode::Array(maps(f)?),
        Node::ScalarArray(e, d) => ValueNode::ScalarArray(e, d.to_vec()),
        Node::String(b, n) => ValueNode::String(b.to_vec(), n),
        Node::Mpz(neg, l) => ValueNode::Mpz(neg, l),
        Node::Thunk(c) => ValueNode::Thunk(map(c)?),
        _ => {
            return Err(slean_db::Error::Corrupt(format!(
                "{:?}: an object a module part cannot hold",
                o.ptr
            )));
        }
    })
}

/// `store --roots=A,B [--check] <dir>...`: the value store of a closure (spec 018 FR12): its
/// columns' sizes (raw and in zstd), encode and decode times, and with `--check` every module part
/// compacted from the decoded store compared with its file.
fn cmd_store(args: &[String]) -> slean_db::Result<()> {
    let roots: Vec<_> = args
        .iter()
        .find_map(|a| a.strip_prefix("--roots="))
        .unwrap_or("Init")
        .split(',')
        .map(mod_name)
        .collect();
    let search = search_path(args);
    // `--base=<database>`: a delta store against that database's value store (spec 018 FR14): the
    // base's closure (its module table's modules, in order), then the roots' closure.
    let base = match opt(args, "--base=") {
        None => None,
        // A database or a store file (`values::to_file`): either holds the base's value store.
        Some(p) => {
            let b = slean_db::values::of_path(Path::new(&p))?
                .ok_or_else(|| slean_db::Error::Unsupported(format!("{p}: no value store")))?;
            Some(b)
        }
    };
    let mut closure = Vec::new();
    let mut base_len = 0;
    if let Some(b) = &base {
        let names: Vec<_> = slean_db::values::Decoder::new(b)?
            .decoded()
            .modules
            .iter()
            .map(|m| mod_name(&m.name))
            .collect();
        closure = open_closure(&search, &names)?;
        if closure.iter().map(|m| &m.name).ne(names.iter()) {
            return Err(slean_db::Error::Unsupported(
                "the base's modules do not open in its order".into(),
            ));
        }
        base_len = closure.len();
    }
    closure.extend(open_closure(&search, &roots)?);
    let t = Instant::now();
    let check = args.iter().any(|a| a == "--check");
    let mut trace = Vec::new();
    let enc = match &base {
        None => slean_db::values::encode_traced(
            &closure,
            check.then_some(&mut trace),
            slean_db::values::SEGMENT,
        )?,
        Some(b) => slean_db::values::encode_delta(
            b,
            base_len,
            &closure,
            check.then_some(&mut trace),
            slean_db::values::SEGMENT,
        )?,
    };
    let t_enc = t.elapsed();
    let z = |b: &[u8]| {
        ruzstd::encoding::compress_to_vec(b, ruzstd::encoding::CompressionLevel::Fastest).len()
    };
    let cols = [
        ("lens", &enc.lens),
        ("bodies", &enc.bodies),
        ("refs", &enc.refs),
        ("modules", &enc.modules),
    ];
    let mut total = 0;
    for (n, c) in cols {
        let zc = z(c);
        total += zc;
        println!("  {n:<8} {:>12} bytes raw, {zc:>12} zstd", c.len());
    }
    println!(
        "{} modules, {} objects: {total} bytes in zstd, encoded in {t_enc:.2?}",
        closure.len() - base_len,
        enc.count
    );
    if let Some(b) = &base {
        println!(
            "  (a delta over a base of {} objects, {} bytes of columns)",
            b.count,
            b.lens.len() + b.bodies.len() + b.refs.len() + b.modules.len()
        );
    }
    let t = Instant::now();
    let dec = match &base {
        None => slean_db::values::decode(&enc)?,
        Some(b) => slean_db::values::Decoder::with_base(
            &enc,
            slean_db::values::decode(b)?,
            b.content_id_bytes(),
        )?
        .finish()?,
    };
    println!("decoded in {:.2?}", t.elapsed());
    if check && base.is_none() {
        // The first value whose decoded node is not its object's (children compared by content).
        for (id, &(mi, ci, addr)) in trace.iter().enumerate() {
            if ci != 0 {
                continue;
            }
            let img = &closure[mi as usize].image;
            let o = img.obj(slean_olean::Ptr(addr))?;
            let ig = slean_olean::writer::ImageGraph { img };
            let want = slean_olean::writer::ObjGraph::node(&ig, o.ptr)?;
            let got = slean_olean::writer::ObjGraph::node(&dec, id as u32)?;
            if let (
                slean_olean::writer::Node::Ctor {
                    tag: a,
                    scalars: sa,
                    fields: fa,
                },
                slean_olean::writer::Node::Ctor {
                    tag: b,
                    scalars: sb,
                    fields: fb,
                },
            ) = (&want, &got)
                && (a != b || *sa != *sb || fa.len() != fb.len())
            {
                println!(
                    "value {id} (module {}, {addr:#x}) decodes differently: tag {a} scalars {sa:02x?} vs tag {b} scalars {sb:02x?}; children {:?}",
                    closure[mi as usize].name.join("."),
                    fb
                );
                for c in fb {
                    if let slean_olean::writer::Child::Obj(k) = c {
                        let (km, _, ka) = trace[*k as usize];
                        let ko = closure[km as usize].image.obj(slean_olean::Ptr(ka))?;
                        let decoded = match slean_olean::writer::ObjGraph::node(&dec, *k)? {
                            slean_olean::writer::Node::Ctor { scalars, .. } => {
                                format!("scalars {scalars:02x?}")
                            }
                            _ => "not a constructor".to_owned(),
                        };
                        println!(
                            "  child {k}: tag {} scalars {:02x?}; decoded {decoded}",
                            ko.tag(),
                            ko.scalars()
                        );
                    }
                }
                break;
            }
        }
    }
    if check {
        let t = Instant::now();
        let (mut same, mut differ, mut bytes) = (0usize, 0usize, 0usize);
        // The module table's modules: a delta store's are the closure's after its base's.
        for (i, m) in closure[base_len..].iter().enumerate() {
            let stem = m.path.with_extension("");
            for (suffix, f) in dec.module_files(i)? {
                let mut p = stem.clone().into_os_string();
                p.push(suffix);
                let path = PathBuf::from(p);
                let want =
                    std::fs::read(&path).map_err(|e| slean_db::Error::Io(path.clone(), e))?;
                bytes += want.len();
                if f == want {
                    same += 1;
                } else {
                    differ += 1;
                    if differ <= 5 {
                        let at = f.iter().zip(&want).position(|(a, b)| a != b);
                        println!(
                            "  differs: {} ({} bytes, {} compacted; first difference at {at:?})",
                            path.display(),
                            want.len(),
                            f.len()
                        );
                        if let Some(a) = at {
                            let s = a.saturating_sub(24) & !7;
                            let e = (a + 24).min(want.len()).min(f.len());
                            println!("    file:      {:02x?}", &want[s..e]);
                            println!("    compacted: {:02x?}", &f[s..e]);
                        }
                    }
                }
            }
        }
        println!(
            "check: {same} parts are their files, {differ} differ ({bytes} bytes), compacted in {:.2?}",
            t.elapsed()
        );
    }
    // `--out=<file>`: the store on its own (spec 018 FR14), a delta store with its base named.
    if let Some(out) = opt(args, "--out=") {
        let bytes = slean_db::values::to_file(enc)?;
        std::fs::write(&out, &bytes).map_err(|e| slean_db::Error::Io(PathBuf::from(&out), e))?;
        println!("{out}: {} bytes", bytes.len());
    }
    Ok(())
}

/// `hydrate <file> [--base=<file>] --out=<dir>`: every module file of the database's value store
/// (spec 018 FR13) written under `<dir>`; a delta store (FR14) decoded over the value store of
/// `--base`.
fn cmd_hydrate(args: &[String]) -> slean_db::Result<()> {
    let file = args
        .iter()
        .find(|a| !a.starts_with("--"))
        .ok_or_else(|| slean_db::Error::Unsupported("hydrate <file> --out=<dir>".into()))?;
    let out = opt(args, "--out=")
        .ok_or_else(|| slean_db::Error::Unsupported("hydrate needs --out=<dir>".into()))?;
    let t = Instant::now();
    let store = |p: &str| -> slean_db::Result<slean_db::values::Encoded> {
        let b = std::fs::read(p).map_err(|e| slean_db::Error::Io(PathBuf::from(p), e))?;
        slean_db::values::of_file(&b)?
            .ok_or_else(|| slean_db::Error::Unsupported(format!("{p}: no value store")))
    };
    let enc = store(file)?;
    let dec = match opt(args, "--base=") {
        None => slean_db::values::decode(&enc)?,
        Some(p) => {
            let base = store(&p)?;
            slean_db::values::Decoder::with_base(
                &enc,
                slean_db::values::decode(&base)?,
                base.content_id_bytes(),
            )?
            .finish()?
        }
    };
    let t_dec = t.elapsed();
    let n = dec.hydrate(Path::new(out))?;
    println!(
        "{n} files of {} modules under {out}: decoded in {t_dec:.2?}, written in {:.2?}",
        dec.modules.len(),
        t.elapsed() - t_dec
    );
    Ok(())
}

/// `lazy-probe <module file>`: with `SLEAN_DB` (and `SLEAN_HYDRATED_CACHE`) set, what lazy
/// hydration does for one module file (spec 018 FR13): the directory, then whether the file is
/// written.
fn cmd_lazy_probe(args: &[String]) -> slean_db::Result<()> {
    let dir = slean_db::values::hydrated_from_env();
    println!("hydrated directory: {dir:?}");
    let Some(path) = args.first() else {
        return Ok(());
    };
    if let Some(name) = args.get(1) {
        let enc =
            slean_db::values::of_path(Path::new(&std::env::var("SLEAN_DB").unwrap_or_default()))?
                .ok_or_else(|| slean_db::Error::Unsupported("SLEAN_DB has no value store".into()))?;
        let dec = slean_db::values::Decoder::new(&enc)?;
        println!(
            "{} modules; {name}: {:?}; first: {:?}",
            dec.decoded().modules.len(),
            dec.module(name),
            dec.decoded().modules.first().map(|m| &m.name)
        );
    }
    let t = Instant::now();
    let wrote = slean_db::values::hydrate_missing(Path::new(path));
    println!(
        "{path}: written {wrote} in {:.2?}; exists now: {}",
        t.elapsed(),
        Path::new(path).exists()
    );
    Ok(())
}

/// `columns <file> --out=<dir>`: the value store's columns as they are before compression (lens,
/// bodies, refs, modules), one file each, for measuring codecs on them.
fn cmd_columns(args: &[String]) -> slean_db::Result<()> {
    let file = args
        .iter()
        .find(|a| !a.starts_with("--"))
        .ok_or_else(|| slean_db::Error::Unsupported("columns <file> --out=<dir>".into()))?;
    let out = opt(args, "--out=")
        .ok_or_else(|| slean_db::Error::Unsupported("columns needs --out=<dir>".into()))?;
    let enc = slean_db::values::of_path(Path::new(file))?
        .ok_or_else(|| slean_db::Error::Unsupported(format!("{file}: no value store")))?;
    std::fs::create_dir_all(&out).map_err(|e| slean_db::Error::Io(PathBuf::from(&out), e))?;
    for (n, c) in [
        ("lens", &enc.lens),
        ("bodies", &enc.bodies),
        ("refs", &enc.refs),
        ("modules", &enc.modules),
    ] {
        let p = Path::new(&out).join(n);
        std::fs::write(&p, c).map_err(|e| slean_db::Error::Io(p.clone(), e))?;
        println!("{n}: {} bytes", c.len());
    }
    Ok(())
}

/// `to-slean <M.olean> <Module.Name> [<M2.olean> <Module2.Name> ...] [--out=<file>] [--distribute]`:
/// the module's own `.slean` (spec 038 FR1) of its part files beside `M.olean` (`.olean.server`,
/// `.olean.private`, `.ir.sig` and `.ir` when present), or with several modules a store of them
/// all (a directory's `.store.slean`), under the local profile unless `--distribute`; the files
/// are left alone.
fn cmd_to_slean(args: &[String]) -> slean_db::Result<()> {
    let usage = || {
        slean_db::Error::Unsupported(
            "to-slean <M.olean> <Module.Name> [--out=<M.slean>] [--distribute]".into(),
        )
    };
    let pos: Vec<&String> = args.iter().filter(|a| !a.starts_with("--")).collect();
    if pos.is_empty() || pos.len() % 2 != 0 {
        return Err(usage());
    }
    let modules: Vec<slean_db::values::PartsModule> = pos
        .chunks(2)
        .map(|c| {
            let olean = PathBuf::from(c[0]);
            let stem = olean.with_extension("");
            let parts = slean_db::values::DATA_SUFFIXES
                .iter()
                .chain(slean_db::values::IR_SUFFIXES.iter())
                .filter_map(|s| {
                    let p = PathBuf::from(format!("{}{s}", stem.display()));
                    std::fs::read(&p).ok().map(|b| (s.to_string(), b))
                })
                .collect();
            slean_db::values::PartsModule {
                name: c[1].split('.').map(str::to_owned).collect(),
                path: olean,
                parts,
            }
        })
        .collect();
    let out = opt(args, "--out=").map_or_else(
        || PathBuf::from(pos[0]).with_extension("slean"),
        PathBuf::from,
    );
    let enc = slean_db::values::encode_parts(modules)?;
    let profile = if args.iter().any(|a| a == "--distribute") {
        slean_db::values::Profile::Distribute
    } else {
        slean_db::values::Profile::Local
    };
    let bytes = slean_db::values::to_file_with(enc, profile)?;
    std::fs::write(&out, &bytes).map_err(|e| slean_db::Error::Io(out.clone(), e))?;
    println!("{}: {} bytes", out.display(), bytes.len());
    Ok(())
}

/// `decode-info <store>`: decodes a store whole and prints its sizes (objects, children, data)
/// and the time it took: what filling the region cache from it holds in memory.
fn cmd_decode_info(args: &[String]) -> slean_db::Result<()> {
    let store = args
        .first()
        .ok_or_else(|| slean_db::Error::Unsupported("decode-info <store>".into()))?;
    let t = std::time::Instant::now();
    let enc = slean_db::values::of_path(Path::new(store))?
        .ok_or_else(|| slean_db::Error::Unsupported(format!("{store}: no value store")))?;
    println!(
        "columns: lens {} MB, bodies {} MB, refs {} MB, modules {} MB ({:.2?})",
        enc.lens.len() / 1_000_000,
        enc.bodies.len() / 1_000_000,
        enc.refs.len() / 1_000_000,
        enc.modules.len() / 1_000_000,
        t.elapsed()
    );
    let dec = slean_db::values::decode(&enc)?;
    let (objects, kids, data) = dec.sizes();
    println!(
        "decoded: {objects} objects, {kids} children, {} MB of data, {} modules ({:.2?})",
        data / 1_000_000,
        dec.modules.len(),
        t.elapsed()
    );
    Ok(())
}

/// `gc-cache [<days> [<max GiB>]]`: removes the region cache's entries unused for `<days>` days
/// (default `SLEAN_REGION_CACHE_DAYS`, else 30), then the least recently used past `<max GiB>`
/// (default `SLEAN_REGION_CACHE_MAX_GB`, else 32; spec 038 FR7).
fn cmd_gc_cache(args: &[String]) -> slean_db::Result<()> {
    let usage = || slean_db::Error::Unsupported("gc-cache [<days> [<max GiB>]]".into());
    let days = match args.first() {
        Some(d) => d.parse().map_err(|_| usage())?,
        None => slean_db::native::retention_days(),
    };
    let max = match args.get(1) {
        Some(g) => g
            .parse::<u64>()
            .map_err(|_| usage())?
            .saturating_mul(1 << 30),
        None => slean_db::native::max_bytes(),
    };
    let removed = slean_db::native::collect_garbage(days, max);
    println!(
        "{removed} region cache entries removed (unused for {days} days, or past {max} bytes)"
    );
    Ok(())
}

/// `fill-cache <store> [<dir>...]`: fills the region cache (spec 038 DEC-2) with every module of
/// the store, a delta store's base found among the `<dir>`s' stores: what an installer runs so
/// that no import pays for it.
fn cmd_fill_cache(args: &[String]) -> slean_db::Result<()> {
    let store = args
        .first()
        .ok_or_else(|| slean_db::Error::Unsupported("fill-cache <store> [<dir>...]".into()))?;
    let dirs: Vec<PathBuf> = args[1..].iter().map(PathBuf::from).collect();
    let t = std::time::Instant::now();
    let n = slean_db::native::fill_cache(Path::new(store), &|| dirs.clone())?;
    println!(
        "{n} modules written to the region cache in {:.2?}",
        t.elapsed()
    );
    Ok(())
}
