//! Development tool for the olean reader: `slean-olean <command> ...`.
//!
//! - `header <file>...`        print file headers
//! - `objects <olean>`         walk every object of a module chain: tag histogram, invariants
//! - `module <olean>`          imports, constant count, extension entries
//! - `decls <olean> [--types]` decode every constant (optionally print types)
//! - `bench <dir>...`          decode every module under the directories, in parallel
//! - `recompact <path>...`     re-compact module chains (files or directories) and compare
//!                             the bytes with the originals

use rayon::prelude::*;
use slean_olean::decode::{ConstantInfo, Decoder};
use slean_olean::image::{
    TAG_ARRAY, TAG_CLOSURE, TAG_MAX_CTOR, TAG_MPZ, TAG_PROMISE, TAG_REF, TAG_SCALAR_ARRAY,
    TAG_STRING, TAG_TASK, TAG_THUNK, check_child,
};
use slean_olean::print::expr_string;
use slean_olean::term::TermsSink;
use slean_olean::{Image, ModuleData, Part, Ptr, Result};
use slean_term::{Store, Terms};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let r = match args.first().map(String::as_str) {
        Some("header") => cmd_header(&args[1..]),
        Some("objects") => cmd_objects(&args[1..]),
        Some("module") => cmd_module(&args[1..]),
        Some("decls") => cmd_decls(&args[1..]),
        Some("bench") => cmd_bench(&args[1..]),
        Some("recompact") => cmd_recompact(&args[1..]),
        _ => {
            eprintln!("usage: slean-olean header|objects|module|decls|bench|recompact ...");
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

fn cmd_header(args: &[String]) -> Result<()> {
    for f in args {
        let p = Part::open(Path::new(f))?;
        let h = p.header();
        println!(
            "{f}: v{} flags {:#x} lean {} githash {} base {:#x} size {} root {:?}",
            h.version,
            h.flags,
            h.lean_version,
            h.githash,
            h.base_addr,
            p.len(),
            p.root()
        );
    }
    Ok(())
}

fn tag_name(t: u8) -> String {
    match t {
        0..=TAG_MAX_CTOR => format!("ctor{t}"),
        TAG_PROMISE => "promise".into(),
        TAG_CLOSURE => "closure".into(),
        TAG_ARRAY => "array".into(),
        TAG_SCALAR_ARRAY => "sarray".into(),
        TAG_STRING => "string".into(),
        TAG_MPZ => "mpz".into(),
        TAG_THUNK => "thunk".into(),
        TAG_TASK => "task".into(),
        TAG_REF => "ref".into(),
        _ => format!("tag{t}"),
    }
}

/// Walk every object of every part in address order, checking sizes and that every pointer
/// goes backwards to an object start.
fn cmd_objects(args: &[String]) -> Result<()> {
    let img = Image::open_module(Path::new(&args[0]))?;
    let mut starts = std::collections::HashSet::new();
    let mut hist: std::collections::BTreeMap<String, (usize, usize)> = Default::default();
    let mut n = 0usize;
    for part in img.parts() {
        let range = part.object_range();
        let mut addr = range.start;
        while addr < range.end {
            let o = img.obj(Ptr(addr))?;
            starts.insert(addr);
            for c in o.children() {
                check_child(o.ptr, c)?;
                if !c.is_scalar() && !starts.contains(&c.0) {
                    return Err(slean_olean::Error::Corrupt(format!(
                        "{:?} points to {c:?}, which is not an object start",
                        o.ptr
                    )));
                }
            }
            let key = if o.is_ctor() {
                format!("ctor{} objs{} sz{}", o.tag(), o.num_objs(), o.bytes().len())
            } else {
                tag_name(o.tag())
            };
            let e = hist.entry(key).or_default();
            e.0 += 1;
            e.1 += o.aligned_size();
            n += 1;
            addr += o.aligned_size() as u64;
        }
        println!(
            "{}: {} bytes, objects end at {:#x} (part end {:#x})",
            part.path().display(),
            part.len(),
            addr,
            range.end
        );
    }
    let mut rows: Vec<_> = hist.into_iter().collect();
    rows.sort_by_key(|r| std::cmp::Reverse(r.1.1));
    println!("{n} objects");
    for (k, (count, bytes)) in rows.iter().take(40) {
        println!("{count:>10} {bytes:>12}  {k}");
    }
    Ok(())
}

fn cmd_module(args: &[String]) -> Result<()> {
    let img = Image::open_module(Path::new(&args[0]))?;
    for (i, part) in img.parts().iter().enumerate() {
        let md = ModuleData::read(&img, part.root())?;
        println!(
            "part {i} {}: isModule {} imports {} constants {} extra {} extensions {}",
            part.path().display(),
            md.is_module,
            md.imports.len(),
            md.constants.len(),
            md.extra_const_names.len(),
            md.entries.len()
        );
        if i + 1 == img.parts().len() {
            for imp in &md.imports {
                println!(
                    "  import {}{}{}{}",
                    img.name_string(imp.module)?,
                    if imp.import_all { " all" } else { "" },
                    if imp.is_exported { " exported" } else { "" },
                    if imp.is_meta { " meta" } else { "" }
                );
            }
            for (name, arr) in &md.entries {
                println!(
                    "  {:>6} {}",
                    img.array(*arr)?.len(),
                    img.name_string(*name)?
                );
            }
        }
    }
    Ok(())
}

fn cmd_decls(args: &[String]) -> Result<()> {
    let img = Image::open_module(Path::new(&args[0]))?;
    let types = args.iter().any(|a| a == "--types");
    let md = ModuleData::read(&img, img.root())?;
    let store = Store::new();
    let mut b = store.builder();
    let mut sink = TermsSink(&mut b);
    let mut dec = Decoder::new(&img, &mut sink);
    let mut out = Vec::new();
    for &c in &md.constants {
        out.push(dec.constant(c)?);
    }
    drop(dec);
    for c in &out {
        let name = b.name_to_string(*c.name());
        if types {
            println!(
                "{} {name} : {}",
                c.kind_str(),
                expr_string(&b, c.cv().ty, 200)
            );
        } else {
            println!("{} {name}", c.kind_str());
        }
    }
    eprintln!("{} constants", out.len());
    Ok(())
}

fn find_oleans(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for e in std::fs::read_dir(dir)? {
        let e = e?;
        let p = e.path();
        if e.file_type()?.is_dir() {
            find_oleans(&p, out)?;
        } else if p.extension().is_some_and(|x| x == "olean") {
            out.push(p);
        }
    }
    Ok(())
}

fn cmd_bench(args: &[String]) -> Result<()> {
    let mut files = Vec::new();
    for d in args {
        find_oleans(Path::new(d), &mut files).map_err(|e| slean_olean::Error::Io(d.into(), e))?;
    }
    files.sort();
    let t0 = Instant::now();
    let consts = AtomicUsize::new(0);
    let bytes = AtomicUsize::new(0);
    // One shared store: every module interns into it concurrently, one builder per thread.
    let store = Store::new();
    let errors: Vec<String> = files
        .par_iter()
        .map_init(
            || store.builder(),
            |b, f| {
                let r = (|| -> Result<()> {
                    let img = Image::open_module(f)?;
                    bytes.fetch_add(img.byte_len(), Ordering::Relaxed);
                    let md = ModuleData::read(&img, img.root())?;
                    let mut sink = TermsSink(b);
                    let mut dec = Decoder::new(&img, &mut sink);
                    let mut n = 0;
                    for &c in &md.constants {
                        let ci: ConstantInfo<_, _> = dec.constant(c)?;
                        std::hint::black_box(&ci);
                        n += 1;
                    }
                    consts.fetch_add(n, Ordering::Relaxed);
                    Ok(())
                })();
                r.err().map(|e| format!("{}: {e}", f.display()))
            },
        )
        .flatten()
        .collect();
    let dt = t0.elapsed();
    for e in errors.iter().take(20) {
        eprintln!("{e}");
    }
    println!(
        "{} modules ({} MB), {} constants, {} distinct exprs in one shared store, {} errors in {:.2?}",
        files.len(),
        bytes.load(Ordering::Relaxed) / 1_000_000,
        consts.load(Ordering::Relaxed),
        {
            let frozen = store.freeze();
            let mut n = 0usize;
            frozen.for_each_expr(|_, _| n += 1);
            n
        },
        errors.len(),
        dt
    );
    if errors.is_empty() {
        Ok(())
    } else {
        Err(slean_olean::Error::Corrupt(format!(
            "{} modules failed",
            errors.len()
        )))
    }
}

/// Re-compact every module chain under the given files or directories with slean's writer and
/// check that each part comes out byte for byte identical.
fn cmd_recompact(args: &[String]) -> Result<()> {
    let mut files = Vec::new();
    for a in args {
        let p = Path::new(a);
        if p.is_dir() {
            find_oleans(p, &mut files).map_err(|e| slean_olean::Error::Io(a.into(), e))?;
        } else {
            files.push(p.to_path_buf());
        }
    }
    files.sort();
    let t0 = Instant::now();
    let bytes = AtomicUsize::new(0);
    let errors: Vec<String> = files
        .par_iter()
        .flat_map(|f| {
            let mut errs = Vec::new();
            let mut chains = vec![f.clone()];
            let ir = f.with_extension("ir");
            if ir.is_file() {
                chains.push(ir);
            }
            for c in chains {
                let r = (|| -> Result<Vec<String>> {
                    let img = if c.extension().is_some_and(|x| x == "ir") {
                        Image::open_chain(&[c.with_extension("ir.sig"), c.clone()])?
                    } else {
                        Image::open_module(&c)?
                    };
                    let out = slean_olean::writer::recompact(&img)?;
                    let mut bad = Vec::new();
                    for (part, new) in img.parts().iter().zip(&out) {
                        bytes.fetch_add(new.len(), Ordering::Relaxed);
                        if part.bytes() != new.as_slice() {
                            let at = part
                                .bytes()
                                .iter()
                                .zip(new)
                                .position(|(a, b)| a != b)
                                .unwrap_or(part.len().min(new.len()));
                            bad.push(format!(
                                "{}: differs at byte {at} (sizes {} vs {})",
                                part.path().display(),
                                part.len(),
                                new.len()
                            ));
                        }
                    }
                    Ok(bad)
                })();
                match r {
                    Ok(bad) => errs.extend(bad),
                    Err(e) => errs.push(format!("{}: {e}", c.display())),
                }
            }
            errs
        })
        .collect();
    for e in errors.iter().take(20) {
        eprintln!("{e}");
    }
    println!(
        "{} modules, {} MB rewritten, {} parts differ, {:.2?}",
        files.len(),
        bytes.load(Ordering::Relaxed) / 1_000_000,
        errors.len(),
        t0.elapsed()
    );
    if errors.is_empty() {
        Ok(())
    } else {
        Err(slean_olean::Error::Corrupt(format!(
            "{} parts differ",
            errors.len()
        )))
    }
}
