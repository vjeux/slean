//! Development tool for the olean reader: `slean-olean <command> ...`.
//!
//! - `header <file>...`        print file headers
//! - `bytes --roots=A,B <dir>...`  where a closure's module data bytes go: constants, names,
//!                             and each extension's entries (objects counted where first reached)
//! - `objects <olean>`         walk every object of a module chain: tag histogram, invariants
//! - `module <olean>`          imports, constant count, extension entries
//! - `decls <olean> [--types]` decode every constant (optionally print types)
//! - `bench <dir>...`          decode every module under the directories, in parallel
//! - `recompact [--typed] <path>...`  re-compact module chains (files or directories) and
//!                             compare the bytes with the originals; `--typed` first decodes
//!                             every constant into slean-term and encodes it back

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
        Some("diff-constants") => cmd_diff_constants(&args[1..]),
        Some("diff-objects") => cmd_diff_objects(&args[1..]),
        Some("stats") => cmd_stats(&args[1..]),
        Some("bytes") => cmd_bytes(&args[1..]),
        Some("extensions") => cmd_extensions(&args[1..]),
        Some("typed-ext") => cmd_typed_ext(&args[1..]),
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
    let limit = if args.iter().any(|a| a == "--all") {
        usize::MAX
    } else {
        40
    };
    for (k, (count, bytes)) in rows.iter().take(limit) {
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
    let only = args.iter().find_map(|a| a.strip_prefix("--name="));
    // `--full`: types and values printed whole (to diff two builds of a module), not cut at 400.
    let limit = if args.iter().any(|a| a == "--full") {
        usize::MAX
    } else {
        400
    };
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
        if let Some(o) = only {
            if name == o {
                println!("{c:?}");
                let names = |ns: &[slean_term::NameId]| -> Vec<String> {
                    ns.iter().map(|n| b.name_to_string(*n)).collect()
                };
                println!("level params {:?}", names(&c.cv().level_params));
                if let slean_olean::decode::ConstantInfo::Defn { all, .. }
                | slean_olean::decode::ConstantInfo::Thm { all, .. }
                | slean_olean::decode::ConstantInfo::Opaque { all, .. } = c
                {
                    println!("all {:?}", names(all));
                }
                println!("type: {}", expr_string(&b, c.cv().ty, limit));
                if let Some(v) = c.value() {
                    println!("value: {}", expr_string(&b, *v, limit));
                }
            }
            continue;
        }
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
    let typed = args.iter().any(|a| a == "--typed");
    let mut files = Vec::new();
    for a in args.iter().filter(|a| !a.starts_with("--")) {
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
            if ir.is_file() && !typed {
                chains.push(ir);
            }
            for c in chains {
                let r = (|| -> Result<Vec<String>> {
                    let img = if c.extension().is_some_and(|x| x == "ir") {
                        Image::open_chain(&[c.with_extension("ir.sig"), c.clone()])?
                    } else {
                        Image::open_module(&c)?
                    };
                    // Typed: the reference is the original re-compacted with bignums max-shared,
                    // since hash-consed terms cannot know which bignums were distinct objects.
                    let (out, reference) = if typed {
                        (
                            slean_olean::encode::roundtrip_constants(&img)?,
                            slean_olean::writer::recompact_with(&img, true)?,
                        )
                    } else {
                        let r = img.parts().iter().map(|p| p.bytes().to_vec()).collect();
                        (slean_olean::writer::recompact(&img)?, r)
                    };
                    let mut bad = Vec::new();
                    for ((part, new), refb) in img.parts().iter().zip(&out).zip(&reference) {
                        bytes.fetch_add(new.len(), Ordering::Relaxed);
                        if refb != new {
                            let at = refb
                                .iter()
                                .zip(new)
                                .position(|(a, b)| a != b)
                                .unwrap_or(refb.len().min(new.len()));
                            bad.push(format!(
                                "{}: differs at byte {at} (sizes {} vs {})",
                                part.path().display(),
                                refb.len(),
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

/// Debugging: encode each constant of a module back and report the first mismatching object.
fn cmd_diff_constants(args: &[String]) -> Result<()> {
    use slean_olean::encode::{Encoder, first_mismatch};
    let img = Image::open_module(Path::new(&args[0]))?;
    let store = Store::new();
    let mut b = store.builder();
    let mut decoded = Vec::new();
    {
        let mut sink = TermsSink(&mut b);
        let mut dec = Decoder::new(&img, &mut sink);
        let md = ModuleData::read(&img, img.root())?;
        for &c in &md.constants {
            decoded.push((c, dec.constant(c)?));
        }
    }
    let mut enc = Encoder::new(&b);
    let mut bad = 0;
    for (p, ci) in &decoded {
        let c = enc.constant(ci)?;
        if let Some(m) = first_mismatch(&img, &enc, *p, c) {
            bad += 1;
            if bad <= 10 {
                println!("{}: {m}", b.name_to_string(*ci.name()));
            }
        }
    }
    println!("{} constants, {bad} mismatch", decoded.len());
    Ok(())
}

/// Debugging: typed round trip of one module, then print the first objects that differ.
fn cmd_diff_objects(args: &[String]) -> Result<()> {
    let path = Path::new(&args[0]);
    let img = Image::open_module(path)?;
    let mk = |out: Vec<Vec<u8>>| -> Result<Image> {
        let parts: Vec<Part> = img
            .parts()
            .iter()
            .zip(out)
            .map(|(p, b)| Part::from_vec(p.path().to_path_buf(), b))
            .collect::<Result<_>>()?;
        Image::from_parts(parts)
    };
    let new = mk(slean_olean::encode::roundtrip_constants(&img)?)?;
    // Compare with the original re-compacted with bignums max-shared (see `recompact --typed`).
    let img = mk(slean_olean::writer::recompact_with(&img, true)?)?;
    for pa in img.parts() {
        let range = pa.object_range();
        let mut addr = range.start;
        let mut shown = 0;
        while addr < range.end && shown < 1 {
            let a = img.obj(Ptr(addr))?;
            let b = new.obj(Ptr(addr))?;
            if a.bytes() != b.bytes() {
                shown += 1;
                println!("{}: object at {addr:#x} differs", pa.path().display());
                for (label, o, im) in [("orig", a, &img), ("new ", b, &new)] {
                    let mut desc = format!(
                        "  {label}: tag {} other {} size {} fields",
                        o.tag(),
                        o.other(),
                        o.bytes().len()
                    );
                    for c in o.children() {
                        let s = if c.is_scalar() {
                            format!(" {c:?}")
                        } else {
                            let co = im.obj(c)?;
                            let extra = if co.tag() == slean_olean::image::TAG_STRING {
                                format!(" {:?}", co.str()?)
                            } else {
                                String::new()
                            };
                            format!(" {c:?}(tag {}{extra})", co.tag())
                        };
                        desc.push_str(&s);
                    }
                    if o.is_ctor() {
                        let s = o.scalars();
                        desc.push_str(&format!(" scalars {:?}", &s[..s.len().min(32)]));
                    }
                    println!("{desc}");
                }
            }
            addr += a.aligned_size().max(b.aligned_size()) as u64;
        }
    }
    Ok(())
}

/// Statistics for the database design: decode a closure's constants into separate stores for
/// interfaces (types, non-theorem values) and proofs (theorem values), and count what is
/// shared.
fn cmd_stats(args: &[String]) -> Result<()> {
    use slean_olean::closure::{SearchPath, mod_name, open_closure};
    let roots: Vec<_> = args
        .iter()
        .find_map(|a| a.strip_prefix("--roots="))
        .unwrap_or("Init")
        .split(',')
        .map(mod_name)
        .collect();
    let search = SearchPath::new(
        args.iter()
            .filter(|a| !a.starts_with("--"))
            .map(std::path::PathBuf::from)
            .collect(),
    );
    let t0 = Instant::now();
    let closure = open_closure(&search, &roots)?;
    println!("closure: {} modules in {:.2?}", closure.len(), t0.elapsed());
    let iface = Store::new();
    let proofs = Store::new();
    let all = Store::new();
    let t1 = Instant::now();
    let counts: Vec<(usize, usize, usize, usize, usize)> = closure
        .par_iter()
        .map_init(
            || (iface.builder(), proofs.builder(), all.builder()),
            |(bi, bp, ba), m| -> Result<(usize, usize, usize, usize, usize)> {
                let md = &m.data;
                let mut si = TermsSink(bi);
                let mut di = Decoder::new(&m.image, &mut si);
                let mut thms = 0;
                for &c in &md.constants {
                    let o = m.image.obj(c)?;
                    if o.tag() == slean_olean::decode::tag::THM {
                        // Interface of a theorem: its statement only.
                        thms += 1;
                        let v = m.image.obj(o.field(0)?)?;
                        let cv = m.image.obj(v.field(0)?)?;
                        di.expr(cv.field(2)?)?;
                    } else {
                        let ci: ConstantInfo<_, _> = di.constant(c)?;
                        std::hint::black_box(&ci);
                    }
                }
                drop(di);
                // Proof store: only theorem values.
                let mut sp = TermsSink(bp);
                let mut dp = Decoder::new(&m.image, &mut sp);
                for &c in &md.constants {
                    let o = m.image.obj(c)?;
                    if o.tag() == slean_olean::decode::tag::THM {
                        let v = m.image.obj(o.field(0)?)?;
                        dp.expr(v.field(1)?)?;
                    }
                }
                drop(dp);
                let mut sa = TermsSink(ba);
                let mut da = Decoder::new(&m.image, &mut sa);
                for &c in &md.constants {
                    da.constant(c)?;
                }
                // Exported part: how many constants, how many differ from the private ones.
                let public = ModuleData::read(&m.image, m.image.parts()[0].root())?;
                let same = public
                    .constants
                    .iter()
                    .filter(|p| md.constants.contains(p))
                    .count();
                Ok((
                    md.constants.len(),
                    thms,
                    public.constants.len(),
                    same,
                    md.entries.len(),
                ))
            },
        )
        .collect::<Result<_>>()?;
    let sum =
        |f: fn(&(usize, usize, usize, usize, usize)) -> usize| counts.iter().map(f).sum::<usize>();
    println!(
        "decoded in {:.2?}: {} constants ({} theorems); exported parts: {} constants, {} identical objects to the private ones",
        t1.elapsed(),
        sum(|c| c.0),
        sum(|c| c.1),
        sum(|c| c.2),
        sum(|c| c.3)
    );
    let count = |s: Store| {
        let f = s.freeze();
        let (mut e, mut n) = (0usize, 0usize);
        f.for_each_expr(|_, _| e += 1);
        f.for_each_name(|_, _| n += 1);
        (e, n)
    };
    let (ei, ni) = count(iface);
    let (ep, np) = count(proofs);
    let (ea, na) = count(all);
    println!("interface store (types, and values of non-theorems): {ei} exprs, {ni} names");
    println!("proof store (theorem values only): {ep} exprs, {np} names");
    println!("one store for everything: {ea} exprs, {na} names");
    Ok(())
}

/// `extensions --roots=X <search path>`: every extension name in the closure's private parts,
/// with its number of modules and entries.
fn cmd_extensions(args: &[String]) -> Result<()> {
    use slean_olean::closure::{SearchPath, mod_name, open_closure};
    let roots: Vec<_> = args
        .iter()
        .find_map(|a| a.strip_prefix("--roots="))
        .unwrap_or("Init")
        .split(',')
        .map(mod_name)
        .collect();
    let search = SearchPath::new(
        args.iter()
            .filter(|a| !a.starts_with("--"))
            .map(std::path::PathBuf::from)
            .collect(),
    );
    let closure = open_closure(&search, &roots)?;
    let mut totals: std::collections::BTreeMap<String, (usize, usize)> = Default::default();
    for m in &closure {
        for &(name, arr) in &m.data.entries {
            let n = m.image.name_string(name)?;
            let len = m.image.obj(arr)?.array_len()?;
            let t = totals.entry(n).or_default();
            t.0 += 1;
            t.1 += len;
        }
    }
    let mut v: Vec<_> = totals.into_iter().collect();
    v.sort_by(|a, b| b.1.1.cmp(&a.1.1));
    for (n, (mods, entries)) in v {
        println!("{entries:>9} {mods:>6} {n}");
    }
    Ok(())
}

/// `typed-ext --roots=X <search path>`: decode every instance and default-instance entry of the
/// closure, and find the simp sets (extensions whose every entry decodes as a scoped
/// `SimpEntry`).
fn cmd_typed_ext(args: &[String]) -> Result<()> {
    use slean_olean::closure::{SearchPath, mod_name, open_closure};
    use slean_olean::ext::{Scoped, SimpEntry};
    let roots: Vec<_> = args
        .iter()
        .find_map(|a| a.strip_prefix("--roots="))
        .unwrap_or("Init")
        .split(',')
        .map(mod_name)
        .collect();
    let search = SearchPath::new(
        args.iter()
            .filter(|a| !a.starts_with("--"))
            .map(std::path::PathBuf::from)
            .collect(),
    );
    let t = Instant::now();
    let closure = open_closure(&search, &roots)?;
    // Per extension: (entries decoded as simp entries, entries that failed, theorems, scoped).
    let results: Vec<
        Result<(
            usize,
            usize,
            usize,
            std::collections::BTreeMap<String, (usize, usize, usize, usize)>,
        )>,
    > = closure
        .par_iter()
        .map(|m| {
            let store = Store::new();
            let mut b = store.builder();
            let mut sink = TermsSink(&mut b);
            let mut dec = Decoder::new(&m.image, &mut sink);
            let (mut inst, mut scoped_inst, mut defaults) = (0, 0, 0);
            let mut simp: std::collections::BTreeMap<String, (usize, usize, usize, usize)> =
                Default::default();
            for &(name, arr) in &m.data.entries {
                let ext = m.image.name_string(name)?;
                let items: Vec<slean_olean::Ptr> = m.image.array(arr)?.collect();
                match ext.as_str() {
                    "Lean.Meta.instanceExtension" => {
                        for p in items {
                            match dec
                                .scoped_entry(p, |d, x| d.instance_entry(x))
                                .map_err(|e| e.in_file(&m.path))?
                            {
                                Scoped::Global(_) => inst += 1,
                                Scoped::Scoped(..) => scoped_inst += 1,
                            }
                        }
                    }
                    "Lean.Meta.defaultInstanceExtension" => {
                        for p in items {
                            dec.default_instance_entry(p)
                                .map_err(|e| e.in_file(&m.path))?;
                            defaults += 1;
                        }
                    }
                    _ => {
                        let s = simp.entry(ext).or_default();
                        for p in items {
                            match dec.scoped_entry(p, |d, x| d.simp_entry(x)) {
                                Ok(e) => {
                                    s.0 += 1;
                                    let e = match e {
                                        Scoped::Global(e) => e,
                                        Scoped::Scoped(_, e) => {
                                            s.3 += 1;
                                            e
                                        }
                                    };
                                    if matches!(e, SimpEntry::Thm(_)) {
                                        s.2 += 1;
                                    }
                                }
                                Err(_) => s.1 += 1,
                            }
                        }
                    }
                }
            }
            Ok((inst, scoped_inst, defaults, simp))
        })
        .collect();
    let (mut inst, mut scoped_inst, mut defaults) = (0, 0, 0);
    let mut simp: std::collections::BTreeMap<String, (usize, usize, usize, usize)> =
        Default::default();
    for r in results {
        let (a, b, c, s) = r?;
        inst += a;
        scoped_inst += b;
        defaults += c;
        for (k, v) in s {
            let e = simp.entry(k).or_default();
            e.0 += v.0;
            e.1 += v.1;
            e.2 += v.2;
            e.3 += v.3;
        }
    }
    println!(
        "instances: {inst} global, {scoped_inst} scoped; default instances: {defaults}; {:.2?}",
        t.elapsed()
    );
    for (k, (ok, bad, thms, scoped)) in simp {
        if ok > 0 && bad == 0 {
            println!("simp set {k}: {ok} entries ({thms} theorems, {scoped} scoped)");
        } else if ok > 0 {
            println!("  partial: {k}: {ok} decode as SimpEntry, {bad} do not");
        }
    }
    Ok(())
}

/// `bytes --roots=A,B <dir>...`: the bytes of every module's main data (the `.olean` chain's
/// root `ModuleData`), by what reaches each object first: the constants, their names, the extra
/// names, then each extension's entries; summed over the closure, largest first.
fn cmd_bytes(args: &[String]) -> Result<()> {
    use slean_olean::closure::{SearchPath, mod_name, open_closure};
    let roots: Vec<_> = args
        .iter()
        .find_map(|a| a.strip_prefix("--roots="))
        .unwrap_or("Init")
        .split(',')
        .map(mod_name)
        .collect();
    let search = SearchPath::new(
        args.iter()
            .filter(|a| !a.starts_with("--"))
            .map(PathBuf::from)
            .collect(),
    );
    let closure = open_closure(&search, &roots)?;
    let per: Vec<Vec<(String, usize)>> = closure
        .par_iter()
        .map(|m| -> Result<Vec<(String, usize)>> {
            let img = &m.image;
            let md = &m.data;
            let mut seen = rustc_hash::FxHashSet::default();
            let mut walk = |starts: &mut dyn Iterator<Item = Ptr>| -> Result<usize> {
                let mut total = 0;
                let mut stack: Vec<Ptr> = starts.collect();
                while let Some(p) = stack.pop() {
                    if p.is_scalar() || !seen.insert(p) {
                        continue;
                    }
                    let o = img.obj(p)?;
                    total += o.aligned_size();
                    if o.tag() == slean_olean::image::TAG_ARRAY {
                        for i in 0..o.array_len()? {
                            stack.push(o.array_get(i)?);
                        }
                    } else if o.is_ctor() {
                        stack.extend(o.fields());
                    }
                }
                Ok(total)
            };
            let mut out = vec![
                (
                    "constants".to_string(),
                    walk(&mut md.constants.iter().copied())?,
                ),
                (
                    "constNames".to_string(),
                    walk(&mut md.const_names.iter().copied())?,
                ),
                (
                    "extraConstNames".to_string(),
                    walk(&mut md.extra_const_names.iter().copied())?,
                ),
            ];
            for &(n, arr) in &md.entries {
                let name = img.name_string(n).unwrap_or_default();
                out.push((format!("entries {name}"), walk(&mut std::iter::once(arr))?));
            }
            Ok(out)
        })
        .collect::<Result<_>>()?;
    let mut sums: rustc_hash::FxHashMap<String, usize> = Default::default();
    for v in per {
        for (k, b) in v {
            *sums.entry(k).or_default() += b;
        }
    }
    let mut v: Vec<_> = sums.into_iter().collect();
    v.sort_by_key(|x| std::cmp::Reverse(x.1));
    let total: usize = v.iter().map(|x| x.1).sum();
    println!("{} modules, {total} bytes of module data", closure.len());
    for (k, b) in v.iter().take(40) {
        println!("  {b:>12} {:>5.1}%  {k}", 100.0 * *b as f64 / total as f64);
    }
    Ok(())
}
