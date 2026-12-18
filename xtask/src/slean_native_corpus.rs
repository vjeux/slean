//! `cargo xtask slean-native-corpus`: spec 017 FR44 on Mathlib. A sample of Mathlib's files,
//! elaborated with every import read from one `.store.slean` holding Mathlib's closure (through
//! the region cache), writes what the same files write over Mathlib's `.olean` files, byte for
//! byte, with the same messages.

use rayon::prelude::*;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str =
    "  slean-native-corpus [--lean PATH] [--mathlib DIR] [--sample N] [--jobs N]
      spec 017 FR44 on Mathlib: writes the store of Mathlib's closure (its built .olean files, its
      packages' and the toolchain's core) under target/slean-native-corpus, once until Mathlib is
      built again (about 45 GB of memory and three minutes), then elaborates N of Mathlib's files
      (default 24, spread over the library) twice, their imports read from the store and from
      the .olean files (SLEAN_OLEAN=1 -o, the proof cache off, Mathlib's lakefile options), and
      checks that both runs write the same .olean, .olean.server and .olean.private bytes, print
      the same messages and exit alike, N/2 files at a time unless --jobs says. DIR defaults to the oracle's Mathlib checkout
      (built), PATH to target/slean-toolchain/bin/lean.
";

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let root = crate::util::repo_root();
    let mut lean = root.join("target/slean-toolchain/bin/lean");
    let mut mathlib = std::env::var_os("HOME")
        .map(|h| PathBuf::from(h).join(".cache/slean-oracle/src/mathlib4"))
        .ok_or("no HOME: pass --mathlib DIR")?;
    let mut sample = 24usize;
    let mut jobs = None;
    let number = |v: Option<String>, what: &str| {
        v.and_then(|v| v.parse::<usize>().ok())
            .filter(|&n| n > 0)
            .ok_or(format!("{what} N"))
    };
    while let Some(a) = args.next() {
        match a.as_str() {
            "--lean" => lean = PathBuf::from(args.next().ok_or("--lean PATH")?),
            "--mathlib" => mathlib = PathBuf::from(args.next().ok_or("--mathlib DIR")?),
            "--sample" => sample = number(args.next(), "--sample")?,
            "--jobs" => jobs = Some(number(args.next(), "--jobs")?),
            _ => {
                return Err(format!(
                    "slean-native-corpus: unknown argument {a}\n{USAGE}"
                ));
            }
        }
    }
    if !lean.is_file() {
        return Err(format!(
            "{}: no lean: run `cargo xtask slean` first",
            lean.display()
        ));
    }
    let lib = |d: &Path| d.join(".lake/build/lib/lean");
    let main_olean = lib(&mathlib).join("Mathlib.olean");
    if !main_olean.is_file() {
        return Err(format!(
            "{}: Mathlib is not built there (pass --mathlib DIR)",
            main_olean.display()
        ));
    }
    // Mathlib's build directory, then its packages' (the search path Lake gives it).
    let mut dirs = vec![lib(&mathlib)];
    let mut packages: Vec<PathBuf> = std::fs::read_dir(mathlib.join(".lake/packages"))
        .map_err(|e| format!("{}/.lake/packages: {e}", mathlib.display()))?
        .flatten()
        .map(|e| lib(&e.path()))
        .filter(|d| d.is_dir())
        .collect();
    packages.sort();
    dirs.extend(packages);
    let core = lean
        .parent()
        .and_then(Path::parent)
        .map(|t| t.join("lib/lean"))
        .ok_or("the toolchain of --lean")?;
    let out = root.join("target/slean-native-corpus");
    let store_dir = out.join("store");
    write_store(&store_dir, &dirs, &core, &main_olean)?;
    // The sample: every k-th of Mathlib's files in path order.
    let mut files = Vec::new();
    crate::util::walk(&mathlib.join("Mathlib"), &mut files);
    let mut files: Vec<PathBuf> = files
        .into_iter()
        .filter(|f| f.extension().is_some_and(|e| e == "lean"))
        .filter_map(|f| f.strip_prefix(&mathlib).ok().map(Path::to_path_buf))
        .collect();
    files.sort();
    let step = (files.len() / sample).max(1);
    let picked: Vec<PathBuf> = files.into_iter().step_by(step).take(sample).collect();
    let runs = out.join("runs");
    let _ = std::fs::remove_dir_all(&runs);
    for mode in ["native", "olean"] {
        std::fs::create_dir_all(runs.join(mode)).map_err(|e| format!("{}: {e}", runs.display()))?;
    }
    let olean_path = std::env::join_paths(&dirs).map_err(|e| e.to_string())?;
    let run_one = |file: &Path, mode: &str| -> Result<Run, String> {
        let name = file.with_extension("").to_string_lossy().replace('/', "_");
        let target = runs.join(mode).join(format!("{name}.olean"));
        let mut cmd = Command::new(&lean);
        // The options Mathlib's lakefile gives its files (some need `maxSynthPendingDepth`).
        cmd.args(MATHLIB_OPTIONS)
            .arg(file)
            .arg("-o")
            .arg(&target)
            .current_dir(&mathlib)
            .env("SLEAN_OLEAN", "1")
            .env("SLEAN_PROOF_CACHE", "0")
            .env("XDG_CACHE_HOME", out.join("cache-home"));
        crate::util::without_log_area(&mut cmd, "region-stats");
        if mode == "native" {
            cmd.env("LEAN_PATH", &store_dir);
        } else {
            cmd.env("LEAN_PATH", &olean_path);
        }
        let o = cmd
            .output()
            .map_err(|e| format!("{}: {e}", lean.display()))?;
        let mut parts = Vec::new();
        for ext in ["olean", "olean.server", "olean.private"] {
            parts.push(std::fs::read(target.with_extension(ext)).ok());
        }
        Ok(Run {
            status: o.status.code(),
            messages: [o.stdout, o.stderr].concat(),
            parts,
        })
    };
    let jobs = jobs.unwrap_or_else(|| (sample / 2).max(1));
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(jobs)
        .build()
        .map_err(|e| e.to_string())?;
    let started = std::time::Instant::now();
    let results: Vec<(PathBuf, Result<(), String>)> = pool.install(|| {
        picked
            .par_iter()
            .map(|f| {
                let r = rayon::join(|| run_one(f, "native"), || run_one(f, "olean"));
                (f.clone(), compare(r))
            })
            .collect()
    });
    let mut differ = Vec::new();
    for (f, r) in &results {
        match r {
            Ok(()) => println!("same: {}", f.display()),
            Err(e) => {
                println!("DIFFERENT: {}: {e}", f.display());
                differ.push(f.display().to_string());
            }
        }
    }
    if !differ.is_empty() {
        return Err(format!(
            "slean-native-corpus: {} of {} files differ over the store: {}",
            differ.len(),
            results.len(),
            differ.join(", ")
        ));
    }
    println!(
        "slean-native-corpus: ok: {} of Mathlib's files write the same bytes and messages over \
         the store as over .olean files ({:.1} s)",
        results.len(),
        started.elapsed().as_secs_f64()
    );
    Ok(())
}

/// The options Mathlib's lakefile gives every file it builds (`mathlibLeanOptions`).
const MATHLIB_OPTIONS: &[&str] = &[
    "-Dpp.unicode.fun=true",
    "-DautoImplicit=false",
    "-DmaxSynthPendingDepth=3",
];

/// One elaboration: its exit code, what it printed, and the three parts `-o` wrote (each `None`
/// when not written).
struct Run {
    status: Option<i32>,
    messages: Vec<u8>,
    parts: Vec<Option<Vec<u8>>>,
}

fn compare((native, olean): (Result<Run, String>, Result<Run, String>)) -> Result<(), String> {
    let (n, o) = (native?, olean?);
    if n.status != o.status {
        return Err(format!(
            "exit {:?} over the store, {:?} over .olean files",
            n.status, o.status
        ));
    }
    if n.messages != o.messages {
        return Err(format!(
            "messages differ:\n--- over the store\n{}\n--- over .olean files\n{}",
            String::from_utf8_lossy(&n.messages),
            String::from_utf8_lossy(&o.messages)
        ));
    }
    if o.status != Some(0) {
        // The same failure both ways (an elaboration that fails under these options): the reading
        // is not what differs.
        return Ok(());
    }
    for (ext, (a, b)) in ["olean", "olean.server", "olean.private"]
        .iter()
        .zip(n.parts.iter().zip(&o.parts))
    {
        if a != b {
            return Err(format!(
                ".{ext}: {} over the store, {} over .olean files",
                a.as_ref()
                    .map_or("none".into(), |a| format!("{} bytes", a.len())),
                b.as_ref()
                    .map_or("none".into(), |b| format!("{} bytes", b.len()))
            ));
        }
    }
    Ok(())
}

/// The store of Mathlib's closure over `dirs` and the toolchain's `core`, written to
/// `<store_dir>/.store.slean` unless one newer than Mathlib's `main_olean` is there.
fn write_store(
    store_dir: &Path,
    dirs: &[PathBuf],
    core: &Path,
    main_olean: &Path,
) -> Result<(), String> {
    let store = store_dir.join(slean_db::native::STORE_FILE);
    let modified = |p: &Path| std::fs::metadata(p).and_then(|m| m.modified()).ok();
    if let (Some(s), Some(m)) = (modified(&store), modified(main_olean))
        && s > m
    {
        return Ok(());
    }
    println!(
        "slean-native-corpus: writing the store of Mathlib's closure to {}",
        store.display()
    );
    let started = std::time::Instant::now();
    let mut search: Vec<PathBuf> = dirs.to_vec();
    search.push(core.to_path_buf());
    let search = slean_olean::closure::SearchPath::new(search);
    let roots = [slean_olean::closure::mod_name("Mathlib")];
    let closure =
        slean_olean::closure::open_closure(&search, &roots).map_err(|e| format!("{e}"))?;
    let modules = closure.len();
    let enc = slean_db::values::encode(&closure).map_err(|e| format!("encoding: {e}"))?;
    drop(closure);
    let packed = slean_db::values::to_file(enc).map_err(|e| format!("packing: {e}"))?;
    std::fs::create_dir_all(store_dir).map_err(|e| format!("{}: {e}", store_dir.display()))?;
    let tmp = store_dir.join(format!(".store.slean.tmp.{}", std::process::id()));
    std::fs::write(&tmp, &packed).map_err(|e| format!("{}: {e}", tmp.display()))?;
    std::fs::rename(&tmp, &store).map_err(|e| format!("{}: {e}", store.display()))?;
    println!(
        "slean-native-corpus: {modules} modules, {} bytes, in {:.0} s",
        packed.len(),
        started.elapsed().as_secs_f64()
    );
    Ok(())
}

pub const PACK_TOOLCHAIN_USAGE: &str = "  slean-pack-toolchain [--toolchain DIR] [--out DIR]
      spec 035 FR8, spec 017 FR53: OUT (default target/slean-pack-toolchain), the toolchain DIR
      (default target/slean-toolchain) with its Lean core held as released: its files hard links
      to DIR's (copies across file systems), lib/lean's module files replaced by one package
      pack, lib/lean/core.slean, compact as the release ships it (about 3.3 GB of memory and two
      minutes). `oracle lean-tests --slean OUT/bin/lean` then runs the corpus with every core
      import read from it, its first run making it raw.
";

pub fn pack_toolchain(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let root = crate::util::repo_root();
    let mut from = root.join("target/slean-toolchain");
    let mut out = root.join("target/slean-pack-toolchain");
    while let Some(a) = args.next() {
        match a.as_str() {
            "--toolchain" => from = PathBuf::from(args.next().ok_or("--toolchain DIR")?),
            "--out" => out = PathBuf::from(args.next().ok_or("--out DIR")?),
            _ => {
                return Err(format!(
                    "slean-pack-toolchain: unknown argument {a}\n{PACK_TOOLCHAIN_USAGE}"
                ));
            }
        }
    }
    if !from.join("bin/lean").is_file() {
        return Err(format!(
            "{}: no toolchain: run `cargo xtask slean` first",
            from.display()
        ));
    }
    let _ = std::fs::remove_dir_all(&out);
    mirror(&from, &out)?;
    let started = std::time::Instant::now();
    let c = crate::release::core_pack(&out, None)?;
    println!(
        "slean-pack-toolchain: {}: {} modules' files ({} MB) replaced by {} ({} MB raw, {} MB \
         compact) in {:.0} s",
        out.display(),
        c.modules,
        c.files / 1_000_000,
        slean_pack::install::CORE,
        c.raw / 1_000_000,
        c.compact / 1_000_000,
        started.elapsed().as_secs_f64()
    );
    Ok(())
}

/// `to` made a copy of the tree `from`: directories created, symbolic links made again, files
/// hard-linked (copied when `to` is on another file system).
fn mirror(from: &Path, to: &Path) -> Result<(), String> {
    std::fs::create_dir_all(to).map_err(|e| format!("{}: {e}", to.display()))?;
    for e in std::fs::read_dir(from).map_err(|e| format!("{}: {e}", from.display()))? {
        let e = e.map_err(|e| format!("{}: {e}", from.display()))?;
        let (src, dst) = (e.path(), to.join(e.file_name()));
        let kind = e
            .file_type()
            .map_err(|e| format!("{}: {e}", src.display()))?;
        if kind.is_symlink() {
            let target = std::fs::read_link(&src).map_err(|e| format!("{}: {e}", src.display()))?;
            crate::util::symlink_any(&target, &dst)
                .map_err(|e| format!("{}: {e}", dst.display()))?;
        } else if kind.is_dir() {
            mirror(&src, &dst)?;
        } else if std::fs::hard_link(&src, &dst).is_err() {
            std::fs::copy(&src, &dst).map_err(|e| format!("{}: {e}", dst.display()))?;
        }
    }
    Ok(())
}
