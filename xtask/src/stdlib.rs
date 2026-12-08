//! `cargo xtask stdlib`: compiles the C that Lean's compiler generated for Lean's own `Init`,
//! `Std`, `Lean`, `LeanExport` and `Lake` against slean's `lean.h`, archives one static library
//! per package, and writes the link arguments that `slean-cli`'s build script uses to link the
//! `slean` binary (`SLEAN_LINK_ARGS`).
//!
//! The generated C comes from a Lean build directory (stage 1 of Lean's CMake build, whose
//! `lib/temp` holds one `.c` per module). Until slean provides them, the C++ parts (runtime,
//! kernel, library: `libleanrt.a`, `libleancpp.a`, `libleanshell.a`) also come from that build;
//! they are replaced piece by piece by Rust.

use crate::util::{self, Args};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::SystemTime;

/// Packages linked into `slean`, in dependency order (dependents first, for the linker).
const PACKAGES: &[&str] = &["Lake", "LeanExport", "Lean", "Std", "Init"];

/// Flags Lean's build uses for the generated C of its own libraries (see `leanc --print-cflags`
/// and Lake's `-O3 -DNDEBUG` for release builds); `LEAN_EXPORTING` gives `LEAN_EXPORT` symbols
/// default visibility, so the IR interpreter can find them with `dlsym`.
const CFLAGS: &[&str] = &[
    "-O3",
    "-DNDEBUG",
    "-fstack-clash-protection",
    "-ffp-contract=off",
    "-fdata-sections",
    "-ffunction-sections",
    "-fPIC",
    "-fvisibility=hidden",
    "-DLEAN_EXPORTING",
    "-Wno-unused-command-line-argument",
];

pub const USAGE: &str =
    "  stdlib --lean-build <dir> [--include DIR] [--out DIR] [--cc CC] [--ar AR] [--jobs N]
      Compile Lean's generated C for Init/Std/Lean/LeanExport/Lake (from <dir>/lib/temp, a Lean
      stage-1 build directory such as <lean4>/build/release/stage1) against DIR/lean/lean.h
      (default crates/slean-rt/include), into DIR (default target/slean): lib/lib<Pkg>.a and
      link-args.txt for SLEAN_LINK_ARGS.
";

struct Unit {
    c: PathBuf,
    o: PathBuf,
    package: &'static str,
}

fn mtime(p: &Path) -> Option<SystemTime> {
    std::fs::metadata(p).and_then(|m| m.modified()).ok()
}

/// Newest modification time of the files in `dir` (headers).
fn newest(dir: &Path) -> Option<SystemTime> {
    let mut files = Vec::new();
    util::walk(dir, &mut files);
    files.iter().filter_map(|f| mtime(f)).max()
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["lean-build", "include", "out", "cc", "ar", "jobs"])?;
    args.check(&["lean-build", "include", "out", "cc", "ar", "jobs"])?;
    let lean_build = PathBuf::from(
        args.value("lean-build")
            .ok_or_else(|| format!("usage:\n{USAGE}"))?,
    );
    let root = util::repo_root();
    let include = args
        .value("include")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("crates/slean-rt/include"));
    if !include.join("lean/lean.h").exists() {
        return Err(format!(
            "{}: no lean/lean.h (pass --include)",
            include.display()
        ));
    }
    let out = args
        .value("out")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/slean"));
    let cc = args
        .value("cc")
        .map(String::from)
        .or_else(|| std::env::var("CC").ok())
        .unwrap_or_else(|| "clang".into());
    let ar = args
        .value("ar")
        .map(String::from)
        .or_else(|| std::env::var("AR").ok())
        .unwrap_or_else(|| "ar".into());
    let jobs = util::jobs(&args);

    let temp = lean_build.join("lib/temp");
    let mut files = Vec::new();
    util::walk(&temp, &mut files);
    let mut units = Vec::new();
    for c in files {
        if c.extension().is_none_or(|e| e != "c") {
            continue;
        }
        let rel = c.strip_prefix(&temp).unwrap();
        let first = rel
            .components()
            .next()
            .unwrap()
            .as_os_str()
            .to_string_lossy();
        let pkg = first.strip_suffix(".c").unwrap_or(&first);
        let Some(package) = PACKAGES.iter().find(|p| **p == pkg) else {
            continue;
        };
        let o = out.join("obj").join(rel).with_extension("o");
        units.push(Unit { c, o, package });
    }
    units.sort_by(|a, b| a.c.cmp(&b.c));
    if units.is_empty() {
        return Err(format!(
            "{}: no generated C files (is this a Lean stage-1 build directory?)",
            temp.display()
        ));
    }

    // Rebuild everything when the flags, compiler or headers change; otherwise only C files
    // newer than their object.
    let mut flags: Vec<String> = CFLAGS.iter().map(|s| s.to_string()).collect();
    flags.push(format!("-I{}", include.display()));
    let stamp_path = out.join("obj/flags.txt");
    let stamp = format!("{cc}\n{}\n", flags.join("\n"));
    let force = std::fs::read_to_string(&stamp_path).ok().as_deref() != Some(stamp.as_str());
    let headers = newest(&include);
    let todo: Vec<&Unit> = units
        .iter()
        .filter(|u| {
            force
                || match (mtime(&u.o), mtime(&u.c)) {
                    (Some(o), Some(c)) => o < c || headers.is_some_and(|h| o < h),
                    _ => true,
                }
        })
        .collect();
    eprintln!(
        "stdlib: {} C files, {} to compile, {jobs} jobs",
        units.len(),
        todo.len()
    );
    let started = std::time::Instant::now();
    let results = util::par_map(&todo, jobs, |u| {
        if let Some(dir) = u.o.parent() {
            let _ = std::fs::create_dir_all(dir);
        }
        let output = Command::new(&cc)
            .args(&flags)
            .arg("-c")
            .arg(&u.c)
            .arg("-o")
            .arg(&u.o)
            .output();
        match output {
            Ok(o) if o.status.success() => Ok(()),
            Ok(o) => {
                let _ = std::fs::remove_file(&u.o);
                Err(format!(
                    "{}:\n{}",
                    u.c.display(),
                    String::from_utf8_lossy(&o.stderr)
                ))
            }
            Err(e) => Err(format!("{cc}: {e}")),
        }
    });
    let errors: Vec<String> = results.into_iter().filter_map(Result::err).collect();
    if !errors.is_empty() {
        for e in &errors {
            eprintln!("{e}");
        }
        return Err(format!(
            "{} of {} C files failed to compile",
            errors.len(),
            todo.len()
        ));
    }
    std::fs::create_dir_all(stamp_path.parent().unwrap()).map_err(|e| e.to_string())?;
    std::fs::write(&stamp_path, &stamp).map_err(|e| e.to_string())?;
    eprintln!(
        "stdlib: compiled in {:.1}s",
        started.elapsed().as_secs_f64()
    );

    // One archive per package, rebuilt when any member changed. Objects defining `main` (the
    // `leanexport` driver in `LeanExport.c`) are left out: the archives are linked whole.
    let lib_dir = out.join("lib");
    std::fs::create_dir_all(&lib_dir).map_err(|e| e.to_string())?;
    let mut archives = Vec::new();
    for pkg in PACKAGES {
        let mut members: Vec<&Unit> = Vec::new();
        for u in units.iter().filter(|u| u.package == *pkg) {
            if crate::symbols::defines(&u.o, "main")? {
                eprintln!("stdlib: leaving out {} (defines main)", u.o.display());
            } else {
                members.push(u);
            }
        }
        if members.is_empty() {
            return Err(format!(
                "no C files for package {pkg} in {}",
                temp.display()
            ));
        }
        let lib = lib_dir.join(format!("lib{pkg}.a"));
        let newest_member = members.iter().filter_map(|u| mtime(&u.o)).max();
        if !(mtime(&lib).is_some() && newest_member.is_some_and(|m| mtime(&lib).unwrap() >= m)) {
            let rsp = lib_dir.join(format!("lib{pkg}.rsp"));
            let list: String = members
                .iter()
                .map(|u| format!("\"{}\"\n", u.o.display()))
                .collect();
            std::fs::write(&rsp, list).map_err(|e| e.to_string())?;
            let _ = std::fs::remove_file(&lib);
            let status = Command::new(&ar)
                .arg("rcs")
                .arg(&lib)
                .arg(format!("@{}", rsp.display()))
                .status()
                .map_err(|e| format!("{ar}: {e}"))?;
            if !status.success() {
                return Err(format!("{ar} failed for {}", lib.display()));
            }
        }
        archives.push(lib);
    }

    // Link arguments for `slean`: the Lean libraries in full (the IR interpreter finds compiled
    // code with `dlsym`, so nothing may be dropped), then Lean's C++ libraries, then the system
    // libraries Lean's own `leanc --print-ldflags` lists.
    let lean_lib = lean_build.join("lib/lean");
    let shell = lean_build.join("lib/temp/libleanshell.a");
    let mut link = vec!["-Wl,--whole-archive".to_string()];
    link.extend(archives.iter().map(|a| a.display().to_string()));
    link.push("-Wl,--no-whole-archive".into());
    link.push("-Wl,--start-group".into());
    for l in [
        shell,
        lean_lib.join("libleancpp.a"),
        lean_lib.join("libleanrt.a"),
        lean_lib.join("libcadical.a"),
    ] {
        if !l.exists() {
            return Err(format!("{}: missing (incomplete Lean build?)", l.display()));
        }
        link.push(l.display().to_string());
    }
    link.push("-Wl,--end-group".into());
    link.extend(system_ldflags(&lean_build, &cc)?);
    link.push("-rdynamic".into());
    let link_file = out.join("link-args.txt");
    std::fs::write(&link_file, link.join("\n") + "\n").map_err(|e| e.to_string())?;
    eprintln!("stdlib: wrote {}", link_file.display());
    eprintln!(
        "build slean with: SLEAN_LINK_ARGS={} cargo build --release -p slean-cli",
        link_file.display()
    );
    Ok(())
}

/// The directory holding `file` in `cc`'s library search path (`cc -print-file-name=file`).
fn cc_lib_dir(cc: &str, file: &str) -> Option<PathBuf> {
    let out = Command::new(cc)
        .arg(format!("-print-file-name={file}"))
        .output()
        .ok()?;
    let path = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
    // An unresolved name is echoed back as is.
    if path.is_absolute() {
        path.parent().map(Path::to_path_buf)
    } else {
        None
    }
}

/// The system part of `leanc --print-ldflags` (C++ standard library, GMP, libuv, OpenSSL,
/// pthread, ...), without Lean's own libraries.
fn system_ldflags(lean_build: &Path, cc: &str) -> Result<Vec<String>, String> {
    let leanc = lean_build.join("bin/leanc");
    let out = Command::new(&leanc)
        .arg("--print-ldflags")
        .output()
        .map_err(|e| format!("{}: {e}", leanc.display()))?;
    if !out.status.success() {
        return Err(format!("{} --print-ldflags failed", leanc.display()));
    }
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    let lean_libs = [
        "-lleancpp",
        "-lLean",
        "-lStd",
        "-lInit",
        "-lleanrt",
        "-lcadical",
        "-lLake",
        "-lLeanExport",
    ];
    let mut flags = Vec::new();
    let mut it = text.split_whitespace().peekable();
    let mut seen_lib = false;
    while let Some(f) = it.next() {
        match f {
            // Compile flags and the Lean library directory come before the libraries.
            "-I" | "-L" if !seen_lib => {
                it.next();
            }
            _ if !seen_lib && !f.starts_with("-l") && !f.starts_with("-Wl,") => {}
            "-Wl,--start-group" | "-Wl,--end-group" => seen_lib = true,
            _ if lean_libs.contains(&f) => seen_lib = true,
            // The C++ standard library of the compiler that built Lean's C++ parts: clang may use
            // a newer GCC installation than the `cc` that links Rust binaries.
            "-lstdc++" => {
                seen_lib = true;
                if let Some(dir) = cc_lib_dir(cc, "libstdc++.so") {
                    flags.push(format!("-L{}", dir.display()));
                }
                flags.push(f.to_string());
            }
            _ => {
                seen_lib = true;
                flags.push(f.to_string());
            }
        }
    }
    Ok(flags)
}
