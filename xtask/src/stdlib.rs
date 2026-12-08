//! `cargo xtask stdlib`: compiles the C that Lean's compiler generated for Lean's own `Init`,
//! `Std`, `Lean`, `LeanExport` and `Lake` against slean's `lean.h`, archives one static library
//! per package, and writes the link arguments that `slean-cli`'s build script uses to link the
//! `slean` binary (`SLEAN_LINK_ARGS`).
//!
//! The generated C comes from a Lean build directory (stage 1 of Lean's CMake build, whose
//! `lib/temp` holds one `.c` per module). Until slean provides them, the C++ parts (runtime,
//! kernel, library: `libleanrt.a`, `libleancpp.a`, `libleanshell.a`) also come from that build;
//! they are replaced piece by piece by Rust.

use crate::symbols::Library;
use crate::util::{self, Args};
use std::collections::BTreeSet;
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
    "  stdlib [--lean-build DIR] [--include DIR] [--out DIR] [--cc CC] [--ar AR] [--jobs N]
      Compile Lean's generated C for Init/Std/Lean/LeanExport/Lake, found in the lib/temp of
      a Lean stage-1 build directory (--lean-build, default target/lean4/build/release/stage1),
      against lean/lean.h in --include (default crates/slean-rt/include). Writes
      lib/lib<Pkg>.a and link-args.txt (for SLEAN_LINK_ARGS) to --out (default target/slean).
  slean [stdlib flags] [--toolchain-base DIR]
      `stdlib`, then `cargo build --release -p slean-cli` linked with its output, then a
      toolchain directory target/slean-toolchain (bin/lean = slean; the rest from
      --toolchain-base, default elan's v4.36.0 release if installed, else the Lean build)
      for `elan toolchain link slean target/slean-toolchain`.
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
    compile(&args, &BTreeSet::new()).map(|_| ())
}

/// `cargo xtask slean`: `stdlib`, then `cargo build --release -p slean-cli` linking its output.
pub fn build_slean(args: impl Iterator<Item = String>) -> Result<(), String> {
    let flags = [
        "lean-build",
        "include",
        "out",
        "cc",
        "ar",
        "jobs",
        "toolchain-base",
    ];
    let args = Args::parse(args, &flags)?;
    args.check(&flags)?;
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    // The C symbols slean's Rust crates define replace Lean's C++ definitions.
    let rust_symbols = rust_defined_symbols(&cargo)?;
    let link_file = compile(&args, &rust_symbols)?;
    let status = Command::new(&cargo)
        .current_dir(util::repo_root())
        .args(["build", "--release", "-p", "slean-cli"])
        .env("SLEAN_LINK_ARGS", &link_file)
        .status()
        .map_err(|e| e.to_string())?;
    if !status.success() {
        return Err("cargo build -p slean-cli failed".into());
    }
    let root = util::repo_root();
    let slean = root.join("target/release/slean");
    eprintln!("slean: {}", slean.display());
    let base = match args.value("toolchain-base") {
        Some(d) => PathBuf::from(d),
        None => official_toolchain().unwrap_or(lean_build_dir(&args)?),
    };
    let toolchain = assemble_toolchain(&slean, &base, &root.join("target/slean-toolchain"))?;
    eprintln!(
        "toolchain: {} (`elan toolchain link slean {}`, then `lean +slean` / `lake +slean`)",
        toolchain.display(),
        toolchain.display()
    );
    Ok(())
}

/// Elan's install of the official Lean v4.36.0 release, if present.
fn official_toolchain() -> Option<PathBuf> {
    let elan = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")))?;
    let dir = elan.join("toolchains/leanprover--lean4---v4.36.0");
    dir.join("bin/lean").exists().then_some(dir)
}

/// A Lean toolchain directory around `slean`: `bin/lean` is a copy of slean (Lean finds its
/// library relative to the real path of its executable); the other executables (Lake, which
/// runs the `lean` next to it, the bundled C compiler, ...) are hard links to those of `base`,
/// and `lib` and `include` link to `base`'s. `base` is the official release when elan has it
/// (self-contained, with its own C toolchain), else the Lean build.
fn assemble_toolchain(slean: &Path, base: &Path, dir: &Path) -> Result<PathBuf, String> {
    let bin = dir.join("bin");
    std::fs::create_dir_all(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
    // Replace rather than overwrite in place: the old binary may be running.
    let tmp = bin.join("lean.tmp");
    std::fs::copy(slean, &tmp)
        .map_err(|e| format!("{} -> {}: {e}", slean.display(), tmp.display()))?;
    std::fs::rename(&tmp, bin.join("lean")).map_err(|e| e.to_string())?;
    let entries =
        std::fs::read_dir(base.join("bin")).map_err(|e| format!("{}: {e}", base.display()))?;
    for entry in entries.flatten() {
        let name = entry.file_name();
        if name == "lean" {
            continue;
        }
        let (from, to) = (entry.path(), bin.join(&name));
        let _ = std::fs::remove_file(&to);
        if let Ok(target) = std::fs::read_link(&from) {
            std::os::unix::fs::symlink(&target, &to)
                .map_err(|e| format!("{}: {e}", to.display()))?;
        } else if std::fs::hard_link(&from, &to).is_err() {
            std::fs::copy(&from, &to)
                .map_err(|e| format!("{} -> {}: {e}", from.display(), to.display()))?;
        }
    }
    for sub in ["lib", "include"] {
        let link = dir.join(sub);
        let target = base.join(sub);
        if std::fs::read_link(&link).ok().as_deref() != Some(target.as_path()) {
            let _ = std::fs::remove_file(&link);
            std::os::unix::fs::symlink(&target, &link)
                .map_err(|e| format!("{}: {e}", link.display()))?;
        }
    }
    Ok(dir.to_path_buf())
}

/// The Lean stage-1 build directory: `--lean-build`, default target/lean4/build/release/stage1.
fn lean_build_dir(args: &Args) -> Result<PathBuf, String> {
    match args.value("lean-build") {
        Some(d) => Ok(PathBuf::from(d)),
        None => {
            let d = util::repo_root().join("target/lean4/build/release/stage1");
            if d.exists() {
                Ok(d)
            } else {
                Err(format!(
                    "no Lean build: pass --lean-build or run `cargo xtask lean-build`\n\nusage:\n{USAGE}"
                ))
            }
        }
    }
}

/// The output directory: `--out`, default `target/slean`.
fn out_dir(args: &Args) -> PathBuf {
    args.value("out")
        .map(PathBuf::from)
        .unwrap_or_else(|| util::repo_root().join("target/slean"))
}

/// The C symbols defined by the Rust crates `slean` links (the workspace packages `slean-cli`
/// depends on, transitively): functions and statics marked `#[unsafe(no_mangle)]` or
/// `#[unsafe(export_name = "...")]` in their sources. A source scan, because release builds
/// use LTO and their rlibs hold LLVM bitcode, not symbol tables. Definitions generated by
/// macros are not seen (slean-rt's `#[abi]` ones are off in this build); a miss shows up as a
/// duplicate symbol at link time, and a cfg'd-out definition as an undefined one.
fn rust_defined_symbols(cargo: &str) -> Result<BTreeSet<String>, String> {
    let root = util::repo_root();
    let out = Command::new(cargo)
        .current_dir(&root)
        .args(["metadata", "--format-version", "1", "--no-deps"])
        .output()
        .map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err("cargo metadata failed".into());
    }
    let meta: serde_json::Value = serde_json::from_slice(&out.stdout).map_err(|e| e.to_string())?;
    let packages = meta["packages"].as_array().cloned().unwrap_or_default();
    let by_name = |name: &str| packages.iter().find(|p| p["name"] == name);
    // Workspace closure of slean-cli through its normal (not dev) dependencies.
    let mut todo = vec!["slean-cli".to_string()];
    let mut seen = BTreeSet::new();
    while let Some(name) = todo.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let Some(p) = by_name(&name) else { continue };
        for d in p["dependencies"].as_array().into_iter().flatten() {
            if d["kind"].is_null()
                && d["path"].is_string()
                && let Some(n) = d["name"].as_str()
            {
                todo.push(n.to_string());
            }
        }
    }
    let mut symbols = BTreeSet::new();
    for name in &seen {
        let Some(p) = by_name(name) else { continue };
        let manifest = PathBuf::from(p["manifest_path"].as_str().unwrap_or_default());
        let mut files = Vec::new();
        util::walk(&manifest.parent().unwrap().join("src"), &mut files);
        for f in files
            .iter()
            .filter(|f| f.extension().is_some_and(|e| e == "rs"))
        {
            let text = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
            symbols.extend(exported_names(&text));
        }
    }
    Ok(symbols)
}

/// Names exported by `#[unsafe(no_mangle)]`/`#[no_mangle]` items (the identifier after the next
/// `fn` or `static`) and by `export_name = "..."` attributes.
fn exported_names(text: &str) -> Vec<String> {
    let mut names = Vec::new();
    for (i, _) in text.match_indices("no_mangle") {
        let before = &text[..i];
        // Only attributes, not mentions in comments or strings.
        let line_start = before.rfind('\n').map(|p| p + 1).unwrap_or(0);
        if !text[line_start..i].trim_start().starts_with("#[") {
            continue;
        }
        let rest = &text[i..];
        let item = rest
            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .filter(|w| !w.is_empty())
            .skip_while(|w| *w != "fn" && *w != "static")
            .nth(1);
        if let Some(name) = item {
            names.push(name.to_string());
        }
    }
    for (i, _) in text.match_indices("export_name") {
        let rest = &text[i..];
        if let Some(q) = rest.find('"')
            && let Some(len) = rest[q + 1..].find('"')
        {
            names.push(rest[q + 1..q + 1 + len].to_string());
        }
    }
    names
}

/// Copies `lib` into `dir` with every definition of a symbol in `replaced` renamed to
/// `slean_cpp_<symbol>` (references inside the archive follow), so slean's Rust definition
/// wins at link time while the C++ one stays callable for cross-checking. Returns the archive
/// to link and the renamed symbols.
fn rename_replaced(
    lib: &Path,
    dir: &Path,
    replaced: &BTreeSet<String>,
) -> Result<(PathBuf, Vec<String>), String> {
    let defined = Library::read(lib)?.defined();
    let renamed: Vec<String> = defined.intersection(replaced).cloned().collect();
    if renamed.is_empty() {
        return Ok((lib.to_path_buf(), renamed));
    }
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let name = lib.file_name().unwrap().to_string_lossy().to_string();
    let map = dir.join(format!("{name}.redefine"));
    let lines: String = renamed
        .iter()
        .map(|s| format!("{s} slean_cpp_{s}\n"))
        .collect();
    std::fs::write(&map, lines).map_err(|e| e.to_string())?;
    let out = dir.join(&name);
    let objcopy = std::env::var("OBJCOPY").unwrap_or_else(|_| "objcopy".into());
    let status = Command::new(&objcopy)
        .arg(format!("--redefine-syms={}", map.display()))
        .arg(lib)
        .arg(&out)
        .status()
        .map_err(|e| format!("{objcopy}: {e}"))?;
    if !status.success() {
        return Err(format!("{objcopy} failed on {}", lib.display()));
    }
    Ok((out, renamed))
}

/// Compiles and archives; returns the link arguments file. Definitions in Lean's C++ archives
/// of symbols in `replaced` (defined by slean's Rust crates) are renamed out of the way.
fn compile(args: &Args, replaced: &BTreeSet<String>) -> Result<PathBuf, String> {
    let root = util::repo_root();
    let lean_build = lean_build_dir(args)?;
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
    let out = out_dir(args);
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
    let jobs = util::jobs(args);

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
    let mut all_renamed = Vec::new();
    for l in [
        shell,
        lean_lib.join("libleancpp.a"),
        lean_lib.join("libleanrt.a"),
        lean_lib.join("libcadical.a"),
    ] {
        if !l.exists() {
            return Err(format!("{}: missing (incomplete Lean build?)", l.display()));
        }
        let (l, renamed) = rename_replaced(&l, &out.join("cpp"), replaced)?;
        all_renamed.extend(renamed);
        link.push(l.display().to_string());
    }
    link.push("-Wl,--end-group".into());
    if !all_renamed.is_empty() {
        eprintln!(
            "stdlib: {} C++ definitions replaced by Rust: {}",
            all_renamed.len(),
            all_renamed.join(" ")
        );
    }
    link.extend(system_ldflags(&lean_build, &cc)?);
    link.push("-rdynamic".into());
    let link_file = out.join("link-args.txt");
    std::fs::write(&link_file, link.join("\n") + "\n").map_err(|e| e.to_string())?;
    eprintln!("stdlib: wrote {}", link_file.display());
    Ok(link_file)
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
