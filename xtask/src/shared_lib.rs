//! spec 035 FR10: slean's own `libleanshared`, the shared library that plugins and the executables
//! importing Lean or Lake link against. It is the multi-call binary's own link done a second time as
//! a shared library, from the same objects (one compile, one LTO, the same code), by a wrapper that
//! rustc runs as the linker of the binary alone (`-C linker`, through `cargo rustc`).
//!
//! `bin/lean` stays the static multi-call binary: run from the shared library behind a launcher, the
//! lean-bench core programs took 1.1-4.4% more instructions (general-dynamic TLS and GOT accesses
//! in a shared object; perf-elab-kernel, Dec 14), so the library is a second artifact, not the tool.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The name the wrapper is started under (a symbolic link to the xtask binary): rustc's
/// `-C linker` for the multi-call binary's link.
pub const WRAPPER_NAME: &str = "slean-cc";
/// The variable naming the shared library the wrapper writes.
pub const OUT_ENV: &str = "SLEAN_INTERNAL_SHARED_OUT";
/// The variable naming the C compiler driver the wrapper links with (default `cc`, rustc's).
pub const CC_ENV: &str = "SLEAN_INTERNAL_SHARED_CC";
/// The library's file name and SONAME: the name plugins built against Lean's need.
pub const SONAME: &str = if cfg!(target_vendor = "apple") {
    "libleanshared.dylib"
} else {
    "libleanshared.so"
};
/// The binary's entry point (its Rust `main`, which starts Rust's runtime) under the name a
/// launcher calls.
pub const ENTRY: &str = "slean_lib_main";
/// The names stock Lean's other shared libraries go by, which plugins built against them need:
/// links to slean's one library in the toolchain's `lib/lean` (the dynamic loader opens one file
/// for all of them: it compares files, not names; on macOS, dyld finds each import in the one
/// image whichever of these names the program recorded it under).
pub const ALIASES: &[&str] = if cfg!(target_vendor = "apple") {
    &[
        "libLake_shared.dylib",
        "libInit_shared.dylib",
        "libleanshared_1.dylib",
        "libleanshared_2.dylib",
    ]
} else {
    &[
        "libLake_shared.so",
        "libInit_shared.so",
        "libleanshared_1.so",
        "libleanshared_2.so",
        "libleanshared_3.so",
    ]
};

/// True when this process was started as the linker wrapper.
pub fn invoked_as_wrapper() -> bool {
    std::env::args_os()
        .next()
        .map(PathBuf::from)
        .and_then(|p| p.file_name().map(|n| n == WRAPPER_NAME))
        .unwrap_or(false)
}

/// The wrapper: the link as rustc asked for it, then, with [`OUT_ENV`] set and that link an
/// executable's (`-pie`), the same inputs linked again as the shared library. Exits with the first
/// failing link's status.
pub fn wrapper_main() -> ! {
    let args: Vec<OsString> = std::env::args_os().skip(1).collect();
    let cc = std::env::var_os(CC_ENV).unwrap_or_else(|| "cc".into());
    let run = |a: &[OsString]| -> i32 {
        match Command::new(&cc).args(a).status() {
            Ok(s) if s.success() => 0,
            Ok(s) => s.code().unwrap_or(1),
            Err(e) => {
                eprintln!("{WRAPPER_NAME}: {}: {e}", Path::new(&cc).display());
                1
            }
        }
    };
    let code = run(&args);
    if code != 0 {
        std::process::exit(code);
    }
    let Some(out) = std::env::var_os(OUT_ENV) else {
        std::process::exit(0);
    };
    let expanded = match expand_response_files(&args) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("{WRAPPER_NAME}: {e}");
            std::process::exit(1);
        }
    };
    let out = PathBuf::from(out);
    let tmp = out.with_extension(format!("tmp.{}", std::process::id()));
    // The executable just linked (its `-o`), which compiles the bundled programs' shim.
    let exe_out = expanded
        .iter()
        .position(|a| a == "-o")
        .and_then(|i| expanded.get(i + 1))
        .map(PathBuf::from)
        .unwrap_or_default();
    let Some(shared) = shared_args(&expanded, &tmp) else {
        std::process::exit(0);
    };
    let shared: Vec<OsString> = shared.into_iter().map(OsString::from).collect();
    let code = run(&shared);
    if code != 0 {
        let _ = std::fs::remove_file(&tmp);
        eprintln!("{WRAPPER_NAME}: linking {} failed", out.display());
        std::process::exit(code);
    }
    // The stock toolchain's bundled programs (lean-beam, ...) need slean's library to define the
    // compiled-only Lean functions they call: linked into it, compiled from the stock IR.
    if let Some(base) = std::env::var_os(BUNDLED_ENV) {
        let args: Vec<String> = shared
            .iter()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        match bundled_shim_args(&args, &tmp, Path::new(&base), &exe_out) {
            Ok(None) => {}
            Ok(Some(relink)) => {
                let relink: Vec<OsString> = relink.into_iter().map(OsString::from).collect();
                let code = run(&relink);
                if code != 0 {
                    let _ = std::fs::remove_file(&tmp);
                    eprintln!(
                        "{WRAPPER_NAME}: linking {} with its bundled shim failed",
                        out.display()
                    );
                    std::process::exit(code);
                }
            }
            Err(e) => {
                let _ = std::fs::remove_file(&tmp);
                eprintln!("{WRAPPER_NAME}: the bundled programs' shim: {e}");
                std::process::exit(1);
            }
        }
    }
    if let Err(e) = std::fs::rename(&tmp, &out) {
        eprintln!("{WRAPPER_NAME}: {}: {e}", out.display());
        std::process::exit(1);
    }
    std::process::exit(0)
}

/// The executable's link arguments `args` turned into the shared library's, written to `out`.
/// On Linux, `-pie` becomes `-shared` with the SONAME, calls between the library's own functions
/// bound within it (`-Bsymbolic-functions`, as they are in the executable), and the entry point
/// exported as [`ENTRY`]. On macOS (spec 035 FR7: rustc passes no `-pie` there, executables
/// being position-independent anyway), `-dynamiclib` with the install name `@rpath/<SONAME>` and
/// the entry point as an alias of `main` (the two-level namespace already binds the library's
/// own calls within it). `-o` names `out`. None for a link that makes no executable.
pub fn shared_args(args: &[String], out: &Path) -> Option<Vec<String>> {
    let apple = cfg!(target_vendor = "apple");
    let library_link = args
        .iter()
        .any(|a| a == "-shared" || a == "-dynamiclib" || a == "-bundle");
    if library_link
        || !args.iter().any(|a| a == "-o")
        || (!apple && !args.iter().any(|a| a == "-pie"))
    {
        return None;
    }
    let mut v = Vec::with_capacity(args.len() + 4);
    if apple {
        v.push("-dynamiclib".to_string());
        v.push(format!("-Wl,-install_name,@rpath/{SONAME}"));
        v.push(format!("-Wl,-alias,_main,_{ENTRY}"));
    }
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if a == "-pie" && !apple {
            v.push("-shared".to_string());
            v.push(format!("-Wl,-soname,{SONAME}"));
            v.push("-Wl,-Bsymbolic-functions".to_string());
            v.push(format!("-Wl,--defsym,{ENTRY}=main"));
        } else if a == "-o" && i + 1 < args.len() {
            v.push("-o".to_string());
            v.push(out.display().to_string());
            i += 1;
        } else {
            v.push(a.clone());
        }
        i += 1;
    }
    Some(v)
}

/// The linker argument that exports the symbol `from` also as `to` in the shared library being
/// linked (ELF: `--defsym`; Mach-O: `-alias`, its names with the leading underscore).
fn alias_arg(from: &str, to: &str) -> String {
    if cfg!(target_vendor = "apple") {
        format!("-Wl,-alias,_{from},_{to}")
    } else {
        format!("-Wl,--defsym,{to}={from}")
    }
}

/// `args` with every `@file` argument replaced by the arguments the file holds, as the C compiler
/// driver reads them (rustc writes one when a command line is too long for the system): separated
/// by whitespace, a backslash escaping the next character, quotes grouping.
fn expand_response_files(args: &[OsString]) -> Result<Vec<String>, String> {
    let mut v = Vec::new();
    for a in args {
        let a = a
            .to_str()
            .ok_or_else(|| format!("a link argument is not UTF-8: {}", a.to_string_lossy()))?;
        match a.strip_prefix('@') {
            Some(file) => {
                let text = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
                v.extend(split_response(&text));
            }
            None => v.push(a.to_string()),
        }
    }
    Ok(v)
}

/// The arguments of a response file's text (see [`expand_response_files`]).
fn split_response(text: &str) -> Vec<String> {
    let mut v = Vec::new();
    let mut cur = String::new();
    let mut started = false;
    let mut quote: Option<char> = None;
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match (c, quote) {
            ('\\', _) => {
                if let Some(n) = chars.next() {
                    cur.push(n);
                }
                started = true;
            }
            (q, Some(open)) if q == open => quote = None,
            (q @ ('"' | '\''), None) => {
                quote = Some(q);
                started = true;
            }
            (w, None) if w.is_whitespace() => {
                if started {
                    v.push(std::mem::take(&mut cur));
                    started = false;
                }
            }
            (c, _) => {
                cur.push(c);
                started = true;
            }
        }
    }
    if started {
        v.push(cur);
    }
    v
}

/// The variable naming the stock toolchain whose bundled programs slean's library serves.
pub const BUNDLED_ENV: &str = "SLEAN_INTERNAL_SHARED_BUNDLED";
/// The name the bundled programs' shim gives its module initializer in slean's library, which
/// slean's `lean_initialize` runs once Lean is initialized.
pub const BUNDLED_INIT: &str = "slean_bundled_shim_initialize";
/// The stock tools slean's own replace (its multi-call binary): not bundled programs.
const REPLACED_TOOLS: &[&str] = &[
    "lean",
    "lake",
    "leanc",
    "leanchecker",
    "leanexport",
    "leanir",
];

/// The stock toolchain `base`'s bundled programs: its executables in `bin` but the tools slean
/// replaces, and the shared libraries one directory down in `lib` but Lean's own (`lib/lean`)
/// and the C runtime's, that call Lean's functions (they import `l_…` or `initialize_…`
/// symbols); with those imports.
pub fn bundled_imports(base: &Path) -> Result<(Vec<PathBuf>, Vec<String>), String> {
    let mut files = Vec::new();
    if let Ok(rd) = std::fs::read_dir(base.join("bin")) {
        for e in rd.flatten() {
            let name = e.file_name().to_string_lossy().into_owned();
            if !REPLACED_TOOLS.contains(&name.as_str()) && e.path().is_file() {
                files.push(e.path());
            }
        }
    }
    if let Ok(rd) = std::fs::read_dir(base.join("lib")) {
        for d in rd.flatten() {
            let name = d.file_name();
            if name == "lean" || name == "glibc" || name == "clang" || !d.path().is_dir() {
                continue;
            }
            for e in std::fs::read_dir(d.path()).into_iter().flatten().flatten() {
                let ext = if cfg!(target_vendor = "apple") {
                    "dylib"
                } else {
                    "so"
                };
                if e.path().extension().is_some_and(|x| x == ext) {
                    files.push(e.path());
                }
            }
        }
    }
    files.sort();
    let mut programs = Vec::new();
    let mut imports = std::collections::BTreeSet::new();
    for f in files {
        // Not an ELF file (a script, a text file): no imports.
        let Ok(undefined) = slean_ir::jit::shim::undefined_symbols(&f) else {
            continue;
        };
        let lean: Vec<String> = undefined
            .into_iter()
            .filter(|s| s.starts_with("l_") || s.starts_with("initialize_"))
            .collect();
        if !lean.is_empty() {
            programs.push(f);
            imports.extend(lean);
        }
    }
    Ok((programs, imports.into_iter().collect()))
}

/// The relink of slean's library (`args`, its link, which wrote `lib`) with the shim of the
/// functions the stock toolchain `base`'s bundled programs call and it lacks, compiled from the
/// stock IR into objects beside `lib` by the binary `exe` just linked (`--slean-shim-objects`: the
/// compiler needs slean's runtime), their initializer exported as [`BUNDLED_INIT`]; `None` when
/// they lack nothing.
fn bundled_shim_args(
    args: &[String],
    lib: &Path,
    base: &Path,
    exe: &Path,
) -> Result<Option<Vec<String>>, String> {
    let (programs, _) = bundled_imports(base)?;
    if programs.is_empty() {
        return Ok(None);
    }
    let dir = lib.with_extension("bundled.d");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let o = Command::new(exe)
        .arg("--slean-shim-objects")
        .arg(&dir)
        .arg("SleanBundledShim")
        .arg(lib)
        .arg(base.join("lib").join("lean"))
        .args(&programs)
        .stderr(std::process::Stdio::inherit())
        .output()
        .map_err(|e| format!("{}: {e}", exe.display()))?;
    if !o.status.success() {
        return Err(format!(
            "{} --slean-shim-objects: {}",
            exe.display(),
            o.status
        ));
    }
    let text = String::from_utf8_lossy(&o.stdout);
    let mut lines = text.lines();
    let Some(init) = lines.next().and_then(|l| l.strip_prefix("init ")) else {
        return Ok(None);
    };
    let objs: Vec<&str> = lines.filter(|l| !l.is_empty()).collect();
    let mut v = args.to_vec();
    v.extend(objs.iter().map(|o| o.to_string()));
    v.push(alias_arg(init, BUNDLED_INIT));
    eprintln!(
        "{WRAPPER_NAME}: the Lean functions {} call and slean lacks: {} objects compiled into {}",
        programs
            .iter()
            .filter_map(|p| p.file_name().map(|n| n.to_string_lossy().into_owned()))
            .collect::<Vec<_>>()
            .join(", "),
        objs.len(),
        lib.display()
    );
    Ok(Some(v))
}

/// The toolchain's `lib/lean` given slean's library `lib` in place of stock Lean's: `libleanshared.so`
/// a copy of it (replacing the mirror's link to the stock file), and each of [`ALIASES`] a link to
/// it, so that a plugin built against stock Lean's libraries finds its needs (spec 035 FR10).
pub fn install(lib: &Path, lib_lean: &Path) -> Result<(), String> {
    let dst = lib_lean.join(SONAME);
    let tmp = lib_lean.join(format!("{SONAME}.tmp.{}", std::process::id()));
    std::fs::copy(lib, &tmp).map_err(|e| format!("{} -> {}: {e}", lib.display(), tmp.display()))?;
    let _ = std::fs::remove_file(&dst);
    std::fs::rename(&tmp, &dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    for alias in ALIASES {
        let p = lib_lean.join(alias);
        let _ = std::fs::remove_file(&p);
        crate::util::symlink_any(Path::new(SONAME), &p)
            .map_err(|e| format!("{}: {e}", p.display()))?;
    }
    Ok(())
}

/// slean's runtime as a static library, which the programs leanc and Lake link statically get in
/// place of stock Lean's C++ runtime (spec 035 FR10): `libslean_rt_static.a` in `lib/lean`.
pub const RT_STATIC: &str = "libslean_rt_static.a";

/// Stock Lean's libraries that slean's replace (spec 035 FR10), relative to a toolchain: its C++
/// runtime and library, the compiled Lean of Lean, Lake and the stock tools, the C++ SAT solver's
/// library, and GMP and libuv, which nothing slean ships uses (its binary has neither's symbols).
pub const STOCK_LIBS: &[&str] = &[
    "lib/lean/libLean.a",
    "lib/lean/libLake.a",
    "lib/lean/libLeanExport.a",
    "lib/lean/libleancpp.a",
    "lib/lean/libleanrt.a",
    "lib/lean/libLeanc.a",
    "lib/lean/libLeanChecker.a",
    "lib/lean/libLeanIR.a",
    "lib/lean/libleanmanifest.a",
    "lib/lean/libinitialize_minimal.a",
    "lib/lean/libinitialize_minimal_shim.a",
    "lib/lean/libmimalloc_paranoid.a",
    "lib/lean/libcadical.a",
    "lib/libgmp.a",
    "lib/libuv.a",
];

/// `root` (a toolchain, or a release's stage) given slean's libraries in place of stock Lean's
/// (spec 035 FR10): slean's `libleanshared` (`shared`) under the stock names, and, with `rt`
/// (the default Lean version), slean's static runtime in `lib/lean` and none of [`STOCK_LIBS`].
/// Other Lean versions keep the stock static libraries, which their link flags name (their Lake,
/// Lean's compiled code, does not plan the link of a program importing Lean).
pub fn replace_stock_libs(root: &Path, shared: &Path, rt: Option<&Path>) -> Result<(), String> {
    let lib_lean = root.join("lib").join("lean");
    install(shared, &lib_lean)?;
    let Some(rt) = rt else {
        return Ok(());
    };
    let dst = lib_lean.join(RT_STATIC);
    let _ = std::fs::remove_file(&dst);
    std::fs::copy(rt, &dst).map_err(|e| format!("{} -> {}: {e}", rt.display(), dst.display()))?;
    for rel in STOCK_LIBS {
        let p = root.join(rel);
        if std::fs::symlink_metadata(&p).is_ok() {
            std::fs::remove_file(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        }
    }
    Ok(())
}

/// Whether the shared library `path` is slean's (it exports the binary's entry point, [`ENTRY`]),
/// not stock Lean's.
pub fn is_sleans(path: &Path) -> Result<bool, String> {
    use object::read::{Object, ObjectSymbol};
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let cache = object::read::ReadCache::new(file);
    let f = object::File::parse(&cache).map_err(|e| format!("{}: {e}", path.display()))?;
    // A Windows DLL's exports are its export table's (spec 035 FR10 on Windows: each of slean's DLLs
    // exports the entry point, the export DLLs as a forwarder).
    if f.format() == object::BinaryFormat::Pe {
        let mut exports = f
            .exports()
            .map_err(|e| format!("{}: {e}", path.display()))?;
        return Ok(exports
            .any(|e| e.is_ok_and(|e| e.name() == object::NameOrOrdinal::Name(ENTRY.as_bytes()))));
    }
    // A Mach-O library's exports are in its symbol table, named with a leading underscore.
    if f.format() == object::BinaryFormat::MachO {
        let entry = format!("_{ENTRY}");
        return Ok(f
            .symbols()
            .any(|s| s.is_definition() && s.name().is_ok_and(|n| n == entry)));
    }
    Ok(f.dynamic_symbols()
        .any(|s| s.is_definition() && s.name().is_ok_and(|n| n == ENTRY)))
}

/// Problems with `root`'s libraries (a release's unpacked toolchain) under spec 035 FR10: a
/// `libleanshared` that is not slean's, a stock name that is not a link to it, and for the default
/// Lean version (`default_version`) a stock static library left or slean's static runtime missing.
pub fn check_libs(root: &Path, default_version: bool) -> Result<Vec<String>, String> {
    let mut bad: Vec<String> = if default_version {
        STOCK_LIBS
            .iter()
            .filter(|rel| std::fs::symlink_metadata(root.join(rel)).is_ok())
            .map(|rel| format!("stock {rel}"))
            .collect()
    } else {
        Vec::new()
    };
    let lib = root.join("lib").join("lean");
    if !is_sleans(&lib.join(SONAME))? {
        bad.push(format!("lib/lean/{SONAME} is not slean's"));
    }
    if default_version && !lib.join(RT_STATIC).is_file() {
        bad.push(format!("no lib/lean/{RT_STATIC}"));
    }
    for alias in ALIASES {
        if std::fs::read_link(lib.join(alias)).ok().as_deref() != Some(Path::new(SONAME)) {
            bad.push(format!("lib/lean/{alias} is not a link to {SONAME}"));
        }
    }
    Ok(bad)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn strs(v: &[&str]) -> Vec<String> {
        v.iter().map(|s| s.to_string()).collect()
    }

    /// spec 035 FR10: the binary's link becomes the library's: on Linux `-pie` turned into
    /// `-shared` with the SONAME, symbolic function binding and the exported entry point; on macOS
    /// (FR7) `-dynamiclib` with the install name and the entry point as an alias of `main`; `-o`
    /// names the library; every other argument (objects, libraries, the binary's own link
    /// arguments) kept in order.
    #[test]
    fn the_binarys_link_becomes_the_shared_librarys() {
        let exe = strs(&[
            "-m64",
            "a.o",
            "-o",
            "target/gate/deps/slean-1",
            "-pie",
            "-Wl,-O1",
            "libStd.a",
        ]);
        let got = shared_args(&exe, Path::new("/t/libleanshared")).unwrap();
        let want = if cfg!(target_vendor = "apple") {
            strs(&[
                "-dynamiclib",
                "-Wl,-install_name,@rpath/libleanshared.dylib",
                "-Wl,-alias,_main,_slean_lib_main",
                "-m64",
                "a.o",
                "-o",
                "/t/libleanshared",
                "-pie",
                "-Wl,-O1",
                "libStd.a",
            ])
        } else {
            strs(&[
                "-m64",
                "a.o",
                "-o",
                "/t/libleanshared",
                "-shared",
                "-Wl,-soname,libleanshared.so",
                "-Wl,-Bsymbolic-functions",
                "-Wl,--defsym,slean_lib_main=main",
                "-Wl,-O1",
                "libStd.a",
            ])
        };
        assert_eq!(got, want);
        // A library's link is left alone; on Linux, so is a link that makes no
        // position-independent executable.
        assert_eq!(
            shared_args(&strs(&["a.o", "-shared", "-o", "x"]), Path::new("y")),
            None
        );
        if !cfg!(target_vendor = "apple") {
            assert_eq!(
                shared_args(&strs(&["a.o", "-o", "x"]), Path::new("y")),
                None
            );
        }
    }

    /// spec 035 FR10: a response file's arguments as the C compiler driver reads them.
    #[test]
    fn response_files_split_as_the_driver_reads_them() {
        assert_eq!(
            split_response("\"-o\"\n\"/a b/c\"\n-Wl,x\\ y 'q r'\n"),
            strs(&["-o", "/a b/c", "-Wl,x y", "q r"])
        );
        assert_eq!(split_response("\"\"\n"), strs(&[""]));
    }

    /// spec 035 FR10: the toolchain's `lib/lean` holds slean's library under the stock names, the
    /// aliases links to it.
    #[test]
    fn install_puts_slean_s_library_under_the_stock_names() {
        let d = std::env::temp_dir().join(format!("slean-shared-install-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib_lean = d.join("lib/lean");
        std::fs::create_dir_all(&lib_lean).unwrap();
        std::fs::write(lib_lean.join(SONAME), b"stock").unwrap();
        std::fs::write(lib_lean.join("libLake_shared.so"), b"stock lake").unwrap();
        let ours = d.join("built.so");
        std::fs::write(&ours, b"slean").unwrap();
        install(&ours, &lib_lean).unwrap();
        assert_eq!(std::fs::read(lib_lean.join(SONAME)).unwrap(), b"slean");
        for a in ALIASES {
            assert_eq!(
                std::fs::read_link(lib_lean.join(a)).unwrap(),
                Path::new(SONAME)
            );
            assert_eq!(std::fs::read(lib_lean.join(a)).unwrap(), b"slean");
        }
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR10: the default Lean version's toolchain loses the stock static libraries for
    /// slean's static runtime; another version's keeps them (its link flags name them) and only
    /// gets slean's shared library.
    #[test]
    fn stock_static_libraries_go_for_the_default_version_only() {
        let d = std::env::temp_dir().join(format!("slean-shared-replace-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let ours = d.join("built.so");
        let rt = d.join("rt.a");
        std::fs::create_dir_all(&d).unwrap();
        std::fs::write(&ours, b"slean").unwrap();
        std::fs::write(&rt, b"rt").unwrap();
        for default_version in [true, false] {
            let root = d.join(format!("tc-{default_version}"));
            let lib_lean = root.join("lib/lean");
            std::fs::create_dir_all(&lib_lean).unwrap();
            for rel in STOCK_LIBS {
                std::fs::write(root.join(rel), b"stock").unwrap();
            }
            replace_stock_libs(&root, &ours, default_version.then_some(rt.as_path())).unwrap();
            assert_eq!(std::fs::read(lib_lean.join(SONAME)).unwrap(), b"slean");
            assert_eq!(lib_lean.join(RT_STATIC).is_file(), default_version);
            for rel in STOCK_LIBS {
                assert_eq!(root.join(rel).exists(), !default_version, "{rel}");
            }
        }
        std::fs::remove_dir_all(&d).unwrap();
    }
}
