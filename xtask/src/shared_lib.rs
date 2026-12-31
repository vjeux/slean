//! spec 035 FR10: slean's own `libleanshared`, the shared library that plugins and the executables
//! importing Lean or Lake link against. It is the multi-call binary's own link done a second time as
//! a shared library, from the same objects (one compile, one LTO, the same code), by a wrapper that
//! rustc runs as the linker of the binary alone (`-C linker`, through `cargo rustc`). Where the binary's
//! objects cannot be linked so, a release's on Linux, it is a link of its own, of the package `slean-shared`,
//! compiled as the binary is but position-independent; the wrapper is that one's linker then.
//!
//! That library has of Lean's `Init` and `Std` what is in Rust. The toolchain's has them whole: [`crate::whole_library`] links it once more,
//! by the arguments that the wrapper keeps.
//!
//! `bin/lean` stays the static multi-call binary: run from the shared library behind a launcher, the
//! lean-bench core programs took 1.1-4.4% more instructions (general-dynamic TLS and GOT accesses
//! in a shared object; perf-elab-kernel, Dec 14), so the library is a second artifact, not the tool.

use crate::platform::made_for;
use std::collections::BTreeSet;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The name the wrapper is started under (a symbolic link to the xtask binary): rustc's
/// `-C linker` for the multi-call binary's link.
pub const WRAPPER_NAME: &str = "slean-cc";
/// The variable naming the shared library the wrapper writes.
pub const OUT_ENV: &str = "SLEAN_INTERNAL_SHARED_OUT";
/// The variable naming where the package `slean-shared`'s own link is kept (default: beside the library it writes, which cargo has in a
/// directory of its own).
pub const KEEP_ENV: &str = "SLEAN_INTERNAL_SHARED_KEEP";
/// The variable naming the C compiler driver the wrapper links with (default `cc`, rustc's).
pub const CC_ENV: &str = "SLEAN_INTERNAL_SHARED_CC";
/// The variable naming the Windows binary's symbol table names, in order (`build_win_symtab`'s
/// `win_symtab.txt`; default: beside [`OUT_ENV`]'s library).
pub const WIN_SYMTAB_ENV: &str = "SLEAN_INTERNAL_WIN_SYMTAB";
/// The library's file name and SONAME: the name plugins built against Lean's need (on Windows the
/// main DLL of the set, [`WINDOWS_DLLS`]).
pub fn soname() -> &'static str {
    if made_for().is_mac() {
        "libleanshared.dylib"
    } else if made_for().is_windows() {
        crate::win_dll::BENEATH
    } else {
        "libleanshared.so"
    }
}
/// spec 035 FR10 on Windows: slean's DLLs, in a toolchain's `bin` (where Windows finds a program's DLLs, on its `PATH`: Lake's `leanSharedLibDir`, and where its `leanSharedDynlibs` looks for them): the one with
/// all of the code, and the six by the names of official Lean's ([`crate::win_dll`]).
pub const WINDOWS_DLLS: [&str; 7] = [
    crate::win_dll::BENEATH,
    crate::win_dll::DOORS[0],
    crate::win_dll::DOORS[1],
    crate::win_dll::DOORS[2],
    crate::win_dll::DOORS[3],
    crate::win_dll::DOORS[4],
    crate::win_dll::DOORS[5],
];
/// spec 035 FR10 on Windows: the import libraries, in a toolchain's `lib/lean`, all of which a program importing Lean links. (Nobody links with the DLL beneath the six by itself.)
pub fn windows_import_libs() -> [String; 6] {
    crate::win_dll::DOORS.map(crate::win_dll::import_library)
}
/// The binary's entry point (its Rust `main`, which starts Rust's runtime) under the name a
/// launcher calls.
pub const ENTRY: &str = "slean_lib_main";
/// The names stock Lean's other shared libraries go by, which plugins built against them need:
/// links to slean's one library in the toolchain's `lib/lean` (the dynamic loader opens one file
/// for all of them: it compares files, not names; on macOS, dyld finds each import in the one
/// image whichever of these names the program recorded it under).
pub fn aliases() -> [String; 5] {
    let names = [
        "Lake_shared",
        "Init_shared",
        "leanshared_1",
        "leanshared_2",
        "leanshared_3",
    ];
    names.map(stock_lib_link)
}

/// The wrapper's file name: [`WRAPPER_NAME`], with `.exe` on Windows (a program's name there).
pub fn wrapper_file() -> String {
    format!("{WRAPPER_NAME}{}", std::env::consts::EXE_SUFFIX)
}

/// True when this process was started as the linker wrapper.
pub fn invoked_as_wrapper() -> bool {
    std::env::args_os()
        .next()
        .map(PathBuf::from)
        .and_then(|p| p.file_stem().map(|n| n == WRAPPER_NAME))
        .unwrap_or(false)
}

/// The wrapper: the link as rustc asked for it, then, with [`OUT_ENV`] set and that link an
/// executable's (`-pie`), the same inputs linked again as the shared library; or the library's own link
/// ([`own_link`]). Exits with the first failing link's status.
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
    let expanded = match expand_response_files(&args) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("{WRAPPER_NAME}: {e}");
            std::process::exit(1);
        }
    };
    // spec 035 FR10: the library's own link, of the package `slean-shared`.
    match own_link(&expanded) {
        Ok(None) => {}
        Ok(Some((own, out))) => {
            let line: Vec<OsString> = own.iter().map(OsString::from).collect();
            let code = run(&line);
            let keep = std::env::var_os(KEEP_ENV).map_or_else(|| out.clone(), PathBuf::from);
            if code == 0
                && let Err(e) = refuse_tls(&out).and_then(|()| {
                    crate::whole_library::keep(&cc.to_string_lossy(), &own, &keep, &out, None)
                })
            {
                let _ = std::fs::remove_file(&out);
                eprintln!("{WRAPPER_NAME}: {e}");
                std::process::exit(1);
            }
            std::process::exit(code);
        }
        Err(e) => {
            eprintln!("{WRAPPER_NAME}: {e}");
            std::process::exit(1);
        }
    }
    let code = run(&args);
    if code != 0 {
        std::process::exit(code);
    }
    let Some(out) = std::env::var_os(OUT_ENV) else {
        std::process::exit(0);
    };
    let out = PathBuf::from(out);
    let linked = output(&expanded).unwrap_or_default();
    // spec 035 FR10 on Windows: the main DLL and its thin DLLs, with their import libraries
    // (`crate::win_dll`), beside `out`, read from the binary this link just wrote.
    if crate::win_dll::links_windows_exe(&expanded) {
        let table = std::env::var_os(WIN_SYMTAB_ENV)
            .map(PathBuf::from)
            .unwrap_or_else(|| out.with_file_name("win_symtab.txt"));
        let cc = cc.to_string_lossy().into_owned();
        match crate::win_dll::link_first(&cc, &expanded, &linked, &table, &out) {
            Ok(()) => std::process::exit(0),
            Err(e) => {
                eprintln!("{WRAPPER_NAME}: {e}");
                std::process::exit(1);
            }
        }
    }
    let tmp = out.with_extension(format!("tmp.{}", std::process::id()));
    let Some(shared) = shared_args(&expanded, &tmp) else {
        std::process::exit(0);
    };
    let line: Vec<OsString> = shared.iter().map(OsString::from).collect();
    let code = run(&line);
    if code != 0 {
        let _ = std::fs::remove_file(&tmp);
        eprintln!("{WRAPPER_NAME}: linking {} failed", out.display());
        std::process::exit(code);
    }
    let kept = refuse_tls(&tmp).and_then(|()| {
        crate::whole_library::keep(&cc.to_string_lossy(), &shared, &out, &linked, None)
    });
    if let Err(e) = kept {
        let _ = std::fs::remove_file(&tmp);
        eprintln!("{WRAPPER_NAME}: {e}");
        std::process::exit(1);
    }
    if let Err(e) = std::fs::rename(&tmp, &out) {
        eprintln!("{WRAPPER_NAME}: {}: {e}", out.display());
        std::process::exit(1);
    }
    std::process::exit(0)
}

/// spec 035 FR12: an error if the shared library `lib` can't be loaded into any process: it reaches its thread-locals through
/// TLS descriptors, or needs static TLS, which `dlopen` refuses in a process whose static TLS surplus is smaller than its
/// thread-local block (every process that loads it after start-up: Python, a test harness, a plugin host).
pub fn refuse_tls(lib: &Path) -> Result<(), String> {
    if !made_for().is_linux() {
        return Ok(());
    }
    if uses_tls_descriptors(lib)? {
        return Err(format!(
            "{} reaches its thread-locals through TLS descriptors (R_X86_64_TLSDESC: code compiled with \
             -enable-tlsdesc), which clobber vector registers in a process that loads it late under glibc before 2.40 \
             (spec 035 FR12)",
            lib.display()
        ));
    }
    if needs_static_tls(lib)? {
        return Err(format!(
            "{} needs static TLS (DF_STATIC_TLS: an initial-exec access to a thread-local in its objects), which dlopen \
             refuses (spec 035 FR12): `readelf -r` names the thread-local of its R_X86_64_TPOFF64 relocation",
            lib.display()
        ));
    }
    Ok(())
}

/// What the link with the arguments `args` writes.
fn output(args: &[String]) -> Option<PathBuf> {
    let o = args.iter().position(|a| a == "-o")?;
    args.get(o + 1).map(PathBuf::from)
}

/// spec 035 FR10: the arguments of the library's own link and where it writes the library, if `args`, rustc's for a shared
/// library with a version script, are one: with its SONAME, every reference between its own symbols bound within it
/// ([`shared_args`]), and exported, beside the names of Rust's that rustc's version script lists, the initializers that the
/// linker script defines (spec 002 FR29). A program that calls one the library lacks would have its whole module compiled
/// beside it.
fn own_link(args: &[String]) -> Result<Option<(Vec<String>, PathBuf)>, String> {
    const SCRIPT: &str = "-Wl,--version-script=";
    let script = args.iter().position(|a| a.starts_with(SCRIPT));
    let (Some(script), Some(out)) = (script, output(args)) else {
        return Ok(None);
    };
    let rusts = Path::new(&args[script][SCRIPT.len()..]);
    let failed = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let text = std::fs::read_to_string(rusts).map_err(|e| failed(rusts, e))?;
    let ours = out.with_extension("exports");
    std::fs::write(
        &ours,
        exporting(&text, &crate::abi_gen::noop_initializers()?)?,
    )
    .map_err(|e| failed(&ours, e))?;
    let mut v = args.to_vec();
    v[script] = format!("{SCRIPT}{}", ours.display());
    v.push(format!("-Wl,-soname,{}", soname()));
    v.push("-Wl,-Bsymbolic".into());
    Ok(Some((v, out)))
}

/// rustc's version script `text`, exporting `more` as well.
pub fn exporting(text: &str, more: &[String]) -> Result<String, String> {
    let (before, after) = text
        .split_once("global:\n")
        .ok_or_else(|| format!("rustc's version script has no `global:` line: {text:.200}"))?;
    let more: String = more.iter().map(|n| format!("    {n};\n")).collect();
    Ok(format!("{before}global:\n{more}{after}"))
}

/// The executable's link arguments `args` turned into the shared library's, written to `out`.
/// On Linux, `-pie` becomes `-shared` with the SONAME, every reference between the library's own
/// symbols bound within it (`-Bsymbolic`, as they are in the executable, and as in stock Lean's
/// library), and the entry point exported as [`ENTRY`]. Bound functions alone left its references
/// to its own data (the Lean globals, 27,000 of them) for the dynamic loader to look up in every
/// process that loads it: two thirds of the instructions of a program that imports `Lean` and does
/// nothing (spec 035 FR10). On macOS (spec 035 FR7: rustc passes no `-pie` there, executables
/// being position-independent anyway), `-dynamiclib` with the install name `@rpath/<its name>` and
/// the entry point as an alias of `main` (the two-level namespace already binds the library's
/// own calls within it). `-o` names `out`. None for a link that makes no executable.
pub fn shared_args(args: &[String], out: &Path) -> Option<Vec<String>> {
    let (apple, soname) = (made_for().is_mac(), soname());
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
        v.push(format!("-Wl,-install_name,@rpath/{soname}"));
        v.push(format!("-Wl,-alias,_main,_{ENTRY}"));
        // (no notes for a debugger on where each object file lies: spec 035 FR4)
        v.push("-Wl,-S".to_string());
    }
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if a == "-pie" && !apple {
            v.push("-shared".to_string());
            v.push(format!("-Wl,-soname,{soname}"));
            v.push("-Wl,-Bsymbolic".to_string());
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

/// `args` with every `@file` argument replaced by the arguments the file holds, as the C compiler
/// driver reads them (rustc writes one when a command line is too long for the system).
fn expand_response_files(args: &[OsString]) -> Result<Vec<String>, String> {
    let mut v = Vec::new();
    for a in args {
        let a = a
            .to_str()
            .ok_or_else(|| format!("a link argument is not UTF-8: {}", a.to_string_lossy()))?;
        match a.strip_prefix('@') {
            Some(file) => {
                let text = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
                v.extend(slean_base::response::split(&text));
            }
            None => v.push(a.to_string()),
        }
    }
    Ok(v)
}

/// The toolchain's `lib/lean` given slean's library `lib` in place of stock Lean's: `libleanshared.so`
/// a copy of it (replacing the mirror's link to the stock file), and each of [`aliases`] a link to
/// it, so that a plugin built against stock Lean's libraries finds its needs (spec 035 FR10).
pub fn install(lib: &Path, lib_lean: &Path) -> Result<(), String> {
    let soname = soname();
    let dst = lib_lean.join(soname);
    let tmp = lib_lean.join(format!("{soname}.tmp.{}", std::process::id()));
    std::fs::copy(lib, &tmp).map_err(|e| format!("{} -> {}: {e}", lib.display(), tmp.display()))?;
    let _ = std::fs::remove_file(&dst);
    std::fs::rename(&tmp, &dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    for alias in aliases() {
        let p = lib_lean.join(alias);
        let _ = std::fs::remove_file(&p);
        crate::util::symlink_any(Path::new(soname), &p)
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
    MANIFEST,
    "lib/lean/libinitialize_minimal.a",
    "lib/lean/libinitialize_minimal_shim.a",
    "lib/lean/libmimalloc_paranoid.a",
    "lib/lean/libcadical.a",
    "lib/libgmp.a",
    "lib/libuv.a",
];

/// The library with the manifest that each program for Windows is linked with, relative to a toolchain.
pub const MANIFEST: &str = "lib/lean/libleanmanifest.a";

/// spec 035 FR27: the stock static libraries of compiled Lean, among [`STOCK_LIBS`], whose code
/// slean's library holds: for the default Lean version, `lib/lean` links each one's shared-library
/// name to slean's library, so that a program's own `-lLake` or `-lLean` (checkdecls'
/// `weakLinkArgs`, for Lake's API) links slean's library where stock Lean's links the archive.
pub const STOCK_LIB_LINKS: [&str; 2] = ["Lean", "Lake"];

/// The file name of [`STOCK_LIB_LINKS`]' `name` as a shared library: what `-l<name>` finds first.
pub fn stock_lib_link(name: &str) -> String {
    if made_for().is_mac() {
        format!("lib{name}.dylib")
    } else {
        format!("lib{name}.so")
    }
}

/// `root` (a toolchain, or a release's stage) given slean's libraries in place of stock Lean's
/// (spec 035 FR10): slean's `libleanshared` (`shared`) under the stock names, and, with `rt`
/// (the default Lean version), slean's static runtime in `lib/lean` and none of [`STOCK_LIBS`].
/// Other Lean versions keep the stock static libraries, which their link flags name (their Lake,
/// Lean's compiled code, does not plan the link of a program importing Lean).
pub fn replace_stock_libs(root: &Path, shared: &Path, rt: Option<&Path>) -> Result<(), String> {
    let lib_lean = root.join("lib").join("lean");
    if is_windows_set(shared) {
        // (a build's own has nothing in it until there's a core to compile the rest from: `win_dll::link_first`)
        if std::fs::metadata(shared).is_ok_and(|file| file.len() > 0) {
            install_windows(shared, root)?;
        }
    } else {
        install(shared, &lib_lean)?;
    }
    let Some(rt) = rt else {
        return Ok(());
    };
    let dst = lib_lean.join(RT_STATIC);
    let _ = std::fs::remove_file(&dst);
    std::fs::copy(rt, &dst).map_err(|e| format!("{} -> {}: {e}", rt.display(), dst.display()))?;
    for rel in STOCK_LIBS {
        let p = root.join(rel);
        // (slean's own, on Windows: `release_src::build_manifest_lib`)
        if is_windows_set(shared) && *rel == MANIFEST {
            continue;
        }
        if std::fs::symlink_metadata(&p).is_ok() {
            std::fs::remove_file(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        }
    }
    // spec 035 FR27: `-lLake` and `-lLean` find slean's library (Windows links its DLLs' import
    // libraries, `install_windows`).
    if !is_windows_set(shared) {
        for name in STOCK_LIB_LINKS {
            let p = lib_lean.join(stock_lib_link(name));
            let _ = std::fs::remove_file(&p);
            crate::util::symlink_any(Path::new(soname()), &p)
                .map_err(|e| format!("{}: {e}", p.display()))?;
        }
    }
    Ok(())
}

/// spec 035 FR12: whether the ELF shared library `path` needs static thread-local storage
/// (`DF_STATIC_TLS` in its `DT_FLAGS`: an initial-exec access to one of its thread-locals). The C
/// library then places the library's whole thread-local block in the static TLS of every thread,
/// and `dlopen` refuses it ("cannot allocate memory in static TLS block") once the block is larger
/// than what is left of that surplus (glibc's default: about 1.6 KB): libleanshared's is 9 KB.
pub fn needs_static_tls(path: &Path) -> Result<bool, String> {
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let cache = object::read::ReadCache::new(file);
    static_tls_in(&cache).map_err(|e| format!("{}: {e}", path.display()))
}

/// [`needs_static_tls`] of an ELF64 image: its `PT_DYNAMIC` segment's `DT_FLAGS`.
fn static_tls_in<'a, R: object::ReadRef<'a>>(data: R) -> object::read::Result<bool> {
    use object::read::elf::{Dyn as _, FileHeader as _, ProgramHeader as _};
    /// `DT_NULL`, `DT_FLAGS` and its `DF_STATIC_TLS` bit (the ELF gABI).
    const DT_NULL: i32 = 0;
    const DT_FLAGS: i32 = 30;
    const DF_STATIC_TLS: u64 = 0x10;
    let header = object::elf::FileHeader64::<object::Endianness>::parse(data)?;
    let endian = header.endian()?;
    for ph in header.program_headers(endian, data)? {
        let Some(dynamic) = ph.dynamic(endian, data)? else {
            continue;
        };
        for d in dynamic {
            let val: u64 = d.d_val(endian).into();
            match d.tag32(endian) {
                Some(DT_NULL) => break,
                Some(DT_FLAGS) if val & DF_STATIC_TLS != 0 => return Ok(true),
                _ => {}
            }
        }
    }
    Ok(false)
}

/// spec 035 FR12: whether the x86-64 ELF shared library `path` reaches a thread-local through a TLS
/// descriptor (an `R_X86_64_TLSDESC` relocation: code compiled with `-enable-tlsdesc`). Loaded
/// after start-up, its descriptors resolve to glibc's `_dl_tlsdesc_dynamic`, which before glibc
/// 2.40 (BZ #31372) does not preserve the vector registers the compiler keeps live across the
/// access: a thread's first access can change its caller's values.
pub fn uses_tls_descriptors(path: &Path) -> Result<bool, String> {
    use object::read::Object;
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let cache = object::read::ReadCache::new(file);
    let f = object::File::parse(&cache).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(f.architecture() == object::Architecture::X86_64
        && f.dynamic_relocations().is_some_and(|mut relocs| {
            relocs.any(|(_, r)| {
                matches!(r.flags(), object::RelocationFlags::Elf { r_type } if r_type == object::elf::R_X86_64_TLSDESC)
            })
        }))
}

/// spec 035 FR10: the names of Lean's and slean's that the binary `bin` exports, its functions, constants and initializers,
/// and the library `lib` does not: a program could not call it, or would have code of its own for it beside the library's.
pub fn lacks(lib: &Path, bin: &Path) -> Result<Vec<String>, String> {
    let library = exported(lib)?;
    Ok(exported(bin)?.difference(&library).cloned().collect())
}

/// The names of Lean's and slean's that the shared library or program at `path` exports.
pub fn exported(path: &Path) -> Result<BTreeSet<String>, String> {
    // (the rest are Rust's, C++'s and the C libraries' in the binary: nobody's to call)
    const OURS: [&str; 8] = [
        "l_",
        "lean_",
        "slean_",
        "initialize_",
        "runtime_initialize_",
        "meta_initialize_",
        "lake_",
        "llvm_",
    ];
    begin_with(path, &OURS)
}

/// The same, and what C code calls besides that was compiled with stock Lean's headers: mimalloc's functions, by which it makes and frees a small object, and
/// a few of Lean's in C++.
pub fn called_by_c(path: &Path) -> Result<BTreeSet<String>, String> {
    let mut names = exported(path)?;
    names.extend(begin_with(path, &["mi_", "_ZN4lean"])?);
    Ok(names)
}

fn begin_with(path: &Path, of: &[&str]) -> Result<BTreeSet<String>, String> {
    // (nor what cxx has between Rust and C++, though a crate of slean's own may have such a bridge)
    let is_ours = |n: &String| of.iter().any(|of| n.starts_with(of)) && !n.contains("$cxxbridge");
    Ok(all_exported(path)?.into_iter().filter(is_ours).collect())
}

/// The names that the shared library or program at `path` exports.
pub fn all_exported(path: &Path) -> Result<Vec<String>, String> {
    use object::read::{Object, ObjectSymbol};
    let failed = |e: String| format!("{}: {e}", path.display());
    let file = std::fs::File::open(path).map_err(|e| failed(e.to_string()))?;
    let cache = object::read::ReadCache::new(file);
    let f = object::File::parse(&cache).map_err(|e| failed(e.to_string()))?;
    Ok(match f.format() {
        // (a DLL's are in its export table, and a Mac's in its symbol table, with an underscore before each)
        object::BinaryFormat::Pe => {
            let exports = f.exports().map_err(|e| failed(e.to_string()))?;
            let mut names = Vec::new();
            for e in exports {
                if let object::NameOrOrdinal::Name(n) = e.map_err(|e| failed(e.to_string()))?.name()
                {
                    names.push(String::from_utf8_lossy(n).into_owned());
                }
            }
            names
        }
        object::BinaryFormat::MachO => (f.symbols())
            .filter(|s| s.is_definition() && s.is_global())
            .filter_map(|s| Some(s.name().ok()?.strip_prefix('_')?.to_string()))
            .collect(),
        _ => (f.dynamic_symbols())
            .filter(|s| s.is_definition())
            .filter_map(|s| s.name().ok().map(str::to_string))
            .collect(),
    })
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

/// Whether `shared` is the main DLL of a Windows set ([`WINDOWS_DLLS`]) rather than a shared
/// library of its own.
fn is_windows_set(shared: &Path) -> bool {
    shared
        .extension()
        .is_some_and(|e| e.eq_ignore_ascii_case("dll"))
}

/// spec 035 FR10 on Windows: the directories of the DLLs and of the import libraries of the set
/// whose main DLL is `main`: the wrapper's output directory holds both, a toolchain its DLLs in
/// `bin` and its import libraries in `lib/lean`.
fn windows_set_dirs(main: &Path) -> (PathBuf, PathBuf) {
    let dir = main
        .parent()
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."));
    if dir.join(&windows_import_libs()[0]).is_file() {
        (dir.clone(), dir)
    } else {
        let lib_lean = dir.join("..").join("lib").join("lean");
        (dir, lib_lean)
    }
}

/// spec 035 FR10 on Windows: `root` (a toolchain, or a release's stage) given slean's DLLs in its
/// `bin` and their import libraries in its `lib/lean`, in place of stock Lean's of the same names,
/// from the set whose main DLL is `main`.
pub fn install_windows(main: &Path, root: &Path) -> Result<(), String> {
    let (dll_dir, lib_dir) = windows_set_dirs(main);
    let copy = |from: PathBuf, to_dir: PathBuf, name: &str| -> Result<(), String> {
        std::fs::create_dir_all(&to_dir).map_err(|e| format!("{}: {e}", to_dir.display()))?;
        let dst = to_dir.join(name);
        // a set installed into the toolchain that holds it already
        if let (Ok(a), Ok(b)) = (from.canonicalize(), dst.canonicalize())
            && a == b
        {
            return Ok(());
        }
        let tmp = to_dir.join(format!("{name}.tmp.{}", std::process::id()));
        std::fs::copy(&from, &tmp)
            .map_err(|e| format!("{} -> {}: {e}", from.display(), tmp.display()))?;
        let _ = std::fs::remove_file(&dst);
        std::fs::rename(&tmp, &dst).map_err(|e| format!("{}: {e}", dst.display()))
    };
    for dll in WINDOWS_DLLS {
        copy(dll_dir.join(dll), root.join("bin"), dll)?;
    }
    for lib in windows_import_libs() {
        copy(lib_dir.join(&lib), root.join("lib").join("lean"), &lib)?;
    }
    // (the one that `lean.exe` has beneath the six)
    let small = crate::win_dll::SMALL;
    copy(
        lib_dir.join(small).join(crate::win_dll::BENEATH),
        root.join("lib").join("lean").join(small),
        crate::win_dll::BENEATH,
    )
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
    if default_version && !lib.join(RT_STATIC).is_file() {
        bad.push(format!("no lib/lean/{RT_STATIC}"));
    }
    bad.extend(crate::c_math::problems(root)?);
    // A Windows toolchain: the six DLLs in `bin`, each slean's, and their import libraries.
    if root.join("bin").join(crate::win_dll::DOORS[0]).exists() {
        for dll in WINDOWS_DLLS {
            let p = root.join("bin").join(dll);
            if !p.is_file() || !is_sleans(&p)? {
                bad.push(format!("bin/{dll} is not slean's"));
            }
        }
        for implib in windows_import_libs() {
            if !lib.join(&implib).is_file() {
                bad.push(format!("no lib/lean/{implib}"));
            }
        }
        let small = Path::new(crate::win_dll::SMALL).join(crate::win_dll::BENEATH);
        if !lib.join(&small).is_file() {
            bad.push(format!("no lib/lean/{}", small.display()));
        }
        return Ok(bad);
    }
    let soname = soname();
    if !is_sleans(&lib.join(soname))? {
        bad.push(format!("lib/lean/{soname} is not slean's"));
    } else if made_for().is_linux() {
        if needs_static_tls(&lib.join(soname))? {
            bad.push(format!(
                "lib/lean/{soname} needs static TLS: dlopen refuses it (spec 035 FR12)"
            ));
        }
        if uses_tls_descriptors(&lib.join(soname))? {
            bad.push(format!(
                "lib/lean/{soname} uses TLS descriptors, unsafe when loaded late under glibc \
                 before 2.40 (spec 035 FR12)"
            ));
        }
    }
    for alias in aliases() {
        if std::fs::read_link(lib.join(&alias)).ok().as_deref() != Some(Path::new(soname)) {
            bad.push(format!("lib/lean/{alias} is not a link to {soname}"));
        }
    }
    if default_version {
        for name in STOCK_LIB_LINKS {
            let link = stock_lib_link(name);
            if std::fs::read_link(lib.join(&link)).ok().as_deref() != Some(Path::new(soname)) {
                bad.push(format!(
                    "lib/lean/{link} is not a link to {soname} (spec 035 FR27)"
                ));
            }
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

    /// A minimal little-endian ELF64 shared object: its header, one `PT_DYNAMIC` program header
    /// and that segment's `DT_FLAGS` entry (`flags`) and `DT_NULL`.
    fn elf_with_dt_flags(flags: u64) -> Vec<u8> {
        let mut b = vec![0u8; 64];
        b[..4].copy_from_slice(b"\x7fELF");
        b[4] = 2; // ELFCLASS64
        b[5] = 1; // ELFDATA2LSB
        b[6] = 1; // EV_CURRENT
        b[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
        b[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
        b[20..24].copy_from_slice(&1u32.to_le_bytes());
        b[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        b[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
        b[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        b[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum
        b[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
        let dynamic = 64 + 56;
        let mut ph = vec![0u8; 56];
        ph[..4].copy_from_slice(&2u32.to_le_bytes()); // PT_DYNAMIC
        for (at, v) in [
            (8, dynamic),
            (16, dynamic),
            (24, dynamic),
            (32, 32),
            (40, 32),
            (48, 8),
        ] {
            ph[at..at + 8].copy_from_slice(&(v as u64).to_le_bytes());
        }
        b.extend(ph);
        for v in [30u64, flags, 0, 0] {
            b.extend(v.to_le_bytes());
        }
        b
    }

    /// spec 035 FR12: a shared library needs static TLS exactly when its `DT_FLAGS` has
    /// `DF_STATIC_TLS` (libleanshared's had it, with `BIND_NOW`, from the allocator shim's
    /// initial-exec access), which the wrapper refuses and a release's check reports.
    #[test]
    fn static_tls_is_read_from_the_dynamic_flags() {
        assert!(super::static_tls_in(&elf_with_dt_flags(0x18)[..]).unwrap());
        assert!(!super::static_tls_in(&elf_with_dt_flags(0x08)[..]).unwrap());
        assert!(super::static_tls_in(&b"not an ELF file at all, long enough"[..]).is_err());
    }

    /// spec 035 FR12: a library whose thread-locals go through TLS descriptors is told from one
    /// whose accesses call `__tls_get_addr` (the C compiler's `gnu2` and `gnu` TLS dialects of the
    /// same source).
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn tls_descriptors_are_read_from_the_dynamic_relocations() {
        let dir = std::env::temp_dir().join(format!("slean-tlsdesc-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let src = dir.join("t.c");
        std::fs::write(&src, "__thread int x; int *get(void) { return &x; }\n").unwrap();
        for (dialect, want) in [("gnu2", true), ("gnu", false)] {
            let lib = dir.join(format!("{dialect}.so"));
            let status = std::process::Command::new("cc")
                .args([
                    "-shared",
                    "-fPIC",
                    "-O1",
                    &format!("-mtls-dialect={dialect}"),
                ])
                .arg(&src)
                .arg("-o")
                .arg(&lib)
                .status()
                .unwrap();
            assert!(status.success(), "{dialect}: cc failed");
            assert_eq!(super::uses_tls_descriptors(&lib), Ok(want), "{dialect}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 035 FR10: the binary's link becomes the library's: on Linux `-pie` turned into
    /// `-shared` with the soname(), symbolic binding and the exported entry point; on macOS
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
                "-Wl,-S",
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
                "-Wl,-Bsymbolic",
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

    /// spec 035 FR10: the library's own link has the library's name, binds its references within it, and exports the
    /// initializers that only the linker script defines, beside what rustc's version script lists; a link without one is not
    /// the library's. (Linux' link: version scripts and SONAMEs are ELF's.)
    #[cfg(target_os = "linux")]
    #[test]
    fn the_librarys_own_link_exports_what_no_rust_code_defines() {
        let dir = std::env::temp_dir().join(format!("slean-own-link-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (script, out) = (dir.join("list"), dir.join("libslean_shared.so"));
        std::fs::write(&script, "{\n  global:\n    lean_x;\n\n  local:\n    *;\n};").unwrap();
        let rusts = format!("-Wl,--version-script={}", script.display());
        let link = strs(&["-m64", &rusts, "-o", out.to_str().unwrap(), "-shared"]);
        let (args, to) = own_link(&link).unwrap().expect("the library's link");
        assert_eq!(to, out);
        let ours = args[1].strip_prefix("-Wl,--version-script=").unwrap();
        let text = std::fs::read_to_string(ours).unwrap();
        let noop = &crate::abi_gen::noop_initializers().unwrap()[0];
        let global = text.split("local:").next().unwrap();
        for name in ["lean_x", noop] {
            assert!(global.contains(&format!("    {name};\n")), "{text}");
        }
        assert!(text.ends_with("local:\n    *;\n};"), "{text}");
        assert_eq!(args[2..5], link[2..]);
        assert_eq!(
            args[5..],
            strs(&["-Wl,-soname,libleanshared.so", "-Wl,-Bsymbolic"])
        );
        assert_eq!(own_link(&strs(&["a.o", "-o", "x", "-pie"])), Ok(None));
        std::fs::write(&script, "V1 { };").unwrap();
        assert!(own_link(&link).is_err());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 035 FR10 on Windows: a set's DLLs go to the toolchain's `bin`, its import libraries to
    /// its `lib/lean`, from the wrapper's output directory (both side by side) or from another
    /// toolchain (a release's stage), over stock Lean's files of the same names.
    #[test]
    fn windows_sets_install_dlls_in_bin_and_import_libraries_in_lib() {
        let d = std::env::temp_dir().join(format!("slean-win-install-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let out = d.join("out");
        let small = Path::new(crate::win_dll::SMALL).join(crate::win_dll::BENEATH);
        std::fs::create_dir_all(out.join(crate::win_dll::SMALL)).unwrap();
        std::fs::write(out.join(&small), "small").unwrap();
        let import_libs = windows_import_libs();
        for f in WINDOWS_DLLS
            .into_iter()
            .chain(import_libs.iter().map(|l| &**l))
        {
            std::fs::write(out.join(f), format!("slean {f}")).unwrap();
        }
        let tc = d.join("tc");
        std::fs::create_dir_all(tc.join("bin")).unwrap();
        std::fs::write(tc.join("bin").join(WINDOWS_DLLS[0]), b"stock").unwrap();
        install_windows(&out.join(WINDOWS_DLLS[0]), &tc).unwrap();
        for dll in WINDOWS_DLLS {
            assert_eq!(
                std::fs::read_to_string(tc.join("bin").join(dll)).unwrap(),
                format!("slean {dll}")
            );
        }
        for lib in &import_libs {
            assert!(tc.join("lib/lean").join(lib).is_file());
        }
        let small_one = |root: &Path| std::fs::read_to_string(root.join("lib/lean").join(&small));
        assert_eq!(small_one(&tc).unwrap(), "small");
        // from a toolchain's layout, and into the toolchain that holds the set already
        let stage = d.join("stage");
        install_windows(&tc.join("bin").join(WINDOWS_DLLS[0]), &stage).unwrap();
        assert!(stage.join("bin").join(WINDOWS_DLLS[6]).is_file());
        assert!(stage.join("lib/lean").join(&import_libs[5]).is_file());
        assert_eq!(small_one(&stage).unwrap(), "small");
        install_windows(&tc.join("bin").join(WINDOWS_DLLS[0]), &tc).unwrap();
        assert!(tc.join("bin").join(WINDOWS_DLLS[1]).is_file());
        assert!(is_windows_set(Path::new("x/libslean_shared.dll")));
        assert!(!is_windows_set(Path::new("x/libleanshared.so")));
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 035 FR10: every core library the branch's Lake looks for (`Lake.leanSharedDynlibs`,
    /// read from the vendored `Lake/Config/InstallPath.lean`: v4.37 adds `leanshared_3`) is one of
    /// slean's: on Windows a DLL of the set in `bin`, with its import library in `lib/lean`; on
    /// Linux and macOS slean's library or one of its aliases in `lib/lean`.
    #[test]
    fn the_windows_set_holds_every_library_lakes_install_path_names() {
        let src = crate::util::repo_root().join("stdlib/src/lake/Lake/Config/InstallPath.lean");
        let text = std::fs::read_to_string(&src).unwrap();
        // `leanSharedDynlibs.libs`: `let lean3 := f "leanshared_3" #[lean2, lean1, init]`
        let names: Vec<&str> = text
            .lines()
            .filter_map(|l| {
                let rest = l.trim().strip_prefix("let ")?.split_once(":= f \"")?.1;
                rest.split_once('"').map(|(name, _)| name)
            })
            .collect();
        assert!(
            names.contains(&"leanshared") && names.contains(&"Init_shared"),
            "{names:?}"
        );
        for name in &names {
            let dll = format!("lib{name}.dll");
            assert!(WINDOWS_DLLS.contains(&dll.as_str()), "bin/{dll}");
            let implib = crate::win_dll::import_library(&dll);
            assert!(windows_import_libs().contains(&implib), "lib/lean/{implib}");
            if !cfg!(windows) {
                let ext = if cfg!(target_vendor = "apple") {
                    "dylib"
                } else {
                    "so"
                };
                let unix = format!("lib{name}.{ext}");
                assert!(
                    unix == soname() || aliases().contains(&unix),
                    "lib/lean/{unix}"
                );
            }
        }
    }

    /// spec 035 FR10: the toolchain's `lib/lean` holds slean's library under the stock names, the
    /// aliases links to it.
    #[test]
    fn install_puts_slean_s_library_under_the_stock_names() {
        let d = std::env::temp_dir().join(format!("slean-shared-install-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib_lean = d.join("lib/lean");
        std::fs::create_dir_all(&lib_lean).unwrap();
        std::fs::write(lib_lean.join(soname()), b"stock").unwrap();
        std::fs::write(lib_lean.join("libLake_shared.so"), b"stock lake").unwrap();
        let ours = d.join("built.so");
        std::fs::write(&ours, b"slean").unwrap();
        install(&ours, &lib_lean).unwrap();
        assert_eq!(std::fs::read(lib_lean.join(soname())).unwrap(), b"slean");
        for a in aliases() {
            assert_eq!(
                std::fs::read_link(lib_lean.join(&a)).unwrap(),
                Path::new(soname())
            );
            assert_eq!(std::fs::read(lib_lean.join(&a)).unwrap(), b"slean");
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
            assert_eq!(std::fs::read(lib_lean.join(soname())).unwrap(), b"slean");
            assert_eq!(lib_lean.join(RT_STATIC).is_file(), default_version);
            for rel in STOCK_LIBS {
                assert_eq!(root.join(rel).exists(), !default_version, "{rel}");
            }
        }
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR27: the default Lean version's `lib/lean` links `libLake` and `libLean`'s
    /// shared-library names to slean's library, so that a program's `-lLake` links where the stock
    /// archive is gone (`cannot find -lLake` before); another version keeps the stock archives and
    /// gets no such link, which would take `-lLean` from them.
    #[test]
    fn lake_and_lean_link_slean_s_library_for_the_default_version() {
        let d = std::env::temp_dir().join(format!("slean-shared-links-{}", std::process::id()));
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
            for name in STOCK_LIB_LINKS {
                let link = lib_lean.join(stock_lib_link(name));
                if default_version {
                    assert_eq!(
                        std::fs::read_link(&link).unwrap(),
                        Path::new(soname()),
                        "{name}"
                    );
                    assert_eq!(std::fs::read(&link).unwrap(), b"slean", "{name}");
                } else {
                    assert!(std::fs::symlink_metadata(&link).is_err(), "{name}");
                }
            }
        }
        std::fs::remove_dir_all(&d).unwrap();
    }
}
