//! spec 035 FR10: how a program that Lean's compiler compiled links against slean's toolchain
//! (Lake's `compileExe`, leanc, `slean build`'s executables). Lean's static linker flags, slean's
//! on Linux, link it on Lean's `Init` and `Std` over slean's runtime (`libslean_rt_static.a`): a
//! self-contained executable. A program whose objects import Lean or Lake (they call a module
//! initializer `initialize_Lean…` or `initialize_Lake…` none of them defines, or `lean_initialize`)
//! links against slean's `libleanshared` instead, which holds Lean, Lake and the process's one
//! runtime. Lean's
//! compiler lets user code call compiled-only functions of Lean's modules (specializations, private
//! helpers) that slean's Rust ports never define: those come from the program's shim, compiled from
//! the toolchain's IR as a plugin's is (spec 015 FR18), which the executable needs beside it.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

/// The argument that marks slean's static linker flags (`slean_leanc::LEANC_STATIC_LINKER_FLAGS`).
const STATIC_MARK: &str = "-lslean_rt_static";

/// The static flags' libraries, which a program on the shared library links from it instead.
const STATIC_LIBS: &[&str] = &["-lStd", "-lInit", STATIC_MARK];

/// The shared library, in the toolchain's `lib/lean` (`.dylib` on macOS, spec 035 FR7; on Windows
/// the main DLL's import library, the DLLs themselves in the toolchain's `bin`).
const SHARED: &str = if cfg!(target_vendor = "apple") {
    "libleanshared.dylib"
} else if cfg!(windows) {
    "libleanshared.dll.a"
} else {
    "libleanshared.so"
};

/// spec 035 FR10 on Windows: slean's six DLLs (in the toolchain's `bin`: the main one holds the
/// code, the others export the functions it has no room for, under the stock names v4.37's leanc
/// links: `-lInit_shared -lleanshared_3 -lleanshared_2 -lleanshared_1 -lleanshared`, and Lake's)
/// and the `-l` flags of their import libraries (in `lib/lean`), all of which a program importing
/// Lean links: each function is imported from the one DLL that exports it.
const WINDOWS_DLLS: [(&str, &str); 6] = [
    ("libleanshared.dll", "-lleanshared"),
    ("libInit_shared.dll", "-lInit_shared"),
    ("libleanshared_1.dll", "-lleanshared_1"),
    ("libleanshared_2.dll", "-lleanshared_2"),
    ("libleanshared_3.dll", "-lleanshared_3"),
    ("libLake_shared.dll", "-lLake_shared"),
];

/// The flags that link a program on slean's shared library, whose toolchain's `lib/lean` is `dir`:
/// the library, found at run time through the run path; on Windows (`windows`) the import
/// libraries of all six DLLs, which Windows finds on the `PATH` (the toolchain's `bin`).
fn shared_link_flags(dir: &str, windows: bool) -> Vec<String> {
    let mut v = vec!["-L".to_string(), dir.to_string()];
    if windows {
        v.extend(WINDOWS_DLLS.iter().map(|(_, l)| l.to_string()));
    } else {
        v.extend(["-lleanshared".to_string(), format!("-Wl,-rpath,{dir}")]);
    }
    v
}

/// The symbols slean's DLLs export, together (spec 035 FR10 on Windows), from the toolchain's
/// `bin` beside `lib_dir` (its `lib/lean`).
fn windows_library_symbols(lib_dir: &Path) -> Result<HashSet<String>, String> {
    let bin = lib_dir.join("..").join("..").join("bin");
    let mut all = HashSet::new();
    for (dll, _) in WINDOWS_DLLS {
        let path = bin.join(dll);
        if path.is_file() {
            all.extend(library_symbols(&path)?.iter().cloned());
        }
    }
    Ok(all)
}

/// The arguments of a link (`args`, the C compiler driver's) as slean's toolchain runs it: as they
/// are, unless they carry slean's static flags and the program imports Lean or Lake; then on
/// `libleanshared` (found with the `-L` that names the toolchain's `lib/lean`, which the executable
/// keeps as its run path), with the program's shim beside the output when it calls functions the
/// library lacks. An executable linked against `libleanshared` by its own flags (`leanc
/// -leanshared`, Lean's compile tests) gets the shim it needs too.
pub fn plan(args: &[String]) -> Result<Vec<String>, String> {
    let static_flags = args.iter().any(|a| a == STATIC_MARK);
    let shared_exe =
        args.iter().any(|a| a == "-lleanshared") && !args.iter().any(|a| a == "-shared");
    if !static_flags && !shared_exe {
        return Ok(args.to_vec());
    }
    let Some(lib_dir) = lean_lib_dir(args) else {
        return Ok(args.to_vec());
    };
    let shared = lib_dir.join(SHARED);
    if !shared.is_file() {
        return Ok(args.to_vec());
    }
    let inputs = inputs(args);
    let (undefined, defined) = object_symbols(&inputs)?;
    let needed: Vec<String> = undefined
        .iter()
        .filter(|s| !defined.contains(*s))
        .cloned()
        .collect();
    let lib: Arc<HashSet<String>> = if cfg!(windows) {
        Arc::new(windows_library_symbols(&lib_dir)?)
    } else {
        library_symbols(&shared)?
    };
    // The program imports Lean or Lake: it initializes one of their modules (umbrella modules
    // such as `Lake.All` included, whose initializers only the shim has) or Lean's runtime
    // with Lean (`lean_initialize`, which Lean's compiler emits for a program using Lean).
    let imports_lean = needed.iter().any(|s| {
        s.starts_with("initialize_Lean")
            || s.starts_with("initialize_Lake")
            || s == "lean_initialize"
    });
    if static_flags && !imports_lean {
        return Ok(args.to_vec());
    }
    let mut out: Vec<String> = if static_flags {
        let mut v: Vec<String> = args
            .iter()
            .filter(|a| !STATIC_LIBS.contains(&a.as_str()))
            .cloned()
            .collect();
        drop_empty_groups(&mut v);
        v.extend(shared_link_flags(
            &lib_dir.display().to_string(),
            cfg!(windows),
        ));
        v
    } else if cfg!(windows) {
        // `-lleanshared` alone names one of the six import libraries
        let mut v = args.to_vec();
        for (_, l) in WINDOWS_DLLS {
            if !v.iter().any(|a| a == l) {
                v.push(l.to_string());
            }
        }
        v
    } else {
        args.to_vec()
    };
    let has = |s: &str| lib.contains(s) || defined.contains(s);
    if needed
        .iter()
        .any(|s| (s.starts_with("l_") || s.starts_with("initialize_")) && !has(s))
    {
        let exe = output(args).ok_or("spec 035 FR10: a link that needs a shim names no output")?;
        let exe_dir = match exe.parent() {
            Some(d) if !d.as_os_str().is_empty() => d.to_path_buf(),
            _ => PathBuf::from("."),
        };
        let cache = crate::jit::shim::cache_dir().ok_or("no cache directory for shims")?;
        let key = crate::jit::seal::key()?;
        let what = exe.display().to_string();
        // The toolchain's IR: its `lib/lean`'s module files, or a release's package pack holding
        // them, read module by module (spec 015 FR34, spec 017 FR56).
        let search: Vec<PathBuf> = vec![lib_dir.clone()];
        // On Windows the shim links against slean's DLLs through their import libraries.
        let link = if cfg!(windows) {
            shared_link_flags(&lib_dir.display().to_string(), true)
        } else {
            vec![]
        };
        let built =
            crate::jit::shim::build_exe_shim(&needed, &what, &search, &cache, &has, &key, &link)?;
        if let Some((shim, name)) = built {
            let file = format!("{name}{}", std::env::consts::DLL_SUFFIX);
            std::fs::create_dir_all(&exe_dir).map_err(|e| format!("{}: {e}", exe_dir.display()))?;
            let dst = exe_dir.join(&file);
            let tmp = exe_dir.join(format!("{file}.tmp.{}", crate::jit::aot::unique_tag()));
            std::fs::copy(&shim, &tmp)
                .map_err(|e| format!("{} -> {}: {e}", shim.display(), tmp.display()))?;
            std::fs::rename(&tmp, &dst).map_err(|e| format!("{}: {e}", dst.display()))?;
            if cfg!(target_vendor = "apple") {
                // ld64 names a library by its install name (`@rpath/<file>`), found beside the
                // executable (spec 035 FR7).
                out.extend([
                    dst.display().to_string(),
                    "-Wl,-rpath,@loader_path".to_string(),
                ]);
            } else if cfg!(windows) {
                // the shim's import library, written beside the cached shim; Windows finds the
                // DLL beside the executable
                out.push(
                    crate::jit::shim::import_library(&shim)
                        .display()
                        .to_string(),
                );
            } else {
                out.extend([
                    "-L".to_string(),
                    exe_dir.display().to_string(),
                    format!("-l:{file}"),
                    "-Wl,-rpath,$ORIGIN".to_string(),
                ]);
            }
        }
    }
    Ok(out)
}

/// leanc's [`plan`] (`cc` its C compiler): a command that compiles C sources and links them in one
/// go has its sources compiled first, each to an object beside the output (`<output>.<stem>.o`,
/// with the command's own flags), so that the link's needs can be read from them.
pub fn plan_leanc(cc: &str, args: &[String]) -> Result<Vec<String>, String> {
    let links_lean = args.iter().any(|a| a == STATIC_MARK || a == "-lleanshared");
    if !links_lean || args.iter().any(|a| a == "-c" || a == "-shared") {
        return Ok(args.to_vec());
    }
    let Some(out) = output(args) else {
        return Ok(args.to_vec());
    };
    let is_source = |a: &str| {
        Path::new(a)
            .extension()
            .is_some_and(|e| e == "c" || e == "cc" || e == "cpp" || e == "cxx")
            && Path::new(a).is_file()
    };
    let mut sources = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if WITH_VALUE.contains(&args[i].as_str()) {
            i += 2;
            continue;
        }
        if is_source(&args[i]) {
            sources.push(i);
        }
        i += 1;
    }
    if sources.is_empty() {
        return plan(args);
    }
    // The command without its sources and its output: the flags every source compiles with.
    let o = args.iter().position(|a| a == "-o").unwrap_or(args.len());
    let flags: Vec<&String> = args
        .iter()
        .enumerate()
        .filter(|(j, _)| !sources.contains(j) && *j != o && *j != o + 1)
        .map(|(_, a)| a)
        .collect();
    let mut linked = args.to_vec();
    for &s in &sources {
        let stem = Path::new(&args[s])
            .file_stem()
            .map(|x| x.to_string_lossy().into_owned())
            .unwrap_or_default();
        let obj = PathBuf::from(format!("{}.{stem}.o", out.display()));
        let st = std::process::Command::new(cc)
            .args(&flags)
            .args(["-c", &args[s], "-o"])
            .arg(&obj)
            .status()
            .map_err(|e| format!("{cc}: {e}"))?;
        if !st.success() {
            return Err(format!("compiling {} failed: {st}", args[s]));
        }
        linked[s] = obj.display().to_string();
    }
    plan(&linked)
}

/// The toolchain's `lib/lean` among the `-L` directories of `args` (`-L dir` or `-Ldir`).
fn lean_lib_dir(args: &[String]) -> Option<PathBuf> {
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let dir = if a == "-L" {
            it.next().map(String::as_str)
        } else {
            a.strip_prefix("-L")
        };
        if let Some(d) = dir.map(Path::new)
            && d.ends_with("lib/lean")
        {
            return Some(d.to_path_buf());
        }
    }
    None
}

/// The output `-o` names.
fn output(args: &[String]) -> Option<PathBuf> {
    args.iter()
        .position(|a| a == "-o")
        .and_then(|i| args.get(i + 1))
        .map(PathBuf::from)
}

/// The options whose value is the next argument (none of them an input).
const WITH_VALUE: &[&str] = &[
    "-o",
    "-L",
    "-I",
    "-isystem",
    "--sysroot",
    "-MF",
    "-MT",
    "-MQ",
    "-include",
    "-x",
    "-T",
    "-z",
    "-Xlinker",
    "-target",
    "--target",
];

/// The input files of `args`: object files, archives and shared libraries named as arguments.
fn inputs(args: &[String]) -> Vec<PathBuf> {
    let mut v = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if WITH_VALUE.contains(&a.as_str()) {
            it.next();
            continue;
        }
        if a.starts_with('-') || a.starts_with('@') {
            continue;
        }
        let p = Path::new(a);
        if p.is_file() {
            v.push(p.to_path_buf());
        }
    }
    v
}

/// The global symbols the inputs need (undefined) and define, by name: object files' and archive
/// members' symbol tables, shared libraries' dynamic ones (definitions only).
fn object_symbols(inputs: &[PathBuf]) -> Result<(BTreeSet<String>, HashSet<String>), String> {
    use cranelift_object::object::BinaryFormat;
    use cranelift_object::object::read::{Object, ObjectSymbol};
    use object::read::archive::ArchiveFile;
    let mut undefined = BTreeSet::new();
    let mut defined = HashSet::new();
    let mut add = |data: &[u8], file: &Path| -> Result<(), String> {
        let f = cranelift_object::object::File::parse(data)
            .map_err(|e| format!("{}: {e}", file.display()))?;
        // A Mach-O file has no table of dynamic symbols (its symbol table holds its imports and
        // exports), and its names carry a leading underscore (spec 035 FR7).
        let macho = f.format() == BinaryFormat::MachO;
        let shared = matches!(f.kind(), cranelift_object::object::ObjectKind::Dynamic);
        let syms: Vec<_> = if shared && !macho {
            f.dynamic_symbols().collect()
        } else {
            f.symbols().collect()
        };
        for s in syms {
            if !s.is_global() {
                continue;
            }
            let Ok(name) = s.name() else { continue };
            let name = match name.strip_prefix('_') {
                Some(c) if macho => c,
                _ => name,
            };
            if s.is_undefined() {
                if !shared {
                    undefined.insert(name.to_string());
                }
            } else {
                defined.insert(name.to_string());
            }
        }
        Ok(())
    };
    for p in inputs {
        let data = std::fs::read(p).map_err(|e| format!("{}: {e}", p.display()))?;
        match ArchiveFile::parse(&*data) {
            Ok(archive) => {
                for m in archive.members() {
                    let m = m.map_err(|e| format!("{}: {e}", p.display()))?;
                    let bytes = m
                        .data(&*data)
                        .map_err(|e| format!("{}: {e}", p.display()))?;
                    // An archive's index and string table are members without an object.
                    if cranelift_object::object::File::parse(bytes).is_ok() {
                        add(bytes, p)?;
                    }
                }
            }
            Err(_) => add(&data, p)?,
        }
    }
    Ok((undefined, defined))
}

/// The symbols the shared library `path` defines and exports, read once per process (Lake links
/// many executables in one).
pub fn library_symbols(path: &Path) -> Result<Arc<HashSet<String>>, String> {
    use cranelift_object::object::read::{Object, ObjectSymbol};
    static CACHE: Mutex<Option<HashMap<PathBuf, Arc<HashSet<String>>>>> = Mutex::new(None);
    if let Some(s) = CACHE
        .lock()
        .unwrap()
        .as_ref()
        .and_then(|c| c.get(path).cloned())
    {
        return Ok(s);
    }
    // A DLL's exports are its export table (spec 035 FR10 on Windows).
    if path
        .extension()
        .is_some_and(|e| e.eq_ignore_ascii_case("dll"))
    {
        use object::read::Object as _;
        let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let cache = object::read::ReadCache::new(file);
        let f = object::File::parse(&cache).map_err(|e| format!("{}: {e}", path.display()))?;
        let syms: HashSet<String> = f
            .exports()
            .map_err(|e| format!("{}: {e}", path.display()))?
            .filter_map(Result::ok)
            .filter_map(|e| {
                e.name()
                    .name()
                    .and_then(|n| std::str::from_utf8(n).ok())
                    .map(str::to_string)
            })
            .collect();
        let syms = Arc::new(syms);
        CACHE
            .lock()
            .unwrap()
            .get_or_insert_with(HashMap::new)
            .insert(path.to_path_buf(), syms.clone());
        return Ok(syms);
    }
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let cache = cranelift_object::object::read::ReadCache::new(file);
    let f = cranelift_object::object::File::parse(&cache)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    // A Mach-O library's exports are its symbol table's global definitions, named with a leading
    // underscore (spec 035 FR7).
    let syms: HashSet<String> = if f.format() == cranelift_object::object::BinaryFormat::MachO {
        f.symbols()
            .filter(|s| s.is_definition() && s.is_global())
            .filter_map(|s| s.name().ok())
            .map(|n| n.strip_prefix('_').unwrap_or(n).to_string())
            .collect()
    } else {
        f.dynamic_symbols()
            .filter(|s| s.is_definition())
            .filter_map(|s| s.name().ok().map(str::to_string))
            .collect()
    };
    let syms = Arc::new(syms);
    CACHE
        .lock()
        .unwrap()
        .get_or_insert_with(HashMap::new)
        .insert(path.to_path_buf(), syms.clone());
    Ok(syms)
}

/// `args` without the `--start-group`/`--end-group` pairs left empty by the static libraries'
/// removal.
fn drop_empty_groups(args: &mut Vec<String>) {
    let mut i = 0;
    while i + 1 < args.len() {
        if args[i] == "-Wl,--start-group" && args[i + 1] == "-Wl,--end-group" {
            args.drain(i..i + 2);
        } else {
            i += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cranelift_object::object::write::{Object, Symbol, SymbolSection};
    use cranelift_object::object::{
        Architecture, BinaryFormat, Endianness, SymbolFlags, SymbolKind, SymbolScope,
    };

    fn strs(v: &[&str]) -> Vec<String> {
        v.iter().map(|s| s.to_string()).collect()
    }

    /// An ELF object file defining `defs` and needing `undefs`.
    fn object(path: &Path, defs: &[&str], undefs: &[&str]) {
        let mut o = Object::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
        let text = o.section_id(cranelift_object::object::write::StandardSection::Text);
        let off = o.append_section_data(text, &[0xc3; 16], 1);
        for d in defs {
            o.add_symbol(Symbol {
                name: d.as_bytes().to_vec(),
                value: off,
                size: 1,
                kind: SymbolKind::Text,
                scope: SymbolScope::Dynamic,
                weak: false,
                section: SymbolSection::Section(text),
                flags: SymbolFlags::None,
            });
        }
        for u in undefs {
            o.add_symbol(Symbol {
                name: u.as_bytes().to_vec(),
                value: 0,
                size: 0,
                kind: SymbolKind::Text,
                scope: SymbolScope::Dynamic,
                weak: false,
                section: SymbolSection::Undefined,
                flags: SymbolFlags::None,
            });
        }
        std::fs::write(path, o.write().unwrap()).unwrap();
    }

    /// spec 035 FR10: an object's needs are what it calls and defines nowhere; inputs are the
    /// arguments that name files, not the values of options (`-o`, `-L`).
    #[test]
    fn an_objects_needs_are_its_undefined_symbols_defined_nowhere() {
        let d = std::env::temp_dir().join(format!("slean-exe-link-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let main = d.join("Main.c.o.export");
        let helper = d.join("Helper.c.o.export");
        object(
            &main,
            &["main", "initialize_Main"],
            &[
                "initialize_Lean_Elab_Frontend",
                "l_Helper_f",
                "lean_dec_ref_cold",
            ],
        );
        object(
            &helper,
            &["l_Helper_f", "initialize_Helper"],
            &["initialize_Init"],
        );
        let args: Vec<String> = vec![
            main.display().to_string(),
            "-o".to_string(),
            helper.display().to_string(),
            "-L".to_string(),
            d.display().to_string(),
        ];
        // `helper` follows `-o`: the output, not an input.
        assert_eq!(inputs(&args), vec![main.clone()]);
        let both = vec![main.clone(), helper.clone()];
        let (undefined, defined) = object_symbols(&both).unwrap();
        let needed: Vec<&String> = undefined.iter().filter(|s| !defined.contains(*s)).collect();
        assert_eq!(
            needed,
            vec![
                "initialize_Init",
                "initialize_Lean_Elab_Frontend",
                "lean_dec_ref_cold"
            ]
        );
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR10: a program importing Lean links slean's library from the toolchain's
    /// `lib/lean`, found through the run path; on Windows the import libraries of all six DLLs
    /// (each function imported from the one DLL that exports it, v4.37's `libleanshared_3`
    /// included), with no run path.
    #[test]
    fn windows_programs_link_all_six_import_libraries() {
        assert_eq!(
            shared_link_flags("/t/lib/lean", false),
            [
                "-L",
                "/t/lib/lean",
                "-lleanshared",
                "-Wl,-rpath,/t/lib/lean"
            ]
        );
        assert_eq!(
            shared_link_flags("C:/t/lib/lean", true),
            [
                "-L",
                "C:/t/lib/lean",
                "-lleanshared",
                "-lInit_shared",
                "-lleanshared_1",
                "-lleanshared_2",
                "-lleanshared_3",
                "-lLake_shared"
            ]
        );
    }

    /// spec 035 FR10: links without slean's static flags, or without the toolchain's `lib/lean`
    /// among the `-L` directories, run as they are; the toolchain's `lib/lean` is found in either
    /// `-L` form.
    #[test]
    fn other_links_run_as_they_are() {
        let a = strs(&["x.o", "-o", "x", "-lc"]);
        assert_eq!(plan(&a).unwrap(), a);
        let b = strs(&["x.o", "-o", "x", "-lslean_rt_static"]);
        assert_eq!(plan(&b).unwrap(), b);
        assert_eq!(
            lean_lib_dir(&strs(&["-L", "/t/lib", "-L/t/lib/lean"])),
            Some(PathBuf::from("/t/lib/lean"))
        );
        assert_eq!(
            lean_lib_dir(&strs(&["-L", "/t/lib/lean", "-L/t/lib"])),
            Some(PathBuf::from("/t/lib/lean"))
        );
    }

    /// spec 035 FR10: the static libraries' group, emptied, goes with them.
    #[test]
    fn emptied_groups_are_dropped() {
        let mut a = strs(&[
            "-lStd",
            "-Wl,--start-group",
            "-Wl,--end-group",
            "-lm",
            "-Wl,--start-group",
            "-lfoo",
            "-Wl,--end-group",
        ]);
        a.retain(|x| !STATIC_LIBS.contains(&x.as_str()));
        drop_empty_groups(&mut a);
        assert_eq!(
            a,
            strs(&["-lm", "-Wl,--start-group", "-lfoo", "-Wl,--end-group"])
        );
    }
}

/// spec 017 DEC-10: the link `args` of an executable (a C compiler driver's: `-o`, objects and
/// archives, `-L`, `-l`, `-Wl,`, `--sysroot`, `-fuse-ld=lld`, `-pthread`, `-rdynamic`) as the
/// toolchain's own `ld.lld` (beside its C compiler `cc`) runs it, as its clang runs it on Linux
/// (what `clang -###` prints): a position-independent executable over the sysroot's C start files
/// (`Scrt1.o`, `crti.o`, `crtn.o`) and the compiler runtime's (`crtbegin`, `crtend`, builtins),
/// all the toolchain's. `None` for a link it does not know (another system or architecture, a
/// shared library, a flag outside these, no `--sysroot`, a toolchain without `ld.lld` or those
/// files), which the C compiler links.
pub fn lld_link(cc: &Path, args: &[String]) -> Option<Vec<String>> {
    let (emulation, loader) = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", "x86_64") => ("elf_x86_64", "/lib64/ld-linux-x86-64.so.2"),
        ("linux", "aarch64") => ("aarch64linux", "/lib/ld-linux-aarch64.so.1"),
        _ => return None,
    };
    let (mut out, mut sysroot, mut pthread, mut rdynamic) = (None, None, false, false);
    let (mut dirs, mut inputs) = (Vec::new(), Vec::new());
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-o" => out = Some(it.next()?.clone()),
            "--sysroot" => sysroot = Some(it.next()?.clone()),
            "-L" => dirs.push(it.next()?.clone()),
            "-pthread" => pthread = true,
            "-fuse-ld=lld" => {}
            "-rdynamic" => rdynamic = true,
            s if s.starts_with("--sysroot=") => sysroot = Some(s["--sysroot=".len()..].to_string()),
            s if s.starts_with("-L") => dirs.push(s[2..].to_string()),
            s if s.starts_with("-l") => inputs.push(s.to_string()),
            s if s.starts_with("-Wl,") => inputs.extend(s[4..].split(',').map(str::to_string)),
            s if s.starts_with('-') || s.starts_with('@') => return None,
            s => inputs.push(s.to_string()),
        }
    }
    let (out, sysroot) = (out?, sysroot?);
    // The driver's own directory, its links followed (where clang finds `ld.lld` and its runtime).
    let cc = std::fs::canonicalize(cc).ok()?;
    let bin = cc.parent()?;
    let lld = bin.join("ld.lld");
    let lib = Path::new(&sysroot).join("lib");
    // The compiler runtime's directory: `lib/clang/<version>/lib/<triple>`.
    let rt = std::fs::read_dir(bin.parent()?.join("lib").join("clang"))
        .ok()?
        .flatten()
        .map(|v| {
            v.path()
                .join("lib")
                .join(format!("{}-unknown-linux-gnu", std::env::consts::ARCH))
        })
        .find(|d| d.join("clang_rt.crtbegin.o").is_file())?;
    let files = [
        lib.join("Scrt1.o"),
        lib.join("crti.o"),
        lib.join("crtn.o"),
        rt.join("clang_rt.crtbegin.o"),
        rt.join("clang_rt.crtend.o"),
        rt.join("libclang_rt.builtins.a"),
    ];
    if !lld.is_file() || files.iter().any(|f| !f.is_file()) {
        return None;
    }
    let s = |p: &Path| p.to_string_lossy().into_owned();
    let [scrt1, crti, crtn, crtbegin, crtend, builtins] = files.map(|f| s(&f));
    let mut argv = vec![
        s(&lld),
        format!("--sysroot={sysroot}"),
        "--hash-style=gnu".to_string(),
        "--eh-frame-hdr".to_string(),
        "-m".to_string(),
        emulation.to_string(),
    ];
    if rdynamic {
        argv.push("-export-dynamic".to_string());
    }
    argv.extend([
        "-pie".to_string(),
        "-dynamic-linker".to_string(),
        loader.to_string(),
        "-o".to_string(),
        out,
        scrt1,
        crti,
        crtbegin,
    ]);
    argv.extend(dirs.iter().map(|d| format!("-L{d}")));
    argv.push(format!("-L{}", s(&rt)));
    argv.push(format!("-L{}", s(&lib)));
    argv.extend(inputs);
    argv.push(builtins.clone());
    if pthread {
        argv.push("-lpthread".to_string());
    }
    argv.extend(["-lc".to_string(), builtins, crtend, crtn]);
    Some(argv)
}
