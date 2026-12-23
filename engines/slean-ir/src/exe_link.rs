//! spec 035 FR10: how a program that Lean's compiler compiled links against slean's toolchain
//! (Lake's `compileExe`, leanc, `slean build`'s executables). Lean's static linker flags, slean's
//! on Linux, link it on Lean's `Init` and `Std` over slean's runtime (`libslean_rt_static.a`): a
//! self-contained executable. A program that needs more of Lean links against slean's `libleanshared`
//! instead, which holds Lean, Lake and the process's one runtime: one whose objects import Lean or Lake
//! (they call a module initializer `initialize_Lean…` or `initialize_Lake…` none of them defines, or
//! `lean_initialize`), one whose C, in an object or in a library, calls a function of Lean's modules by its
//! symbol, and one with a library that is linked against `libleanshared` itself. Lean's
//! compiler lets user code call compiled-only functions of Lean's modules (specializations, private
//! helpers) that slean's Rust ports never define: those come from the program's shim, compiled from
//! the toolchain's IR as a plugin's is (spec 015 FR18), which the executable needs beside it.

use crate::code::{FxMap, FxSet};
use slean_base::sync::{Arc, Mutex};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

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
fn windows_library_symbols(lib_dir: &Path) -> Result<FxSet<String>, String> {
    let bin = lib_dir.join("..").join("..").join("bin");
    let mut all = FxSet::default();
    for (dll, _) in WINDOWS_DLLS {
        let path = bin.join(dll);
        if path.is_file() {
            all.extend(library_symbols(&path)?.iter().cloned());
        }
    }
    Ok(all)
}

/// The names that the static flags' libraries, in the toolchain's `lib_dir`, define: those of their indexes,
/// read once per process.
fn static_symbols(lib_dir: &Path) -> Result<Arc<FxSet<String>>, String> {
    static CACHE: Mutex<Option<FxMap<PathBuf, Arc<FxSet<String>>>>> = Mutex::new(None);
    let mut kept = CACHE.lock().unwrap();
    let kept = kept.get_or_insert_with(FxMap::default);
    if let Some(s) = kept.get(lib_dir) {
        return Ok(s.clone());
    }
    let mut all = FxSet::default();
    for flag in STATIC_LIBS {
        let path = lib_dir.join(format!("lib{}.a", flag.trim_start_matches("-l")));
        let why = |e: &dyn std::fmt::Display| format!("{}: {e}", path.display());
        let file = std::fs::File::open(&path).map_err(|e| why(&e))?;
        let cache = object::read::ReadCache::new(file);
        let archive = object::read::archive::ArchiveFile::parse(&cache).map_err(|e| why(&e))?;
        let index = archive.symbols().map_err(|e| why(&e))?;
        for s in index.ok_or_else(|| why(&"no index"))? {
            let s = s.map_err(|e| why(&e))?;
            let name = String::from_utf8_lossy(s.name());
            // (a Mach-O file's names carry a leading underscore)
            let name = match cfg!(target_vendor = "apple") {
                true => name.strip_prefix('_').unwrap_or(&name),
                false => &name,
            };
            all.insert(name.to_string());
        }
    }
    let all = Arc::new(all);
    kept.insert(lib_dir.to_path_buf(), all.clone());
    Ok(all)
}

/// The arguments of a link (`args`, the C compiler driver's) as slean's toolchain runs it: as they
/// are, unless they carry slean's static flags and the program needs what the libraries they name lack; then on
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
    let Symbols {
        undefined,
        asked,
        defined,
        taken,
        own,
        on_lean,
        ..
    } = symbols(&link_inputs(args, &lib_dir))?;
    if let Some(s) = OWN_WEAK.iter().find(|s| own.contains(**s)) {
        return Err(format!(
            "multiple definition of `{s}': the program's, and that of slean"
        ));
    }
    let mut needed: Vec<String> = undefined.difference(&defined).cloned().collect();
    let lib: Arc<FxSet<String>> = if cfg!(windows) {
        Arc::new(windows_library_symbols(&lib_dir)?)
    } else {
        library_symbols(&shared)?
    };
    // The toolchain's IR: its `lib/lean`'s module files, or a release's package pack holding
    // them, read module by module (spec 015 FR34, spec 017 FR56).
    let search = std::slice::from_ref(&lib_dir);
    if static_flags && !on_lean {
        // A program that needs nothing of Lean's beyond the static libraries links as it is. (One that imports
        // Lean needs `lean_initialize` and the initializers of its modules. A function that C calls by its symbol
        // is looked for in all of Lean's modules: nothing says which one it's of.)
        let there = static_symbols(&lib_dir)?;
        let of_lean =
            |s: &&String| (["l_", "lean_", "initialize_"].iter()).any(|p| s.starts_with(p));
        let beyond = needed.iter().chain(asked.difference(&defined));
        let beyond = beyond.filter(|s| of_lean(s) && !there.contains(*s));
        let beyond: BTreeSet<String> = beyond.cloned().collect();
        if !beyond.iter().any(|s| lib.contains(s))
            && crate::jit::shim::of_leans(&beyond, search)?.is_empty()
        {
            return Ok(args.to_vec());
        }
    }
    // (a library may ask for other libraries' functions too, which the loader finds)
    let asked = asked.difference(&defined).filter(|s| !lib.contains(*s));
    needed.extend(crate::jit::shim::of_leans(
        &asked.cloned().collect(),
        search,
    )?);
    let modules = crate::jit::shim::defined_twice(&needed, taken.iter(), search)?;
    let modules = modules
        .into_iter()
        .map(|(s, m)| (s, format!("{m}, which it imports")));
    // The runtime's functions, and what the library exports: a program that imports Lean links them all.
    let runtime = own
        .iter()
        .filter(|s| s.starts_with("lean_") || s.starts_with("slean_"));
    let runtime = (runtime.filter(|s| lib.contains(*s))).map(|s| (s.clone(), "Lean".to_string()));
    let twice: BTreeSet<(String, String)> = modules.chain(runtime).collect();
    if !twice.is_empty() {
        let each = twice.iter().map(|(s, whose)| {
            format!("multiple definition of `{s}': the program's, and that of {whose}")
        });
        return Err(each.collect::<Vec<_>>().join("\n"));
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
        let what = exe.display().to_string();
        // On Windows the shim links against slean's DLLs through their import libraries.
        let link = if cfg!(windows) {
            shared_link_flags(&lib_dir.display().to_string(), true)
        } else {
            vec![]
        };
        let built = crate::jit::shim::in_cache(|cache, key| {
            crate::jit::shim::build_exe_shim(&needed, &what, search, cache, &has, key, &link)
        })?;
        if let Some((shim, name)) = built {
            let file = format!("{name}{}", std::env::consts::DLL_SUFFIX);
            let dst = place_shim(&shim, &exe_dir)?;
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
                // (compilers of some systems leave out a library that only another library asks for)
                out.extend([
                    "-Wl,--no-as-needed".to_string(),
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

/// Puts the shim `shim` in `dir`, for the programs there that need it beside them: whole or not at
/// all, as another link may be putting the same one there.
fn place_shim(shim: &Path, dir: &Path) -> Result<PathBuf, String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let file = shim.file_name().unwrap_or_default().to_string_lossy();
    let dst = dir.join(&*file);
    let tmp = dir.join(format!("{file}.tmp.{}", crate::jit::aot::unique_tag()));
    slean_base::observe::mutate("write", &dst);
    std::fs::copy(shim, &tmp)
        .map_err(|e| format!("{} -> {}: {e}", shim.display(), tmp.display()))?;
    std::fs::rename(&tmp, &dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    Ok(dst)
}

/// What the system's loader reads of `program`: the file names of the libraries it needs, and the
/// directories of its run path, its own (`$ORIGIN`, `@loader_path`) written out. Nothing of a file
/// that is no program (a script).
fn loads(program: &Path) -> (Vec<String>, Vec<PathBuf>) {
    let own = program.parent().unwrap_or(Path::new("")).to_string_lossy();
    let read = || {
        let file = slean_base::observe::open(program).ok()?;
        let cache = object::read::ReadCache::new(file);
        let f = object::File::parse(&cache).ok()?;
        let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
        let libs = object::Object::import_libraries(&f)
            .ok()?
            .filter_map(|l| Some(text(l.ok()?.name())))
            .map(|l| l.rsplit('/').next().unwrap_or(&l).to_string())
            .collect();
        let mut dirs = Vec::new();
        match &f {
            object::File::Elf64(elf) => {
                let table = elf.elf_dynamic_table().ok()?;
                for d in &table {
                    if d.tag == object::elf::DT_RPATH || d.tag == object::elf::DT_RUNPATH {
                        let all = text(table.string(d).ok()?);
                        dirs.extend(all.split(':').map(String::from));
                    }
                }
            }
            object::File::MachO64(macho) => {
                use object::read::macho::LoadCommandVariant;
                let mut commands = macho.macho_load_commands().ok()?;
                while let Some(c) = commands.next().ok()? {
                    if let Ok(LoadCommandVariant::Rpath(r)) = c.variant() {
                        dirs.push(text(c.string(macho.endian(), r.path).ok()?));
                    }
                }
            }
            _ => {}
        }
        let resolved = |d: &String| {
            let d = ["${ORIGIN}", "$ORIGIN", "@loader_path", "@executable_path"]
                .iter()
                .fold(d.clone(), |d, name| d.replace(name, &own));
            PathBuf::from(d)
        };
        Some((libs, dirs.iter().map(resolved).collect()))
    };
    read().unwrap_or_default()
}

/// spec 031 FR126: the library of slean's that `program` needs to start and does not find, `None`
/// when it finds them all: its shim, beside it, or `libleanshared`, once the toolchain that linked
/// it ([`plan`]) is no longer where the program's run path names it.
pub fn lacks(program: &Path) -> Option<PathBuf> {
    let (libs, run_path) = loads(program);
    let there = |lib: &Path| slean_base::observe::is_file(lib);
    libs.iter().find_map(|lib| {
        let expected = if lib.starts_with(crate::jit::shim::EXE_SHIM) {
            program.with_file_name(lib)
        } else if lib == SHARED {
            run_path.iter().find(|d| d.ends_with("lib/lean"))?.join(lib)
        } else {
            return None;
        };
        let found = there(&expected) || run_path.iter().any(|d| there(&d.join(lib)));
        (!found).then_some(expected)
    })
}

/// spec 031 FR126: puts the shims `program` needs, which are beside it, in `dir` too, where a copy
/// of the program is.
pub fn copy_shims(program: &Path, dir: &Path) -> Result<(), String> {
    for lib in loads(program).0 {
        if lib.starts_with(crate::jit::shim::EXE_SHIM)
            && !slean_base::observe::is_file(dir.join(&lib))
        {
            place_shim(&program.with_file_name(&lib), dir)?;
        }
    }
    Ok(())
}

/// spec 015 FR80: what slean's object code calls where it is there and Lean's runtime lacks, by weak
/// references: no function of a program's or a library's may take the name.
const OWN_WEAK: [&str; 2] = ["lean_add_heartbeats", "slean_ir_throw"];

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

/// The values that `args` give the option `option` (`-L dir` or `-Ldir`).
fn values<'a>(args: &'a [String], option: &'a str) -> impl Iterator<Item = &'a str> {
    let mut it = args.iter();
    std::iter::from_fn(move || {
        loop {
            match it.next()?.strip_prefix(option) {
                Some("") => return it.next().map(String::as_str),
                Some(value) => return Some(value),
                None => {}
            }
        }
    })
}

/// The toolchain's `lib/lean` among the `-L` directories of `args`.
fn lean_lib_dir(args: &[String]) -> Option<PathBuf> {
    let dir = values(args, "-L").map(Path::new);
    dir.into_iter()
        .find(|d| d.ends_with("lib/lean"))
        .map(Path::to_path_buf)
}

/// One file a link is given, in its place among the others.
#[derive(Clone)]
struct Input {
    path: PathBuf,
    /// Named by its file, rather than by `-l`.
    named: bool,
    /// Every member of it goes into the program, if it's an archive.
    whole: bool,
}

/// A link's files in order, and the symbols it needs before any of them (the C start files' `main`, and
/// those that `-u` and `-e` name, with `--undefined-glob`'s patterns).
#[derive(Default)]
struct Link {
    inputs: Vec<Input>,
    forced: BTreeSet<String>,
    patterns: Vec<String>,
}

struct Parser<'a> {
    dirs: Vec<PathBuf>,
    lib_dir: &'a Path,
    link: Link,
    whole: bool,
    static_only: bool,
    startfiles: bool,
}

impl Parser<'_> {
    fn add(&mut self, path: PathBuf, named: bool, whole: bool) {
        self.link.inputs.push(Input { path, named, whole });
    }

    /// The library `-l` names, looked for in the `-L` directories, but for the toolchain's own: in each
    /// directory the linker takes the shared one first, unless `-Bstatic` is in force. (The system's
    /// libraries are in no such directory. On Windows `-l` names import libraries, whose own link says
    /// where each function comes from; they aren't read.)
    fn library(&mut self, name: &str) {
        if cfg!(windows) {
            return;
        }
        let files = match name.strip_prefix(':') {
            Some(file) => vec![file.to_string()],
            None if self.static_only => vec![format!("lib{name}.a")],
            None => vec![
                format!("lib{name}{}", std::env::consts::DLL_SUFFIX),
                format!("lib{name}.a"),
            ],
        };
        let found = self
            .dirs
            .iter()
            .flat_map(|d| files.iter().map(move |f| d.join(f)))
            .find(|p| p.is_file() && p.parent() != Some(self.lib_dir));
        if let Some(path) = found {
            self.add(path, false, self.whole);
        }
    }

    /// Linker options, as `-Wl,` gives them (one of them may take the next as its value).
    fn linker(&mut self, parts: &[&str]) {
        let mut i = 0;
        while i < parts.len() {
            let a = parts[i];
            i += 1;
            let mut value = || {
                let v = parts.get(i).copied();
                i += usize::from(v.is_some());
                v
            };
            match a {
                "--whole-archive" | "-whole-archive" | "-all_load" => self.whole = true,
                "--no-whole-archive" | "-no-whole-archive" | "-noall_load" => self.whole = false,
                // A group changes nothing here: the toolchain's linker keeps every archive it has
                // seen and pulls a member in whenever something later needs it (see `symbols`).
                "--start-group" | "-(" | "--end-group" | "-)" => {}
                "-Bstatic" => self.static_only = true,
                "-Bdynamic" | "-Bshared" => self.static_only = false,
                "-u" | "-undefined" | "--undefined" | "-e" | "-entry" | "--entry" => {
                    self.link.forced.extend(value().map(str::to_string));
                }
                "-undefined-glob" | "--undefined-glob" => {
                    self.link.patterns.extend(value().map(str::to_string));
                }
                "-force_load" => {
                    if let Some(path) = value().map(Path::new).filter(|p| p.is_file()) {
                        self.add(path.to_path_buf(), true, true);
                    }
                }
                "-l" | "-library" | "--library" => {
                    if let Some(name) = value() {
                        self.library(name);
                    }
                }
                _ => {
                    // A symbol glued to `-u` or `-e`. The linker takes its long options with one
                    // dash too, and those aren't symbols: a C symbol has no `-` in it, and the
                    // ones without a dash of their own are named above, but for `-unique`.
                    let short = |option: &str| {
                        (!a.starts_with("--"))
                            .then(|| a.strip_prefix(option))
                            .flatten()
                            .filter(|v| !v.is_empty() && !v.contains('-') && *v != "nique")
                    };
                    let long = |options: &[&str]| {
                        options
                            .iter()
                            .find_map(|o| a.strip_prefix(o)?.strip_prefix('='))
                    };
                    if let Some(v) = long(&["-undefined-glob", "--undefined-glob"]) {
                        self.link.patterns.push(v.to_string());
                    } else if let Some(v) =
                        long(&["-undefined", "--undefined", "-entry", "--entry"])
                            .or_else(|| short("-u"))
                            .or_else(|| short("-e"))
                    {
                        self.link.forced.insert(v.to_string());
                    } else if let Some(name) = long(&["-library", "--library"]).or_else(|| {
                        // (`-lto` and its kin are the linker's, not libraries)
                        a.strip_prefix("-l")
                            .filter(|v| !v.is_empty() && !a.starts_with("--"))
                            .filter(|_| {
                                !["-lto", "-library-path", "-load-pass-plugin"]
                                    .iter()
                                    .any(|o| {
                                        a == *o
                                            || a.starts_with(&format!("{o}="))
                                            || a.starts_with(&format!("{o}-"))
                                    })
                            })
                    }) {
                        self.library(name);
                    }
                }
            }
        }
    }
}

/// Whether a linker option takes the next argument as its value.
fn takes_value(option: &str) -> bool {
    matches!(
        option,
        "-u" | "-undefined"
            | "--undefined"
            | "-undefined-glob"
            | "--undefined-glob"
            | "-e"
            | "-entry"
            | "--entry"
            | "-force_load"
            | "-l"
            | "-library"
            | "--library"
    )
}

/// The directories `-L` names, wherever they stand (the linker searches them for a `-l` that came
/// before them too), in the driver's form and in `-Wl,`'s and `-Xlinker`'s.
fn lib_dirs(args: &[String]) -> Vec<PathBuf> {
    let mut tokens: Vec<&str> = Vec::new();
    for a in args {
        match a.strip_prefix("-Wl,") {
            Some(parts) => tokens.extend(parts.split(',')),
            None => tokens.push(a),
        }
    }
    let mut dirs = Vec::new();
    let mut it = tokens.into_iter().peekable();
    while let Some(a) = it.next() {
        let a = if a == "-Xlinker" {
            match it.next() {
                Some(a) => a,
                None => break,
            }
        } else {
            a
        };
        match a.strip_prefix("-L") {
            Some("") => {
                let next = if it.peek() == Some(&"-Xlinker") {
                    it.next();
                    it.next()
                } else {
                    it.next()
                };
                dirs.extend(next.map(PathBuf::from));
            }
            Some(dir) => dirs.push(PathBuf::from(dir)),
            None => {}
        }
    }
    dirs
}

/// The files `args` gives a link, in order: object files, archives and shared libraries named as arguments
/// or by `-l`, with what `--whole-archive`, `-force_load`, `-all_load` and `-Bstatic` say of
/// each, in the driver's forms and in `-Wl,`'s and `-Xlinker`'s.
fn link_inputs(args: &[String], lib_dir: &Path) -> Link {
    let mut p = Parser {
        dirs: lib_dirs(args),
        lib_dir,
        link: Link::default(),
        whole: false,
        static_only: false,
        startfiles: true,
    };
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        i += 1;
        if a == "-Xlinker" {
            let Some(option) = args.get(i).map(String::as_str) else {
                break;
            };
            i += 1;
            let mut parts = vec![option];
            if takes_value(option) {
                if args.get(i).is_some_and(|a| a == "-Xlinker") {
                    i += 1;
                }
                if let Some(value) = args.get(i) {
                    parts.push(value);
                    i += 1;
                }
            }
            p.linker(&parts);
        } else if let Some(parts) = a.strip_prefix("-Wl,") {
            p.linker(&parts.split(',').collect::<Vec<_>>());
        } else if a == "-force_load" || a == "-u" || a == "-e" || takes_value(a) {
            let parts: Vec<&str> = [Some(a), args.get(i).map(String::as_str)]
                .into_iter()
                .flatten()
                .collect();
            i += 1;
            p.linker(&parts);
        } else if WITH_VALUE.contains(&a) {
            i += 1;
        } else if a == "-static" {
            p.static_only = true;
        } else if a == "-nostartfiles" || a == "-nostdlib" || a == "-nodefaultlibs" {
            p.startfiles = a == "-nodefaultlibs";
        } else if a.starts_with('-') && a != "-" {
            // (the driver's own forms of the linker's options, and `-l`)
            p.linker(&[a]);
        } else if !a.starts_with('@') && Path::new(a).is_file() {
            p.add(PathBuf::from(a), true, p.whole);
        }
    }
    if p.startfiles {
        p.link.forced.insert("main".to_string());
    }
    p.link
}

/// Whether the shared library `path` is linked against one of Lean's.
fn linked_on_lean(path: &Path) -> bool {
    let needs = loads(path).0;
    let leans = crate::jit::shim::LEAN_SONAMES;
    needs.iter().any(|l| leans.contains(&l.as_str()))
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

/// The global symbols of one object file, archive member or shared library.
#[derive(Default)]
struct Unit {
    /// What it needs, but for a weak reference, which neither pulls an archive member in nor needs an answer.
    undefined: BTreeSet<String>,
    /// What it defines, weak and common definitions included: either satisfies a need, and an archive member
    /// with one is pulled in for it.
    defined: BTreeSet<String>,
    /// Those of its definitions that aren't weak.
    strong: BTreeSet<String>,
}

/// What a file of a link holds.
enum Loaded {
    Object(Unit),
    /// A shared library, and whether it's linked against one of Lean's.
    Shared(Unit, bool),
    Archive(Vec<Unit>),
    /// A script of the linker's, which is left to it.
    Ignored,
}

/// The global symbols of the files that go into a program, by name.
#[derive(Default)]
struct Symbols {
    /// What its object files and the archive members in it need.
    undefined: BTreeSet<String>,
    /// What its shared libraries need.
    asked: BTreeSet<String>,
    /// What all of them define.
    defined: BTreeSet<String>,
    /// What the object files and archive members that are named by their files define.
    taken: BTreeSet<String>,
    /// What the object files define, which are in the program whatever it uses.
    own: BTreeSet<String>,
    /// Whether one of the shared libraries is linked against Lean's.
    on_lean: bool,
    /// What nothing in the program yet defines, which is what an archive is searched for.
    unresolved: BTreeSet<String>,
}

impl Symbols {
    fn add(&mut self, unit: &Unit, shared: bool, archived: bool, named: bool) {
        for d in &unit.defined {
            self.defined.insert(d.clone());
            self.unresolved.remove(d);
        }
        if !shared && named {
            self.taken.extend(unit.defined.iter().cloned());
        }
        if !shared && !archived {
            self.own.extend(unit.strong.iter().cloned());
        }
        let needs = if shared {
            &mut self.asked
        } else {
            &mut self.undefined
        };
        needs.extend(unit.undefined.iter().cloned());
        self.unresolved.extend(
            unit.undefined
                .iter()
                .filter(|s| !self.defined.contains(*s))
                .cloned(),
        );
    }
}

/// The symbols of one object file or shared library, and whether it's a shared library.
fn unit(data: &[u8], file: &Path) -> Result<(Unit, bool), String> {
    use cranelift_object::object::BinaryFormat;
    use cranelift_object::object::read::{Object, ObjectSymbol};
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
    let mut unit = Unit::default();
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
            if !s.is_weak() {
                unit.undefined.insert(name.to_string());
            }
        } else {
            unit.defined.insert(name.to_string());
            if !s.is_weak() {
                unit.strong.insert(name.to_string());
            }
        }
    }
    Ok((unit, shared))
}

/// What the file `input` holds.
fn load(input: &Input) -> Result<Loaded, String> {
    use object::read::archive::ArchiveFile;
    let p = &input.path;
    // (mapped, not read: a library of hundreds of megabytes has a small table of symbols)
    let Some(data) = slean_olean::archive::map_readonly(p) else {
        return match input.named {
            true => Err(format!("{}: cannot be mapped", p.display())),
            false => Ok(Loaded::Ignored),
        };
    };
    if let Ok(archive) = ArchiveFile::parse(&*data) {
        let mut members = Vec::new();
        for m in archive.members() {
            let m = m.map_err(|e| format!("{}: {e}", p.display()))?;
            // A thin archive names its members instead of holding them, by paths from its own directory.
            let held;
            let bytes = if m.is_thin() {
                let name = Path::new(&*String::from_utf8_lossy(m.name())).to_path_buf();
                let path = match name.is_absolute() {
                    true => name,
                    false => p.parent().unwrap_or(Path::new("")).join(name),
                };
                held = slean_olean::archive::map_readonly(&path)
                    .ok_or_else(|| format!("{}: cannot be mapped", path.display()))?;
                &*held
            } else {
                m.data(&*data)
                    .map_err(|e| format!("{}: {e}", p.display()))?
            };
            // An archive's index and string table are members without an object.
            if cranelift_object::object::File::parse(bytes).is_ok() {
                members.push(unit(bytes, p)?.0);
            }
        }
        return Ok(Loaded::Archive(members));
    }
    match unit(&data, p) {
        Ok((unit, true)) => Ok(Loaded::Shared(unit, linked_on_lean(p))),
        Ok((unit, false)) => Ok(Loaded::Object(unit)),
        Err(why) if input.named => Err(why),
        Err(_) => Ok(Loaded::Ignored),
    }
}

/// Whether `name` fits a `--undefined-glob` pattern (`*` and `?`, as the linker reads them).
fn fits(pattern: &str, name: &str) -> bool {
    let (mut p, mut n) = (pattern.as_bytes(), name.as_bytes());
    let (mut star, mut back) = (None, 0usize);
    while !n.is_empty() {
        match p.first() {
            Some(b'*') => {
                p = &p[1..];
                star = Some(p);
                back = n.len();
            }
            Some(b'?') => {
                p = &p[1..];
                n = &n[1..];
            }
            Some(c) if *c == n[0] => {
                p = &p[1..];
                n = &n[1..];
            }
            _ => match star {
                Some(rest) if back > 0 => {
                    p = rest;
                    back -= 1;
                    n = &name.as_bytes()[name.len() - back..];
                }
                _ => return false,
            },
        }
    }
    p.iter().all(|c| *c == b'*')
}

/// The archive members that go into the program now: `lazy` holds, for each name, the members of
/// the archives seen so far that define it, in the order the link gave them. The earliest member
/// defining something nothing in the program yet defines goes in first, again and again, since a
/// member's own needs may be another archive's.
fn pull(
    all: &mut Symbols,
    link: &Link,
    loaded: &[Loaded],
    selected: &mut [Vec<bool>],
    lazy: &FxMap<String, Vec<(usize, usize)>>,
) {
    loop {
        // (a pattern asks for every name it fits that nothing yet defines)
        let patterned: Vec<&(usize, usize)> = match link.patterns.is_empty() {
            true => Vec::new(),
            false => lazy
                .iter()
                .filter(|(name, _)| {
                    !all.defined.contains(*name) && link.patterns.iter().any(|p| fits(p, name))
                })
                .flat_map(|(_, members)| members)
                .collect(),
        };
        let next = all
            .unresolved
            .iter()
            .filter_map(|s| lazy.get(s))
            .flatten()
            .chain(patterned)
            .copied()
            .filter(|&(i, m)| !selected[i][m])
            .min();
        let Some((i, m)) = next else { return };
        selected[i][m] = true;
        let Loaded::Archive(members) = &loaded[i] else {
            unreachable!("only an archive's members are lazy")
        };
        all.add(&members[m], false, true, link.inputs[i].named);
    }
}

/// spec 035 FR10: the symbols of what the linker puts into a program. An archive contributes only the members it
/// pulls in, so a member that nothing needs — a module of a dependency that the program doesn't use, calling
/// Lean's functions — doesn't send the program to `libleanshared`; `--whole-archive` and `-force_load` put in
/// every member.
///
/// The files count in order, as the toolchain's own linker has them (`ld.lld`, which Lake runs directly on
/// Linux and clang runs elsewhere; stock Lean's toolchain bundles the same one). It keeps every archive it has
/// seen and pulls a member in whenever something later needs what it defines, so an archive before the object
/// that needs it still links, and a group changes nothing. What order does decide is who answers a name first:
/// a shared library that defines it before the archive is asked keeps the member out, and one that comes after
/// doesn't. A shared library counts whether the program uses it or not, `--as-needed` included — `ld.lld`
/// still pulls in what its undefined symbols need, and errors on one of them that nothing answers — and its
/// needs pull archive members in as an object's do. (A host linker that searches an archive once, where it
/// stands, refuses the links this reads more of, rather than making a different program of them.)
fn symbols(link: &Link) -> Result<Symbols, String> {
    let loaded: Vec<Loaded> = link.inputs.iter().map(load).collect::<Result<_, _>>()?;
    let mut selected: Vec<Vec<bool>> = loaded
        .iter()
        .map(|l| match l {
            Loaded::Archive(members) => vec![false; members.len()],
            _ => Vec::new(),
        })
        .collect();
    let mut all = Symbols {
        undefined: link.forced.clone(),
        unresolved: link.forced.clone(),
        ..Symbols::default()
    };
    let mut lazy: FxMap<String, Vec<(usize, usize)>> = FxMap::default();
    for (i, file) in loaded.iter().enumerate() {
        match file {
            Loaded::Object(unit) => all.add(unit, false, false, link.inputs[i].named),
            Loaded::Shared(unit, on_lean) => {
                all.on_lean |= *on_lean;
                all.add(unit, true, false, link.inputs[i].named);
            }
            Loaded::Archive(members) if link.inputs[i].whole => {
                for (m, member) in members.iter().enumerate() {
                    selected[i][m] = true;
                    all.add(member, false, true, link.inputs[i].named);
                }
            }
            Loaded::Archive(members) => {
                for (m, member) in members.iter().enumerate() {
                    for name in &member.defined {
                        lazy.entry(name.clone()).or_default().push((i, m));
                    }
                }
            }
            Loaded::Ignored => {}
        }
        pull(&mut all, link, &loaded, &mut selected, &lazy);
    }
    Ok(all)
}

/// The symbols the shared library `path` defines and exports, read once per process (Lake links
/// many executables in one).
pub fn library_symbols(path: &Path) -> Result<Arc<FxSet<String>>, String> {
    use cranelift_object::object::read::{Object, ObjectSymbol};
    static CACHE: Mutex<Option<FxMap<PathBuf, Arc<FxSet<String>>>>> = Mutex::new(None);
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
        let syms: FxSet<String> = f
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
            .get_or_insert_with(FxMap::default)
            .insert(path.to_path_buf(), syms.clone());
        return Ok(syms);
    }
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let cache = cranelift_object::object::read::ReadCache::new(file);
    let f = cranelift_object::object::File::parse(&cache)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    // A Mach-O library's exports are its symbol table's global definitions, named with a leading
    // underscore (spec 035 FR7).
    let syms: FxSet<String> = if f.format() == cranelift_object::object::BinaryFormat::MachO {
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
        .get_or_insert_with(FxMap::default)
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

    /// An archive of the object files `members`, in that order.
    fn archive(path: &Path, members: &[&Path]) {
        let mut out = b"!<arch>\n".to_vec();
        for (i, member) in members.iter().enumerate() {
            let data = std::fs::read(member).unwrap();
            out.extend(
                format!(
                    "{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n",
                    format!("m{i}.o/"),
                    0,
                    0,
                    0,
                    "100644",
                    data.len()
                )
                .bytes(),
            );
            out.extend(&data);
            if data.len() % 2 == 1 {
                out.push(b'\n');
            }
        }
        std::fs::write(path, out).unwrap();
    }

    fn paths(link: &Link) -> Vec<PathBuf> {
        link.inputs.iter().map(|i| i.path.clone()).collect()
    }

    fn linked(args: &[&str]) -> Symbols {
        symbols(&link_inputs(&strs(args), Path::new("/t/lib/lean"))).unwrap()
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
        assert_eq!(
            paths(&link_inputs(&args, Path::new("/t/lib/lean"))),
            [main.clone()]
        );
        let all = linked(&[&main.display().to_string(), &helper.display().to_string()]);
        assert_eq!(
            all.undefined.difference(&all.defined).collect::<Vec<_>>(),
            vec![
                "initialize_Init",
                "initialize_Lean_Elab_Frontend",
                "lean_dec_ref_cold"
            ]
        );
        let names = ["initialize_Helper", "initialize_Main", "l_Helper_f", "main"];
        assert_eq!(all.own.iter().collect::<Vec<_>>(), names);
        // One that `-l` names is looked for in the `-L` directories; a script of the linker's is left to it.
        std::fs::write(d.join("libscript.a"), "INPUT(-lhelper)").unwrap();
        std::fs::copy(&helper, d.join("libhelper.a")).unwrap();
        let dir = d.display().to_string();
        let named = strs(&[
            &main.display().to_string(),
            "-L",
            &dir,
            "-lhelper",
            "-l",
            "script",
            "-lnowhere",
            "-lm",
        ]);
        let found = link_inputs(&named, Path::new("/t/lib/lean"));
        if cfg!(not(windows)) {
            assert_eq!(
                paths(&found),
                [main.clone(), d.join("libhelper.a"), d.join("libscript.a")]
            );
            assert_eq!(paths(&link_inputs(&named, &d)), [main.clone()]);
        }
        let all = symbols(&found).unwrap();
        assert_eq!(all.defined.contains("l_Helper_f"), cfg!(not(windows)));
        assert!(!all.taken.contains("l_Helper_f"));
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR10: an archive gives a program only the members that something in it needs, found again and
    /// again within the archive; a member that nothing needs, calling Lean's functions, is none of the program's.
    /// A whole archive, `-u` and a shared library's needs pull in what they should. The order is the
    /// toolchain's linker's, measured on its `ld.lld`: an archive before what needs it still gives
    /// its members, a group changes nothing, and a shared library defining a name first keeps the
    /// archive's member out.
    #[test]
    fn an_archive_gives_only_the_members_a_program_needs() {
        let d = std::env::temp_dir().join(format!("slean-exe-archive-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let f = |n: &str| d.join(n);
        object(&f("main.o"), &["main"], &["used"]);
        object(&f("used.o"), &["used"], &["helper"]);
        object(&f("helper.o"), &["helper"], &[]);
        object(&f("unused.o"), &["unused"], &["l_Lean_Json_isNull"]);
        archive(
            &f("libcontrol.a"),
            &[&f("unused.o"), &f("helper.o"), &f("used.o")],
        );
        let (main, control, dir) = (
            f("main.o").display().to_string(),
            f("libcontrol.a").display().to_string(),
            d.display().to_string(),
        );
        let wl = format!("-Wl,-L{dir}");
        let mut cases = vec![vec![main.as_str(), control.as_str()]];
        if cfg!(not(windows)) {
            // `-l`, with `-L` before it, after it, and inside `-Wl,`
            cases.push(vec![main.as_str(), "-L", dir.as_str(), "-lcontrol"]);
            cases.push(vec![main.as_str(), "-lcontrol", "-L", dir.as_str()]);
            cases.push(vec![main.as_str(), wl.as_str(), "-lcontrol"]);
        }
        for args in cases {
            let all = linked(&args);
            assert!(
                all.defined.contains("used") && all.defined.contains("helper"),
                "{args:?}"
            );
            assert!(!all.defined.contains("unused"), "{args:?}");
            assert!(!all.undefined.contains("l_Lean_Json_isNull"), "{args:?}");
        }
        // The linker's long options with one dash, which aren't symbols glued to `-u` or `-e`:
        // `-undefined` and `-entry` name one, and the others name none.
        for args in [
            vec![main.as_str(), "-Wl,-undefined,unused", control.as_str()],
            vec![main.as_str(), "-Wl,-undefined=unused", control.as_str()],
            vec![main.as_str(), "-Wl,--undefined-glob=un*", control.as_str()],
            vec![main.as_str(), "-Wl,-entry,unused", control.as_str()],
        ] {
            assert!(linked(&args).defined.contains("unused"), "{args:?}");
        }
        let none = linked(&[
            &main,
            "-Wl,-exclude-libs,ALL",
            "-Wl,-export-dynamic",
            "-Wl,-eh-frame-hdr",
            "-Wl,-unique",
            "-Wl,-lto",
            "-Wl,--init=unused",
            "-Wl,--export-dynamic-symbol=unused",
            &control,
        ]);
        assert!(none.defined.contains("used") && !none.defined.contains("unused"));
        assert_eq!(none.unresolved, BTreeSet::new());
        let force = format!("-Wl,-force_load,{control}");
        for args in [
            vec![
                main.as_str(),
                "-Wl,--whole-archive",
                control.as_str(),
                "-Wl,--no-whole-archive",
            ],
            vec![main.as_str(), force.as_str()],
            vec![
                main.as_str(),
                "-Xlinker",
                "--whole-archive",
                control.as_str(),
                "-Xlinker",
                "--no-whole-archive",
            ],
            vec![main.as_str(), "-Wl,-u,unused", control.as_str()],
            vec![
                main.as_str(),
                "-Wl,--start-group",
                control.as_str(),
                "-Wl,--end-group",
            ],
        ] {
            let all = linked(&args);
            assert!(
                args[1].contains("start-group") || all.undefined.contains("l_Lean_Json_isNull"),
                "{args:?}"
            );
            assert!(all.defined.contains("used"), "{args:?}");
        }
        // The archive before the object that needs it, in a group or not: the same members.
        for args in [
            vec![control.as_str(), main.as_str()],
            vec![
                "-Wl,--start-group",
                control.as_str(),
                main.as_str(),
                "-Wl,--end-group",
            ],
        ] {
            let all = linked(&args);
            assert!(
                all.defined.contains("used") && all.defined.contains("helper"),
                "{args:?}"
            );
            assert!(!all.defined.contains("unused"), "{args:?}");
        }
        #[cfg(unix)]
        {
            object(&f("main2.o"), &["main"], &["foo"]);
            std::fs::write(
                f("shared.c"),
                "int used(void);\nint foo(void) { return used(); }\n",
            )
            .unwrap();
            let shared = f("libshared.so");
            let st = std::process::Command::new("cc")
                .args(["-shared", "-fPIC"])
                .arg(f("shared.c"))
                .arg("-o")
                .arg(&shared)
                .status()
                .unwrap();
            assert!(st.success());
            let (main2, shared) = (
                f("main2.o").display().to_string(),
                shared.display().to_string(),
            );
            // A shared library's needs pull archive members in, on either side of it.
            for args in [
                vec![main2.as_str(), shared.as_str(), control.as_str()],
                vec![main2.as_str(), control.as_str(), shared.as_str()],
            ] {
                let all = linked(&args);
                assert!(
                    all.defined.contains("used") && all.defined.contains("helper"),
                    "{args:?}"
                );
                assert!(!all.defined.contains("unused"), "{args:?}");
            }
            // Order decides who answers a name: the library defines `foo` too, and the archive's
            // `foo` calls Lean's function.
            object(&f("foo.o"), &["foo"], &["l_Lean_Json_isNull"]);
            archive(&f("libfoo.a"), &[&f("foo.o")]);
            let foo = f("libfoo.a").display().to_string();
            let shared_first = linked(&[&main2, &shared, &foo]);
            assert!(!shared_first.undefined.contains("l_Lean_Json_isNull"));
            for args in [
                vec![main2.as_str(), foo.as_str(), shared.as_str()],
                vec![foo.as_str(), main2.as_str(), shared.as_str()],
            ] {
                assert!(
                    linked(&args).undefined.contains("l_Lean_Json_isNull"),
                    "{args:?}"
                );
            }
        }
        #[cfg(unix)]
        {
            let st = std::process::Command::new("ar")
                .args(["rcs", "--thin"])
                .arg(f("libthin.a"))
                .args([f("unused.o"), f("helper.o"), f("used.o")])
                .status()
                .unwrap();
            assert!(st.success());
            let all = linked(&[&main, &f("libthin.a").display().to_string()]);
            assert!(all.defined.contains("used") && !all.defined.contains("unused"));
        }
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 015 FR80: a program is not linked with what slean's object code calls by a weak reference.
    #[test]
    fn a_program_has_no_function_that_sleans_objects_call() {
        let d = std::env::temp_dir().join(format!("slean-fr80-{}", std::process::id()));
        let (lean, o) = (d.join("lib").join("lean"), d.join("program.o"));
        std::fs::create_dir_all(&lean).unwrap();
        std::fs::write(lean.join(SHARED), b"").unwrap();
        object(&o, &["main", "slean_ir_throw"], &[]);
        let (lean, o) = (lean.display().to_string(), o.display().to_string());
        let why = plan(&strs(&[&o, "-o", "program", "-L", &lean, STATIC_MARK])).unwrap_err();
        assert!(
            why.starts_with("multiple definition of `slean_ir_throw': "),
            "{why}"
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

    /// spec 031 FR126: a program lacks what the loader will not find for it: its shim, once it is not
    /// beside it, and `libleanshared`, once the toolchain its run path names is gone; copied with
    /// its shims it lacks nothing. A program that needs neither, a script and a missing file lack
    /// nothing, and one that finds `libleanshared` by other means than such a run path is left alone.
    #[cfg(unix)]
    #[test]
    fn a_program_lacks_the_libraries_it_does_not_find() {
        let d = std::env::temp_dir().join(format!("slean-exe-lacks-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (bin, lib) = (d.join("bin"), d.join("tc/lib/lean"));
        for dir in [&bin, &lib, &d.join("copy")] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let cc = |args: &[&str]| {
            let st = std::process::Command::new("cc")
                .args(args)
                .current_dir(&d)
                .status();
            assert!(st.unwrap().success(), "cc {args:?}");
        };
        std::fs::write(d.join("lib.c"), "int f(void) { return 0; }\n").unwrap();
        std::fs::write(d.join("shim.c"), "int g(void) { return 0; }\n").unwrap();
        std::fs::write(
            d.join("main.c"),
            "int f(void); int g(void);\nint main(void) { return f() + g(); }\n",
        )
        .unwrap();
        std::fs::write(d.join("plain.c"), "int main(void) { return 0; }\n").unwrap();
        std::fs::write(
            d.join("own.c"),
            "int f(void);\nint main(void) { return f(); }\n",
        )
        .unwrap();
        let shim = format!("SleanExeShim_ab{}", std::env::consts::DLL_SUFFIX);
        let (named, own_dir) = if cfg!(target_vendor = "apple") {
            ("-Wl,-install_name,@rpath/", "-Wl,-rpath,@loader_path")
        } else {
            ("-Wl,-soname,", "-Wl,-rpath,$ORIGIN")
        };
        let (shared, beside) = (format!("tc/lib/lean/{SHARED}"), format!("bin/{shim}"));
        cc(&[
            "-shared",
            "-fPIC",
            "lib.c",
            "-o",
            &shared,
            &format!("{named}{SHARED}"),
        ]);
        cc(&[
            "-shared",
            "-fPIC",
            "shim.c",
            "-o",
            &beside,
            &format!("{named}{shim}"),
        ]);
        let toolchain = format!("-Wl,-rpath,{}", lib.display());
        cc(&[
            "main.c", "-o", "bin/w", &shared, &beside, &toolchain, own_dir,
        ]);
        cc(&["plain.c", "-o", "bin/plain"]);
        cc(&["own.c", "-o", "bin/own", &shared]);
        std::fs::write(bin.join("script"), "#!/bin/sh\n").unwrap();

        let program = bin.join("w");
        assert_eq!(lacks(&program), None);
        for other in ["plain", "own", "script", "missing"] {
            assert_eq!(lacks(&bin.join(other)), None, "{other}");
        }
        // Copied alone, and with its shims.
        let copy = d.join("copy/w");
        std::fs::copy(&program, &copy).unwrap();
        assert_eq!(lacks(&copy), Some(d.join("copy").join(&shim)));
        copy_shims(&program, &d.join("copy")).unwrap();
        assert_eq!(lacks(&copy), None);
        assert!(
            std::process::Command::new(&copy)
                .status()
                .unwrap()
                .success()
        );
        // Its shim gone from beside it, then its toolchain.
        std::fs::remove_file(bin.join(&shim)).unwrap();
        assert_eq!(lacks(&program), Some(bin.join(&shim)));
        std::fs::rename(d.join("tc"), d.join("moved")).unwrap();
        assert_eq!(lacks(&copy), Some(lib.join(SHARED)));
        std::fs::remove_dir_all(&d).unwrap();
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
