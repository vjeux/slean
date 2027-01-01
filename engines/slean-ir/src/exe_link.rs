//! spec 035 FR10: how a program that Lean's compiler compiled links against slean's toolchain
//! (Lake's `compileExe`, leanc). Lean's static linker flags, slean's
//! on Linux, link it on Lean's `Init` and `Std` over slean's runtime (`libslean_rt_static.a`): a
//! self-contained executable. A program that needs more of Lean gets the parts of slean's library that it uses, in one object file made for
//! this link (spec 035 FR51: [`crate::parts`]); or, where the toolchain has none in parts, or something outside of the program asks for
//! Lean's functions by their names, it links against slean's `libleanshared`
//! instead, which holds Lean, Lake and the process's one runtime. That's one whose objects import Lean or Lake
//! (they call a module initializer `initialize_Lean…` or `initialize_Lake…` none of them defines, or
//! `lean_initialize`), one whose C, in an object or in a library, calls a function of Lean's modules by its
//! symbol, and one with a library that is linked against `libleanshared` itself. Lean's
//! compiler lets user code call compiled-only functions of Lean's modules (specializations, private
//! helpers) that slean's Rust ports never define: those come from the program's shim, compiled from
//! the toolchain's IR for this link ([`crate::jit::shim`]): on Linux it's within the program, and else a library that the
//! executable needs beside it.

pub mod bundled;
/// What a command of the C compiler's says.
mod driver;
/// What the linker leaves of a program.
mod kept;
/// What a host's linker and libraries may lack of stock Lean's.
mod owed;
mod unwinder;

use crate::code::{FxMap, FxSet};
use crate::name::Name;
use driver::Command;
use slean_base::sync::{Arc, Mutex};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::path::{Path, PathBuf};

/// The argument that marks slean's static linker flags ([`crate::leanc::LEANC_STATIC_LINKER_FLAGS`]).
const STATIC_MARK: &str = "-lslean_rt_static";

/// The static flags' libraries, which a program on the shared library links from it instead.
const STATIC_LIBS: &[&str] = &["-lStd", "-lInit", STATIC_MARK];

/// The shared library, in the toolchain's `lib/lean` (`.dylib` on macOS, spec 035 FR7; on Windows
/// an import library, the DLLs themselves in the toolchain's `bin`).
const SHARED: &str = if cfg!(target_vendor = "apple") {
    "libleanshared.dylib"
} else if cfg!(windows) {
    "libleanshared.dll.a"
} else {
    "libleanshared.so"
};

/// spec 035 FR10 on Windows: slean's six DLLs by the names of official Lean's (in the toolchain's `bin`: the main one holds the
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

/// What tells the C compiler of the toolchain `root` for Windows that its system is there, as `leanc`'s line for a program does (spec 035 FR11). It takes that of a MinGW
/// whose `gcc` is on the `PATH` otherwise, and what slean links of its own code alone would be another file on each machine.
fn its_own_system(root: &str) -> Vec<String> {
    ["--sysroot", root, "-L"]
        .map(String::from)
        .into_iter()
        .chain([format!("{root}/lib")])
        .collect()
}

/// The symbols that slean's DLLs have code or a value for, together (spec 035 FR10 on Windows), from the toolchain's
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
        let bytes = whole(&path)?;
        let archive = object::read::archive::ArchiveFile::parse(&bytes[..]).map_err(|e| why(&e))?;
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

/// Whether a program has its shim within it: its link gets the shim's objects. (On other systems it's a library beside the program.)
const WITHIN: bool = cfg!(target_os = "linux");

/// What a link has to say other than it does to make its program on slean's toolchain.
struct Change {
    /// The static flags' libraries go.
    not_static: bool,
    /// What comes before Lean's shared libraries, wherever these are named: what's in both is taken from this.
    before: Vec<String>,
    /// What comes after its arguments.
    more: Vec<String>,
    /// Whether that has slean's own code in it, which calls an unwinder (spec 035 FR45).
    unwinds: bool,
}

impl Change {
    fn of(&self, args: &[String]) -> Vec<String> {
        let goes = |a: &String| self.not_static && STATIC_LIBS.contains(&a.as_str());
        let mut args: Vec<String> = args.iter().filter(|a| !goes(a)).cloned().collect();
        if self.not_static {
            drop_empty_groups(&mut args);
        }
        let is_leans = |a: &String| WINDOWS_DLLS.iter().any(|(_, l)| l == a);
        match args.iter().position(is_leans) {
            Some(at) => drop(args.splice(at..at, self.before.iter().cloned())),
            None => with_files(&mut args, &self.before),
        }
        with_files(&mut args, &self.more);
        args
    }
}

/// The command `args` with the objects and options `more` behind it.
fn with_files<S: Into<String> + Clone>(args: &mut Vec<String>, more: &[S]) {
    if Command::read(args).ends_in_a_language() {
        args.extend(["-x", "none"].map(String::from));
    }
    args.extend(more.iter().cloned().map(Into::into));
}

/// Whether the library that `-l` names `name` is one of C's own, or one that Lean's own flags name.
fn is_of_c(name: &str) -> bool {
    // (On Linux some are scripts of the linker's. A Mac has them all in one, and no file for each.)
    const OF_C: [&str; 4] = ["c", "dl", "m", "pthread"];
    if OF_C.contains(&name) {
        return true;
    }
    let flags = crate::leanc::LEANC_STATIC_LINKER_FLAGS.split(' ');
    let mut libraries = flags.filter_map(|flag| flag.strip_prefix("-l"));
    libraries.any(|library| library == name)
}

/// spec 035 FR46: whether a program may have a `main` though none of the files that its link reads defines one: a library of the system's
/// does (gtest has one), or what a file defines can't be seen (gcc's `-flto` leaves an object without its names).
fn may_have_a_main(cc: &str, link: &Link, loaded: &[Loaded]) -> Result<bool, String> {
    let may = |unit: &Unit| {
        ["main", "__gnu_lto_slim"]
            .iter()
            .any(|s| unit.defined.contains(*s))
    };
    let may = |file: &Loaded| match file {
        Loaded::Object(unit) | Loaded::Shared(unit, _) => may(unit),
        Loaded::Archive(members) => members.iter().any(may),
        Loaded::Other => true,
    };
    if loaded.iter().any(may) {
        return Ok(true);
    }
    // (the C library's own have none)
    for library in link.elsewhere.iter().filter(|l| !is_of_c(&l.name)) {
        let mut found = None;
        for file in &library.files {
            if found.is_none() {
                found = self::found(cc, &[], file)?;
            }
        }
        if found.is_none_or(|file| may(&load(&file))) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// spec 035 FR46: the object file, in a directory of this link's (`made`), of the module `LeanExport`, whose `main` stock Lean's
/// static flags give a program that has none: they end in `-lLeanExport`. `None` where the toolchain has no such module: before 4.35.
fn leanexport(lib_dir: &Path, made: &mut Option<Made>) -> Result<Option<String>, String> {
    let module = Name::from(slean_base::name!("LeanExport"));
    let search = &[lib_dir.to_path_buf()][..];
    if !crate::fileenv::FileEnv::has_module(search, &module) {
        return Ok(None);
    }
    let object = Made::of(made)?.join("LeanExport.o");
    crate::exe_object::module_object(&module, search, &object, None)?;
    Ok(Some(object.display().to_string()))
}

/// What the link `args` (the C compiler driver's, its response files read) of a program has to say other than it does: nothing,
/// unless it carries slean's static flags and the program needs what the libraries they name lack; then it gets an object with the parts
/// of slean's library that it uses (spec 035 FR51, in a directory of this link's, `made`), or it's on
/// `libleanshared` (found with the `-L` that names the toolchain's `lib/lean`, which the executable
/// keeps as its run path). Either way with the program's shim when it calls functions the
/// library lacks: on Linux within the program, whose link gets the objects, and else beside
/// the output. An executable linked against `libleanshared` by its own flags (`leanc
/// -leanshared`, Lean's compile tests) gets the shim it needs too.
fn change(
    args: &[String],
    lib_dir: &Path,
    (link, loaded, symbols): (&Link, &[Loaded], Symbols),
    made: &mut Option<Made>,
) -> Result<Option<Change>, String> {
    let static_flags = args.iter().any(|a| a == STATIC_MARK);
    let shared = lib_dir.join(SHARED);
    let Symbols {
        undefined,
        asked,
        weak,
        defined,
        taken,
        own,
        on_lean,
        files,
        ..
    } = symbols;
    if let Some(s) = OWN_WEAK.iter().find(|s| own.contains(**s)) {
        return Err(format!(
            "multiple definition of `{s}': the program's, and that of slean"
        ));
    }
    let mut needed: Vec<String> = undefined.difference(&defined).cloned().collect();
    let lib: Arc<FxSet<String>> = if cfg!(windows) {
        Arc::new(windows_library_symbols(lib_dir)?)
    } else {
        library_symbols(&shared)?
    };
    // The toolchain's IR: its `lib/lean`'s module files, or a release's package pack holding
    // them, read module by module (spec 015 FR34, spec 017 FR56).
    let search = &[lib_dir.to_path_buf()][..];
    if static_flags && !on_lean {
        // A program that needs nothing of Lean's beyond the static libraries links as it is. (One that imports
        // Lean needs `lean_initialize` and the initializers of its modules. A function that C calls by its symbol
        // is looked for in all of Lean's modules: nothing says which one it's of.)
        let there = static_symbols(lib_dir)?;
        let of_lean =
            |s: &&String| (["l_", "lean_", "initialize_"].iter()).any(|p| s.starts_with(p));
        let beyond = |of: &mut dyn Iterator<Item = &String>| -> BTreeSet<String> {
            let of = of.filter(|s| of_lean(s) && !there.contains(*s));
            of.cloned().collect()
        };
        let of_leans = |names: &BTreeSet<String>| {
            let has = names.iter().any(|s| lib.contains(s));
            Ok::<_, String>(has || !crate::jit::shim::of_leans(names, search)?.is_empty())
        };
        let its = beyond(&mut needed.iter());
        // (what only a function needs that the linker throws out isn't needed)
        let kept = || {
            let files = (link, loaded, &files[..]);
            kept::refers_to(&Command::read(args), files, &its)
        };
        if !of_leans(&beyond(&mut asked.difference(&defined)))? && !(of_leans(&its)? && kept()) {
            if cfg!(target_vendor = "apple") {
                refuses_twice(lib_dir, link, (loaded, &files))?;
            }
            return Ok(None);
        }
    }
    // (a library may ask for other libraries' functions too, which the loader finds)
    let asked: BTreeSet<String> = asked.difference(&defined).cloned().collect();
    let beyond = asked.iter().filter(|s| !lib.contains(*s));
    needed.extend(crate::jit::shim::of_leans(
        &beyond.cloned().collect(),
        search,
    )?);
    let modules = crate::jit::shim::defined_twice(&needed, taken.iter(), search)?;
    let modules = modules
        .into_iter()
        .map(|(s, m)| (s, format!("{m}, which it imports")));
    // The runtime's functions, and what the library exports: a program that imports Lean links them all.
    let runtime = own.iter().filter(|s| {
        (s.starts_with("lean_") || s.starts_with("slean_")) && !A_PROGRAMS_OWN.contains(&s.as_str())
    });
    let runtime = (runtime.filter(|s| lib.contains(*s))).map(|s| (s.clone(), "Lean".to_string()));
    let twice: BTreeSet<(String, String)> = modules.chain(runtime).collect();
    if !twice.is_empty() {
        let each = twice.iter().map(|(s, whose)| {
            format!("multiple definition of `{s}': the program's, and that of {whose}")
        });
        return Err(each.collect::<Vec<_>>().join("\n"));
    }
    let has = |s: &str| lib.contains(s) || defined.contains(s);
    let lacks = |s: &String| (s.starts_with("l_") || s.starts_with("initialize_")) && !has(s);
    let lacks = needed.iter().any(lacks);
    let exe = Command::read(args).writes();
    let what = exe.display().to_string();
    let (mut before, mut more) = (Vec::new(), Vec::new());
    // spec 035 FR51: a program that nothing outside of it asks for Lean's functions by name has what it uses of slean's library within it.
    let library = match static_flags && !on_lean && !exports(args) {
        true => crate::parts::take::Library::of(lib_dir)?,
        false => None,
    };
    if let Some(library) = library {
        let parts = library.parts();
        let dir = Made::of(made)?;
        let mut wanted: BTreeSet<String> = needed.iter().cloned().collect();
        if lacks {
            let has = |s: &str| parts.gives(s) || defined.contains(s);
            let dir = dir.join("shim");
            let shim = crate::jit::shim::within_a_program(&needed, &what, search, &has, &dir)?;
            for object in &shim {
                if let Loaded::Object(unit) = load(object) {
                    wanted.extend(unit.undefined);
                    wanted.extend(unit.weak);
                }
            }
            more.extend(shim.iter().map(|object| object.display().to_string()));
        }
        // (what a shared library asks for the linker gives it, once the program has it. And what's used where it's there is there, as in a
        // program on the library: nobody would miss it as it's linked.)
        wanted.extend(asked);
        wanted.extend(weak);
        wanted.retain(|name| parts.gives(name) && !defined.contains(name));
        let object = dir.join("lean.o");
        parts.take(&wanted, &object)?;
        more.push(object.display().to_string());
        // (macOS has the C++ library itself, and C's compiler names it for C++ alone. The others have it in the parts.)
        let cxx = "-lc++".to_string();
        if cfg!(target_vendor = "apple") && !args.contains(&cxx) {
            more.push(cxx);
        }
        return Ok(Some(Change {
            not_static: true,
            before: Vec::new(),
            more,
            unwinds: true,
        }));
    }
    // (before the library: some compilers' linkers leave out one that nothing before it needs)
    if lacks && WITHIN {
        let dir = Made::of(made)?.join("shim");
        let shim = crate::jit::shim::within_a_program(&needed, &what, search, &has, &dir)?;
        more.extend(shim.iter().map(|object| object.display().to_string()));
    }
    if static_flags {
        more.extend(shared_link_flags(
            &lib_dir.display().to_string(),
            cfg!(windows),
        ));
    } else if cfg!(windows) {
        // `-lleanshared` alone names one of the six import libraries
        let libs = WINDOWS_DLLS.iter().map(|(_, l)| l.to_string());
        more.extend(libs.filter(|l| !args.contains(l)));
    } else if !more.is_empty() {
        more.push("-lleanshared".to_string());
    }
    if lacks && !WITHIN {
        let exe_dir = match exe.parent() {
            Some(d) if !d.as_os_str().is_empty() => d.to_path_buf(),
            _ => PathBuf::from("."),
        };
        // On Windows the shim links against slean's DLLs through their import libraries.
        let link = if cfg!(windows) {
            let root = lib_dir.ancestors().nth(2).unwrap_or(lib_dir);
            let own = its_own_system(&root.display().to_string());
            [own, shared_link_flags(&lib_dir.display().to_string(), true)].concat()
        } else {
            vec![]
        };
        let shim = crate::jit::shim::build_exe_shim(&needed, &what, search, &exe_dir, &has, &link)?;
        if let Some(shim) = shim {
            if cfg!(windows) {
                // (Windows finds the DLL beside the executable. Lean's have its names, too: those lead to code that isn't compiled for the program.)
                before.push(
                    crate::jit::shim::import_library(&shim)
                        .display()
                        .to_string(),
                );
            } else {
                // ld64 names a library by its install name (`@rpath/<file>`), found beside the
                // executable (spec 035 FR7).
                more.extend([
                    shim.display().to_string(),
                    "-Wl,-rpath,@loader_path".to_string(),
                ]);
            }
        }
    }
    // spec 035 FR10: the run path goes before `LD_LIBRARY_PATH`, which names the other toolchain's library in `lake env` of a
    // package of stock Lean's. (`lld` writes one that goes after it unless it's told so, as GNU `ld` does on some systems. A
    // package that asks for that one gets it.)
    let asks_for_the_other = || args.iter().any(|a| a.contains("--enable-new-dtags"));
    let has_run_path = more.iter().any(|a| a.starts_with("-Wl,-rpath,"));
    if cfg!(target_os = "linux") && has_run_path && !asks_for_the_other() {
        more.push("-Wl,--disable-new-dtags".to_string());
    }
    Ok(Some(Change {
        not_static: static_flags,
        before,
        more,
        unwinds: false,
    }))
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
/// of the program is: whole or not at all, as another copy may be putting the same one there.
pub fn copy_shims(program: &Path, dir: &Path) -> Result<(), String> {
    for lib in loads(program).0 {
        let to = dir.join(&lib);
        if lib.starts_with(crate::jit::shim::EXE_SHIM) && !slean_base::observe::is_file(&to) {
            let from = program.with_file_name(&lib);
            slean_base::observe::mutate("write", &to);
            let copy = |part: &Path| std::fs::copy(&from, part).map(|_| ());
            slean_base::replace::replace_with(&to, copy)
                .map_err(|e| format!("{} -> {}: {e}", from.display(), to.display()))?;
        }
    }
    Ok(())
}

/// spec 035 FR33: the functions of Lean's that a program may have one of its own for, as in stock Lean, whose linker then leaves out the
/// archive member that has Lean's. Nothing in Lean's library calls them, and slean's calls its own. (What Lean's own code calls would
/// be the program's there with stock Lean, and wouldn't with slean: such a link is an error.)
const A_PROGRAMS_OWN: [&str; 2] = ["lean_initialize", "lean_main"];

/// Whether the link `args` makes a program that gives names of its own to the libraries that it loads, and to whoever looks them up in it, as
/// Lake's `supportInterpreter` has it do.
fn exports(args: &[String]) -> bool {
    let words = args.iter().flat_map(|a| match a.strip_prefix("-Wl,") {
        Some(options) => options.split(',').collect(),
        None => vec![a.as_str()],
    });
    let options = ["export-dynamic", "dynamic-list", "version-script"];
    words.into_iter().any(|word| {
        let long = word.trim_start_matches('-');
        ["-rdynamic", "-E"].contains(&word)
            || word.starts_with('-') && options.iter().any(|o| long.starts_with(o))
    })
}

/// spec 015 FR80: what slean's object code calls where it is there and Lean's runtime lacks, by weak
/// references: no function of a program's or a library's may take the name.
const OWN_WEAK: [&str; 2] = ["lean_add_heartbeats", "slean_ir_throw"];

/// A directory of this link's alone, for what it needs while it runs.
struct Made(PathBuf);

impl Made {
    /// The directory `made`, which is made where it isn't yet.
    fn of(made: &mut Option<Made>) -> Result<&Path, String> {
        if made.is_none() {
            *made = Some(Made::new()?);
        }
        Ok(&made.as_ref().expect("made for it").0)
    }

    fn new() -> Result<Made, String> {
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt as _;
            builder.mode(0o700);
        }
        loop {
            let name = format!("slean-link-{}", crate::jit::aot::unique_tag());
            let dir = slean_base::env::temp_dir().join(name);
            match builder.create(&dir) {
                Ok(()) => return Ok(Made(dir)),
                // (a process of this one's number was stopped)
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(e) => return Err(format!("{}: {e}", dir.display())),
            }
        }
    }
}

impl Drop for Made {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A command as slean's toolchain runs it ([`planned`]).
pub struct Planned {
    /// The C compiler's arguments.
    pub args: Vec<String>,
    /// Whether some of them were in a response file.
    from_a_file: bool,
    /// Files of theirs, the objects of a program's shim among them, which go when this goes.
    made: Option<Made>,
    /// What the link is owed of stock Lean's (spec 035 FR44).
    owed: owed::Owed,
    /// Why what it links may find no unwinder (spec 035 FR45).
    no_unwinder: Option<String>,
}

impl Planned {
    /// What's to be said besides when the command doesn't end well, which `asked` runs by `cc`.
    pub fn when_it_fails(&self, cc: &str, asked: bundled::Asked<'_>) -> Option<String> {
        let known = self.owed.when_it_fails().or(self.no_unwinder.as_deref());
        known
            .map(str::to_string)
            .or_else(|| bundled::of_a_link(cc, &self.args, asked))
    }

    /// spec 035 FR45: the link by `cc`, with an unwinder where nobody names one and slean's static runtime or its `own` code needs
    /// one. `all`: its arguments, the response files read.
    fn with_an_unwinder(mut self, cc: &str, all: &[String], own: &unwinder::Own) -> Planned {
        match unwinder::missing(cc, all, own) {
            Ok(mut missing) => self.args.append(&mut missing),
            Err(why) => self.no_unwinder = Some(why),
        }
        self
    }

    /// The command ended well: an error where what it made is wrong all the same.
    pub fn made(&self) -> Result<(), String> {
        self.owed.made()
    }

    /// The arguments for a command line. That has an end, so they go into a response file again where some were in one.
    pub fn command_line(&self) -> Result<Vec<String>, String> {
        let Some(made) = self.made.as_ref().filter(|_| self.from_a_file) else {
            return Ok(self.args.clone());
        };
        let file = made.0.join("args");
        std::fs::write(&file, slean_base::response::text(&self.args))
            .map_err(|e| format!("{}: {e}", file.display()))?;
        Ok(vec![format!("@{}", file.display())])
    }
}

/// The file of the library `name` (`libssl.so`), which a link by `cc` finds that looks in `dirs`, too. An error where the compiler can't be asked.
fn found(cc: &str, dirs: &[PathBuf], name: &str) -> Result<Option<PathBuf>, String> {
    let named = dirs.iter().map(|d| d.join(name)).find(|p| p.is_file());
    if named.is_some() {
        return Ok(named);
    }
    let mut asked = std::process::Command::new(cc);
    let says = slean_base::asked::answer(asked.arg(format!("-print-file-name={name}")))?;
    let file = PathBuf::from(String::from_utf8_lossy(&says.stdout).trim());
    Ok(file.is_absolute().then_some(file))
}

/// spec 035 FR43: what the C compiler `cc` is told besides the command `args` ([`Planned::args`]) of a program's link, so that `lld`
/// links it, stock Lean's linker. Nothing on another system than Linux; where `args` name a linker, or give one a script; where
/// `LEAN_CC` names the compiler, be it the host's; where `cc` is the toolchain's own; where the host's ([`crate::leanc::host_cc`])
/// finds no `lld` or an old one, or has a script for its own linker ([`own_linker_is_a_script`]); and where the command has a source
/// left to read, which is read once. Whoever runs it so runs it as it was where it doesn't end well: an `lld` can refuse what the
/// compiler's own linker takes. An error where the compiler can't be asked.
pub fn by_lld(
    cc: &str,
    args: &[String],
    getenv: &dyn Fn(&str) -> Option<String>,
) -> Result<&'static [&'static str], String> {
    const LLD: &[&str] = &["-fuse-ld=lld"];
    /// The oldest that slean's objects were linked by.
    const FROM: u32 = 17;
    static VERSIONS: Mutex<Option<FxMap<String, Option<u32>>>> = Mutex::new(None);
    let all = driver::expanded(args);
    let command = Command::read(&all);
    if !cfg!(target_os = "linux")
        || getenv("LEAN_CC").is_some()
        || cc != crate::leanc::host_cc(getenv)
        || !command.links_a_program()
        || !command.sources().is_empty()
        || command.names_a_linker()
    {
        return Ok(&[]);
    }
    let known = |all: &mut Option<FxMap<_, _>>| all.get_or_insert_default().get(cc).copied();
    let version = known(&mut VERSIONS.lock().unwrap());
    let version = match version {
        Some(version) => version,
        // (asked without the lock: `with_room`)
        None => {
            let mut asked = std::process::Command::new(cc);
            let says = slean_base::asked::answer(asked.args(LLD).arg("-Wl,--version"))?;
            let version = match lld_version(&String::from_utf8_lossy(&says.stdout)) {
                Some(version) if !own_linker_is_a_script(cc, getenv)? => Some(version),
                _ => None,
            };
            let mut versions = VERSIONS.lock().unwrap();
            versions
                .get_or_insert_default()
                .insert(cc.to_string(), version);
            version
        }
    };
    Ok(match version.is_some_and(|v| v >= FROM) {
        true => LLD,
        false => &[],
    })
}

/// Whether the compiler `cc` runs a script where others have their linker: NixOS's tells the linker where the libraries are that a
/// program needs as it starts, and would tell `lld` nothing.
fn own_linker_is_a_script(
    cc: &str,
    getenv: &dyn Fn(&str) -> Option<String>,
) -> Result<bool, String> {
    use std::io::Read as _;
    let mut asked = std::process::Command::new(cc);
    let says = slean_base::asked::answer(asked.arg("-print-prog-name=ld"))?;
    let own = String::from_utf8_lossy(&says.stdout).trim().to_string();
    // (a compiler with none of its own says the name alone)
    let own = match own.contains('/') {
        true => Some(PathBuf::from(own)),
        false => crate::leanc::on_path("ld", getenv),
    };
    let mut begins = [0; 2];
    let file = own.and_then(|own| std::fs::File::open(own).ok());
    Ok(file.is_some_and(|mut f| f.read_exact(&mut begins).is_ok() && &begins == b"#!"))
}

/// The first number of the version that `lld` says it has: `LLD 21.1.8 (compatible with GNU linkers)`, where a distributor may have
/// its name before that.
fn lld_version(says: &str) -> Option<u32> {
    let (_, version) = says.lines().next()?.split_once("LLD ")?;
    let first = version.split(|c: char| !c.is_ascii_digit()).next()?;
    first.parse().ok()
}

/// Why a command isn't run.
pub enum Stopped<E> {
    /// What's to be said.
    Why(String),
    /// A source of its doesn't compile, the first of which gave this.
    Compiling(E),
}

impl<E> From<String> for Stopped<E> {
    fn from(why: String) -> Self {
        Stopped::Why(why)
    }
}

/// spec 017 FR77: whether the C compiler that's given `args` makes one file with them, in which and beside which nobody looks for its name
/// ([`Command::is_of_one_file`]).
pub fn is_of_one_file(args: &[String]) -> bool {
    Command::read(&driver::expanded(args)).is_of_one_file()
}

/// spec 035 FR10, FR41: the command `args` of the C compiler as slean's toolchain runs it: one that links a program over Lean's
/// static or shared flags, linked on what the program needs ([`change`]), any other as it is. What a program needs is read
/// from object files, so the command's sources are compiled first, by `compile`, which runs the C compiler with the
/// arguments that it's given, and their objects linked. But where the compiler was asked for more than objects
/// ([`Command::writes_more`]), its command keeps its sources, and `compile` is quiet (`true`): it only shows the needs, and
/// what's wrong with a source, the command says.
///
/// spec 035 FR44: a program and a shared library get what stock Lean's linker and line give their C and C++ code besides
/// ([`owed::Owed`]), as `cc` finds it.
///
/// spec 035 FR45: and what is linked with slean's static runtime an unwinder, where `cc` names none ([`unwinder`]).
///
/// spec 035 FR46: a program that nobody gives a `main` gets the one that stock Lean's line has at its end ([`leanexport`]).
pub fn planned<E>(
    cc: &str,
    args: &[String],
    compile: &mut dyn FnMut(Vec<String>, bool) -> Result<(), E>,
) -> Result<Planned, Stopped<E>> {
    let all = driver::expanded(args);
    let command = Command::read(&all);
    let on_leans = all.iter().any(|a| a == STATIC_MARK || a == "-lleanshared");
    let root = on_leans.then(|| root_with_a_header(&all)).flatten();
    let includes = root.map_or(Vec::new(), |root| command.includes(&root));
    let as_it_is = || Planned {
        args: [args, &includes].concat(),
        from_a_file: false,
        made: None,
        owed: owed::Owed::default(),
        no_unwinder: None,
    };
    let (sources, quiet) = (command.sources(), command.writes_more());
    // (a source that isn't there, the command says; and of any other file, the linker)
    let is_there = |s: &driver::Source| all[s.at] == "-" || Path::new(&all[s.at]).exists();
    let library = !command.links_a_program();
    if !on_leans || !sources.iter().all(is_there) {
        return Ok(as_it_is());
    }
    if library && !command.links_a_library() {
        return Ok(as_it_is());
    }
    if library && !may_be_owed(&all, &command) {
        return Ok(as_it_is().with_an_unwinder(cc, &all, &unwinder::Own::default()));
    }
    let mut made = None;
    if !sources.is_empty() || all != args {
        made = Some(Made::new()?);
    }
    let file = |name: String| made.as_ref().expect("made for it").0.join(name);
    let (mut objects, mut failed) = (Vec::new(), None);
    for (i, source) in sources.iter().enumerate() {
        let object = file(format!("{i}.o"));
        // (standard input is read once)
        let is_seen = !quiet || all[source.at] != "-";
        match is_seen.then(|| compile(command.compiles(source, &object, &includes), quiet)) {
            None => return Ok(as_it_is()),
            Some(Err(_)) if quiet => return Ok(as_it_is()),
            // (the compiler goes on with the next one, too)
            Some(Err(e)) => failed = failed.or(Some(e)),
            Some(Ok(())) => {}
        }
        objects.push(object);
    }
    if let Some(e) = failed {
        return Err(Stopped::Compiling(e));
    }
    let mut of_objects = command.of_objects(&sources, &objects);
    let mut linked = match quiet {
        true => [&all[..], &includes].concat(),
        false => of_objects.clone(),
    };
    let Some(lib_dir) = lean_lib_dir(&of_objects) else {
        return Ok(Planned {
            args: linked,
            from_a_file: all != args,
            made,
            owed: owed::Owed::default(),
            no_unwinder: None,
        });
    };
    let read = |args: &[String]| {
        let mut link = link_inputs(args, &lib_dir, !library);
        let mut loaded = link.load();
        let mut all = symbols(&link, &loaded);
        // (a program calls the initializer of a module that nobody here has: a library with it may be where the compiler alone looks, or
        // where only the linker finds it, and then nobody knows what that needs of Lean's)
        let search = &[lib_dir.clone()][..];
        let mut lacks_one = !library && all.calls_a_module_besides(search);
        if lacks_one && link.finds(cc)? {
            loaded = link.load();
            all = symbols(&link, &loaded);
            lacks_one = all.calls_a_module_besides(search);
        }
        all.on_lean |= lacks_one;
        Ok::<_, String>((link, loaded, all))
    };
    let (mut link, mut loaded, mut symbols) = read(&of_objects)?;
    if symbols.unresolved.contains("main")
        && of_objects.iter().any(|a| a == STATIC_MARK)
        && !may_have_a_main(cc, &link, &loaded)?
        && let Some(object) = leanexport(&lib_dir, &mut made)?
    {
        for args in [&mut of_objects, &mut linked] {
            with_files(args, &[&object]);
        }
        (link, loaded, symbols) = read(&of_objects)?;
    }
    let output = library.then(|| command.writes());
    let owed = owed::Owed::of(cc, &of_objects, (&link, &loaded, &symbols), output)?;
    let mut own = unwinder::Own::of(&link, &loaded, &symbols);
    let change = match library {
        true => None,
        false => change(&of_objects, &lib_dir, (&link, &loaded, symbols), &mut made)?,
    };
    owed.put_into(&mut linked, &lib_dir);
    let in_parts = change.as_ref().is_some_and(|c| c.unwinds);
    let args_now = change.map_or(linked.clone(), |c| c.of(&linked));
    if !library && (in_parts || args_now.iter().any(|a| a == STATIC_MARK)) {
        own.with_sleans(cc, owed.has_a_library())?;
    }
    let planned = Planned {
        args: args_now.clone(),
        from_a_file: all != args,
        made,
        owed,
        no_unwinder: None,
    };
    Ok(planned.with_an_unwinder(cc, &args_now, &own))
}

/// Whether the command of a shared library has a file that spec 035 FR44 is about: an archive, C++, or an object that isn't a
/// module's. (Those of its modules alone are many, and aren't read.)
fn may_be_owed(all: &[String], command: &Command) -> bool {
    let named = |a: &String| !a.starts_with('-') && Path::new(a).is_file();
    let sources: Vec<usize> = command.sources().iter().map(|s| s.at).collect();
    let mut files = (0..all.len()).filter(|i| named(&all[*i]) && !sources.contains(i));
    // (an archive can be in a directory besides the toolchain's, or beside its libraries)
    let beside = |dir: PathBuf| {
        let link = link_inputs(all, &dir, false);
        link.inputs.iter().any(|i| i.path.parent() == Some(&*dir))
    };
    command.has_cxx()
        || files.any(|i| owed::may_be_owed(Path::new(&all[i])))
        || lib_dirs(all).len() > 1
        || lean_lib_dir(all).is_some_and(beside)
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

/// The toolchain's `lib/lean` among the `-L` directories of `args`: the first of that name with slean's library in it.
fn lean_lib_dir(args: &[String]) -> Option<PathBuf> {
    let is = |d: &&Path| d.ends_with("lib/lean") && d.join(SHARED).is_file();
    let dir = values(args, "-L").map(Path::new).find(is);
    dir.map(Path::to_path_buf)
}

/// The toolchain that `args` link with ([`lean_lib_dir`]), if it has a `lean.h`.
fn root_with_a_header(args: &[String]) -> Option<PathBuf> {
    let root = lean_lib_dir(args)?.parent()?.parent()?.to_path_buf();
    root.join("include/lean/lean.h").is_file().then_some(root)
}

/// One file a link is given, in its place among the others.
#[derive(Clone)]
struct Input {
    path: PathBuf,
    /// Named by its file, rather than by `-l`.
    named: bool,
    /// Every member of it goes into the program, if it's an archive.
    whole: bool,
    /// The group (`--start-group`) that it's in, by its number: a linker that searches an archive once searches that again.
    group: Option<usize>,
}

/// A link's files in order, and the symbols it needs before any of them (the C start files' `main`, and
/// those that `-u` and `-e` name, with `--undefined-glob`'s patterns).
#[derive(Default)]
struct Link {
    inputs: Vec<Input>,
    forced: BTreeSet<String>,
    patterns: Vec<String>,
    /// The names that `-l` gives.
    libraries: Vec<String>,
    elsewhere: Vec<Elsewhere>,
}

/// A library that `-l` gives and that none of the link's directories has: the system's, or another that the compiler finds.
struct Elsewhere {
    name: String,
    /// The files that it can be in. (None on Windows.)
    files: Vec<String>,
    /// How many of the link's files stand before it.
    before: usize,
    /// As an [`Input`]'s.
    whole: bool,
    group: Option<usize>,
}

impl Link {
    fn load(&self) -> Vec<Loaded> {
        self.inputs.iter().map(|i| load(&i.path)).collect()
    }

    /// Looks for the libraries that none of the link's directories has where `cc` finds them by itself, in `LIBRARY_PATH` and its own directories, but for C's
    /// own. Those that are there are files of the link from now on, in their places. Whether there's one. An error where the compiler can't be asked.
    fn finds(&mut self, cc: &str) -> Result<bool, String> {
        let dirs = slean_base::env::any("LIBRARY_PATH".as_ref()).unwrap_or_default();
        let dirs: Vec<PathBuf> = std::env::split_paths(&dirs).collect();
        let mut found = 0;
        for mut library in std::mem::take(&mut self.elsewhere) {
            library.before += found;
            let mut file = None;
            for name in library.files.iter().filter(|_| !is_of_c(&library.name)) {
                if file.is_none() {
                    file = self::found(cc, &dirs, name)?;
                }
            }
            match file {
                Some(path) => {
                    let input = Input {
                        path,
                        named: false,
                        whole: library.whole,
                        group: library.group,
                    };
                    self.inputs.insert(library.before, input);
                    found += 1;
                }
                None => self.elsewhere.push(library),
            }
        }
        Ok(found > 0)
    }
}

/// The libraries in a toolchain's `lib/lean` that are its own, by the names that `-l` gives them: slean's, and stock Lean's, which slean's toolchain of
/// another Lean version than the default one has, too. No link reads them: slean knows what they have ([`static_symbols`], [`library_symbols`]). Any other
/// file there was put beside them by somebody, as Nix puts packages and a toolchain in one tree, and is a library like those elsewhere.
const OF_THE_TOOLCHAIN: [&str; 22] = [
    "Init",
    "Std",
    "Lean",
    "Lake",
    "slean_rt_static",
    "leanshared",
    "leanshared_1",
    "leanshared_2",
    "leanshared_3",
    "Init_shared",
    "Lake_shared",
    "leanrt",
    "leancpp",
    "leanmanifest",
    "LeanExport",
    "Leanc",
    "LeanChecker",
    "LeanIR",
    "initialize_minimal",
    "initialize_minimal_shim",
    "mimalloc_paranoid",
    "cadical",
];

/// Whether a file of this name in the toolchain's `lib/lean` is one of [`OF_THE_TOOLCHAIN`].
fn is_the_toolchains(file: &str) -> bool {
    let name = file.strip_prefix("lib").unwrap_or(file);
    let ends = [".dll.a", ".a", ".so", ".dylib", ".dll", ".lib"];
    let name = ends.iter().find_map(|end| name.strip_suffix(end));
    name.is_some_and(|name| OF_THE_TOOLCHAIN.contains(&name))
}

/// The files that `-l` can mean by `name` on the system `os`, in the order in which the linker looks for them in each directory: a shared library before an
/// archive, and on Windows its import library before both, and the DLL itself last (`lld`, and GNU's linker for it). With `-Bstatic` archives alone.
fn files_of(name: &str, static_only: bool, os: &str) -> Vec<String> {
    if let Some(file) = name.strip_prefix(':') {
        return vec![file.to_string()];
    }
    let (first, archives, last): (&[&str], &[&str], &[&str]) = match os {
        "windows" => (
            &["lib*.dll.a", "*.dll.a"],
            &["lib*.a", "*.lib"],
            &["lib*.dll", "*.dll"],
        ),
        "macos" => (&["lib*.dylib"], &["lib*.a"], &[]),
        _ => (&["lib*.so"], &["lib*.a"], &[]),
    };
    let all = match static_only {
        true => archives.to_vec(),
        false => [first, archives, last].concat(),
    };
    all.iter().map(|file| file.replace('*', name)).collect()
}

struct Parser<'a> {
    dirs: Vec<PathBuf>,
    lib_dir: &'a Path,
    link: Link,
    whole: bool,
    static_only: bool,
    startfiles: bool,
    group: Option<usize>,
    groups: usize,
}

impl Parser<'_> {
    fn add(&mut self, path: PathBuf, named: bool, whole: bool) {
        let group = self.group;
        self.link.inputs.push(Input {
            path,
            named,
            whole,
            group,
        });
    }

    /// The library `-l` names, looked for in the `-L` directories as the linker does ([`files_of`]), but for the toolchain's own ([`OF_THE_TOOLCHAIN`]). (The
    /// system's libraries are in no such directory.)
    fn library(&mut self, name: &str) {
        self.link.libraries.push(name.to_string());
        let mut files = files_of(name, self.static_only, std::env::consts::OS);
        let is_own = |p: &Path| {
            let file = p.file_name().unwrap_or_default().to_string_lossy();
            p.parent() == Some(self.lib_dir) && is_the_toolchains(&file)
        };
        let in_each = |d: &PathBuf| files.iter().map(|f| d.join(f)).collect::<Vec<_>>();
        let there = self.dirs.iter().flat_map(in_each).filter(|p| p.is_file());
        let (own, others): (Vec<_>, Vec<_>) = there.partition(|p| is_own(p));
        match others.into_iter().next() {
            Some(path) => self.add(path, false, self.whole),
            None if !own.is_empty() => {}
            None => {
                if cfg!(windows) {
                    files.clear();
                }
                self.link.elsewhere.push(Elsewhere {
                    name: name.to_string(),
                    files,
                    before: self.link.inputs.len(),
                    whole: self.whole,
                    group: self.group,
                });
            }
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
                // (A group changes nothing for stock's linker, which keeps every archive it has seen and pulls a member in
                // whenever something later needs it: see `symbols`. It does for another: see `owed`.)
                "--start-group" | "-(" => {
                    self.groups += 1;
                    self.group = Some(self.groups);
                }
                "--end-group" | "-)" => self.group = None,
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
fn link_inputs(args: &[String], lib_dir: &Path, program: bool) -> Link {
    let mut p = Parser {
        dirs: lib_dirs(args),
        lib_dir,
        link: Link::default(),
        whole: false,
        static_only: false,
        startfiles: program,
        group: None,
        groups: 0,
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
        } else if let values @ 1.. = driver::values_after(a) {
            i += values;
        } else if a == "-static" {
            p.static_only = true;
        } else if a == "-nostartfiles" || a == "-nostdlib" || a == "-nodefaultlibs" {
            p.startfiles = program && a == "-nodefaultlibs";
        } else if a.starts_with('-') && a != "-" {
            // (the driver's own forms of the linker's options, and `-l`)
            p.linker(&[a]);
        } else if Path::new(a).is_file() {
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
    let is_leans = |l: &String| {
        let l = l.strip_suffix(std::env::consts::DLL_SUFFIX);
        l.is_some_and(|l| crate::jit::shim::LEANS_LIBRARIES.contains(&l))
    };
    loads(path).0.iter().any(is_leans)
}

/// The global symbols of one object file, archive member or shared library.
#[derive(Default)]
struct Unit {
    /// What it needs, but for a weak reference, which neither pulls an archive member in nor needs an answer.
    undefined: BTreeSet<String>,
    /// Those: what it uses where it's there.
    weak: BTreeSet<String>,
    /// What it defines, weak and common definitions included: either satisfies a need, and an archive member
    /// with one is pulled in for it.
    defined: BTreeSet<String>,
    /// Those of its definitions that aren't weak, and that no other file may have too.
    strong: BTreeSet<String>,
    within: Within,
}

/// Where an object file is that a file of a link has.
#[derive(Default)]
enum Within {
    /// It's that file.
    #[default]
    Itself,
    /// These bytes of an archive.
    Part(Range<usize>),
    /// Another file, which a thin archive names.
    Named(PathBuf),
}

/// What a file of a link holds.
enum Loaded {
    Object(Unit),
    /// A shared library, and whether it's linked against one of Lean's.
    Shared(Unit, bool),
    Archive(Vec<Unit>),
    /// Nothing that shows its symbols: a script of the linker's, or what it will say itself is wrong.
    Other,
}

/// The global symbols of the files that go into a program, by name.
#[derive(Default)]
struct Symbols {
    /// What its object files and the archive members in it need.
    undefined: BTreeSet<String>,
    /// What its shared libraries need.
    asked: BTreeSet<String>,
    /// What all of them use where it's there, by weak references.
    weak: BTreeSet<String>,
    /// What all of them define.
    defined: BTreeSet<String>,
    /// What the object files and archive members that are named by their files define.
    taken: BTreeSet<String>,
    /// What the object files define, which are in the program whatever it uses.
    own: BTreeSet<String>,
    /// Whether one of the shared libraries is linked against Lean's, or a library that nobody has read may call any of Lean's functions.
    on_lean: bool,
    /// What nothing in the program yet defines, which is what an archive is searched for.
    unresolved: BTreeSet<String>,
    /// The object files and archive members in it: each one's file, by its place in the link, and its own place among the file's members.
    files: Vec<(usize, usize)>,
}

impl Symbols {
    /// Whether something in the program calls a package's function, or the initializer of a module that isn't one of the toolchain's (those are found on `search`), and nothing in it
    /// has that. (Of an `l_…` nobody can say so soon whose it is. Whoever uses a module calls its initializer, too.)
    fn calls_a_module_besides(&self, search: &[PathBuf]) -> bool {
        let is_the_toolchains = |s: &str| {
            let module = crate::name::initialized_by(s);
            module.is_some_and(|m| crate::fileenv::FileEnv::has_module(search, &m))
        };
        let is_anothers = |s: &str| {
            let is_a_modules = slean_base::symbol::is_a_modules(s) && !s.starts_with("l_");
            is_a_modules && !is_the_toolchains(s)
        };
        let mut lacked = self.undefined.difference(&self.defined);
        lacked.any(|s| is_anothers(s))
    }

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
        self.weak.extend(unit.weak.iter().cloned());
        self.unresolved.extend(
            unit.undefined
                .iter()
                .filter(|s| !self.defined.contains(*s))
                .cloned(),
        );
    }
}

/// The symbols of the object file or shared library `data`, and whether it's a shared library. `None` of anything else.
fn unit(data: &[u8]) -> Option<(Unit, bool)> {
    use cranelift_object::object::BinaryFormat;
    use cranelift_object::object::read::{Object, ObjectSymbol};
    // (what LLVM's import libraries for Windows have for each function of a DLL is no object file, but its name)
    if let Ok(import) = object::read::coff::ImportFile::parse(data) {
        let name = String::from_utf8_lossy(import.symbol()).into_owned();
        let defined = BTreeSet::from([format!("__imp_{name}"), name]);
        let unit = Unit {
            strong: defined.clone(),
            defined,
            ..Unit::default()
        };
        return Some((unit, false));
    }
    let f = cranelift_object::object::File::parse(data).ok()?;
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
    // (a DLL has no symbols, but a table of what it exports)
    if f.format() == BinaryFormat::Pe {
        let exports = f.exports().ok()?.filter_map(Result::ok);
        let names =
            exports.filter_map(|e| Some(std::str::from_utf8(e.name().name()?).ok()?.into()));
        unit.defined = names.collect();
        unit.strong = unit.defined.clone();
        return Some((unit, shared));
    }
    for s in syms {
        if !s.is_global() {
            continue;
        }
        let Ok(name) = s.name() else { continue };
        let name = match name.strip_prefix('_') {
            Some(c) if macho => c.to_string(),
            // (none that C has: `main` in an assembler's file isn't C's. It's written so in LLVM, too.)
            None if macho => format!("\u{1}{name}"),
            _ => name.to_string(),
        };
        if s.is_undefined() {
            let needs = match s.is_weak() {
                true => &mut unit.weak,
                false => &mut unit.undefined,
            };
            needs.insert(name);
        } else {
            if !s.is_weak() && !s.is_common() {
                unit.strong.insert(name.clone());
            }
            unit.defined.insert(name);
        }
    }
    Some((unit, shared))
}

/// What the file `p` holds.
fn load(p: &Path) -> Loaded {
    use object::read::archive::ArchiveFile;
    // (mapped, not read: a library of hundreds of megabytes has a small table of symbols)
    let Some(data) = slean_olean::archive::map_readonly(p) else {
        return Loaded::Other;
    };
    if let Ok(archive) = ArchiveFile::parse(&*data) {
        // (an archive's index and string table are members without an object)
        let members = archive.members().map_while(Result::ok).filter_map(|m| {
            if !m.is_thin() {
                let (unit, _) = unit(m.data(&*data).ok()?)?;
                let (at, size) = m.file_range();
                let within = Within::Part(at as usize..(at + size) as usize);
                return Some(Unit { within, ..unit });
            }
            // A thin archive names its members instead of holding them, by paths from its own directory.
            let name = String::from_utf8_lossy(m.name());
            let member = p.parent().unwrap_or(Path::new("")).join(&*name);
            let (unit, _) = unit(&slean_olean::archive::map_readonly(&member)?)?;
            let within = Within::Named(member);
            Some(Unit { within, ..unit })
        });
        return Loaded::Archive(members.collect());
    }
    match unit(&data) {
        Some((unit, true)) => Loaded::Shared(unit, linked_on_lean(p)),
        Some((unit, false)) => Loaded::Object(unit),
        None => Loaded::Other,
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
        all.files.push((i, m));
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
/// needs pull archive members in as an object's do. (A host's linker that searches an archive once, where it stands, refuses some
/// of these links, and takes another archive's member in others: DIFFERENCES.md.)
fn symbols(link: &Link, loaded: &[Loaded]) -> Symbols {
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
            Loaded::Object(unit) => {
                all.files.push((i, 0));
                all.add(unit, false, false, link.inputs[i].named);
            }
            Loaded::Shared(unit, on_lean) => {
                all.on_lean |= *on_lean;
                all.add(unit, true, false, link.inputs[i].named);
            }
            Loaded::Archive(members) if link.inputs[i].whole => {
                for (m, member) in members.iter().enumerate() {
                    selected[i][m] = true;
                    all.files.push((i, m));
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
            Loaded::Other => {}
        }
        pull(&mut all, link, loaded, &mut selected, &lazy);
    }
    all
}

/// spec 015 FR80, FR81: that no two of the files in a program over Lean's static libraries define one name, as the linker says elsewhere. (A Mac's takes the first one
/// where the other is an archive's, and says so at most as a warning.)
fn refuses_twice(
    lib_dir: &Path,
    link: &Link,
    (loaded, files): (&[Loaded], &[(usize, usize)]),
) -> Result<(), String> {
    let units = units_of(link, loaded, files);
    let mut twice = defined_twice(&units);
    let there = static_symbols(lib_dir)?;
    let mut own = units.iter().flat_map(|(_, unit)| &unit.strong);
    if twice.is_empty() && own.any(|s| there.contains(s)) {
        // (which of their members are in it depends on all that the program needs)
        let mut link = Link {
            inputs: link.inputs.clone(),
            forced: link.forced.clone(),
            patterns: link.patterns.clone(),
            ..Link::default()
        };
        let libraries = STATIC_LIBS.iter().map(|l| l.trim_start_matches("-l"));
        link.inputs.extend(libraries.map(|name| Input {
            path: lib_dir.join(format!("lib{name}.a")),
            named: false,
            whole: false,
            group: None,
        }));
        let loaded = link.load();
        let files = symbols(&link, &loaded).files;
        twice = defined_twice(&units_of(&link, &loaded, &files));
        twice.retain(|_, files| !files.iter().all(|file| file.starts_with(lib_dir)));
    }
    let each = twice.iter().map(|(name, [one, other])| {
        let (one, other) = (one.display(), other.display());
        format!("multiple definition of `{name}': in {one}, and in {other}")
    });
    match twice.is_empty() {
        true => Ok(()),
        false => Err(each.collect::<Vec<_>>().join("\n")),
    }
}

/// The names that two of `units` define, with the first two files of each.
fn defined_twice(units: &[(&Path, &Unit)]) -> BTreeMap<String, [PathBuf; 2]> {
    let mut by: FxMap<&str, usize> = FxMap::default();
    let mut twice = BTreeMap::new();
    for (i, (_, unit)) in units.iter().enumerate() {
        for name in &unit.strong {
            let first = *by.entry(name).or_insert(i);
            if first != i {
                let both = || [first, i].map(|i| units[i].0.to_path_buf());
                twice.entry(name.clone()).or_insert_with(both);
            }
        }
    }
    twice
}

/// The object files at `places`, some of [`Symbols::files`], each with the file that it is or is in.
fn units_of<'a>(
    link: &'a Link,
    loaded: &'a [Loaded],
    places: &[(usize, usize)],
) -> Vec<(&'a Path, &'a Unit)> {
    let of = |(file, member): &(usize, usize)| {
        let unit = match &loaded[*file] {
            Loaded::Object(unit) => unit,
            Loaded::Archive(members) => &members[*member],
            Loaded::Shared(..) | Loaded::Other => unreachable!("it's no object file"),
        };
        (&*link.inputs[*file].path, unit)
    };
    places.iter().map(of).collect()
}

/// All of the library at `path`, one of the toolchain's, mapped: whoever wants its names reads them all. (Until Dec 31, 2026 each of `libleanshared`'s 115,000 names was a seek and a read
/// of its own, for each program that imports Lean.) Where the system gives the process no mapping more, it's read into memory.
fn whole(path: &Path) -> Result<Box<dyn std::ops::Deref<Target = [u8]>>, String> {
    if let Some(map) = slean_olean::archive::map_readonly(path) {
        return Ok(Box::new(map));
    }
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(Box::new(bytes))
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
        let bytes = whole(path)?;
        let f = object::File::parse(&bytes[..]).map_err(|e| format!("{}: {e}", path.display()))?;
        // (those that slean has no native code for lie in a section of their own: xtask's `win_dll`)
        use object::read::ObjectSection as _;
        let lacks = f.section_by_name(".lacks");
        let lacks = lacks.map(|s| s.address()..s.address() + s.size());
        let is_lacked = |e: &object::Export<'_>| {
            let at = match e.target() {
                object::ExportTarget::Address { address } => address,
                _ => return false,
            };
            lacks.as_ref().is_some_and(|all| all.contains(&at))
        };
        let syms: FxSet<String> = f
            .exports()
            .map_err(|e| format!("{}: {e}", path.display()))?
            .filter_map(Result::ok)
            .filter(|e| !is_lacked(e))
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
    let bytes = whole(path)?;
    let f = cranelift_object::object::File::parse(&bytes[..])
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

    /// The arguments that a command without sources is run with.
    fn run_with(args: &[String]) -> Result<Vec<String>, String> {
        match planned::<()>("cc", args, &mut |_, _| unreachable!("it has no source")) {
            Ok(planned) => Ok(planned.args),
            Err(Stopped::Why(why)) => Err(why),
            Err(Stopped::Compiling(())) => unreachable!(),
        }
    }

    fn paths(link: &Link) -> Vec<PathBuf> {
        link.inputs.iter().map(|i| i.path.clone()).collect()
    }

    fn linked(args: &[&str]) -> Symbols {
        let link = link_inputs(&strs(args), Path::new("/t/lib/lean"), true);
        symbols(&link, &link.load())
    }

    /// spec 035 FR7, FR46: a Mac's object has C's names with an underscore. One without isn't C's: a program whose file for the assembler has a
    /// `main` has no `main` of C's.
    #[test]
    fn a_name_without_an_underscore_is_not_one_of_cs() {
        use cranelift_object::object::write::StandardSection;
        let mut o = Object::new(
            BinaryFormat::MachO,
            Architecture::Aarch64,
            Endianness::Little,
        );
        o.set_mangling(cranelift_object::object::write::Mangling::None);
        let text = o.section_id(StandardSection::Text);
        let value = o.append_section_data(text, &[0; 4], 4);
        for (name, section) in [
            ("main", SymbolSection::Section(text)),
            ("_six", SymbolSection::Section(text)),
            ("_puts", SymbolSection::Undefined),
        ] {
            o.add_symbol(Symbol {
                name: name.into(),
                value,
                size: 0,
                kind: SymbolKind::Text,
                scope: SymbolScope::Dynamic,
                weak: false,
                section,
                flags: SymbolFlags::None,
            });
        }
        let (unit, _) = unit(&o.write().unwrap()).unwrap();
        let all = |names: &BTreeSet<String>| names.iter().cloned().collect::<Vec<_>>();
        assert_eq!(all(&unit.defined), ["\u{1}main", "six"]);
        assert_eq!(all(&unit.undefined), ["puts"]);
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
            paths(&link_inputs(&args, Path::new("/t/lib/lean"), true)),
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
        let found = link_inputs(&named, Path::new("/t/lib/lean"), true);
        assert_eq!(
            paths(&found),
            [main.clone(), d.join("libhelper.a"), d.join("libscript.a")]
        );
        let all = symbols(&found, &found.load());
        assert!(all.defined.contains("l_Helper_f"));
        assert!(!all.taken.contains("l_Helper_f"));
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR10: a package's library that somebody put into the toolchain's `lib/lean` is read as one that's elsewhere, by whichever form of `-l`, an archive or a shared one, and the first
    /// that the linker finds is; the toolchain's own aren't. A shared library made with one is looked at, too.
    #[test]
    fn a_library_beside_the_toolchains_own_is_read() {
        let d = std::env::temp_dir().join(format!("slean-beside-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (lean, other) = (d.join("lib/lean"), d.join("other"));
        for dir in [&lean, &other] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let main = d.join("main.o");
        object(&main, &["main"], &["initialize_dep_Dep", "initialize_Init"]);
        let dep = d.join("dep.o");
        object(&dep, &["initialize_dep_Dep"], &["initialize_Lean"]);
        archive(&lean.join("libdep.a"), &[&dep]);
        let shared = format!("libdyn{}", std::env::consts::DLL_SUFFIX);
        std::fs::write(lean.join(&shared), "").unwrap();
        for own in [SHARED, "libInit.a", "libStd.a", "libslean_rt_static.a"] {
            archive(&lean.join(own), &[&dep]);
        }
        let main = main.display().to_string();
        let in_lean = format!("-L{}", lean.display());
        let in_other = format!("-L{}", other.display());
        let link = |args: &[&str]| {
            let args = strs(&[&[&*main], args].concat());
            link_inputs(&args, &lean, true)
        };
        let named = |args: &[&str]| paths(&link(args))[1..].to_vec();
        for form in [
            &["-ldep"][..],
            &["-l", "dep"],
            &["-l:libdep.a"],
            &["-Wl,-ldep"],
            &["-Xlinker", "-ldep"],
            &["-Wl,-Bstatic", "-ldep", "-Wl,-Bdynamic"],
        ] {
            let args = [&[&*in_lean, "-lInit"][..], form, &["-lStd", STATIC_MARK]].concat();
            assert_eq!(named(&args), [lean.join("libdep.a")], "{form:?}");
            let link = link(&args);
            let all = symbols(&link, &link.load());
            assert!(all.defined.contains("initialize_dep_Dep"), "{form:?}");
            assert!(all.undefined.contains("initialize_Lean"), "{form:?}");
            assert!(link.elsewhere.is_empty(), "{form:?}");
        }
        assert_eq!(named(&[&in_lean, "-ldyn"]), [lean.join(&shared)]);
        // (each of the toolchain's own by its file, too)
        let own = ["-l:libInit.a", "-lleanshared", "-l", "Std"];
        assert!(named(&[&[&*in_lean][..], &own].concat()).is_empty());
        // the first directory's
        std::fs::copy(lean.join("libdep.a"), other.join("libdep.a")).unwrap();
        for (dirs, first) in [
            ([&in_lean, &in_other], &lean),
            ([&in_other, &in_lean], &other),
        ] {
            let found = named(&[dirs[0], dirs[1], "-ldep"]);
            assert_eq!(found, [first.join("libdep.a")]);
        }
        let library = |more: &[&str]| {
            let all = strs(&[&["-shared", "-o", "l", &*in_lean, "-lleanshared"], more].concat());
            may_be_owed(&all, &Command::read(&all))
        };
        assert!(library(&["-ldep"]) && !library(&["-lInit"]) && !library(&[]));
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR10: every library that stock Lean's toolchain has in its `lib/lean` is known as the toolchain's own, and every one of slean's.
    #[test]
    fn the_toolchains_own_libraries_are_known() {
        let stock = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
        let files = std::fs::read_dir(stock.join("lib/lean")).expect("its libraries");
        let files = files.map(|f| f.unwrap().file_name().to_string_lossy().into_owned());
        let of_a_library = [".a", ".so", ".dylib"];
        let is_one =
            |f: &String| f.starts_with("lib") && of_a_library.iter().any(|e| f.ends_with(e));
        let libraries: Vec<String> = files.filter(is_one).collect();
        assert!(libraries.len() > 5, "{libraries:?}");
        let sleans = STATIC_LIBS
            .iter()
            .chain(WINDOWS_DLLS.iter().map(|(_, l)| l));
        let sleans = sleans.map(|l| format!("lib{}.a", l.strip_prefix("-l").unwrap()));
        for file in libraries
            .into_iter()
            .chain(sleans)
            .chain([SHARED.to_string()])
        {
            assert!(is_the_toolchains(&file), "{file}");
        }
        for other in [
            "libdep.a",
            "libInitial.a",
            "Init",
            "libInit.a.old",
            "libLeanDep.so",
        ] {
            assert!(!is_the_toolchains(other), "{other}");
        }
    }

    /// spec 035 FR10: the files that each system's linker looks for, in its order.
    #[test]
    fn a_library_has_the_files_that_the_linker_looks_for() {
        for (os, dynamic, static_only) in [
            ("linux", &["libx.so", "libx.a"][..], &["libx.a"][..]),
            ("macos", &["libx.dylib", "libx.a"], &["libx.a"]),
            (
                "windows",
                &[
                    "libx.dll.a",
                    "x.dll.a",
                    "libx.a",
                    "x.lib",
                    "libx.dll",
                    "x.dll",
                ],
                &["libx.a", "x.lib"],
            ),
        ] {
            assert_eq!(files_of("x", false, os), dynamic, "{os}");
            assert_eq!(files_of("x", true, os), static_only, "{os}");
            assert_eq!(files_of(":x.y", true, os), ["x.y"], "{os}");
        }
    }

    /// spec 035 FR10: what an import library of LLVM's for Windows has of a DLL's function is its name.
    #[test]
    fn an_import_library_says_what_its_dll_has() {
        let (name, dll) = (b"initialize_dep_Dep\0", b"dep.dll\0");
        // (`IMPORT_OBJECT_HEADER`: two signatures, version, machine, time, size, hint, and code by its name)
        let mut import = vec![0, 0, 0xff, 0xff, 0, 0, 0x64, 0x86, 0, 0, 0, 0];
        import.extend(((name.len() + dll.len()) as u32).to_le_bytes());
        import.extend([0, 0, 1 << 2, 0]);
        import.extend(name.iter().chain(dll));
        let (unit, shared) = unit(&import).expect("an import");
        let names = ["__imp_initialize_dep_Dep", "initialize_dep_Dep"];
        assert_eq!(unit.defined.iter().collect::<Vec<_>>(), names);
        assert!(!shared && unit.undefined.is_empty());
    }

    /// spec 035 FR10: where a program calls a module that nobody in its link has, the libraries that only the compiler finds are read, in their places; and only then.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_library_that_the_compiler_finds_is_read_where_a_module_is_missing() {
        use std::os::unix::fs::PermissionsExt as _;
        let d = std::env::temp_dir().join(format!("slean-found-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let f = |name: &str| d.join(name).display().to_string();
        let (main, dep, last) = (f("main.o"), f("dep.o"), f("last.o"));
        object(
            Path::new(&main),
            &["main"],
            &["lp_dep_Dep_f", "initialize_Init"],
        );
        object(Path::new(&dep), &["lp_dep_Dep_f"], &["initialize_Lean"]);
        object(Path::new(&last), &["last"], &[]);
        archive(Path::new(&f("libdep.a")), &[Path::new(&dep)]);
        // (a compiler that finds that one alone)
        let cc = f("cc");
        let says = "#!/bin/sh\ncase \"$1\" in -print-file-name=libdep.a) echo \"$(dirname \"$0\")/libdep.a\";; *) echo \"${1#*=}\";; esac\n";
        std::fs::write(&cc, says).unwrap();
        std::fs::set_permissions(&cc, std::fs::Permissions::from_mode(0o755)).unwrap();
        let stock = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
        let search = [stock.join("lib/lean")];
        let args = strs(&[&main, "-lgone", "-ldep", "-lm", &last]);
        let mut link = link_inputs(&args, Path::new("/t/lib/lean"), true);
        assert!(symbols(&link, &link.load()).calls_a_module_besides(&search));
        assert!(link.finds(&cc).unwrap());
        assert_eq!(
            paths(&link),
            [&main, &f("libdep.a"), &last].map(PathBuf::from)
        );
        let left: Vec<_> = link
            .elsewhere
            .iter()
            .map(|l| (&*l.name, l.before))
            .collect();
        assert_eq!(left, [("gone", 1), ("m", 2)]);
        let all = symbols(&link, &link.load());
        // (what's lacked now is the toolchain's)
        assert!(!all.calls_a_module_besides(&search) && all.undefined.contains("initialize_Lean"));
        assert!(!link.finds(&cc).unwrap());
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 015 FR81: a name that two files of a program define is found, one that's in an archive's member as well, where the program has that; and where it hasn't,
    /// it's nobody's.
    #[test]
    fn a_name_that_two_files_define_is_found() {
        let d = std::env::temp_dir().join(format!("slean-twice-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let [main, more, both, one, has_both, has_one] = [
            "main.o",
            "more.o",
            "both.o",
            "one.o",
            "libboth.a",
            "libone.a",
        ]
        .map(|f| d.join(f));
        object(&main, &["main", "l_f"], &["l_g"]);
        object(&more, &["l_g"], &[]);
        object(&both, &["l_f", "l_g"], &[]);
        object(&one, &["l_f"], &[]);
        archive(&has_both, &[&both]);
        archive(&has_one, &[&one]);
        let twice = |files: &[&Path]| {
            let args: Vec<String> = files.iter().map(|f| f.display().to_string()).collect();
            let link = link_inputs(&args, Path::new("/t/lib/lean"), true);
            let loaded = link.load();
            let units = units_of(&link, &loaded, &symbols(&link, &loaded).files);
            let twice = defined_twice(&units).into_iter();
            twice
                .map(|(name, files)| {
                    let [one, other] = files.each_ref().map(|f| f.file_name().unwrap());
                    format!("{name}: {} {}", one.display(), other.display())
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(twice(&[&main, &has_both]), ["l_f: main.o libboth.a"]);
        assert_eq!(twice(&[&main, &both]), ["l_f: main.o both.o"]);
        assert!(twice(&[&main, &more, &has_one, &has_both]).is_empty());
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
            // (a Mac's linker wants to know that somebody else has what the library lacks)
            let lacks = match cfg!(target_vendor = "apple") {
                true => &["-Wl,-undefined,dynamic_lookup"][..],
                false => &[],
            };
            let st = std::process::Command::new("cc")
                .args(["-shared", "-fPIC"])
                .args(lacks)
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
        // (the other two systems' `ar` makes none such)
        #[cfg(target_os = "linux")]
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
        let link = strs(&[&o, "-o", "program", "-L", &lean, STATIC_MARK]);
        let why = run_with(&link).unwrap_err();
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

    /// spec 035 FR10: on Windows a program's shim comes before Lean's libraries, wherever the command names these: they have its names, too, and a linker takes the first that
    /// has one.
    #[test]
    fn a_shim_comes_before_leans_libraries() {
        let change = |not_static, before: &[&str]| Change {
            not_static,
            before: strs(before),
            more: strs(&["-L", "/t/lib/lean", "-lleanshared", "-lInit_shared"]),
            unwinds: false,
        };
        let more = ["-L", "/t/lib/lean", "-lleanshared", "-lInit_shared"];
        let is = |change: Change, args: &[&str], first: &[&str]| {
            assert_eq!(change.of(&strs(args)), strs(&[first, &more[..]].concat()));
        };
        let own = ["a.o", "-lInit_shared", "-lleanshared", "-o", "a.exe"];
        let shimmed = [
            "a.o",
            "shim.dll.a",
            "-lInit_shared",
            "-lleanshared",
            "-o",
            "a.exe",
        ];
        is(change(false, &["shim.dll.a"]), &own, &shimmed);
        is(change(false, &[]), &own, &own);
        // (by the static flags, which go, nothing of Lean's is named before what's added)
        is(
            change(true, &["shim.dll.a"]),
            &["a.o", "-lStd", "-lInit", STATIC_MARK],
            &["a.o", "shim.dll.a"],
        );
        // (what stands behind a language is a source)
        is(
            change(false, &["shim.dll.a"]),
            &["-x", "c", "a"],
            &["-x", "c", "a", "-x", "none", "shim.dll.a"],
        );
    }

    /// spec 035 FR51: a program that gives its names to others is on slean's library, however its link says so; one that doesn't has its own
    /// part of it.
    #[test]
    fn a_link_says_that_its_program_gives_names() {
        for says_it in [
            "-rdynamic",
            "-Wl,-E",
            "-Wl,--gc-sections,-export-dynamic",
            "-Wl,--export-dynamic-symbol=f",
            "-Wl,--dynamic-list=names",
            "-Wl,--version-script=names",
        ] {
            assert!(exports(&strs(&["-o", "p", says_it])), "{says_it}");
        }
        for not in [
            "-Wl,-e,main",
            "-lexport-dynamic",
            "export-dynamic.o",
            "-E.o",
        ] {
            assert!(!exports(&strs(&["-o", "p", not])), "{not}");
        }
    }

    /// spec 035 FR10, FR41: links without slean's static flags, or without the toolchain's `lib/lean`
    /// among the `-L` directories, run as they are; the toolchain's `lib/lean` is found in either
    /// `-L` form, and is the one with slean's library in it.
    #[test]
    fn other_links_run_as_they_are() {
        let a = strs(&["x.o", "-o", "x", "-lc"]);
        assert_eq!(run_with(&a).unwrap(), a);
        let b = strs(&["x.o", "-o", "x", "-lslean_rt_static"]);
        assert_eq!(run_with(&b).unwrap(), b);
        let d = std::env::temp_dir().join(format!("slean-lib-lean-{}", std::process::id()));
        let (another, own) = (d.join("a/lib/lean"), d.join("b/lib/lean"));
        std::fs::create_dir_all(&another).unwrap();
        std::fs::create_dir_all(&own).unwrap();
        std::fs::write(own.join(SHARED), b"").unwrap();
        let [another, dir] = [&another, &own].map(|d| d.display().to_string());
        for dirs in [
            strs(&["-L", &another, &format!("-L{dir}"), "-L/t/lib"]),
            strs(&["-L", "/t/lib", "-L", &dir, "-L", &another]),
        ] {
            assert_eq!(lean_lib_dir(&dirs), Some(own.clone()));
        }
        assert_eq!(lean_lib_dir(&strs(&["-L", &another])), None);
        // (what only asks the compiler something links nothing, with Lean's own flags around it, too. Red first: it was linked with `LeanExport`'s `main`, and had a DLL made beside it on Windows)
        for asks in ["--version", "-print-search-dirs", "-dumpmachine"] {
            let c = strs(&[asks, "-L", &dir, "-lslean_rt_static", "-lInit"]);
            assert_eq!(run_with(&c).unwrap(), c);
        }
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR10, FR11: what slean links on Windows of its own code finds the C library in the toolchain, as a program by `leanc` does.
    #[test]
    fn a_shim_for_windows_is_linked_as_the_program() {
        let own = its_own_system("C:/t");
        assert_eq!(own, ["--sysroot", "C:/t", "-L", "C:/t/lib"]);
        let of_leanc = "--sysroot ROOT -L ROOT/lib".replace("ROOT", "C:/t");
        assert_eq!(own.join(" "), of_leanc);
        #[cfg(windows)]
        assert!(
            crate::leanc::LEANC_INTERNAL_LINKER_FLAGS.starts_with("--sysroot ROOT -L ROOT/lib ")
        );
    }

    /// spec 035 FR46: a link has no `main` where each of its files says so. Where one says nothing, or a library of the system's isn't there
    /// or has one, it may.
    #[test]
    fn a_main_may_be_where_nobody_sees_it() {
        let d = std::env::temp_dir().join(format!("slean-main-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let [none, main, slim, script] =
            ["none.o", "main.o", "slim.o", "script"].map(|f| d.join(f));
        object(&none, &["other"], &["main"]);
        object(&main, &["main"], &[]);
        object(&slim, &["__gnu_lto_slim"], &[]);
        std::fs::write(&script, "INPUT(main.o)\n").unwrap();
        archive(&d.join("libhas.a"), &[&none, &main]);
        archive(&d.join("liblacks.a"), &[&none]);
        let dir = format!("-L{}", d.display());
        let [none, slim, script] = [none, slim, script].map(|f| f.display().to_string());
        let may = |args: &[&str]| {
            let args = strs(&[&[&*none, &*dir], args].concat());
            let link = link_inputs(&args, Path::new("/t/lib/lean"), true);
            may_have_a_main("cc", &link, &link.load()).unwrap()
        };
        assert!(!may(&["-lm", "-lpthread", "-ldl", "-lc"]));
        assert!(!may(&["-llacks", "-lm"]));
        // (of the C library's, but none that Lean's own flags name)
        #[cfg(target_os = "linux")]
        assert!(!may(&["-lresolv"]));
        for args in [
            &["-lhas"][..],
            &["-lnot_there_at_all"],
            &[&*slim],
            &[&*script],
        ] {
            assert!(may(args), "{args:?}");
        }
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 035 FR41: a program's sources are compiled first, each to an object of its own that goes with the link, two of
    /// one name too, and the objects are linked. A script of the linker's stays where it is. Where the compiler writes files
    /// by the command's names, the command keeps its sources. What doesn't compile isn't linked.
    #[test]
    fn a_programs_sources_are_compiled_before_it_is_linked() {
        let d = std::env::temp_dir().join(format!("slean-sources-{}", std::process::id()));
        let lean = d.join("lib").join("lean");
        for dir in [&lean, &d.join("one"), &d.join("two")] {
            std::fs::create_dir_all(dir).unwrap();
        }
        object(&lean.join(SHARED), &[], &[]);
        object(&d.join("o.o"), &["o"], &[]);
        let f = |name: &str| d.join(name).display().to_string();
        for source in ["one/x.c", "two/x.c", "text", "script"] {
            std::fs::write(f(source), source).unwrap();
        }
        let (one, two, text) = (f("one/x.c"), f("two/x.c"), f("text"));
        let (o, script, dir) = (f("o.o"), f("script"), f("lib/lean"));
        let ends = ["-L", &dir, "-lleanshared"];
        let command = |args: &[&str]| strs(&[args, &ends].concat());
        // (Lean's library is six on Windows, of which a link by one gets the others)
        let others = WINDOWS_DLLS.iter().map(|(_, l)| *l);
        let others = others.filter(|l| cfg!(windows) && *l != "-lleanshared");
        let others: Vec<&str> = others.collect();
        let linked = |args: &[&str]| [command(args), strs(&others)].concat();
        let mut compiled = Vec::new();
        let mut run = |args: &[String], fails: bool| {
            compiled.clear();
            let planned = planned("cc", args, &mut |args: Vec<String>, quiet| {
                let object_file = PathBuf::from(args.last().unwrap());
                let defines = format!("f{}", compiled.len());
                object(&object_file, &["main", &defines], &[]);
                compiled.push((args[..args.len() - 1].to_vec(), quiet));
                if fails { Err(compiled.len()) } else { Ok(()) }
            });
            (planned, compiled.clone())
        };

        let args = command(&[
            "-O2", &one, &o, "-x", "c", &text, "-x", "none", &two, &script,
        ]);
        let (planned, compiled) = run(&args, false);
        let planned = planned.ok().expect("a link");
        let source = |s: &[&str]| (strs(&[&["-O2"], s].concat()), false);
        assert_eq!(
            compiled,
            [
                source(&["-c", &one, "-o"]),
                source(&["-x", "c", "-c", &text, "-o"]),
                source(&["-c", &two, "-o"]),
            ]
        );
        let objects: Vec<PathBuf> = [1, 3, 4].map(|i| PathBuf::from(&planned.args[i])).into();
        let there = |i: usize| objects[i].display().to_string();
        assert_eq!(
            planned.args,
            linked(&["-O2", &there(0), &o, &there(1), &there(2), &script])
        );
        assert!(objects.iter().all(|o| o.is_file()) && objects[0] != objects[2]);
        drop(planned);
        assert!(!objects[0].parent().unwrap().exists());

        let with_files = command(&["-MMD", &one]);
        let (planned, compiled) = run(&with_files, false);
        assert_eq!(planned.ok().expect("a link").args, linked(&["-MMD", &one]));
        assert_eq!(compiled.len(), 1);
        assert!(compiled[0].1 && !compiled[0].0.contains(&"-MMD".to_string()));
        assert_eq!(run(&with_files, true).0.ok().unwrap().args, with_files);
        assert!(matches!(run(&args, true).0, Err(Stopped::Compiling(1))));
        // (what the value of an option that nobody knows is, and a file that isn't there, the linker says)
        let odd = command(&["-not_known", "value", &f("missing.o"), &one]);
        let (planned, compiled) = run(&odd, false);
        let options = strs(&["-not_known", "-c", &one, "-o"]);
        assert_eq!(compiled, [(options, false)]);
        let planned = planned.ok().expect("a link");
        assert_eq!(planned.args[..3], odd[..3]);
        assert_ne!(planned.args[3], odd[3]);
        for no_program in ["-S", "-c", "-shared"] {
            let args = command(&[no_program, &one]);
            let (planned, compiled) = run(&args, false);
            assert_eq!(planned.ok().unwrap().args, args);
            assert!(compiled.is_empty(), "{no_program}");
        }

        let response = d.join("args");
        std::fs::write(&response, slean_base::response::text(&args)).unwrap();
        let (planned, compiled) = run(&[format!("@{}", response.display())], false);
        let planned = planned.ok().expect("a link");
        assert_eq!(
            (compiled.len(), planned.args.len()),
            (3, args.len() - 4 + others.len())
        );
        let line = planned.command_line().unwrap();
        assert!(line.len() == 1 && driver::expanded(&line) == planned.args);

        // Each source is told of the toolchain's `lean.h`, a library's, too, but where the command names its directory or wants none.
        let include = d.join("include");
        std::fs::create_dir_all(include.join("lean")).unwrap();
        std::fs::write(include.join("lean/lean.h"), "").unwrap();
        let include = include.display().to_string();
        let told = ["-idirafter", &include];
        let (_, compiled) = run(&command(&["-O2", &one]), false);
        let options = strs(&["-O2", told[0], told[1], "-c", &one, "-o"]);
        assert_eq!(compiled, [(options, false)]);
        for (args, others) in [
            (&["-MMD", &one][..], &others[..]),
            (&["-shared", &one], &[]),
        ] {
            let planned = run(&command(args), false).0.ok().expect("a link");
            assert_eq!(
                planned.args,
                [command(args), strs(&told), strs(others)].concat()
            );
        }
        let itself = format!("-I{include}");
        for args in [
            &["-I", &include, "-shared", &one][..],
            &[&itself, "-shared", &one],
            &["--sysroot", &d.display().to_string(), "-shared", &one],
            &["-nostdinc", "-shared", &one],
            &["-shared", &o],
            &["-S", &o],
        ] {
            let planned = run(&command(args), false).0.ok().expect("a link");
            assert_eq!(planned.args, command(args));
        }
        std::fs::remove_dir_all(&d).unwrap();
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
        slean_test_env::copy_program(&program, &copy).unwrap();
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

    /// spec 035 FR43: which programs' links ask for `lld`, and how old it says it is.
    #[test]
    fn a_link_asks_for_lld_unless_somebody_says_otherwise() {
        let none = |_: &str| None;
        let told = |cc: &str, args: &[&str]| by_lld(cc, &strs(args), &none).unwrap();
        for its_own in [&["a.o", "-fuse-ld=bfd"][..], &["a.o", "-c"], &["a.c"]] {
            assert!(told("cc", its_own).is_empty(), "{its_own:?}");
        }
        // (a toolchain's own, and one that `LEAN_CC` names, be it the host's)
        assert!(told("/a/toolchain/bin/clang", &["a.o"]).is_empty());
        let lean_cc = |v: &str| (v == "LEAN_CC").then(|| "cc".to_string());
        assert_eq!(by_lld("cc", &strs(&["a.o"]), &lean_cc), Ok(&[][..]));
        let of = lld_version;
        assert_eq!(of("LLD 21.1.8 (compatible with GNU linkers)\n"), Some(21));
        assert_eq!(
            of("Ubuntu LLD 14.0.0 (compatible with GNU linkers)\n"),
            Some(14)
        );
        assert_eq!(of("GNU ld version 2.41-66.el10\n"), None);
        assert_eq!(of(""), None);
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
/// all the toolchain's; and `env`'s `LIBRARY_PATH`. `None` for a link it does not know (another
/// system or architecture, a shared library, a flag outside these, no `--sysroot`, a toolchain
/// without `ld.lld` or those files), which the C compiler links.
pub fn lld_link(
    cc: &Path,
    args: &[String],
    env: &dyn Fn(&str) -> Option<String>,
) -> Option<Vec<String>> {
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
    // The user's own directories come last, an empty one of a list being the link's.
    if let Some(theirs) = env("LIBRARY_PATH").filter(|dirs| !dirs.is_empty()) {
        let dirs = theirs
            .split(':')
            .map(|d| if d.is_empty() { "." } else { d });
        argv.extend(dirs.map(|d| format!("-L{d}")));
    }
    argv.extend(inputs);
    argv.push(builtins.clone());
    if pthread {
        argv.push("-lpthread".to_string());
    }
    argv.extend(["-lc".to_string(), builtins, crtend, crtn]);
    Some(argv)
}
