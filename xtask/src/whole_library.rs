//! spec 035 FR50: slean's `libleanshared` has all of Lean's `Init` and `Std`, as stock Lean's has.
//!
//! In Rust it has what slean itself needs of them. Once a toolchain has Lean's core, its `lean` compiles the rest from the modules' IR
//! (`--slean-library-objects`), and the library is linked again with these objects: by the arguments of its first link, which the linker's
//! wrapper ([`crate::shared_lib`]) keeps, and with every name of that rest exported.

use crate::platform::{Platform, is_elsewhere, made_for};
use crate::shared_lib;
use crate::symbols;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The file of a kept link with the C compiler that it runs and that one's arguments.
const ARGS: &str = "args";

/// The file of a kept link for Windows with those names in its symbol table that are data.
const DATA: &str = "data";

/// The file of a kept link that names what rustc had linked: the library itself, or the binary whose link made it.
const OF: &str = "of";

/// The file of a kept link that says what the library with the rest in it was made by ([`by`]).
const MADE_BY: &str = "made-by";

/// Where the link that made `library` is kept: beside it.
fn kept(library: &Path) -> PathBuf {
    library.with_extension("again")
}

/// Whether `library` is there with the link that made it, to be done again, and that was the link of `now`, which cargo has given out: it
/// gives out a program or a library that an earlier build with these flags made, without a link, though another build came between.
pub fn is_kept(library: &Path, now: &Path) -> bool {
    let digest = |p: &Path| slean_pack::cdn::digest_file(p).ok();
    let of = std::fs::read_to_string(kept(library).join(OF));
    library.is_file()
        && of.is_ok_and(|of| digest(Path::new(&of)).is_some_and(|of| Some(of) == digest(now)))
}

/// Keeps the link by `cc` with `args` that has made `library`, or what cargo makes that of, to be done again: rustc deletes its own files
/// among the arguments as soon as it is done. (Everything that a link goes by is in its arguments: a Mac's oldest system, too.) `of`: what
/// rustc had linked, [`is_kept`]. `data`: where a set of DLLs was made of it ([`crate::win_dll`]), the data in their symbol table.
pub fn keep(
    cc: &str,
    args: &[String],
    library: &Path,
    of: &Path,
    data: Option<&BTreeSet<String>>,
) -> Result<(), String> {
    let dir = kept(library);
    let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| io(&dir, e))?;
    let mut line = vec![cc.to_string()];
    for (i, arg) in args.iter().enumerate() {
        let file = Path::new(arg);
        let is_input = (i == 0 || args[i - 1] != "-o") && file.is_file();
        let Some(name) = file.file_name().filter(|_| is_input) else {
            line.push(arg.clone());
            continue;
        };
        let to = dir.join(format!("{i}-{}", name.to_string_lossy()));
        if std::fs::hard_link(file, &to).is_err() {
            std::fs::copy(file, &to).map_err(|e| io(file, e))?;
        }
        line.push(to.display().to_string());
    }
    if let Some(data) = data {
        let to = dir.join(DATA);
        std::fs::write(&to, lines(data)).map_err(|e| io(&to, e))?;
    }
    for (file, text) in [
        (ARGS, slean_base::response::text(line)),
        (OF, of.display().to_string()),
    ] {
        let to = dir.join(file);
        std::fs::write(&to, text).map_err(|e| io(&to, e))?;
    }
    Ok(())
}

/// `names`, a line each.
fn lines(names: &BTreeSet<String>) -> String {
    names.iter().map(|n| format!("{n}\n")).collect()
}

/// How well a release's parts are packed (zstd's level).
pub const RELEASE_LEVEL: i32 = 19;

/// Gives `toolchain`, which has Lean's core, the library `library` of its build with all of `Init` and `Std`. `host`: for another platform than
/// this machine's, the toolchain of this one that the core comes from; `cc`: that platform's C compiler, or this one's; `level`: how well the
/// library in parts is packed.
pub fn complete(
    library: &Path,
    toolchain: &Path,
    host: Option<&Path>,
    (cc, level): (&str, i32),
) -> Result<(), String> {
    let start = std::time::Instant::now();
    let dir = kept(library);
    let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let read = |p: PathBuf| std::fs::read_to_string(&p).map_err(|e| io(&p, e));
    let made = dir.join(library.file_name().ok_or("a library without a name")?);
    let windows = made_for().is_windows();
    let host = host.unwrap_or(toolchain);
    // (a first link that's done again takes the file along, [`keep`])
    let by = by(host)?;
    let (parts, cxx) = (dir.join(slean_ir::parts::FILE), cxx()?);
    let is_there = made.is_file() && parts.is_file() == cxx.is_some();
    if by.is_some() && is_there && read(dir.join(MADE_BY)).ok() == by {
        install(&made, toolchain)?;
        return install_parts(&parts, toolchain);
    }
    let link = slean_base::response::split(&read(dir.join(ARGS))?);
    let (linker, args) = link.split_first().ok_or("an empty link")?;
    let table = library.with_file_name("win_symtab.txt");
    let mut there: BTreeSet<String> = match windows {
        true => read(table)?.lines().map(str::to_string).collect(),
        false => shared_lib::exported(library)?,
    };
    // (what the linker made of these goes with the modules' own ones)
    for name in crate::abi_gen::noop_initializers()? {
        there.remove(&name);
    }
    let rest = objects(&there, &dir.join("rest"), host)?;
    let compiled = start.elapsed();
    let mut names = BTreeSet::new();
    for object in &rest {
        names.append(&mut symbols::object_definitions(object)?);
    }
    let again = again(args, &rest, &names, &made)?;
    if windows {
        let mut data: BTreeSet<String> =
            read(dir.join(DATA))?.lines().map(str::to_string).collect();
        for object in &rest {
            data.extend(symbols::object_data_symbols(object)?.into_keys());
        }
        there.extend(names);
        crate::stdlib::build_win_symtab(cc, &dir, &[], &there, &BTreeSet::new())?;
        let leans = crate::win_dll::leans(&leans_names(host)?)?;
        let table = dir.join("win_symtab.txt");
        crate::win_dll::link_set(linker, &again, (&table, &data), &leans, &dir)?;
    } else {
        let status = Command::new(linker).args(&again).status();
        let status = status.map_err(|e| format!("{linker}: {e}"))?;
        if !status.success() {
            return Err(format!(
                "spec 035 FR50: {} with all of Init and Std: {status}",
                made.display()
            ));
        }
        shared_lib::refuse_tls(&made)?;
    }
    install(&made, toolchain)?;
    let _ = std::fs::remove_file(&parts);
    match cxx {
        Some(cxx) => in_parts(&again, &made, cxx, (&parts, level))?,
        None if has_parts(made_for()) => eprintln!(
            "lean.parts: not made, since `cc` finds no libstdc++.a: a program that imports Lean will need this toolchain where it runs. (Fedora has it in libstdc++-static, Debian and Ubuntu in libstdc++-<version>-dev; spec 035 FR51)"
        ),
        None => {}
    }
    install_parts(&parts, toolchain)?;
    let _ = std::fs::remove_dir_all(dir.join("rest"));
    let lacks = lacks(toolchain)?;
    if let Some(first) = lacks.first() {
        return Err(format!(
            "spec 035 FR50: slean's libleanshared lacks {} name(s) of Init and Std: {first}, ...",
            lacks.len()
        ));
    }
    if let Some(by) = by {
        std::fs::write(dir.join(MADE_BY), by).map_err(|e| io(&dir.join(MADE_BY), e))?;
    }
    eprintln!(
        "libleanshared: with the rest of Init and Std, compiled in {:.1} s, linked in {:.1} s (spec 035 FR50)",
        compiled.as_secs_f64(),
        (start.elapsed() - compiled).as_secs_f64()
    );
    Ok(())
}

/// spec 035 FR51: whether a toolchain for `platform` has the library in parts, too, for programs that run without it. (macOS' has none for now: on ARM
/// some functions of Rust's standard library got a wrong place for the routine that deals with a panic, Jan 1, 2027.)
pub fn has_parts(platform: Platform) -> bool {
    !platform.is_mac()
}

/// The file `name` that the C compiler of [`made_for`] links with, if it has one.
pub(crate) fn of_cc(name: &str) -> Result<Option<PathBuf>, String> {
    let cc = match is_elsewhere() {
        true => crate::kit::compiler()?,
        // (no compiler on Windows has the name `cc`)
        false if cfg!(windows) => "clang".into(),
        false => "cc".into(),
    };
    let asked = Command::new(&cc)
        .arg(format!("-print-file-name={name}"))
        .output();
    let said = asked.map_err(|e| format!("{}: {e}", cc.display()))?;
    let file = PathBuf::from(String::from_utf8_lossy(&said.stdout).trim());
    Ok(file.is_absolute().then_some(file))
}

/// The C++ library that goes into the parts with CaDiCaL, and on Windows what unwinds the stack, which its programs have no other of: archives. (macOS has both
/// itself.) A toolchain that's built where the compiler has none has no parts, and no release is such a one ([`check_parts`]).
fn cxx() -> Result<Option<Vec<PathBuf>>, String> {
    let names: &[&str] = match made_for() {
        platform if !has_parts(platform) => return Ok(None),
        platform if platform.is_mac() => &[],
        platform if platform.is_windows() => &["libc++.a", "libunwind.a"],
        _ => &["libstdc++.a"],
    };
    names.iter().map(|name| of_cc(name)).collect()
}

/// What the library calls by these names, and a program has in their place: the set-up, which is another in a program, and on Linux what the C library
/// got after 2.26, the version that stock Lean's `clang` links with (slean-os's `older_c`).
fn instead() -> &'static [(&'static str, &'static str)] {
    const ALL: [(&str, &str); 4] = [
        ("slean_library_setup", "slean_program_setup"),
        ("closefrom", "slean_closefrom"),
        ("__libc_single_threaded", "slean_single_threaded"),
        ("__isoc23_strtoul", "slean_strtoul"),
    ];
    match made_for().is_linux() {
        true => &ALL,
        false => &ALL[..1],
    }
}

/// The libraries that every host has which links programs, whose names the parts leave to them: the C library's and an unwinder; on Windows the archives of
/// the C library and those that name the system's DLLs, all of which a program's link has (slean-ir's `LEANC_STATIC_LINKER_FLAGS`, and clang's own). (What
/// macOS' have is in a list of the repository's: [`crate::kit::in_macos_libraries`].)
fn of_every_host() -> &'static [&'static str] {
    match made_for() {
        platform if platform.is_mac() => &[],
        Platform::Windows => &[
            "libmingw32.a",
            "libmingwex.a",
            "libmsvcrt.a",
            "libkernel32.a",
            "libadvapi32.a",
            "libshell32.a",
            "libuser32.a",
            "libntdll.a",
            "libsynchronization.a",
            "libpsapi.a",
            "libiphlpapi.a",
            "libuserenv.a",
            "libws2_32.a",
            "libdbghelp.a",
            "libole32.a",
            "libbcrypt.a",
            "libucrtbase.a",
        ],
        Platform::LinuxAarch64 => &[
            "libc.so.6",
            "libm.so.6",
            "libc_nonshared.a",
            "ld-linux-aarch64.so.1",
            "libgcc_s.so.1",
        ],
        _ => &[
            "libc.so.6",
            "libm.so.6",
            "libc_nonshared.a",
            "ld-linux-x86-64.so.2",
            "libgcc_s.so.1",
        ],
    }
}

/// The names that the library `library` gives a program: Lean's, those by which its object code calls slean's, and the runtime's others: in C++, and those of
/// mimalloc's that C code compiled against Lean's own `lean.h` calls (spec 010 FR92). (Of slean's own, `main` is each program's.)
fn given(library: &Path) -> Result<Vec<String>, String> {
    let mut given = match made_for().is_windows() {
        // (a DLL has too few exports for them: they're in the table beside it)
        true => {
            let table = library.with_file_name("win_symtab.txt");
            let names = std::fs::read_to_string(&table);
            let names = names.map_err(|e| format!("{}: {e}", table.display()))?;
            names.lines().map(str::to_string).collect()
        }
        false => shared_lib::called_by_c(library)?,
    };
    given.remove(shared_lib::ENTRY);
    Ok(given.into_iter().collect())
}

/// spec 035 FR51: makes the file `out` with the library `library` and `cxx` in parts, from what the link `args` made it of, packed at zstd's
/// `level`.
fn in_parts(
    args: &[String],
    library: &Path,
    cxx: Vec<PathBuf>,
    (out, level): (&Path, i32),
) -> Result<(), String> {
    let start = std::time::Instant::now();
    // (the first of a Rust link names the exported symbols, and nothing else, and so does Windows' table)
    let is_input = |a: &&String| {
        let name = Path::new(a)
            .file_name()
            .unwrap_or_default()
            .to_string_lossy();
        let is = [".o", ".rlib", ".a"].iter().any(|e| name.ends_with(e));
        let names_alone = ["symbols.o", "win_symtab.o"]
            .iter()
            .any(|n| name.ends_with(n));
        is && !names_alone && Path::new(a).is_file()
    };
    let mut files: Vec<PathBuf> = args.iter().filter(is_input).map(PathBuf::from).collect();
    files.extend(cxx);
    let nothing: Vec<String> = crate::abi_gen::noop_initializers()?;
    let given = given(library)?;
    let mut outside = Vec::new();
    for name in of_every_host() {
        outside.push(of_cc(name)?.ok_or_else(|| format!("cc finds no {name}"))?);
    }
    let made = slean_ir::parts::make::make(
        &slean_ir::parts::make::Library {
            files: &files,
            given: &given,
            instead: instead(),
            nothing: (&nothing, crate::stdlib::NOOP),
            outside: &outside,
            named: &match made_for().is_mac() {
                true => crate::kit::in_macos_libraries()?,
                false => Vec::new(),
            },
            level,
        },
        out,
    )?;
    eprintln!(
        "lean.parts: {} parts, {:.1} MB, in {:.1} s (spec 035 FR51)",
        made.parts,
        made.bytes as f64 / 1e6,
        start.elapsed().as_secs_f64()
    );
    Ok(())
}

/// Puts the library in parts, `made`, into `toolchain`; where there's none, `toolchain` has none.
fn install_parts(made: &Path, toolchain: &Path) -> Result<(), String> {
    let to = toolchain.join("lib/lean").join(slean_ir::parts::FILE);
    let done = match made.is_file() {
        true => std::fs::copy(made, &to).map(drop),
        false if to.is_file() => std::fs::remove_file(&to),
        false => Ok(()),
    };
    done.map_err(|e| format!("{}: {e}", to.display()))
}

/// spec 035 FR51: that the unpacked release `dir` has the library in parts.
pub fn check_parts(dir: &Path) -> Result<(), String> {
    let library = slean_ir::parts::take::Library::of(&dir.join("lib/lean"))?;
    let none = "it was built where the C++ library is no archive (`libstdc++.a`, spec 035 FR51)";
    match library {
        Some(_) => Ok(()),
        None => Err(format!("no lib/lean/{}: {none}", slean_ir::parts::FILE)),
    }
}

/// Puts the library `made` into `toolchain`.
fn install(made: &Path, toolchain: &Path) -> Result<(), String> {
    match made_for().is_windows() {
        true => shared_lib::install_windows(made, toolchain),
        false => shared_lib::install(made, &toolchain.join("lib/lean")),
    }
}

/// What the rest is made by, beside the kept link: `host`'s compiler with its modules, and this program. `None` of a toolchain whose modules
/// are files of their own, a release's: it's built once.
fn by(host: &Path) -> Result<Option<String>, String> {
    let core = host.join("lib/lean").join(slean_pack::install::CORE);
    if !core.is_file() {
        return Ok(None);
    }
    let lean = format!("lean{}", std::env::consts::EXE_SUFFIX);
    let this = std::env::current_exe().map_err(|e| format!("this program: {e}"))?;
    let of = [host.join("bin").join(lean), core, this];
    let digest = |file: &PathBuf| Ok(slean_pack::cdn::digest_file(file)?.1);
    let of: Vec<String> = of.iter().map(digest).collect::<Result<_, String>>()?;
    Ok(Some(of.join("\n")))
}

/// What official Lean's shared libraries have, as `host`'s `lean` says it of the modules in its library ([`slean_ir::jit::leans::listed`]).
fn leans_names(host: &Path) -> Result<String, String> {
    let lean = format!("lean{}", std::env::consts::EXE_SUFFIX);
    let lean = host.join("bin").join(lean);
    let mut lean = slean_oracle::toolchain::users_command(lean);
    lean.arg("--slean-library-names").arg(host.join("lib/lean"));
    let said = lean.stderr(std::process::Stdio::inherit()).output();
    let said = said.map_err(|e| format!("{}: {e}", host.display()))?;
    match said.status.success() {
        true => String::from_utf8(said.stdout).map_err(|e| e.to_string()),
        false => Err(format!(
            "spec 035 FR10: the names of official Lean's libraries: {}",
            said.status
        )),
    }
}

/// The object files, in `dir`, of what the names `there` lack of `Init` and `Std`, compiled by `host`'s `lean` from its library.
fn objects(there: &BTreeSet<String>, dir: &Path, host: &Path) -> Result<Vec<PathBuf>, String> {
    let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let _ = std::fs::remove_dir_all(dir);
    std::fs::create_dir_all(dir).map_err(|e| io(dir, e))?;
    let list = dir.join("there.txt");
    std::fs::write(&list, lines(there)).map_err(|e| io(&list, e))?;
    let lean = format!("lean{}", std::env::consts::EXE_SUFFIX);
    let mut lean = slean_oracle::toolchain::users_command(host.join("bin").join(lean));
    lean.arg("--slean-library-objects")
        .arg(dir)
        .arg(&list)
        .arg(host.join("lib/lean"));
    if is_elsewhere() {
        let target = crate::library_src::objects_target(made_for());
        lean.env(slean_base::env::SLEAN_INTERNAL_OBJECTS_FOR.name, target);
    }
    let made = lean.stderr(std::process::Stdio::inherit()).output();
    let made = made.map_err(|e| format!("{}: {e}", host.display()))?;
    match made.status.success() {
        true => Ok(String::from_utf8_lossy(&made.stdout)
            .lines()
            .map(PathBuf::from)
            .collect()),
        false => Err(format!(
            "spec 035 FR50: the rest of Init and Std: {}",
            made.status
        )),
    }
}

/// The link with the arguments `args` once more, with the objects `rest`, which define `names`, and `made` as what it makes.
fn again(
    args: &[String],
    rest: &[PathBuf],
    names: &BTreeSet<String>,
    made: &Path,
) -> Result<Vec<String>, String> {
    const SCRIPT: &str = "-Wl,--version-script=";
    // (a Mac's linker gives the empty initializer all of its names, whatever defines them)
    let alias = format!("-Wl,-alias,_{},_", crate::stdlib::NOOP);
    let is_defined_now = |arg: &str| {
        arg.strip_prefix(&*alias)
            .is_some_and(|name| names.contains(name))
    };
    // (first of all, as the libraries behind them have what they need)
    let mut all: Vec<String> = rest.iter().map(|o| o.display().to_string()).collect();
    let mut of_output = false;
    for arg in args {
        if std::mem::replace(&mut of_output, arg == "-o") {
            all.push(made.display().to_string());
        } else if let Some(script) = arg.strip_prefix(SCRIPT) {
            let text = std::fs::read_to_string(script).map_err(|e| format!("{script}: {e}"))?;
            let listed: BTreeSet<&str> = text
                .lines()
                .filter_map(|l| l.trim().strip_suffix(';'))
                .collect();
            let more: Vec<String> = names
                .iter()
                .filter(|n| !listed.contains(&***n))
                .cloned()
                .collect();
            let ours = made.with_extension("exports");
            std::fs::write(&ours, shared_lib::exporting(&text, &more)?)
                .map_err(|e| format!("{}: {e}", ours.display()))?;
            all.push(format!("{SCRIPT}{}", ours.display()));
        } else if arg.ends_with("-win_symtab.o") {
            all.push(made.with_file_name("win_symtab.o").display().to_string());
        } else if !is_defined_now(arg) {
            all.push(arg.clone());
        }
    }
    // (a name that nothing defines would be found out only where the library is loaded)
    if made_for().is_linux() {
        all.push("-Wl,-z,defs".into());
    }
    Ok(all)
}

/// The names of `Init` and `Std`, of the static archives that programs are linked with, that the `libleanshared` of the toolchain at `root` doesn't
/// have.
pub fn lacks(root: &Path) -> Result<Vec<String>, String> {
    let lib = root.join("lib/lean");
    let mut has = BTreeSet::new();
    if made_for().is_windows() {
        for dll in shared_lib::WINDOWS_DLLS {
            has.append(&mut shared_lib::exported(&root.join("bin").join(dll))?);
        }
    } else {
        has = shared_lib::exported(&lib.join(shared_lib::soname()))?;
    }
    let mut wanted = BTreeSet::new();
    for archive in crate::library_src::STATIC_ARCHIVES {
        wanted.append(&mut symbols::Library::read(&lib.join(archive))?.defined());
    }
    Ok(wanted.difference(&has).cloned().collect())
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    /// A directory with C sources and what a compiler makes of them.
    struct Dir(PathBuf);

    impl Dir {
        fn new(name: &str) -> Dir {
            let dir = std::env::temp_dir().join(format!("slean-{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            Dir(dir)
        }

        fn at(&self, name: &str) -> String {
            self.0.join(name).display().to_string()
        }

        fn cc(&self, args: &[&str]) {
            let status = Command::new("cc").args(args).current_dir(&self.0).status();
            assert!(status.unwrap().success(), "{args:?}");
        }

        /// The object of the C code `text`.
        fn object(&self, name: &str, text: &str) -> String {
            std::fs::write(self.at("source.c"), text).unwrap();
            let to = self.at(name);
            self.cc(&["-c", "-fPIC", "-o", &to, "source.c"]);
            to
        }
    }

    impl Drop for Dir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// spec 035 FR50: a link is done again when its files are gone, as rustc's own are once it is done: with the rest of the names among its
    /// objects, which call what the library has and are called by it, and exported by the list that rustc wrote for the first one.
    #[test]
    fn the_second_link_has_the_rest_and_exports_it() {
        let dir = Dir::new("whole-library");
        let first = dir.object(
            "first.o",
            "int l_rest(void) __attribute__((weak)); int l_first(void) { return l_rest ? l_rest() : 1; } int hidden(void) { return 0; }",
        );
        std::fs::write(
            dir.at("list"),
            "{\n  global:\n    l_first;\n\n  local:\n    *;\n};",
        )
        .unwrap();
        let library = dir.0.join("libleanshared.so");
        let out = library.display().to_string();
        let script = format!("-Wl,--version-script={}", dir.at("list"));
        let args = ["-shared", &script, &first, "-o", &out].map(String::from);
        dir.cc(&args.each_ref().map(String::as_str));
        assert!(!is_kept(&library, &library));
        keep("cc", &args, &library, &library, None).unwrap();
        assert!(is_kept(&library, &library));
        // cargo gives out what an earlier build made, and this link was another one's
        let earlier = dir.0.join("earlier");
        std::fs::write(&earlier, "another program").unwrap();
        assert!(!is_kept(&library, &earlier));
        std::fs::remove_file(&first).unwrap();

        let kept = kept(&library);
        let line = std::fs::read_to_string(kept.join(ARGS)).unwrap();
        let line = slean_base::response::split(&line);
        assert_eq!(line[0], "cc");
        let rest = dir.object("rest.o", "int l_first(void); int l_rest(void) { return 7; } int l_both(void) { return l_first(); }");
        let names = symbols::object_definitions(Path::new(&rest)).unwrap();
        assert_eq!(names, ["l_both", "l_rest"].map(String::from).into());
        let made = kept.join("libleanshared.so");
        let again = again(&line[1..], &[rest.into()], &names, &made).unwrap();
        dir.cc(&again.iter().map(String::as_str).collect::<Vec<_>>());
        let exports = shared_lib::exported(&made).unwrap();
        assert_eq!(
            exports,
            ["l_both", "l_first", "l_rest"].map(String::from).into()
        );
        let c = "int l_both(void); int main(void) { return l_both() != 7; }";
        let main = dir.object("main.o", c);
        dir.cc(&["-o", "main", &main, made.to_str().unwrap()]);
        assert!(Command::new(dir.at("main")).status().unwrap().success());
    }

    /// spec 035 FR50: on a Mac the empty initializer has the names of those that slean needs nothing of, whatever else defines them. Where the
    /// rest does, it hasn't.
    #[test]
    fn a_name_that_the_rest_defines_is_the_empty_initializers_no_more() {
        let of = |name: &str| format!("-Wl,-alias,_{},_{name}", crate::stdlib::NOOP);
        let args = [
            of("initialize_Init_RCases"),
            of("initialize_Of_Another"),
            "-lm".into(),
        ];
        let names = ["initialize_Init_RCases".to_string()].into();
        let line = again(&args, &["rest.o".into()], &names, Path::new("made")).unwrap();
        assert_eq!(
            line[..3],
            ["rest.o".to_string(), args[1].clone(), args[2].clone()]
        );
    }
}
