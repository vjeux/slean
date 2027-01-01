//! spec 035 FR10: what slean's static runtime asks the C library for. Stock Lean's `clang` links a program with the C library of 2.26, which its toolchain brings along
//! (`lib/glibc`), whatever the machine has, and every program has the runtime within it. So nothing in the runtime asks for what the C library got later, whether a program
//! reaches it today or not: that changes with every commit, and only a program that's linked so would tell. (A name that's asked for weakly may be missing.)

use crate::platform::made_for;
use crate::symbols::Library;
use object::read::elf::{ElfFile64, Sym as _};
use std::collections::BTreeMap;
use std::path::Path;

/// The version of the C library that stock Lean's `clang` links programs with.
const STOCK_LEANS: [u32; 3] = [2, 26, 0];

/// What that one has in the part which goes into the program (`lib/glibc`'s `libc_nonshared.a` and `libpthread_nonshared.a`), and only later ones beside it, from 2.33 on.
const WITHIN_THE_PROGRAM: [&str; 13] = [
    "at_quick_exit",
    "atexit",
    "fstat",
    "fstat64",
    "fstatat",
    "fstatat64",
    "lstat",
    "lstat64",
    "mknod",
    "mknodat",
    "pthread_atfork",
    "stat",
    "stat64",
];

/// What the C library `library` has since a version after [`STOCK_LEANS`], each name with the first version that has it.
fn later(library: &Path) -> Result<BTreeMap<String, [u32; 3]>, String> {
    let why = |e: &dyn std::fmt::Display| format!("{}: {e}", library.display());
    let data = std::fs::read(library).map_err(|e| why(&e))?;
    let file = ElfFile64::<object::Endianness>::parse(&*data).map_err(|e| why(&e))?;
    let (endian, sections) = (file.endian(), file.elf_section_table());
    let versions = sections.versions(endian, &*data).map_err(|e| why(&e))?;
    let versions = versions.ok_or_else(|| why(&"its names have no versions"))?;
    let names = sections.symbols(endian, &*data, object::elf::SHT_DYNSYM);
    let names = names.map_err(|e| why(&e))?;
    let mut since: BTreeMap<String, [u32; 3]> = BTreeMap::new();
    for (i, symbol) in names.enumerate() {
        if symbol.is_undefined(endian) {
            continue;
        }
        let version = versions.version(versions.version_index(endian, i).into());
        let version = version.map_err(|e| why(&e))?.map(|v| v.name());
        let version = version.and_then(|v| std::str::from_utf8(v).ok()?.strip_prefix("GLIBC_"));
        // (one that has no such version is no program's to ask for)
        let Some(version) = version.and_then(crate::release::glibc_version) else {
            continue;
        };
        let name = names.symbol_name(endian, symbol).map_err(|e| why(&e))?;
        let name = String::from_utf8_lossy(name).into_owned();
        let first = since.entry(name).or_insert(version);
        *first = version.min(*first);
    }
    since.retain(|name, version| {
        *version > STOCK_LEANS && !WITHIN_THE_PROGRAM.contains(&name.as_str())
    });
    Ok(since)
}

/// That the static runtime `archive` asks the C library for nothing that this got after [`STOCK_LEANS`]. Only Linux' has versions.
pub fn check(archive: &Path) -> Result<(), String> {
    if !made_for().is_linux() {
        return Ok(());
    }
    let runtime = Library::read_lenient(archive)?;
    let own = runtime.defined();
    let mut newer = Vec::new();
    for name in ["libc.so.6", "libm.so.6"] {
        let library = crate::whole_library::of_cc(name)?;
        let library = library.ok_or_else(|| format!("cc finds no {name}"))?;
        for (name, [major, minor, _]) in later(&library)? {
            if !own.contains(&name) && runtime.undefined().contains(&name) {
                newer.push(format!("`{name}`, of {major}.{minor}"));
            }
        }
    }
    if newer.is_empty() {
        return Ok(());
    }
    Err(format!(
        "{} asks the C library for {}: stock Lean's `clang` links programs with that of {}.{} (spec 035 FR10; slean-os's `older_c`)",
        archive.display(),
        newer.join(", "),
        STOCK_LEANS[0],
        STOCK_LEANS[1]
    ))
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use std::process::Command;

    /// spec 035 FR10: a runtime that asks for what the C library got after stock Lean's isn't built. (Red first: from Dec 31 2026 on the heap asked for `memfd_create` in each
    /// program, and no program that's linked with stock Lean's `clang` could be linked any more. 31 of its tests were red, and nothing that a landing waits for.)
    #[test]
    fn a_runtime_that_needs_a_newer_c_library_is_refused() {
        let dir = std::env::temp_dir().join(format!("slean-older-c-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let archive = |name: &str, text: &str| {
            let (c, o, lib) = (dir.join("x.c"), dir.join("x.o"), dir.join(name));
            std::fs::write(&c, text).unwrap();
            let run = |cmd: &mut Command| assert!(cmd.status().unwrap().success());
            run(Command::new("cc").args(["-c", "-o"]).args([&o, &c]));
            run(Command::new("ar").arg("qc").args([&lib, &o]));
            lib
        };
        // (`pthread_create` has a new version, too, in 2.34, `fopen` an old one alone, and `stat` was in the program itself before 2.33)
        let old = "void *fopen(const char *, const char *); int pthread_create(void); int stat(void);\n\
                   int uses(void) { return pthread_create() + stat() + !!fopen(\"x\", \"r\"); }\n";
        check(&archive("old.a", old)).unwrap();
        let new = "int memfd_create(const char *, unsigned); int uses(void) { return memfd_create(\"x\", 0); }\n";
        let why = check(&archive("new.a", new)).unwrap_err();
        assert!(
            why.contains("asks the C library for `memfd_create`, of 2.27:"),
            "{why}"
        );
        // (whoever can do without it, or has it)
        let weak = new.replace("int memfd_create", "__attribute__((weak)) int memfd_create");
        check(&archive("weak.a", &weak)).unwrap();
        let own = "int memfd_create(const char *name, unsigned flags) { return -1; }\n";
        check(&archive("own.a", own)).unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
