//! A shared library of Linux's that has nothing but names, each with an address in this process: what the libraries loaded
//! after it call by them, the dynamic linker binds to these. It has no code and no data. It's made for one process, in its
//! memory, or, where that can't be loaded from, in a directory that is gone after the load.

mod elf;

use crate::jit::shim::LEANS_LIBRARIES;
use std::fs::File;
use std::io::Write as _;
use std::path::{Path, PathBuf};

/// Makes the process have a library, without anything in it, by the name of each of Lean's ([`LEANS_LIBRARIES`]), where it
/// has none: what needs them finds what they have in slean's own program.
pub(super) fn load_leans() -> Result<(), String> {
    for library in LEANS_LIBRARIES {
        let library = format!("{library}{}", std::env::consts::DLL_SUFFIX);
        if !crate::abi::is_loaded(&library) {
            load(&library, &[])?;
        }
    }
    Ok(())
}

/// Loads a library with the names `names`, for every one that's loaded after it. Those that need `library` by name have
/// it by this one.
pub(super) fn load(library: &str, names: &[(String, usize)]) -> Result<(), String> {
    let bytes = elf::bytes(library, names);
    if in_memory(&bytes).is_some_and(|file| crate::abi::load_names(&file).is_ok()) {
        return Ok(());
    }
    in_a_directory(&bytes, |file| crate::abi::load_names(file))
}

/// The path of a file with `bytes` in memory, on a system that has such files and gives them paths.
fn in_memory(bytes: &[u8]) -> Option<PathBuf> {
    #[cfg(target_os = "linux")]
    {
        use std::os::fd::IntoRawFd as _;
        let mut file = slean_olean::archive::memory_file().ok()?;
        file.write_all(bytes).ok()?;
        // (never closed: the loader knows a library by its path, and would take the next file of that number for this one)
        Some(PathBuf::from(format!(
            "/proc/self/fd/{}",
            file.into_raw_fd()
        )))
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = bytes;
        None
    }
}

/// `load` of a file with `bytes` in a directory that nobody else can open, and that goes after it.
fn in_a_directory(
    bytes: &[u8],
    load: impl FnOnce(&Path) -> Result<(), String>,
) -> Result<(), String> {
    let dir = slean_olean::archive::PrivateDir::new();
    let dir = dir.map_err(|e| format!("a directory among the temporary files: {e}"))?;
    let path = dir.path().join("names");
    let file = File::create_new(&path);
    let written = file.and_then(|mut file| file.write_all(bytes));
    written.map_err(|e| format!("{}: {e}", path.display()))?;
    load(&path)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Names of which some begin as others do, and so many that no table of them is flat.
    fn some(test: &str) -> Vec<(String, usize)> {
        let name = |n: &str| format!("slean_names_{test}{n}");
        let mut names = vec![
            (name("_a"), 0x7f12_3456_789a),
            (name("_a_b"), 1),
            (name(""), usize::MAX),
        ];
        names.extend((0..700).map(|i| (name(&format!("_{i}")), 0x7000_0000 + i)));
        names
    }

    /// spec 015 FR18: once the library is loaded, whoever looks a name up finds the address that it was given; from a file
    /// in memory, and from a directory, which is gone then. What needs a library by its name has it. No name is what
    /// implements a declaration, and the library is none that such code is looked for in (which would be asked of the loader:
    /// spec 015 FR34).
    #[cfg(target_os = "linux")]
    #[test]
    fn names_are_where_they_were_said_to_be() {
        let library = format!("libslean_names_{}.so", std::process::id());
        assert!(!crate::abi::is_loaded(&library));
        let from_memory = some("memory");
        load(&library, &from_memory).unwrap();
        assert!(crate::abi::is_loaded(&library));
        let from_a_directory = some("directory");
        let mut at = PathBuf::new();
        let load = |file: &Path| {
            at = file.to_path_buf();
            crate::abi::load_names(file)
        };
        in_a_directory(&elf::bytes("", &from_a_directory), load).unwrap();
        assert!(!at.parent().unwrap().exists());
        for (name, at) in from_memory.iter().chain(&from_a_directory) {
            assert_eq!(crate::abi::lookup_symbol(name) as usize, *at, "{name}");
            assert!(crate::abi::lookup_native(name).is_null(), "{name}");
        }
        assert!(!crate::abi::bindable("slean_names_memory_"));
        let loaded = slean_os::objects::objects();
        let of_names = |o: &&slean_os::objects::Object| o.path().starts_with("/proc/self/fd");
        assert!(loaded.iter().any(|o| of_names(&o)));
        let native = crate::abi::Object::libraries();
        assert!(!native.iter().any(|o| o.file().starts_with("/proc/self/fd")));
    }

    /// spec 015 FR18: nothing in the library may be run.
    #[test]
    fn a_library_of_names_has_no_code() {
        use cranelift_object::object::Endianness;
        use cranelift_object::object::elf::{FileHeader64, PF_R, PF_W};
        use cranelift_object::object::read::elf::{FileHeader as _, ProgramHeader as _};
        for (library, names) in [("libslean_names_test.so", vec![]), ("", some("elf"))] {
            let bytes = elf::bytes(library, &names);
            let header = FileHeader64::<Endianness>::parse(&*bytes).unwrap();
            let e = header.endian().unwrap();
            let segments = header.program_headers(e, &*bytes).unwrap();
            assert_eq!(segments.len(), 3);
            assert!(segments.iter().all(|s| s.p_flags(e) == PF_R | PF_W));
        }
    }
}
