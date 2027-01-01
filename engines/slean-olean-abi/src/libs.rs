//! The libraries loaded in this process, for closure code pointers (`get_loaded_libs`, lean4
//! `src/runtime/compact.cpp`).

use slean_base::file::FileId;

/// A loaded library: its load address, where it ends and the loader's name for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibInfo {
    pub base_addr: usize,
    /// The address past its last segment.
    pub end: usize,
    pub id: String,
}

/// Every loaded library, sorted by load address. The program is one of them, and has an empty name on every system ([`library_identity`]): the loaders of macOS and Windows have a path for it, which another
/// copy of it hasn't.
pub fn loaded_libs() -> Vec<LibInfo> {
    let info = |(i, o): (usize, slean_os::objects::Object)| LibInfo {
        base_addr: o.base,
        end: o.parts.iter().map(|part| part.end).max().unwrap_or(o.base),
        id: match i {
            // (the loader's first)
            0 => String::new(),
            _ => o.name.to_string_lossy().into_owned(),
        },
    };
    let all = slean_os::objects::objects().into_iter().enumerate();
    let mut libs: Vec<LibInfo> = all.map(info).collect();
    libs.sort_by_key(|l| l.base_addr);
    libs
}

/// spec 043 FR10: what a region's library table records beside a library's name, its file's
/// identity. A library linked again at the same
/// path, such as a plugin after an edit, then refuses a region
/// saved against the one before: its closures' code moved by the base address alone would land
/// elsewhere in the new code. The program itself (an empty name) is known by what the linker wrote into it to tell that
/// build from any other, so a copy of it is the same one, and so it is under another name (a hard link moves its file's
/// time): a snapshot saved by another build of slean is refused rather than read with its closures pointing
/// into other code (it crashed `--incr-load`). Where the linker wrote nothing it's the file that runs. A library's
/// file is the one this process loaded, not what is at its path by now. None for a file that cannot be read.
pub fn library_identity(id: &str) -> Option<String> {
    if !id.is_empty() {
        return slean_base::natives::library_file(id).map(|id| id.to_string());
    }
    let build = slean_os::objects::build_id();
    let build = build.map(|id| id.iter().map(|b| format!("{b:02x}")).collect::<String>());
    let file = || match cfg!(target_os = "linux") {
        // (the running file, also once another was moved to its path)
        true => FileId::at(std::path::Path::new("/proc/self/exe"), true),
        false => FileId::at(&std::env::current_exe().ok()?, true),
    };
    let build = build.map(|id| format!("build {id}"));
    build.or_else(|| file().map(|id| id.to_string()))
}

/// The identity a region's table gives a library whose own is not known ([`library_identity`]): no
/// library's, so that a read of the region is refused.
pub const UNKNOWN_IDENTITY: &str = "?";

/// A library table's name ([`library_identity`]): the library's path, then, for a region saved
/// since spec 043 FR10, a NUL and its identity.
pub fn split_library_id(id: &str) -> (&str, Option<&str>) {
    match id.split_once('\0') {
        Some((path, identity)) => (path, Some(identity)),
        None => (id, None),
    }
}

/// The libraries (of `libs`, sorted) containing the code pointers `funs` (`used_libs`).
pub fn used_libs(
    libs: &[LibInfo],
    funs: impl Iterator<Item = usize>,
) -> Result<Vec<LibInfo>, String> {
    let mut used = vec![false; libs.len()];
    for f in funs {
        let i = libs.partition_point(|l| l.base_addr <= f);
        if i == 0 || f >= libs[i - 1].end {
            return Err("closure function pointer does not belong to any loaded library".into());
        }
        used[i - 1] = true;
    }
    Ok(libs
        .iter()
        .zip(used)
        .filter(|(_, u)| *u)
        .map(|(l, _)| l.clone())
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 043 FR10: the program has no name among the libraries, whatever the system's loader calls it: what a snapshot says of it is its build, which a copy and a hard link of it have, too. (On macOS and
    /// Windows it had its path and its file's identity, so a snapshot was refused once the file had one more name.)
    #[test]
    fn the_program_is_known_by_its_build_alone() {
        let here = the_program_is_known_by_its_build_alone as *const () as usize;
        let of = used_libs(&loaded_libs(), [here].into_iter()).unwrap();
        let [program] = &of[..] else { panic!("{of:?}") };
        assert_eq!(program.id, "");
        assert!((program.base_addr..program.end).contains(&here));
        let unnamed = loaded_libs().into_iter().filter(|l| l.id.is_empty());
        assert!(unnamed.into_iter().any(|l| l == *program));
    }
}
