//! spec 031 FR18 (spec 003 FR14): what slean does with a downloaded build archive unpacked into a
//! package's build directory (`Package.fetchBuildArchive`, Lake/Build/Package.lean): its native
//! binaries removed, the directory marked (slean-lake's override of `Package.fetchBuildArchive`).
//! Std only.

/// spec 031 FR18: the file a package's build directory holds once a downloaded build archive
/// (a Reservoir barrel, a GitHub release, `lake build :cache`) was unpacked into it: its URL.
pub const ARCHIVE_MARKER: &str = ".slean-archive";

/// spec 031 FR18 (spec 003 FR14): whether a native binary — a shared library, a static library
/// or an object file, which slean would load (`--load-dynlib`, `--plugin`) or link into one it
/// loads — by its file name. The text files Lake writes beside one (its recorded `.hash`, its
/// `.trace`, the linker's `.rsp` arguments) are not: they hold no code.
pub fn is_native_binary(name: &str) -> bool {
    const EXTS: [&str; 6] = [".so", ".dylib", ".dll", ".a", ".o", ".lib"];
    const TEXT: [&str; 3] = [".hash", ".trace", ".rsp"];
    if TEXT.iter().any(|e| name.ends_with(e)) {
        return false;
    }
    EXTS.iter().any(|e| name.ends_with(e)) || name.contains(".so.")
}

/// spec 031 FR18: whether `file` is inside a build directory a downloaded archive was unpacked into
/// (its [`ARCHIVE_MARKER`] in one of the directories above it, up to the build directory: a
/// library is at most three levels below it, `lib/lean/M.so`).
pub fn in_archive(file: &std::path::Path) -> bool {
    file.ancestors()
        .skip(1)
        .take(4)
        .any(|d| slean_base::observe::exists(d.join(ARCHIVE_MARKER)))
}

/// spec 031 FR18: whether `file` is a program of some system, by the first bytes: its name may be any. A link isn't followed.
fn is_program(file: &std::path::Path) -> std::io::Result<bool> {
    use std::io::Read as _;
    // ELF; Mach-O of 32 and 64 bits, in either order, and of several architectures; what Windows runs
    const FIRST: [&[u8]; 7] = [
        b"\x7fELF",
        b"\xce\xfa\xed\xfe",
        b"\xcf\xfa\xed\xfe",
        b"\xfe\xed\xfa\xce",
        b"\xfe\xed\xfa\xcf",
        b"\xca\xfe\xba\xbe",
        b"MZ",
    ];
    let mut first = Vec::new();
    std::fs::File::open(file)?.take(4).read_to_end(&mut first)?;
    Ok(FIRST.iter().any(|f| first.starts_with(f)))
}

/// spec 031 FR18 (spec 003 FR14): removes every native binary under `dir`, an unpacked build archive, by its name
/// ([`is_native_binary`]) or by its first bytes ([`is_program`]), so that none of the archive's native code is ever loaded,
/// linked or run: Lake rebuilds what it needs from the package's sources. Symbolic links are removed
/// themselves, never followed. The count removed.
pub fn strip_native(dir: &std::path::Path) -> std::io::Result<usize> {
    let mut removed = 0;
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d)? {
            let e = e?;
            let ty = e.file_type()?;
            let path = e.path();
            if ty.is_dir() {
                stack.push(path);
            } else if is_native_binary(&e.file_name().to_string_lossy())
                || (ty.is_file() && is_program(&path)?)
            {
                slean_base::observe::mutate("remove", &path);
                std::fs::remove_file(&path)?;
                removed += 1;
            }
        }
    }
    Ok(removed)
}

/// spec 031 FR18: [`strip_native`] over the unpacked archive in `dir`, then the [`ARCHIVE_MARKER`]
/// (the archive's URL).
pub fn mark_archive(dir: &std::path::Path, url: &str) -> std::io::Result<usize> {
    let n = strip_native(dir)?;
    slean_base::observe::mutate("write", &dir.join(ARCHIVE_MARKER));
    slean_base::replace::replace_file(&dir.join(ARCHIVE_MARKER), format!("{url}\n").as_bytes())?;
    Ok(n)
}
