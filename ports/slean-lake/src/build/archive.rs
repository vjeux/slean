//! spec 031 FR18 (spec 003 FR14): what slean does with a downloaded build archive unpacked into a
//! package's build directory (`Package.fetchBuildArchive`, Lake/Build/Package.lean): its native
//! binaries removed, the directory marked (slean-lake's override of `Package.fetchBuildArchive`).
//! Std only.

/// spec 031 FR18: the file a package's build directory holds once a downloaded build archive
/// (a Reservoir barrel, a GitHub release, `lake build :cache`) was unpacked into it: its URL.
pub const ARCHIVE_MARKER: &str = ".slean-archive";

/// What the name of a native file of an archive ends with where the trace that Lake wrote beside it is kept.
const RECORD: &str = ".trace.archive";

/// spec 031 FR18: where what Lake recorded of the native file `file` of an archive is: its trace, under another name, as what slean makes in that
/// place has its own trace there. ([`crate::build::in_memory`] goes by it.)
pub fn record_of(file: &std::path::Path) -> std::path::PathBuf {
    let mut at = file.as_os_str().to_owned();
    at.push(RECORD);
    at.into()
}

/// spec 031 FR18 (spec 003 FR14): whether a native binary — a shared library, a static library
/// or an object file, which slean would load (`--load-dynlib`, `--plugin`) or link into one it
/// loads — by its file name. The text files Lake writes beside one (its recorded `.hash`, its
/// `.trace`, the linker's `.rsp` arguments) are not: they hold no code. (`<module>.c.o.export` is what Lake
/// calls a module's object: it's an object file as any other.)
pub fn is_native_binary(name: &str) -> bool {
    const EXTS: [&str; 8] = [
        ".so",
        ".dylib",
        ".dll",
        ".a",
        ".o",
        ".o.export",
        ".o.noexport",
        ".lib",
    ];
    const TEXT: [&str; 4] = [".hash", ".trace", ".rsp", RECORD];
    if TEXT.iter().any(|e| name.ends_with(e)) {
        return false;
    }
    EXTS.iter().any(|e| name.ends_with(e)) || name.contains(".so.")
}

/// spec 031 FR18: whether `file` is inside a build directory a downloaded archive was unpacked into
/// (its [`ARCHIVE_MARKER`] in one of the directories above it, up to the build directory: a
/// library is at most three levels below it, `lib/lean/M.so`).
pub fn in_archive(file: &std::path::Path) -> bool {
    archive_of(file).is_some()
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
/// themselves, never followed. So is the trace of a module's C (`<module>.c.trace`), by which slean takes C for what
/// it made of the module's source itself: an archive's is none. The trace of a binary is kept ([`record_of`]), where its new name fits.
/// The count of the binaries removed.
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
                continue;
            }
            let name = e.file_name().to_string_lossy().into_owned();
            let native = name.strip_suffix(".trace").filter(|n| is_native_binary(n));
            if let Some(native) = native {
                let to = record_of(&path.with_file_name(native));
                slean_base::observe::mutate("write", &to);
                // (a name that's too long for the disk with the few bytes more: what loads that library is built here, then)
                if slean_base::replace::place(&path, &to).is_err() {
                    std::fs::remove_file(&path)?;
                }
                continue;
            }
            let is_native = is_native_binary(&name) || (ty.is_file() && is_program(&path)?);
            if is_native || name.ends_with(".c.trace") {
                slean_base::observe::mutate("remove", &path);
                std::fs::remove_file(&path)?;
            }
            removed += usize::from(is_native);
        }
    }
    Ok(removed)
}

/// The line of an [`ARCHIVE_MARKER`] after the URL: what was removed. (Up to 1.18 slean left the modules' objects of an archive and
/// the traces of their C, and its marker had the URL alone.)
const REMOVED: &str =
    "Without its libraries, objects and programs, and the traces of its modules' C.";

/// spec 031 FR18: [`strip_native`] over the unpacked archive in `dir`, then the [`ARCHIVE_MARKER`]
/// (the archive's URL and [`REMOVED`]).
pub fn mark_archive(dir: &std::path::Path, url: &str) -> std::io::Result<usize> {
    let n = strip_native(dir)?;
    slean_base::observe::mutate("write", &dir.join(ARCHIVE_MARKER));
    let said = format!("{url}\n{REMOVED}\n");
    slean_base::replace::replace_file(&dir.join(ARCHIVE_MARKER), said.as_bytes())?;
    Ok(n)
}

/// The directory of the archive that `file` is in, if any.
fn archive_of(file: &std::path::Path) -> Option<&std::path::Path> {
    let above = file.ancestors().skip(1).take(4);
    above
        .into_iter()
        .find(|d| slean_base::observe::exists(d.join(ARCHIVE_MARKER)))
}

/// spec 031 FR18: a build directory `dir` that an older slean unpacked an archive into gets what it would have had from
/// [`mark_archive`]. (Before any job of a build is there: those hold what they made in it. By one process at a time.)
pub fn bring_up_to_date(dir: &std::path::Path) -> std::io::Result<()> {
    let marker = dir.join(ARCHIVE_MARKER);
    let older = || -> std::io::Result<Option<String>> {
        let said = match slean_base::observe::read_to_string(&marker) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            said => said?,
        };
        Ok((said.lines().nth(1) != Some(REMOVED)).then(|| said.trim().to_string()))
    };
    if older()?.is_none() {
        return Ok(());
    }
    let lock = dir.join(".slean-archive.lock");
    let lock = std::fs::File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(lock)?;
    slean_base::sync::lock_file(&lock, false)?;
    match older()? {
        Some(url) => mark_archive(dir, &url).map(drop),
        None => Ok(()),
    }
}
