//! spec 031 FR130: where a Lean toolchain is installed. Whoever needs a file of one asks a [`Toolchain`] for it, and only
//! this file makes one: from where this program lies, from `LEAN_SYSROOT`, or from what Lake's own rules
//! chose.

use crate::env::LEAN_SYSROOT;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A Lean toolchain: the directory with its programs in `bin` and its library in `lib/lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Toolchain(PathBuf);

impl Toolchain {
    /// The one this program is of: the directory above its own (`IO.appDir`), which `lean --print-prefix` prints.
    /// Looked for once: a process stays the program it was started from, and Lake asks for each module.
    pub fn own() -> Option<Toolchain> {
        Toolchain::own_kept().cloned()
    }

    fn own_kept() -> Option<&'static Toolchain> {
        static OWN: crate::sync::OnceLock<Option<Toolchain>> = crate::sync::OnceLock::new();
        OWN.get_or_init(|| Toolchain::of_program(&std::env::current_exe().ok()?))
            .as_ref()
    }

    /// The one that slean's own code in this process is of: this program's, or, for a program that slean's `leanc` linked, that whose
    /// `libleanshared` it has loaded. (There may be none there: a program that has slean's code within it is none's.)
    fn sleans() -> Option<&'static Toolchain> {
        static SLEANS: crate::sync::OnceLock<Option<Toolchain>> = crate::sync::OnceLock::new();
        let own = || Toolchain::own().filter(Toolchain::is_there);
        let of_the_library = || Toolchain::of_library(&slean_os::objects::own()?.path());
        SLEANS
            .get_or_init(|| own().or_else(of_the_library))
            .as_ref()
    }

    /// The one that `file`, slean's shared library, lies in: beside its modules, and on Windows beside its programs.
    fn of_library(file: &Path) -> Option<Toolchain> {
        let up = if cfg!(windows) { 2 } else { 3 };
        Some(Toolchain(real_path(file).ok()?.ancestors().nth(up)?.into()))
    }

    fn of_program(exe: &Path) -> Option<Toolchain> {
        // (its real path, but as it was started on Windows)
        let real = match cfg!(windows) {
            true => Some(as_lean_names(&exe.to_string_lossy()).into()),
            false => exe.canonicalize().ok(),
        };
        let exe = real.as_deref().unwrap_or(exe);
        Some(Toolchain(exe.parent()?.parent()?.to_path_buf()))
    }

    /// The one that `LEAN_SYSROOT` names to what runs here. (Beside this file, the ports of Lean's and Lake's own
    /// functions read it, which answer as those do.)
    pub fn named() -> Option<Toolchain> {
        Some(Toolchain(LEAN_SYSROOT.get()?.into()))
    }

    /// `Lean.findSysroot`, asked by a program of Lean's own: the one that `LEAN_SYSROOT` names, else its own.
    pub fn of_tool() -> Option<Toolchain> {
        Toolchain::named().or_else(Toolchain::own)
    }

    /// The one whose library this process has in it, whatever `LEAN_SYSROOT` says (another Lake's `lake env` leaves that set):
    /// the program's own, or, for a user's program that is linked with slean's library, the one that this lies in. Where there's none, as around a test,
    /// it's the one that's named.
    pub fn loaded() -> Result<Toolchain, String> {
        let sleans = Toolchain::sleans();
        let there = sleans.filter(|t| t.is_there()).cloned();
        let named = || Some(Toolchain(LEAN_SYSROOT.in_the_process()?.into()));
        there.or_else(named).ok_or_else(|| {
            let lean = sleans.map(|t| format!(" ({} isn't there)", t.program("lean").display()));
            let lean = lean.unwrap_or_default();
            format!("no Lean toolchain around this program or its library{lean}: set LEAN_SYSROOT")
        })
    }

    /// The one at `root`, which Lake found by the rules of its own (`Lake.findInstall?`: slean-lake's
    /// `install_path::lean_root`), or a test made.
    pub fn at(root: impl Into<PathBuf>) -> Toolchain {
        Toolchain(root.into())
    }

    /// Its directory.
    pub fn root(&self) -> &Path {
        &self.0
    }

    /// Its program `name`.
    pub fn program(&self, name: &str) -> PathBuf {
        let file = format!("{name}{}", std::env::consts::EXE_SUFFIX);
        self.0.join("bin").join(file)
    }

    /// Names it to `program`, whose tools of Lean's then use it ([`Toolchain::of_tool`]).
    pub fn name_to<'a>(&self, program: &'a mut Command) -> &'a mut Command {
        program.env(LEAN_SYSROOT.name, &self.0)
    }

    /// The directory of its modules and libraries.
    pub fn lib_dir(&self) -> PathBuf {
        self.0.join("lib").join("lean")
    }

    /// Its shared library `lib<name>`, on Windows beside its programs (`Lake.leanSharedLibDir`).
    pub fn library(&self, name: &str) -> PathBuf {
        let file = format!("lib{name}{}", std::env::consts::DLL_SUFFIX);
        match cfg!(windows) {
            true => self.0.join("bin").join(file),
            false => self.lib_dir().join(file),
        }
    }

    /// Whether `path` lies in its library, as it's written.
    fn holds(&self, path: &Path) -> bool {
        path.strip_prefix(&self.0)
            .is_ok_and(|below| below.starts_with("lib/lean"))
    }

    /// Whether there is one: a package's `.lake/build` has a `bin` and a `lib/lean` too, and no `lean`.
    fn is_there(&self) -> bool {
        self.program("lean").is_file() && self.lib_dir().is_dir()
    }

    /// Whether the library `lib_dir` is one of another toolchain than this: beside a `lean` that is neither this one's nor a
    /// link to it or a copy, which has its size. (A directory that's no toolchain's, as a package's, is nobody's.)
    fn is_another_s(&self, lib_dir: &Path) -> bool {
        let size = |lean: PathBuf| Some(std::fs::metadata(lean).ok()?.len());
        let its = || {
            let real = lib_dir.canonicalize().ok()?;
            size(Toolchain(real.ancestors().nth(2)?.into()).program("lean"))
        };
        let own = size(self.program("lean"));
        own.is_some() && its().is_some_and(|its| Some(its) != own)
    }

    /// Whether its `lean` is the one beside this program: this slean's own, by whatever path.
    pub fn is_own(&self) -> bool {
        is_own_lean(&self.program("lean"))
    }

    /// Whether `lean` is its, by its real path: another file elsewhere has another library beside it, whatever it holds.
    fn has_lean(&self, lean: &Path) -> bool {
        let real = |p: &Path| crate::observe::canonicalize(p).ok();
        real(lean).is_some_and(|lean| real(&self.program("lean")) == Some(lean))
    }
}

/// A path that Windows gives a file, as Lean's `lean_io_realpath` and `lean_io_app_path` name it there: without the prefix of one
/// that's taken as it is, and a drive by its small letter.
pub fn as_lean_names(real: &str) -> String {
    let path = match real.strip_prefix(r"\\?\") {
        Some(rest) => match rest.strip_prefix(r"UNC\") {
            Some(share) => format!(r"\\{share}"),
            None => rest.to_string(),
        },
        None => real.to_string(),
    };
    match path.as_bytes() {
        [drive, b':', ..] => format!("{}{}", drive.to_ascii_lowercase() as char, &path[1..]),
        _ => path,
    }
}

/// The real path of `path`, as Lean's `lean_io_realpath` gives it. No recorder hears of it ([`crate::observe::canonicalize`]).
pub fn real_path(path: &Path) -> std::io::Result<PathBuf> {
    let real = std::fs::canonicalize(path)?;
    Ok(match cfg!(windows) {
        true => as_lean_names(&real.to_string_lossy()).into(),
        false => real,
    })
}

/// Whether `path` is this program's toolchain's library or a file of it: Lean's own modules, which no Lake builds.
pub fn is_in_own_library(path: &Path) -> bool {
    Toolchain::own_kept().is_some_and(|own| own.holds(path))
}

/// spec 004 FR88: leaves a line for the full check ([`crate::crash`]) where this process of slean's reads the module's file `file`
/// from the library of another toolchain than slean's (by where the file is, not by its path: a link to one of stock Lean's is one). A
/// check that hands its own `LEAN_SYSROOT` on to slean, by which it finds stock Lean, says of stock Lean's library what it says of
/// slean's: some did.
pub fn note_another_s_module(file: &Path) {
    if !crate::crash::is_read() {
        return;
    }
    let real = file.canonicalize();
    let real = real.as_deref().unwrap_or(file);
    // (a package's directory of modules has the same form, and nobody asks for a `lean` beside it)
    if crate::layout::in_build(real).is_some() {
        return;
    }
    let library = |dir: &&Path| dir.ends_with("lib/lean");
    if let Some(lib_dir) = real.ancestors().skip(1).find(library) {
        note_another_s(lib_dir);
    }
}

/// [`note_another_s_module`] of the library `lib_dir`.
fn note_another_s(lib_dir: &Path) {
    static NOTED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
    let noted = || NOTED.swap(true, std::sync::atomic::Ordering::Relaxed);
    if let Some(sleans) = Toolchain::sleans()
        && sleans.is_another_s(lib_dir)
        && !noted()
    {
        let lib_dir = lib_dir.to_string_lossy();
        crate::crash::note("runs on another toolchain", lib_dir.as_bytes());
    }
}

/// [`note_another_s_module`] of the toolchain that has `program` in its `bin`, which is about to be started.
pub fn note_another_s_program(program: &Path) {
    if crate::crash::is_read()
        && let Some(root) = program.parent().and_then(Path::parent)
    {
        note_another_s(&Toolchain(root.into()).lib_dir());
    }
}

/// Whether `lean` is the one beside this program ([`Toolchain::is_own`]).
pub fn is_own_lean(lean: &Path) -> bool {
    Toolchain::own().is_some_and(|own| own.has_lean(lean))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR11: what Windows gives for a file is named as Lean names it: a drive's small letter, a share's two backslashes, and
    /// none of the prefix for a path taken as it is.
    #[test]
    fn a_path_of_windows_is_named_as_lean_names_it() {
        let named = as_lean_names;
        assert_eq!(named(r"\\?\C:\Users\José\a.lean"), r"c:\Users\José\a.lean");
        assert_eq!(named(r"\\?\UNC\host\share\a.lean"), r"\\host\share\a.lean");
        assert_eq!(named(r"D:\a"), r"d:\a");
        assert_eq!(named("é"), "é");
        assert_eq!(named(""), "");
    }

    /// spec 031 FR130, spec 035 FR10: slean's library that a user's program is linked with is of the toolchain that it lies in, by whatever name of Lean's the
    /// program was linked with it, and however its path is written.
    #[test]
    fn a_library_is_of_the_toolchain_that_it_lies_in() {
        let d = std::env::temp_dir().join(format!("slean-library-of-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let its = Toolchain::at(&d);
        std::fs::create_dir_all(its.lib_dir()).unwrap();
        std::fs::create_dir_all(d.join("bin")).unwrap();
        let beside = match cfg!(windows) {
            true => d.join("bin"),
            false => its.lib_dir(),
        };
        let library = beside.join("a library");
        std::fs::write(&library, "").unwrap();
        let real = Toolchain::at(real_path(&d).unwrap());
        let and_back = beside.join("..").join(beside.file_name().unwrap());
        for file in [library.clone(), and_back.join("a library")] {
            assert_eq!(Toolchain::of_library(&file), Some(real.clone()));
        }
        #[cfg(unix)]
        {
            let linked = d.join("linked");
            std::os::unix::fs::symlink(&library, &linked).unwrap();
            assert_eq!(Toolchain::of_library(&linked), Some(real));
        }
        assert_eq!(Toolchain::of_library(&beside.join("no library")), None);
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 031 FR130: a program's toolchain is the one its file lies in, by whatever link it was started; a `lean` is
    /// a toolchain's by where it lies: a symbolic link to it is, a copy or a hard link elsewhere isn't; and
    /// where there is no `lean`, there is no toolchain.
    #[cfg(unix)]
    #[test]
    fn a_toolchain_is_where_its_programs_lie() {
        let d = std::env::temp_dir().join(format!("slean-toolchain-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (one, two) = (d.join("one"), d.join("two"));
        for t in [&one, &two] {
            std::fs::create_dir_all(t.join("bin")).unwrap();
            std::fs::write(t.join("bin/lean"), "lean").unwrap();
        }
        std::os::unix::fs::symlink("lean", one.join("bin/lake")).unwrap();
        std::fs::create_dir_all(d.join("three/bin")).unwrap();
        std::fs::hard_link(one.join("bin/lean"), d.join("three/bin/lean")).unwrap();
        std::os::unix::fs::symlink(&one, d.join("linked")).unwrap();
        let real = Toolchain::at(one.canonicalize().unwrap());
        for exe in ["one/bin/lean", "one/bin/lake", "linked/bin/lake"] {
            assert_eq!(
                Toolchain::of_program(&d.join(exe)),
                Some(real.clone()),
                "{exe}"
            );
        }
        // (replaced while it runs: its file is there no more)
        let gone = real.root().join("bin/lean (deleted)");
        assert_eq!(Toolchain::of_program(&gone), Some(real.clone()));
        for (lean, its) in [
            ("one/bin/lake", true),
            ("linked/bin/lean", true),
            ("two/bin/lean", false),
            ("three/bin/lean", false),
            ("none/bin/lean", false),
        ] {
            assert_eq!(real.has_lean(&d.join(lean)), its, "{lean}");
        }
        for (path, its) in [
            ("lib/lean", true),
            ("lib/lean/Init/Prelude.olean", true),
            ("lib/leanx/A.olean", false),
            ("lib/A.olean", false),
        ] {
            assert_eq!(real.holds(&real.root().join(path)), its, "{path}");
        }
        assert!(!real.holds(&two.join("lib/lean")));
        assert!(!real.is_there());
        std::fs::create_dir_all(real.lib_dir()).unwrap();
        assert!(real.is_there());
        // spec 004 FR88: another toolchain's library is one beside another `lean`, by whatever path; a link's or a copy's
        // isn't, nor a package's directory of modules.
        std::fs::write(two.join("bin/lean"), "another lean").unwrap();
        std::fs::create_dir_all(two.join("lib/lean")).unwrap();
        std::fs::create_dir_all(d.join("three/lib")).unwrap();
        std::os::unix::fs::symlink(two.join("lib/lean"), d.join("three/lib/lean")).unwrap();
        std::fs::create_dir_all(d.join("four/bin")).unwrap();
        std::fs::copy(one.join("bin/lean"), d.join("four/bin/lean")).unwrap();
        std::fs::create_dir_all(d.join("four/lib/lean")).unwrap();
        for (dir, is) in [
            ("one/lib/lean", false),
            ("linked/lib/lean", false),
            ("two/lib/lean", true),
            ("three/lib/lean", true),
            ("four/lib/lean", false),
            ("p/.lake/build/lib/lean", false),
            ("none/lib/lean", false),
        ] {
            assert_eq!(real.is_another_s(&d.join(dir)), is, "{dir}");
        }
        // A program that Lake made lies in a directory of the same form.
        let built = Toolchain::of_program(&d.join("p/.lake/build/bin/program")).unwrap();
        std::fs::create_dir_all(built.lib_dir()).unwrap();
        assert!(!built.is_there());
        std::fs::remove_dir_all(&d).unwrap();
    }
}
