//! spec 031 FR135: where Lake keeps a package's files. The package's configuration says it (`buildDir`, `leanLibDir`,
//! `irDir`), and only Lake reads that. Whoever works with a package's files is given its [`Layout`]. Lake's defaults
//! (`Lake/Config/Defaults.lean`) are spelled here and nowhere else: for Lake, for what has to be known before a
//! configuration is read, and for a process that reads none.

use std::path::{Path, PathBuf};

/// `Lake.defaultLakeDir`: in a package's directory, what Lake keeps there. No configuration changes it.
pub const LAKE_DIR: &str = ".lake";
/// `Lake.defaultPackagesDir`, in [`LAKE_DIR`]: the packages that a workspace has from elsewhere.
pub const PACKAGES: &str = "packages";
/// `Lake.defaultBuildDir`, in [`LAKE_DIR`].
pub const BUILD: &str = "build";
/// `Lake.defaultLeanLibDir`, in a build directory: the modules.
pub const LEAN_LIB: &str = "lib/lean";
/// `Lake.defaultIrDir`, in a build directory: the modules' C and objects, and what Lake gives `lean`.
pub const IR: &str = "ir";

/// `file` in the Lake directory of the package at `dir`.
pub fn in_lake_dir(dir: &Path, file: &str) -> PathBuf {
    dir.join(LAKE_DIR).join(file)
}

/// Where the files of a package are.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    /// Its name, as a manifest has it (`Lean.Name.toString`).
    pub name: String,
    /// Its directory, the one with its configuration.
    pub dir: PathBuf,
    /// `Lake.Package.buildDir`.
    pub build: PathBuf,
    /// `Lake.Package.leanLibDir`.
    pub lib: PathBuf,
    /// `Lake.Package.irDir`.
    pub ir: PathBuf,
}

impl Layout {
    /// That of the package `name` at `dir`, if its configuration sets none of these directories.
    pub fn by_default(name: &str, dir: &Path) -> Layout {
        let build = in_lake_dir(dir, BUILD);
        Layout {
            name: name.to_string(),
            dir: dir.to_path_buf(),
            lib: build.join(LEAN_LIB),
            ir: build.join(IR),
            build,
        }
    }

    /// What its files are filed under where those of several packages are: the paths in an object of the channel, and the
    /// records and modules of a pack. It's the name of the directory that Lake clones it into, by which any process knows
    /// whose a file is ([`in_build`]).
    pub fn key(&self) -> String {
        directory_of(&self.name)
    }

    /// Whether what an install brings can lie in the package's library: a pack there is read as this package's
    /// ([`library_of`]). It isn't where the package sets a directory of its own, nor where its directory is called otherwise:
    /// one that's required with a `subDir`, or that somebody has by a link. It may be called as another package of the
    /// workspace, whose modules would then be read there as they were installed.
    pub fn takes_an_install(&self) -> bool {
        // (where Lake has yet to clone it, it will be called as the path says)
        let real = |dir: &Path| match crate::observe::canonicalize(dir) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Some(dir.to_path_buf()),
            real => real.ok(),
        };
        self.is_default() && library_of(&self.lib, real) == Some(self.key())
    }

    /// Whether the package sets no directory of its own. Any process finds what belongs to a file of such a package by
    /// the file's path ([`in_build`]). So only these get their modules from the CDN, and only their modules' packs hold
    /// Lake's records; the records of the others are files, as stock Lake's.
    pub fn is_default(&self) -> bool {
        *self == Layout::by_default(&self.name, &self.dir)
    }
}

/// `Lake.PackageEntry.materialize`: the name of the directory of the package `name` among those that a workspace has from
/// elsewhere. That's the name without its quotes.
pub fn directory_of(name: &str) -> String {
    name.replace(['«', '»'], "")
}

/// The packages of a workspace, its own first, and the directory of that one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Workspace {
    pub dir: PathBuf,
    pub packages: Vec<Layout>,
}

/// A file in the build directory of a package that sets no directory of its own.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InBuild {
    /// The build directory.
    pub build: PathBuf,
    /// The name of the package's directory: for a package that a workspace has from elsewhere, the package's.
    pub package: String,
    /// The file's path there, its parts separated by `/`.
    pub file: String,
}

/// What the file at `path` is, if it's in the build directory of such a package. (On Windows its parts may be separated by
/// `/` and by `\`.)
pub fn in_build(path: &Path) -> Option<InBuild> {
    let text = path.to_str()?;
    let slashes = text.replace('\\', "/");
    let build = format!("/{LAKE_DIR}/{BUILD}/");
    let whole = |dir: String, slashes: &str| {
        let at = slashes.rfind(&build)?;
        let (package, file) = (&slashes[..at], &slashes[at + build.len()..]);
        Some(InBuild {
            build: PathBuf::from(&dir[..at + build.len() - 1]),
            package: package.rsplit('/').next()?.to_string(),
            file: file.to_string(),
        })
    };
    if !slashes.contains("//") && !slashes.contains("/./") {
        return whole(text.to_string(), &slashes);
    }
    // One directory has many names (`leanLibDir = "./lib/lean/"`), and what it holds one: without the parts that say
    // nothing. (What stands before the first `/`, and a second one there, name a disk or a machine on Windows.)
    let (disk, rest) = slashes.split_once('/')?;
    let machine = if rest.starts_with('/') { "/" } else { "" };
    let named = rest.split('/').filter(|part| !matches!(*part, "" | "."));
    let named: Vec<&str> = named.collect();
    let plain = format!("{disk}/{machine}{}", named.join("/"));
    whole(plain.clone(), &plain)
}

/// The package that has its library in the directory `lib`, if any does that sets no directory of its own ([`Layout::key`]):
/// the one that its directory, the one with `.lake`, is called as. That's by its real path, which `real` says, however `lib`
/// is written and whatever links lead there. So any process gives the same answer, who installs something there as who
/// reads it.
pub fn library_of(lib: &Path, real: impl Fn(&Path) -> Option<PathBuf>) -> Option<String> {
    let library = in_lake_dir(Path::new(""), BUILD).join(LEAN_LIB);
    let above = |lib: &Path| {
        let there = lib.ends_with(&library);
        let dir = lib.ancestors().nth(library.iter().count());
        // (`.lake/build/lib/lean` itself is in the current directory)
        let here = |dir: &Path| match dir.as_os_str().is_empty() {
            true => PathBuf::from("."),
            false => dir.to_path_buf(),
        };
        dir.filter(|_| there).map(here)
    };
    // (only the package's directory is asked for its real path: its `.lake` may be a link to another disk)
    let dir = above(lib).or_else(|| above(&real(lib)?))?;
    Some(real(&dir)?.file_name()?.to_str()?.to_string())
}

/// The module's path (`A/B`), of the file `olean` in a library directory called as Lake calls it by default, and the
/// directory of its C beside that, whatever the build directory is called.
pub fn ir_beside(olean: &Path) -> Option<(PathBuf, PathBuf)> {
    let lib = olean.ancestors().find(|d| d.ends_with(LEAN_LIB))?;
    let build = lib.ancestors().nth(Path::new(LEAN_LIB).iter().count())?;
    let module = olean.strip_prefix(lib).ok()?.to_path_buf();
    Some((build.join(IR), module))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR135: a package that sets a directory of its own is told from one that doesn't, however a path is written;
    /// and a file of the latter is known by its path.
    #[test]
    fn a_package_s_files_are_where_its_configuration_says() {
        let dir = Path::new("/w/.lake/packages/dep");
        let plain = Layout::by_default("dep", dir);
        assert!(plain.is_default());
        assert_eq!(plain.key(), "dep");
        let quoted = Layout::by_default("«doc-gen4»", Path::new("/w/.lake/packages/doc-gen4"));
        assert_eq!(in_build(&quoted.lib).unwrap().package, quoted.key());
        assert_eq!(plain.lib, dir.join(".lake/build/lib/lean"));
        assert_eq!(plain.ir, dir.join(".lake/build/ir"));
        let with_slash = Layout {
            lib: PathBuf::from("/w/.lake/packages/dep/.lake/build/lib/lean/"),
            ..plain.clone()
        };
        assert!(with_slash.is_default());
        for own in [
            Layout {
                build: dir.join("out"),
                ..plain.clone()
            },
            Layout {
                lib: dir.join(".lake/build/lib"),
                ..plain.clone()
            },
            Layout {
                ir: dir.join(".lake/build/c"),
                ..plain.clone()
            },
        ] {
            assert!(!own.is_default() && !own.takes_an_install(), "{own:?}");
        }
        let found = in_build(&plain.lib.join("A/B.trace")).unwrap();
        assert_eq!(found.build, plain.build);
        assert_eq!(found.package, "dep");
        assert_eq!(found.file, "lib/lean/A/B.trace");
        let windows = in_build(Path::new(r"C:\w\.lake/build\lib\lean\A.trace")).unwrap();
        assert_eq!(windows.build, Path::new(r"C:\w\.lake/build"));
        assert_eq!(
            (&*windows.package, &*windows.file),
            ("w", "lib/lean/A.trace")
        );
        assert_eq!(in_build(&dir.join("out/lib/lean/A.trace")), None);
        // however the configuration writes the directory
        for lib in [
            "/w/.lake/packages/dep/.lake/build/lib/lean//",
            "/w/.lake/packages/dep/.lake/build/./lib/lean/",
            "/w/.lake/packages//dep/./.lake//build/lib/./lean/",
        ] {
            assert_eq!(
                in_build(Path::new(&format!("{lib}A/B.trace"))).unwrap(),
                found
            );
        }
        let share = in_build(Path::new(r"\\host\w\.lake\build\lib\lean\\A.trace")).unwrap();
        assert_eq!(share.build, Path::new("//host/w/.lake/build"));
        assert_eq!(share.file, "lib/lean/A.trace");
    }

    /// spec 017 FR80, spec 035 FR22: whose library a directory is goes by what the package's directory is really called, for
    /// who installs something there as for who reads it, whatever way leads there. One called otherwise takes no install.
    #[test]
    fn a_library_is_the_package_s_whose_directory_it_really_is() {
        let root = std::env::temp_dir().join(format!("slean-library-of-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let packages = root.join("packages");
        let lib = |dir: &Path| dir.join(".lake/build/lib/lean");
        let of = |lib: &Path| library_of(lib, |dir| dir.canonicalize().ok());
        for name in ["dep", "doc-gen4"] {
            std::fs::create_dir_all(lib(&packages.join(name))).unwrap();
        }
        for way in [
            "dep/.lake/build/lib/lean",
            "dep//.lake/build/lib/lean/",
            "dep/./.lake/build/./lib/lean",
            "dep/.lake/../.lake/build/lib/lean",
            "doc-gen4/../dep/.lake/build/lib/lean",
            "dep/.lake/build/lib/../lib/lean",
        ] {
            assert_eq!(of(&packages.join(way)).as_deref(), Some("dep"), "{way}");
        }
        for none in ["dep", "dep/.lake/build/lib", "dep/.lake/build/lib/lean/A"] {
            assert_eq!(of(&packages.join(none)), None, "{none}");
        }
        // from the directory it's in
        let here = |dir: &Path| (dir == Path::new(".")).then(|| packages.join("dep"));
        for way in [".lake/build/lib/lean", "./.lake/build/lib/lean"] {
            assert_eq!(library_of(Path::new(way), here).as_deref(), Some("dep"));
        }
        let takes = |name: &str, dir: &Path| Layout::by_default(name, dir).takes_an_install();
        assert!(takes("dep", &packages.join("dep")));
        assert!(takes("«doc-gen4»", &packages.join("doc-gen4")));
        assert!(takes("later", &packages.join("later")));
        // (a `subDir`)
        assert!(!takes("cli", &packages.join("cli/dep")));
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            // a link to its library, and one to its directory, called as another package or as none
            symlink(lib(&packages.join("dep")), root.join("link")).unwrap();
            assert_eq!(of(&root.join("link")).as_deref(), Some("dep"));
            for name in ["cli", "other"] {
                symlink(packages.join("dep"), packages.join(name)).unwrap();
                assert_eq!(of(&lib(&packages.join(name))).as_deref(), Some("dep"));
                assert!(!takes(name, &packages.join(name)));
            }
            // what Lake has there, on another disk
            let disk = root.join("disk/doc-gen4-lake");
            std::fs::create_dir_all(disk.parent().unwrap()).unwrap();
            std::fs::rename(packages.join("doc-gen4/.lake"), &disk).unwrap();
            symlink(&disk, packages.join("doc-gen4/.lake")).unwrap();
            assert_eq!(
                of(&lib(&packages.join("doc-gen4"))).as_deref(),
                Some("doc-gen4")
            );
            assert!(takes("«doc-gen4»", &packages.join("doc-gen4")));
        }
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 031 FR135: the C of a module lies beside its library directory, in a build directory of any name.
    #[test]
    fn a_module_s_c_is_beside_its_library() {
        for build in ["/w/.lake/build", "/w/out", "/w"] {
            let olean = Path::new(build).join("lib/lean/A/B.olean");
            let (ir, module) = ir_beside(&olean).unwrap();
            assert_eq!(ir, Path::new(build).join("ir"));
            assert_eq!(module, Path::new("A/B.olean"));
        }
        assert_eq!(ir_beside(Path::new("/w/out/A.olean")), None);
    }
}
