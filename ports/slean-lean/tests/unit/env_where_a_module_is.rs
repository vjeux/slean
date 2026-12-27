//! spec 017 FR54: where a module is (`slean_pack::held`), for whoever asks, and where stock Lean finds it.

use lean_obj::LString;
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::prelude::*;
use slean_base::modname;
use slean_base::name;
use slean_base::names::{self, NameLit};
use slean_base::part::Part;
use slean_ir::fileenv::FileEnv;
use slean_lean::env::fs_view::{Import, begin_import_in};
use slean_lean::env::pack_read::find_module;
use slean_pack::cdn::install::PACK_FILE;
use slean_pack::held::{self, Found, Held, Now, Observed, SearchPath, View, directory, module_in};
use slean_pack::install::CORE;
use std::path::{Path, PathBuf};

/// The two modules that are looked for: a package's root, and one below it.
const MODULES: [NameLit; 2] = [name!("P"), name!("P.M")];

/// The package that the directories are of.
const MINE: &str = "mine";

/// Where Lake builds its modules, in `dir`.
fn library(dir: &Path) -> PathBuf {
    dir.join(MINE).join(".lake/build/lib/lean")
}

/// A module's own `.slean`.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Own {
    No,
    Its,
    AnotherSleans,
    /// Its outputs are gone, and nothing has been built since.
    Empty,
    /// A whole package's pack with that name.
    APackage,
}

/// What a pack has of a module.
#[derive(Clone, Copy, Debug, PartialEq)]
enum In {
    Nothing,
    /// The module, of the directory's package.
    It,
    /// One of that name, but of another package, in whose directory the same pack lies.
    AnotherPackageS,
}

/// Its `.olean` files, and what Lake's trace beside them says of who made them.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Files {
    No,
    /// They're there, and no trace.
    Yes,
    /// There's stock Lake's.
    StockLakes,
    /// This slean's.
    Its,
    AnotherSleans,
}

impl Files {
    fn trace(self) -> Option<String> {
        let says = |number: &str| format!("{{\"slean\": \"{number}\",\n \"depHash\": \"0\"}}");
        match self {
            Files::No | Files::Yes => None,
            Files::StockLakes => Some("{\"depHash\": \"0\"}".into()),
            Files::Its => Some(says(&slean_base::made::hex())),
            Files::AnotherSleans => Some(says("0123")),
        }
    }
}

/// What a directory has of a module.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Has {
    olean: Files,
    own: Own,
    core: bool,
    installed: In,
    /// Whether stock Lake has taken it over since, of which it has written its trace.
    stocks: bool,
}

/// What a directory has.
#[derive(Clone, Copy, Debug)]
struct Dir {
    of: [Has; 2],
    beside: Beside,
}

/// What else there is of the package.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Beside {
    Nothing,
    /// Its directory, whatever is in it.
    Directory,
    /// A third module, in the pack that an install left.
    AnotherModule,
    /// The same, of another package.
    AnotherPackageS,
}

/// The same directory without a pack: whether it has `P.olean`, `P/M.olean` and the directory `P`.
type AsFiles = [bool; 3];

impl Has {
    fn all() -> Vec<Has> {
        let mut all = Vec::new();
        for own in [
            Own::No,
            Own::Its,
            Own::AnotherSleans,
            Own::Empty,
            Own::APackage,
        ] {
            for bits in 0..8 {
                all.push(Has {
                    olean: if bits & 1 > 0 { Files::Yes } else { Files::No },
                    own,
                    core: bits & 2 > 0,
                    installed: if bits & 4 > 0 { In::It } else { In::Nothing },
                    stocks: false,
                });
            }
        }
        // (stock Lake knows neither of a module's own `.slean` nor of a package's pack)
        for (own, installed) in [
            (Own::No, In::It),
            (Own::Its, In::Nothing),
            (Own::AnotherSleans, In::It),
        ] {
            all.push(Has {
                own,
                installed,
                stocks: true,
                ..all[0]
            });
        }
        let installed = In::AnotherPackageS;
        all.push(Has {
            installed,
            ..all[0]
        });
        // (whatever else is there: the files are the module)
        for olean in [Files::StockLakes, Files::Its, Files::AnotherSleans] {
            for own in [Own::No, Own::Its] {
                all.push(Has {
                    olean,
                    own,
                    installed: In::It,
                    ..all[0]
                });
            }
        }
        all
    }

    /// Where the module is, by the last that was written: the `.olean` files; else its own `.slean`; else a package's
    /// pack, Lean's library first.
    fn found(self, dir: &Path, m: NameLit, row: u32) -> Option<Found> {
        let file = |ext| modname::path(dir, &m.into(), ext);
        let package = |name| Found::Held(Held::Package(dir.join(name), row));
        match self {
            Has {
                olean: Files::AnotherSleans,
                ..
            } => Some(Found::Other(file(Part::Olean))),
            Has {
                olean: Files::Yes | Files::StockLakes | Files::Its,
                ..
            } => Some(Found::Files(file(Part::Olean))),
            // (another slean's says so, whoever built the module since)
            Has {
                stocks: true, own, ..
            } if own != Own::AnotherSleans => None,
            Has { own: Own::Its, .. } => Some(Found::Held(Held::Own(file(Part::Slean)))),
            Has {
                own: Own::AnotherSleans,
                ..
            } => Some(Found::Other(file(Part::Slean))),
            Has {
                own: Own::Empty, ..
            } => None,
            Has { core: true, .. } => Some(package(CORE)),
            Has {
                installed: In::It, ..
            } => Some(package(PACK_FILE)),
            _ => None,
        }
    }
}

impl Dir {
    /// What the directory's package pack `name` has of the modules `P`, `P.M` and `P.N`.
    fn pack(&self, name: &str) -> [In; 3] {
        let [root, below] = self.of;
        if name == CORE {
            let has = [root.core, below.core, false];
            return has.map(|has| if has { In::It } else { In::Nothing });
        }
        let third = match self.beside {
            Beside::Nothing | Beside::Directory => In::Nothing,
            Beside::AnotherModule => In::It,
            Beside::AnotherPackageS => In::AnotherPackageS,
        };
        [root.installed, below.installed, third]
    }

    /// Where the module `m` is in this directory, at `dir`.
    fn found(&self, dir: &Path, m: usize) -> Option<Found> {
        let [core, installed] = [CORE, PACK_FILE].map(|name| self.pack(name));
        let pack = if self.of[m].core { core } else { installed };
        let row = pack[..m].iter().filter(|has| **has != In::Nothing).count();
        self.of[m].found(dir, MODULES[m], row as u32)
    }

    fn as_files(&self, dir: &Path) -> AsFiles {
        let [root, module] = [0, 1].map(|m| self.found(dir, m).is_some());
        let below = self.of[1];
        let in_a_pack = |name| self.pack(name)[1..].contains(&In::It);
        let directory = self.beside == Beside::Directory
            || below.olean != Files::No
            || below.own != Own::No
            || below.stocks
            || in_a_pack(CORE)
            || in_a_pack(PACK_FILE);
        [root, module, directory]
    }
}

/// The packs that the directories are made of, each a file.
struct Made(PathBuf);

impl Made {
    fn new(dir: &Path, stock: &Path) -> Made {
        use slean_pack::raw::Pack;
        std::fs::create_dir_all(dir).unwrap();
        let olean = stock.join("lib/lean/Init/Coe.olean");
        let image = slean_olean::image::Image::open_module(&olean).unwrap();
        let of = [name!("P"), name!("P.M"), name!("P.N")].map(|m| {
            let m: names::Name = m.into();
            let raw = slean_pack::adapter::module_pack(&m, &image, None, Vec::new()).unwrap();
            std::fs::write(dir.join(m.to_string()), &raw).unwrap();
            let mut another_s = raw.clone();
            another_s[slean_pack::format::MADE_AT] ^= 1;
            std::fs::write(dir.join(format!("{m}-another")), another_s).unwrap();
            Pack::of_bytes(raw).unwrap()
        });
        for bits in 1..27 {
            let has = [1, 3, 9].map(|i| [In::Nothing, In::It, In::AnotherPackageS][bits / i % 3]);
            let modules = of.iter().zip(has).filter(|(_, has)| *has != In::Nothing);
            let modules = modules.map(|(p, has)| {
                let of = if has == In::It { MINE } else { "another" };
                (of, p)
            });
            let modules: Vec<_> = modules.collect();
            let raw = slean_pack::merge::packages_of(modules.iter().copied()).unwrap();
            std::fs::write(Made::package(dir, PACK_FILE, has), raw).unwrap();
            let raw = slean_pack::merge::package_of(modules.iter().map(|m| m.1)).unwrap();
            std::fs::write(Made::package(dir, CORE, has), raw).unwrap();
        }
        Made(dir.to_path_buf())
    }

    fn package(dir: &Path, name: &str, has: [In; 3]) -> PathBuf {
        dir.join(format!("{name} {has:?}"))
    }

    fn write(&self, dir: &Path, has: &Dir) {
        std::fs::create_dir_all(dir).unwrap();
        if has.beside == Beside::Directory {
            std::fs::create_dir_all(dir.join("P")).unwrap();
        }
        let link = |what: PathBuf, to: PathBuf| std::fs::hard_link(what, to).unwrap();
        for (m, of) in MODULES.into_iter().zip(has.of) {
            let m: names::Name = m.into();
            let file = |ext| modname::path(dir, &m, ext);
            if of.olean != Files::No || of.own != Own::No || of.stocks {
                std::fs::create_dir_all(file(Part::Olean).parent().unwrap()).unwrap();
            }
            if of.olean != Files::No {
                std::fs::write(file(Part::Olean), b"").unwrap();
            }
            if let Some(says) = of.olean.trace() {
                std::fs::write(file(Part::Trace), says).unwrap();
            }
            if of.stocks {
                std::fs::write(file(Part::Trace), b"{}").unwrap();
            }
            match of.own {
                Own::No => {}
                Own::Its => link(self.0.join(m.to_string()), file(Part::Slean)),
                Own::AnotherSleans => link(self.0.join(format!("{m}-another")), file(Part::Slean)),
                Own::Empty => std::fs::write(file(Part::Slean), b"").unwrap(),
                Own::APackage => {
                    let package = Made::package(&self.0, PACK_FILE, [In::It; 3]);
                    link(package, file(Part::Slean))
                }
            }
        }
        for name in [CORE, PACK_FILE] {
            let in_it = has.pack(name);
            if in_it != [In::Nothing; 3] {
                link(Made::package(&self.0, name, in_it), dir.join(name));
            }
        }
    }
}

/// What stock Lean's `findOLean` says of each of [`MODULES`] on each pair of `n` directories in `dir`, `0`, `1` and so on:
/// in which of the two, and whether it's there.
fn ask_stock_lean(stock: &Path, dir: &Path, n: usize) -> Vec<Vec<[Option<(usize, bool)>; 2]>> {
    let program = "import Lean.Util.Path\nopen Lean\n\
        def main (args : List String) : IO Unit := do\n  \
          let dir : System.FilePath := args[0]!\n  \
          let n := args[1]!.toNat!\n  \
          for a in [0:n] do\n    \
            for b in [0:n] do\n      \
              for m in [`P, `P.M] do\n        \
                searchPathRef.set [dir / toString a / \"first\", dir / toString b / \"second\"]\n        \
                let found ← try\n            \
                    let file ← findOLean m\n            \
                    pure s!\"{file} {← file.pathExists}\"\n          \
                  catch _ => pure \"none\"\n        \
                IO.println found\n";
    let file = dir.join("Ask.lean");
    std::fs::write(&file, program).unwrap();
    let out = std::process::Command::new(stock.join("bin/lean"))
        .arg("--run")
        .args([&file, dir])
        .arg(n.to_string())
        .output()
        .expect("stock Lean runs");
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{said}");
    let out = String::from_utf8(out.stdout).unwrap();
    let mut lines = out.lines().map(|line| {
        let (file, there) = line.split_once(' ')?;
        let first = file.contains("/first/");
        assert!(first || file.contains("/second/"), "{line}");
        Some((!first as usize, there == "true"))
    });
    let mut next = || lines.next().expect("a line for each question");
    let mut of_a_pair = || {
        let root = next();
        [root, next()]
    };
    (0..n)
        .map(|_| (0..n).map(|_| of_a_pair()).collect())
        .collect()
}

/// spec 017 FR54: a module is in the first directory of the search path that has its package, and there it's the last
/// written of the files that may hold it, for whoever asks, unless stock Lake has taken it over since. What packs hold counts as the files it stands for: stock Lean
/// says of the same directories with `.olean` files where a module is, and whether it's there. Every directory that can
/// come about is looked at, by itself, before each directory of `.olean` files and after it.
///
/// (Until Dec 23, 2026, an import looked through the search path twice, for `.olean` files and then for packs, so that a
/// module in a later directory was taken for the one in an earlier directory's pack. And the pack of an install counted
/// in the directory of each package that has modules in it, for all of them.)
#[test]
fn a_module_is_where_stock_lean_finds_it() {
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    let tmp = std::env::temp_dir().join(format!("slean-where-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let made = Made::new(&tmp.join("made"), &stock);

    // the directories without packs
    let no = Has::all()[0];
    let yes = Has {
        olean: Files::Yes,
        ..no
    };
    let mut files = Vec::new();
    for of in [[no, no], [yes, no], [no, yes], [yes, yes]] {
        for beside in [Beside::Nothing, Beside::Directory] {
            files.push(Dir { of, beside });
        }
    }
    let of_files = tmp.join("files");
    for (i, has) in files.iter().enumerate() {
        for place in ["first", "second"] {
            made.write(&of_files.join(i.to_string()).join(place), has);
        }
    }
    let kinds: Vec<AsFiles> = files.iter().map(|has| has.as_files(&tmp)).collect();
    let says = ask_stock_lean(&stock, &of_files, files.len());

    // and all that can come about
    let mut dirs = Vec::new();
    for root in Has::all() {
        for below in Has::all() {
            for beside in [
                Beside::Nothing,
                Beside::Directory,
                Beside::AnotherModule,
                Beside::AnotherPackageS,
            ] {
                let has = Dir {
                    of: [root, below],
                    beside,
                };
                let dir = library(&tmp.join(format!("dirs/{}", dirs.len())));
                made.write(&dir, &has);
                dirs.push((dir, has));
            }
        }
    }

    let of_files: Vec<PathBuf> = (0..files.len())
        .map(|i| of_files.join(format!("{i}/first")))
        .collect();
    // (each thread looks at its part of them, in a session of its own)
    std::thread::scope(|s| {
        for dirs in dirs.chunks(dirs.len().div_ceil(12)) {
            let (files, kinds, says, of_files) = (&files, &kinds, &says, &of_files);
            s.spawn(move || {
                crate::env_fs_view::in_session(|| {
                    let all = dirs.iter().map(|d| &d.0).chain(of_files).cloned();
                    begin_import_in(all.collect());
                    for (dir, has) in dirs {
                        for (m, name) in MODULES.into_iter().enumerate() {
                            let name = &name.into();
                            let there = has.found(dir, m);
                            assert_eq!(module_in(&Now, dir, name).unwrap(), there, "{has:?}");
                            assert_eq!(module_in(&Observed, dir, name).unwrap(), there, "{has:?}");
                            assert_eq!(module_in(&Import, dir, name).unwrap(), there, "{has:?}");
                            let held = match there {
                                Some(Found::Held(held)) => Some(held),
                                _ => None,
                            };
                            assert_eq!(held::find(dir, name), held, "{has:?}");
                        }
                        let kind = kinds.iter().position(|kind| *kind == has.as_files(dir));
                        let kind = kind.expect("one of the directories without packs");
                        for (i, other) in of_files.iter().enumerate() {
                            let what = format!("{has:?}, {:?}", files[i]);
                            on(&[dir, other], &says[kind][i], &what);
                            on(&[other, dir], &says[i][kind], &what);
                        }
                    }
                });
            });
        }
    });
    let _ = std::fs::remove_dir_all(&tmp);
}

/// Everyone who looks for each of [`MODULES`] on the search path `dirs` finds it where stock Lean `says`.
fn on(dirs: &[&PathBuf; 2], says: &[Option<(usize, bool)>; 2], what: &str) {
    let search_path = dirs.map(|dir| FilePath::mk(LString::new(&dir.to_string_lossy())));
    let search_path = List::from_vec(search_path.to_vec());
    let owned = dirs.map(PathBuf::clone);
    for (m, says) in MODULES.into_iter().zip(says) {
        let m = &m.into();
        let at = says.map(|(at, _)| dirs[at].as_path());
        let there = says.is_some_and(|(_, there)| there);
        type There = (Option<PathBuf>, bool);
        fn asks(view: &impl View, dirs: &[&PathBuf; 2], m: &names::Name) -> There {
            let root = m.parts().next().unwrap();
            let dir = directory(view, dirs, root).unwrap();
            let there = SearchPath::new(view, dirs.to_vec()).module(m).unwrap();
            (dir.map(Path::to_path_buf), there.is_some())
        }
        let want = (at.map(Path::to_path_buf), there);
        assert_eq!(asks(&Now, dirs, m), want, "{m:?}: {what}");
        assert_eq!(asks(&Observed, dirs, m), want, "{m:?}: {what}");
        // an import
        let found = find_module(&search_path, &lean_types::names::object(m)).ok();
        let olean = at.map(|dir| modname::path(dir, m, Part::Olean));
        assert_eq!(
            found.as_ref().map(|f| &f.0),
            olean.as_ref(),
            "{m:?}: {what}"
        );
        let found = found.and_then(|f| f.1);
        assert_eq!(found.is_some(), there, "{m:?}: {what}");
        // a program's code
        let name = m.clone().into();
        assert_eq!(FileEnv::has_module(&owned, &name), there, "{m:?}: {what}");
    }
}

/// spec 017 FR79: a package's pack that can't be read may have the module that's looked for, so nobody goes on to the next
/// directory: it's an error that names the pack. One that another slean made (FR73) is passed over, and named when the
/// package isn't found.
#[test]
fn a_package_s_pack_that_can_t_be_read_is_never_passed_over_in_silence() {
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    let tmp = std::env::temp_dir().join(format!("slean-where-unread-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let made = Made::new(&tmp.join("made"), &stock);
    let package = |name| std::fs::read(Made::package(&made.0, name, [In::It; 3])).unwrap();
    let raw = package(PACK_FILE);
    let dirs = ["first", "second"].map(|d| library(&tmp.join(d)));
    dirs.iter()
        .for_each(|d| std::fs::create_dir_all(d).unwrap());
    let pack = dirs[0].join(PACK_FILE);
    std::fs::write(dirs[1].join("P.olean"), b"").unwrap();
    let search_path = dirs
        .each_ref()
        .map(|dir| FilePath::mk(LString::new(&dir.to_string_lossy())));
    let search_path = List::from_vec(search_path.to_vec());
    let said = |m: &str| {
        let name = Name::str(Name::anonymous(), LString::new(m));
        let found = find_module(&search_path, &name);
        found.map(|f| f.0).map_err(|e| {
            let e = slean_init::system::init::system::io_error::to_string(e);
            e.as_str().to_owned()
        })
    };
    crate::env_fs_view::in_session(|| {
        // Cut in the middle: its header and its directory are whole.
        std::fs::write(&pack, &raw[..raw.len() / 2]).unwrap();
        begin_import_in(dirs.to_vec());
        let is = |e: slean_pack::held::Unread| assert_eq!(e.path(), pack);
        let p = names::Part::Str("P");
        directory(&Now, &dirs, p).map_err(is).unwrap_err();
        directory(&Observed, &dirs, p).map_err(is).unwrap_err();
        directory(&Import, &dirs, p).map_err(is).unwrap_err();
        let path = SearchPath::new(&Now, dirs.to_vec());
        path.module(&name!("P").into()).map_err(is).unwrap_err();
        let e = said("P").unwrap_err();
        assert!(
            e.starts_with(&format!("failed to read '{}'", pack.display())),
            "{e}"
        );
        let name = slean_ir::name::Name::from_dotted("P");
        assert!(!FileEnv::has_module(&dirs, &name));
        // One that doesn't say which package its modules are of.
        std::fs::write(&pack, package(CORE)).unwrap();
        begin_import_in(dirs.to_vec());
        directory(&Import, &dirs, p).map_err(is).unwrap_err();
        let e = said("P").unwrap_err();
        assert!(
            e.ends_with("doesn't say which package its modules are of"),
            "{e}"
        );
        // Its own file is the module, whatever is in the pack.
        std::fs::write(dirs[0].join("P.olean"), b"").unwrap();
        begin_import_in(dirs.to_vec());
        assert_eq!(said("P"), Ok(dirs[0].join("P.olean")));
        std::fs::remove_file(dirs[0].join("P.olean")).unwrap();
        // Another slean's.
        let mut another_s = raw.clone();
        another_s[slean_pack::format::MADE_AT] ^= 1;
        std::fs::write(&pack, another_s).unwrap();
        begin_import_in(dirs.to_vec());
        assert_eq!(directory(&Now, &dirs, p).unwrap(), Some(&*dirs[1]));
        assert_eq!(said("P"), Ok(dirs[1].join("P.olean")));
        let e = said("Q").unwrap_err();
        let names_it = format!(
            "failed to read file '{}', incompatible header",
            pack.display()
        );
        assert_eq!(e, names_it);
    });
    let _ = std::fs::remove_dir_all(&tmp);
}

/// spec 017 FR73: whoever looks for an import's modules ahead of it records that a module's trace names no other slean, by the version of the file: the import takes
/// that, and reads the trace of none. One that's another version since is read.
#[test]
fn a_trace_read_ahead_of_an_import_is_not_read_again() {
    let lib = library(&std::env::temp_dir().join(format!("slean-ahead-{}", std::process::id())));
    let _ = std::fs::remove_dir_all(&lib);
    std::fs::create_dir_all(lib.join("P")).unwrap();
    let (olean, trace) = (lib.join("P/M.olean"), lib.join("P/M.trace"));
    std::fs::write(&olean, b"").unwrap();
    let ours = slean_base::made::signed("{\"depHash\": \"0\"}");
    let another = ours.replace(&slean_base::made::hex(), &"0".repeat(32));
    assert_eq!(ours.len(), another.len());
    std::fs::write(&trace, &ours).unwrap();
    // (a file's identity tells of its later changes once it's been left alone for a while)
    std::thread::sleep(slean_base::file::SETTLED + std::time::Duration::from_millis(100));
    let m = &name!("P.M").into();
    let recorded = || {
        let id = slean_base::file::FileId::at(&trace, true).unwrap();
        use slean_olean_abi::valid_cache::{Policy, known};
        known(&id, Policy::NOT_ANOTHER_S)
    };
    crate::env_fs_view::in_session(|| {
        begin_import_in(vec![lib.clone()]);
        assert!(!recorded());
        let there = Some(Found::Files(olean.clone()));
        assert_eq!(module_in(&Now, &lib, m).unwrap(), there);
        assert!(recorded(), "for the import, and for the next process");
        assert_eq!(module_in(&Import, &lib, m).unwrap(), there);
        // another slean's by now, of the same length
        std::fs::write(&trace, &another).unwrap();
        begin_import_in(vec![lib.clone()]);
        assert!(!recorded());
        let other = Some(Found::Other(olean.clone()));
        assert_eq!(module_in(&Now, &lib, m).unwrap(), other);
        assert_eq!(module_in(&Import, &lib, m).unwrap(), other);
        assert!(!recorded(), "what refuses a module is asked each time");
    });
    let _ = std::fs::remove_dir_all(lib.ancestors().nth(5).unwrap());
}
