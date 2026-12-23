//! spec 006 FR18: the files of a module, by their endings.
//!
//! What Lean, Lake and slean write for one module lies beside each other, `A/B.olean` and `A/B.ilean` for the module
//! `A.B`, and only the endings tell them apart. An ending may hold a dot (`.olean.server`), and a module's name may
//! (`A.«1.2»` is `A/1.2.olean`): so an ending is put behind the module's path and taken off it as a whole, and only here.

use Part::*;
use std::path::{Path, PathBuf};

/// The pack beside Lean's own modules that holds them all (spec 035 FR8). A package's pack is no module's file, whatever
/// its name says.
pub const CORE_PACK: &str = "core.slean";

/// The pack beside a package's modules that an install brought (spec 035 FR19).
pub const PACKAGE_PACK: &str = "cdn.package.slean";

/// A file of a module (`Lake.Module.oleanFile` and those after it, Lake/Config/Module.lean; and slean's own).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Part {
    /// Its data: what other packages' modules see of it, or all of it where it isn't of the module system.
    Olean,
    /// What the language server needs beside that.
    Server,
    /// The rest.
    Private,
    /// The signatures of its compiled code.
    IrSig,
    /// Its compiled code, for compile time.
    Ir,
    /// Where names are declared and used.
    Ilean,
    /// All of these in one, as slean writes them (spec 017).
    Slean,
    /// Lake's record of its build.
    Trace,
    /// Lake's record of `leanir`'s part.
    IrTrace,
    /// What Lake tells `lean` of it.
    Setup,
    /// What Lake tells `leanir`.
    IrSetup,
    /// Its C.
    C,
    /// The object of its C, for a shared library that shows its symbols.
    Object,
    /// The one for programs.
    HidingObject,
    /// Its LLVM bitcode.
    Bitcode,
    /// The object of that.
    BitcodeObject,
    /// All of it packed, for Lake's artifact cache.
    Ltar,
}

impl Part {
    /// Every one of them; one whose ending ends with another's stands before that.
    const ALL: [Part; 17] = [
        Olean,
        Server,
        Private,
        IrSig,
        Ir,
        Ilean,
        Slean,
        IrTrace,
        Trace,
        Setup,
        IrSetup,
        C,
        Object,
        HidingObject,
        Bitcode,
        BitcodeObject,
        Ltar,
    ];
    /// The files of its data, in the order in which Lean reads them. Only a module of the module system has the second
    /// and the third.
    pub const DATA: [Part; 3] = [Olean, Server, Private];
    /// The files of its compiled code, in the order in which Lean reads them; only such a module has them.
    pub const CODE: [Part; 2] = [IrSig, Ir];
    /// The files that a pack holds: the place of each is its level there (spec 017 DEC-9).
    pub const LEVELS: [Part; 5] = [Olean, Server, Private, IrSig, Ir];

    /// Its ending, without the dot before it.
    pub const fn ext(self) -> &'static str {
        match self {
            Olean => "olean",
            Server => "olean.server",
            Private => "olean.private",
            IrSig => "ir.sig",
            Ir => "ir",
            Ilean => "ilean",
            Slean => "slean",
            Trace => "trace",
            IrTrace => "ir.trace",
            Setup => "setup.json",
            IrSetup => "irsetup.json",
            C => "c",
            Object => "c.o.export",
            HidingObject => "c.o.noexport",
            Bitcode => "bc",
            BitcodeObject => "bc.o",
            Ltar => "ltar",
        }
    }

    /// The one with the ending `ext`, given without the dot before it.
    pub fn of_ext(ext: &str) -> Option<Part> {
        Part::ALL.into_iter().find(|p| p.ext() == ext)
    }

    /// Its level in a pack ([`Part::LEVELS`]).
    pub fn level(self) -> Option<u8> {
        (0u8..)
            .zip(Part::LEVELS)
            .find_map(|(level, p)| (p == self).then_some(level))
    }

    /// The one of that level in a pack.
    pub fn of_level(level: u8) -> Option<Part> {
        Part::LEVELS.get(usize::from(level)).copied()
    }

    /// The path of a module without an ending, and which of its files `file` is.
    pub fn split(file: &str) -> Option<(&str, Part)> {
        Part::ALL
            .into_iter()
            .find_map(|p| Some((file.strip_suffix(p.ext())?.strip_suffix('.')?, p)))
    }

    /// Whether `file` is this one of some module's.
    pub fn is(self, file: &Path) -> bool {
        file.to_str()
            .and_then(Part::split)
            .is_some_and(|(_, p)| p == self)
    }

    /// This file of the module whose path is `stem`, without an ending.
    pub fn at(self, stem: impl AsRef<Path>) -> PathBuf {
        let mut file = stem.as_ref().as_os_str().to_owned();
        file.push(".");
        file.push(self.ext());
        PathBuf::from(file)
    }

    /// [`Part::at`], as text.
    pub fn name(self, stem: &str) -> String {
        format!("{stem}.{}", self.ext())
    }

    /// This file of the module of which `file` is another; beside a file that's none of a module's (`lean -o NAME`), it has
    /// this ending in place of that one's.
    pub fn beside(self, file: &Path) -> PathBuf {
        match file.to_str().and_then(Part::split) {
            Some((stem, _)) => self.at(stem),
            None => file.with_extension(self.ext()),
        }
    }

    /// The path of the module, without an ending, that `file` is of: one of its files, or what Lake keeps of one (its
    /// hash; an object's own record; the record of a build that `--no-build` ended).
    pub fn module_of(file: &str) -> Option<&str> {
        let file = file.strip_suffix(".nobuild").unwrap_or(file);
        if let Some((stem, _)) = file.strip_suffix(".hash").and_then(Part::split) {
            return Some(stem);
        }
        let built = |p: Part| matches!(p, Object | HidingObject | BitcodeObject | Ltar);
        match file.strip_suffix(".trace").and_then(Part::split) {
            Some((stem, of)) if built(of) => Some(stem),
            _ => Part::split(file).map(|(stem, _)| stem),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 006 FR18: each file is known again by its name, whatever the module is called, and stands beside each of the
    /// others.
    #[test]
    fn a_module_s_files_are_known_by_their_endings() {
        for stem in ["A", "lib/lean/A/B", "A/1.2", "A/b.c", "A/x.json"] {
            for p in Part::ALL {
                let file = p.at(stem);
                let text = file.to_str().unwrap();
                assert_eq!(p.name(stem), text);
                assert_eq!(Part::split(text), Some((stem, p)), "{text}");
                assert_eq!(Part::of_ext(p.ext()), Some(p));
                assert!(p.is(&file));
                for q in Part::ALL {
                    assert_eq!(q.beside(&file), q.at(stem), "{q:?} beside {text}");
                }
                for of in ["", ".hash"] {
                    assert_eq!(Part::module_of(&format!("{text}{of}")), Some(stem));
                }
            }
        }
        for none in ["A", "A.lean", "A/lib.so", "olean", "A.xolean"] {
            assert_eq!(Part::split(none), None, "{none}");
        }
        assert_eq!(Olean.beside(Path::new("out/x")), Path::new("out/x.olean"));
        assert_eq!(Slean.beside(Path::new("x.lean")), Path::new("x.slean"));
    }

    /// spec 017 FR45: the module of one of Lake's records, for the endings that Lake writes and no other mix of them:
    /// `b.c.trace` is the record of `«b.c»`, not one of the C of `b`.
    #[test]
    fn a_record_is_of_the_module_that_lake_wrote_it_for() {
        for (file, module) in [
            ("A/B.trace", Some("A/B")),
            ("A/B.ir.trace", Some("A/B")),
            ("A/B.trace.nobuild", Some("A/B")),
            ("A/B.olean.server.hash", Some("A/B")),
            ("A/B.c.hash", Some("A/B")),
            ("A/B.c.o.export", Some("A/B")),
            ("A/B.c.o.export.hash", Some("A/B")),
            ("A/B.c.o.noexport.trace", Some("A/B")),
            ("A/B.bc.o.trace.nobuild", Some("A/B")),
            ("A/B.ltar.trace", Some("A/B")),
            ("A/B.setup.json", Some("A/B")),
            ("A/1.2.olean.server.hash", Some("A/1.2")),
            ("A/b.c.trace", Some("A/b.c")),
            ("A/b.c.c.hash", Some("A/b.c")),
            ("A/b.c.c.o.export.trace", Some("A/b.c")),
            ("libFoo.a.trace", Some("libFoo.a")),
            ("libFoo.a.hash", None),
            ("A/B.lean", None),
        ] {
            assert_eq!(Part::module_of(file), module, "{file}");
        }
    }

    /// spec 017 DEC-9: a file's level in a pack, which packs written before hold.
    #[test]
    fn a_file_s_level_in_a_pack() {
        let levels: Vec<_> = Part::LEVELS.map(|p| (p.level(), p.ext())).into();
        assert_eq!(
            levels,
            [
                (Some(0), "olean"),
                (Some(1), "olean.server"),
                (Some(2), "olean.private"),
                (Some(3), "ir.sig"),
                (Some(4), "ir"),
            ]
        );
        assert_eq!(Part::of_level(3), Some(IrSig));
        assert_eq!((Part::of_level(5), Ilean.level()), (None, None));
    }
}
