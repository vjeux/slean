//! What an import read, by which the kernel knows an environment's header again (spec 014 FR105): what the import was asked for,
//! which modules it read, and where the data of each lies. Whoever writes a module or looks for its imports' files goes by a
//! header, so the constants of an import are believed beside its own alone.
//!
//! It's kept in slean's own memory, from before the code of any module that was read has run. A header is made of Lean's objects, which
//! code can write over (spec 014 FR98): so what one says is asked each time that somebody goes by it.

use lean_obj::{LArray, Value};
use lean_types::init::system::file_path::FilePathApi as _;
use lean_types::lean::compacted_region::{CompactedRegion, CompactedRegionApi as _};
use lean_types::lean::environment::{
    EffectiveImport, EffectiveImportApi as _, EnvironmentHeader, EnvironmentHeaderApi as _,
    ModuleData,
};
use lean_types::lean::setup::{Import, ImportApi as _};
use lean_types::names::{is_kept as is, kept};
use slean_base::hash::{Digest, digest};
use slean_base::names::Name;
use slean_olean::agree;

/// What an import read.
#[derive(PartialEq, Eq)]
pub struct ImportRead {
    /// What a module says of itself that is made with it.
    pub itself: agree::Header,
    /// The modules, in their order.
    pub modules: Vec<Module>,
    /// What stands for the files: the path of each and where its data lies, in their order ([`files`]).
    pub files: Digest,
}

/// One of the modules that an import read.
#[derive(PartialEq, Eq)]
pub struct Module {
    pub name: Name,
    /// Whether it's imported by `import all`, `public import` and `meta import`, all the ways to it taken together.
    pub how: [bool; 3],
    /// Which of its code is imported (`IRPhases`).
    pub ir_phases: u8,
    pub has_data: bool,
    /// Where its data lies. (Nothing else ever comes to lie there: spec 003 FR17.)
    pub data: usize,
}

/// What stands for the files that `regions` were read of.
pub fn files<'a>(regions: impl Iterator<Item = &'a CompactedRegion>) -> Digest {
    let mut all = Vec::new();
    let number = |n: usize| (n as u64).to_le_bytes();
    for r in regions {
        let path = r.file_path().to_string();
        all.extend(number(r.root().as_obj().addr()));
        all.extend(number(path.as_bytes().len()));
        all.extend_from_slice(path.as_bytes());
    }
    digest(&all)
}

fn how(i: &Import) -> [bool; 3] {
    [i.import_all(), i.is_exported(), i.is_meta()]
}

impl Module {
    /// The module that `e` says, whose data `d` is.
    pub fn of((e, d): (&EffectiveImport, &ModuleData)) -> Module {
        Module::named(kept(e.to_import().module()), e, d)
    }

    /// The same, `name` being its name.
    pub fn named(name: Name, e: &EffectiveImport, d: &ModuleData) -> Module {
        Module {
            name,
            how: how(e.to_import()),
            ir_phases: e.ir_phases() as u8,
            has_data: e.has_data(),
            data: d.as_obj().addr(),
        }
    }
}

impl ImportRead {
    /// What `header` says now that was read.
    pub fn by(header: &EnvironmentHeader) -> ImportRead {
        let modules = header.modules().iter().zip(header.module_data().iter());
        ImportRead {
            itself: asked(header.is_module(), header.imports()),
            modules: modules.map(Module::of).collect(),
            files: files(header.regions().iter()),
        }
    }

    /// Whether `imports` begin with what was asked for.
    pub fn begins(&self, imports: &LArray<Import>) -> bool {
        let own = &self.itself.imports;
        let mut both = imports.iter().zip(own);
        own.len() <= imports.len()
            && both.all(|(i, (name, by))| is(i.module(), name) && how(i) == *by)
    }

    /// Whether `header` says just this now, wherever it says it: it has the modules' names a second time, and those that are
    /// `import all`, and some of Lean's code goes by these. (No copy is made of it: who asks for an environment asks for this.)
    pub(crate) fn is_said_by(&self, header: &EnvironmentHeader) -> bool {
        let (itself, modules) = (&self.itself, header.modules());
        let names = lean_types::compat::env_header_module_names(header);
        let of_all: Vec<&Module> = self.modules.iter().filter(|m| m.how[0]).collect();
        header.is_module() == itself.is_module
            && each(header.imports(), &itself.imports, |i, (name, by)| {
                is(i.module(), name) && how(i) == *by
            })
            && each(modules, &self.modules, |e, m| {
                is(e.to_import().module(), &m.name)
                    && how(e.to_import()) == m.how
                    && e.ir_phases() as u8 == m.ir_phases
                    && e.has_data() == m.has_data
            })
            && each(header.module_data(), &self.modules, |d, m| {
                d.as_obj().addr() == m.data
            })
            && each(&names, &self.modules, |n, m| is(n, &m.name))
            && each(header.import_all_modules(), &of_all, |e, m| {
                is(e.to_import().module(), &m.name)
            })
            && files(header.regions().iter()) == self.files
    }

    /// Whether nothing was imported.
    pub(crate) fn is_nothing(&self) -> bool {
        self.itself.imports.is_empty() && self.modules.is_empty()
    }
}

/// What a module says of itself that is, or isn't, a `module`, and imports `imports`.
pub fn asked(is_module: bool, imports: &LArray<Import>) -> agree::Header {
    let imports = imports.iter().map(|i| (kept(i.module()), how(i)));
    agree::Header {
        is_module,
        imports: imports.collect(),
    }
}

/// Whether there are as many of the one as of the other, and `same` says that each two are.
fn each<T: Value, U>(theirs: &LArray<T>, ours: &[U], same: impl Fn(&T, &U) -> bool) -> bool {
    theirs.len() == ours.len() && theirs.iter().zip(ours).all(|(t, u)| same(t, u))
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use lean_obj::LString;
    use lean_types::compat::{env_header_mk, module_data_mk};
    use lean_types::init::core::NonScalar;
    use lean_types::init::prelude::Name;
    use lean_types::init::system::file_path::FilePath;
    use lean_types::lean::setup::IRPhases;
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    use lean_types::prelude::*;
    use slean_rt::containers::HashMapExt as _;

    /// The data of a module without anything: another one at each call.
    fn data() -> ModuleData {
        let names = LArray::new;
        module_data_mk(
            false,
            LArray::new(),
            names(),
            LArray::new(),
            names(),
            LArray::new(),
        )
    }

    fn name(n: &str) -> Name {
        Name::str(Name::anonymous(), LString::new(n))
    }

    /// The header of an import that was asked for `imports` (each with whether it's `import all`) and read `modules`.
    pub(crate) fn header(
        is_module: bool,
        imports: &[(&str, bool)],
        modules: &[(&str, &ModuleData)],
    ) -> EnvironmentHeader {
        let import = |(n, all): &(&str, bool)| Import::mk(name(n), *all, true, false);
        let module = |n: &str| EffectiveImport::mk(import(&(n, false)), IRPhases::All, true);
        env_header_mk(
            0,
            Name::anonymous(),
            is_module,
            LArray::from_vec(imports.iter().map(import).collect()),
            LArray::new(),
            LArray::from_vec(modules.iter().map(|(n, _)| module(n)).collect()),
            LArray::from_vec(modules.iter().map(|(n, _)| name(n)).collect()),
            HashMap::empty(),
            LArray::new(),
            LArray::from_vec(modules.iter().map(|(_, d)| (*d).clone()).collect()),
        )
    }

    /// spec 014 FR105: a header is of an import exactly if it says that the same was asked for and the same read, whichever objects say
    /// so; and of none if it says two things of what was read.
    #[test]
    fn a_header_is_of_an_import_that_read_the_same() {
        let (a, b) = (data(), data());
        let asked: &[_] = &[("A", false)];
        let read: &[_] = &[("A", &a)];
        let one = || header(false, asked, read);
        let others = [
            header(true, asked, read),
            header(false, &[("B", false)], read),
            header(false, &[("A", true)], read),
            header(false, &[], read),
            header(false, asked, &[("B", &a)]),
            header(false, asked, &[("A", &b)]),
            header(false, asked, &[read[0], ("B", &b)]),
            header(false, asked, &[]),
        ];
        let says = ImportRead::by;
        assert!(says(&one()) == says(&one()));
        for (i, a) in others.iter().enumerate() {
            assert!(says(a) != says(&one()), "{i}");
            for (j, b) in others.iter().enumerate() {
                assert_eq!(says(a) == says(b), i == j, "{i}, {j}");
            }
        }
        // How each module is imported, which only the list of modules says.
        let module = |all, exported, meta, phases, data| {
            let i = Import::mk(name("A"), all, exported, meta);
            let e = EffectiveImport::mk(i, phases, data);
            let all = LArray::from_vec(vec![e.clone(); usize::from(all)]);
            one()
                .with_modules(LArray::from_vec(vec![e]))
                .with_import_all_modules(all)
        };
        let ways = [
            module(false, true, false, IRPhases::All, true),
            module(true, true, false, IRPhases::All, true),
            module(false, false, false, IRPhases::All, true),
            module(false, true, true, IRPhases::All, true),
            module(false, true, false, IRPhases::Runtime, true),
            module(false, true, false, IRPhases::All, false),
        ];
        for (i, a) in ways.iter().enumerate() {
            assert_eq!(says(a) == says(&one()), i == 0, "{i}");
        }
        // Which file each part of a module was read from: the path, and where its data lies.
        let of_files = |all: &[(&str, &ModuleData)]| {
            let region = |(path, data): &(&str, &ModuleData)| {
                let root = NonScalar::from_obj(data.as_obj().clone());
                CompactedRegion::mk(FilePath::mk(LString::new(path)), 1, true, 0, 0, root)
            };
            one().with_regions(LArray::from_vec(all.iter().map(region).collect()))
        };
        let files = [
            of_files(&[("A.olean", &a), ("A.ir", &b)]),
            of_files(&[("B.olean", &a), ("A.ir", &b)]),
            of_files(&[("A.olean", &b), ("A.ir", &a)]),
            of_files(&[("A.ir", &b), ("A.olean", &a)]),
            of_files(&[("A.olean", &a)]),
            of_files(&[]),
        ];
        for (i, a) in files.iter().enumerate() {
            assert!(says(a).is_said_by(a), "{i}");
            for (j, b) in files.iter().enumerate() {
                assert_eq!(says(a) == says(b), i == j, "{i}, {j}");
            }
        }
        // What it says a second time.
        let two = [
            one().with_module_names(others[4].module_names().clone()),
            one().with_module_names(LArray::new()),
            one().with_module_data(LArray::new()),
            one().with_import_all_modules(one().modules().clone()),
            ways[1].clone().with_import_all_modules(LArray::new()),
        ];
        assert!(!two.iter().any(|h| says(h).is_said_by(h)));
    }
}
