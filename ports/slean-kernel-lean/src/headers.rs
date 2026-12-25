//! Which import an environment's header is of (spec 014 FR105): the header says what the import was asked for, which modules it
//! read, where the data of each lies and which files those are. Whoever writes a module or looks for its imports' files goes by
//! that, so the constants of an import are believed beside its own header alone.

use crate::unfit::made_of;
use lean_obj::{LArray, Shared, Value};
use lean_types::compat::env_header_module_names;
use lean_types::lean::compacted_region::{CompactedRegion, CompactedRegionApi as _};
use lean_types::lean::environment::{
    EffectiveImportApi as _, EnvironmentHeader, EnvironmentHeaderApi as _,
};
use lean_types::lean::setup::ImportApi as _;
use slean_base::hash::{Digest, digest};

/// The headers of the imports that gave one map of constants. (There are several where an import adds modules without constants to
/// another one, or none.)
pub(crate) struct Headers {
    /// The one that was asked for last, unless a region was freed since, in which some of it may lie.
    last: Option<Shared<EnvironmentHeader>>,
    /// What stands for each of the others ([`stands_for`]).
    others: Vec<Digest>,
}

impl Headers {
    /// `header` alone.
    pub(crate) fn of(header: &EnvironmentHeader) -> Headers {
        Headers {
            last: Some(Shared::new(header.clone())),
            others: Vec::new(),
        }
    }

    /// Whether `header` says that nothing was imported.
    pub(crate) fn is_of_none(header: &EnvironmentHeader) -> bool {
        header.imports().is_empty()
            && header.modules().is_empty()
            && header.module_data().is_empty()
            && header.regions().is_empty()
    }

    /// Whether `header` says what one of them does.
    pub(crate) fn have(&mut self, header: &EnvironmentHeader) -> bool {
        if self.last.as_ref().is_some_and(|l| same(l.get(), header)) {
            return true;
        }
        let is_one = !self.others.is_empty() && self.others.contains(&stands_for(header));
        if is_one {
            self.ask_first(header);
        }
        is_one
    }

    /// `header` is one of them from now on.
    pub(crate) fn add(&mut self, header: &EnvironmentHeader) {
        if !self.have(header) {
            self.ask_first(header);
        }
    }

    fn ask_first(&mut self, header: &EnvironmentHeader) {
        self.put_by();
        self.last = Some(Shared::new(header.clone()));
    }

    /// Keeps of the last one what stands for it alone.
    pub(crate) fn put_by(&mut self) {
        if let Some(last) = self.last.take() {
            let last = stands_for(last.get());
            if !self.others.contains(&last) {
                self.others.push(last);
            }
        }
    }
}

/// Whether two headers say the same of what an import read.
fn same(a: &EnvironmentHeader, b: &EnvironmentHeader) -> bool {
    a.is_module() == b.is_module()
        && each(a.imports(), b.imports(), |a, b| {
            made_of(a.as_obj()) == made_of(b.as_obj())
        })
        && each(a.modules(), b.modules(), |a, b| {
            a.to_import().module() == b.to_import().module()
        })
        && each(a.module_data(), b.module_data(), |_, _| false)
        && each(a.regions(), b.regions(), |a, b| region(a) == region(b))
}

/// Whether two arrays have the same elements: the same objects, or what `same` says of two.
fn each<T: Value>(a: &LArray<T>, b: &LArray<T>, same: impl Fn(&T, &T) -> bool) -> bool {
    let is = |(a, b): (&T, &T)| a.as_obj().ptr_eq(b.as_obj()) || same(a, b);
    a.as_obj().ptr_eq(b.as_obj()) || a.len() == b.len() && a.iter().zip(b.iter()).all(is)
}

/// Where a region's data lies, and what stands for its file's path. (Nothing else ever comes to lie there: spec 003 FR17.)
fn region(r: &CompactedRegion) -> (usize, Digest) {
    (r.root().as_obj().addr(), made_of(r.file_path().as_obj()))
}

/// What stands for all that `header` says of what an import read: the same for another one exactly if that says the same.
fn stands_for(header: &EnvironmentHeader) -> Digest {
    let number = |n: usize| (n as u64).to_le_bytes();
    let mut all = vec![u8::from(header.is_module())];
    all.extend(made_of(header.imports().as_obj()));
    all.extend(made_of(env_header_module_names(header).as_obj()));
    all.extend(number(header.module_data().len()));
    let data = header.module_data().iter();
    all.extend(data.flat_map(|d| number(d.as_obj().addr())));
    for (at, file) in header.regions().iter().map(region) {
        all.extend(number(at));
        all.extend(file);
    }
    digest(&all)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use lean_obj::LString;
    use lean_types::compat::{env_header_mk, module_data_mk};
    use lean_types::init::core::NonScalar;
    use lean_types::init::prelude::Name;
    use lean_types::init::system::file_path::FilePath;
    use lean_types::lean::environment::{EffectiveImport, ModuleData};
    use lean_types::lean::setup::{IRPhases, Import};
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    use lean_types::prelude::*;
    use slean_rt::containers::HashMapExt as _;

    /// The data of a module without anything: another one at each call.
    pub(crate) fn data() -> ModuleData {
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

    /// The header of an import that was asked for `imports` (each with whether it's `import all`) and read `modules`, each from its
    /// file, where it says that.
    pub(crate) fn header(
        is_module: bool,
        imports: &[(&str, bool)],
        modules: &[(&str, &ModuleData, Option<&str>)],
    ) -> EnvironmentHeader {
        let name = |n: &str| Name::str(Name::anonymous(), LString::new(n));
        let import = |(n, all): &(&str, bool)| Import::mk(name(n), *all, true, false);
        let module = |n: &str| EffectiveImport::mk(import(&(n, false)), IRPhases::All, true);
        let region = |(_, data, file): &(&str, &ModuleData, Option<&str>)| {
            let file = FilePath::mk(LString::new((*file)?));
            let root = NonScalar::from_obj(data.as_obj().clone());
            Some(CompactedRegion::mk(file, 1, true, 0, 0, root))
        };
        env_header_mk(
            0,
            Name::anonymous(),
            is_module,
            LArray::from_vec(imports.iter().map(import).collect()),
            LArray::from_vec(modules.iter().filter_map(region).collect()),
            LArray::from_vec(modules.iter().map(|(n, ..)| module(n)).collect()),
            HashMap::empty(),
            LArray::new(),
            LArray::from_vec(modules.iter().map(|(_, d, _)| (*d).clone()).collect()),
        )
    }

    /// spec 014 FR105: a header is of an import exactly if it says that the same was asked for and the same read, whichever objects say
    /// so, and whether a region was freed since or not.
    #[test]
    fn a_header_is_of_an_import_that_read_the_same() {
        let (a, b) = (data(), data());
        let asked: &[_] = &[("A", false)];
        let read: &[_] = &[("A", &a, Some("A.olean"))];
        let one = || header(false, asked, read);
        let others = [
            header(true, asked, read),
            header(false, &[("B", false)], read),
            header(false, &[("A", true)], read),
            header(false, &[], read),
            header(false, asked, &[("B", &a, Some("A.olean"))]),
            header(false, asked, &[("A", &b, Some("A.olean"))]),
            header(false, asked, &[("A", &a, Some("B.olean"))]),
            header(false, asked, &[("A", &a, None)]),
            header(false, asked, &[read[0], ("B", &b, Some("B.olean"))]),
            header(false, asked, &[]),
        ];
        let mut of = Headers::of(&one());
        for freed in [false, true] {
            if freed {
                of.put_by();
            }
            assert!(!others.iter().any(|o| of.have(o)) && of.have(&one()));
        }
        // each of them, once it's one of the imports with these constants, and none before
        for (i, o) in others.iter().enumerate() {
            of.add(o);
            if i % 2 == 1 {
                of.put_by();
            }
            for (j, o) in others.iter().enumerate() {
                assert_eq!(of.have(o), j <= i, "{j} after {i}");
            }
            assert!(of.have(&one()));
        }
        assert_eq!(of.others.len(), others.len() + 1);
    }
}
