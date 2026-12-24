//! Import closures: finding module files and ordering modules the way Lean's
//! `importModulesCore` does (lean4 `src/Lean/Environment.lean`, v4.37.0).
//!
//! Lean visits imports depth-first and appends a module after all of its imports, so a
//! module's index (`ModuleIdx`) comes after every module it depends on. When two modules
//! declare the same constant, `finalizeImport` keeps the later one if it subsumes the earlier
//! (`subsumesInfo`); the order therefore decides which copy an environment
//! holds.

use crate::error::{Error, Result};
use crate::image::Image;
use crate::module::ModuleData;
use slean_base::hash::table::FxHashSet;
use slean_base::names::{self, Name};
use slean_base::part::Part;
use std::path::{Path, PathBuf};

/// The first `.olean` file of a module that is in such files, as whoever asks finds it (slean-pack's `held`, which this
/// crate is below).
pub type Finder<'a> = &'a (dyn Fn(&Name) -> Option<PathBuf> + Sync);

/// The [`Finder`] of a library whose modules are all in `.olean` files in `lib`, as stock Lean's.
pub fn in_library(lib: &Path) -> impl Fn(&Name) -> Option<PathBuf> + Sync + use<> {
    let lib = lib.to_path_buf();
    move |m| Some(slean_base::modname::path(&lib, m, Part::Olean)).filter(|p| p.is_file())
}

/// One module of a closure, opened.
pub struct ClosureModule {
    pub name: Name,
    pub path: PathBuf,
    pub image: Image,
    /// The module data of the last part (private data for module-system files).
    pub data: ModuleData,
}

/// The imports of `img`'s module as names (no number in them: Lean finds no file for such a name,
/// `modToFilePath`'s "ill-formed import").
pub fn imports_of(img: &Image, data: &ModuleData) -> Result<Vec<Name>> {
    let name = |i: &crate::module::Import| {
        let name = img.name(i.module)?;
        let numbered = || crate::error::corrupt("ill-formed import: a number");
        let any = name.parts().any(names::Part::is_number);
        (!any).then_some(name).ok_or_else(numbered)
    };
    data.imports.iter().map(name).collect()
}

/// Open the import closure of `roots` with every part of every module (what a non-`module`
/// file, or `leanexport`, imports), in Lean's module order, each module where `find` says.
pub fn open_closure(find: Finder<'_>, roots: &[Name]) -> Result<Vec<ClosureModule>> {
    let mut seen: FxHashSet<Name> = FxHashSet::default();
    let mut out = Vec::new();
    // Iterative version of `importModulesCore.go`: (module, imports, next import index).
    let mut stack: Vec<(ClosureModule, Vec<Name>, usize)> = Vec::new();
    let mut pending_roots = roots.iter();
    loop {
        // Find the next module to visit: the next unvisited import of the top of the stack, or
        // the next root.
        let next = if let Some((_, imports, i)) = stack.last_mut() {
            if *i < imports.len() {
                *i += 1;
                Some(imports[*i - 1].clone())
            } else {
                let (m, _, _) = stack.pop().unwrap();
                out.push(m);
                continue;
            }
        } else {
            match pending_roots.next() {
                Some(r) => Some(r.clone()),
                None => break,
            }
        };
        let Some(name) = next else { continue };
        if !seen.insert(name.clone()) {
            continue;
        }
        let path = find(&name).ok_or_else(|| {
            Error::Io(
                PathBuf::from(name.to_string()),
                std::io::Error::new(std::io::ErrorKind::NotFound, "module not found"),
            )
        })?;
        let image = Image::open_module(&path)?;
        let data = ModuleData::read(&image, image.root()).map_err(|e| e.in_file(&path))?;
        crate::agree::listed(&image, &data).map_err(|e| e.in_file(&path))?;
        let imports = imports_of(&image, &data).map_err(|e| e.in_file(&path))?;
        stack.push((
            ClosureModule {
                name,
                path,
                image,
                data,
            },
            imports,
            0,
        ));
    }
    Ok(out)
}

/// The `.olean` files under `dir`, recursively (for whole-library scans).
pub fn find_oleans(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut out = Vec::new();
    let mut todo = vec![dir.to_path_buf()];
    while let Some(d) = todo.pop() {
        let rd = std::fs::read_dir(&d).map_err(|e| Error::Io(d.clone(), e))?;
        for e in rd {
            let e = e.map_err(|e| Error::Io(d.clone(), e))?;
            let p = e.path();
            let ft = e.file_type().map_err(|e| Error::Io(p.clone(), e))?;
            if ft.is_dir() {
                todo.push(p);
            } else if Part::Olean.is(&p) {
                out.push(p);
            }
        }
    }
    out.sort();
    Ok(out)
}
