//! Import closures: finding module files and ordering modules the way Lean's
//! `importModulesCore` does (lean4 `src/Lean/Environment.lean`, v4.37.0).
//!
//! Lean visits imports depth-first and appends a module after all of its imports, so a
//! module's index (`ModuleIdx`) comes after every module it depends on. When two modules
//! declare the same constant, `finalizeImport` keeps the later one if it subsumes the earlier
//! (`subsumesInfo`); the order therefore decides which copy an environment
//! holds.

use crate::error::{Error, Result};
use crate::image::{Image, add_extension};
use crate::module::ModuleData;
use rustc_hash::FxHashMap;
use std::path::{Path, PathBuf};

/// A module name as its components (`Mathlib.Data.Nat.Basic` → `["Mathlib", "Data", ...]`).
pub type ModName = Vec<String>;

/// The components of the module key `dotted` ([`slean_base::modname::split`]: a component with a
/// `.` of its own is written `«2607.27197»`).
pub fn mod_name(dotted: &str) -> ModName {
    slean_base::modname::split(dotted)
}

/// The key of the module `m` ([`slean_base::modname::join`]).
pub fn mod_name_string(m: &ModName) -> String {
    slean_base::modname::join(m)
}

/// Directories searched for `.olean` files, in order (Lean's `LEAN_PATH` / search path).
#[derive(Clone, Debug, Default)]
pub struct SearchPath {
    pub roots: Vec<PathBuf>,
}

impl SearchPath {
    pub fn new(roots: Vec<PathBuf>) -> SearchPath {
        SearchPath { roots }
    }

    /// The module `m` in the first root that holds it as `.olean` files: the `.olean` its parts
    /// are read from (a module a pack holds is read from the pack's rows, spec 017 FR54).
    pub fn find_module(&self, m: &ModName) -> Result<Option<PathBuf>> {
        Ok(self.find_olean(m))
    }

    /// The `.olean` of `m` in the first root that has one.
    pub fn find_olean(&self, m: &ModName) -> Option<PathBuf> {
        for r in &self.roots {
            let mut p = r.clone();
            for c in m {
                p.push(c);
            }
            let p = add_extension(&p, "olean");
            if p.is_file() {
                return Some(p);
            }
        }
        None
    }
}

/// One module of a closure, opened.
pub struct ClosureModule {
    pub name: ModName,
    pub path: PathBuf,
    pub image: Image,
    /// The module data of the last part (private data for module-system files).
    pub data: ModuleData,
}

/// The imports of `img`'s module as names (no number in them: Lean finds no file for such a name,
/// `modToFilePath`'s "ill-formed import").
pub fn imports_of(img: &Image, data: &ModuleData) -> Result<Vec<ModName>> {
    let component = |c: &crate::image::NameComponent<'_>| match c {
        crate::image::NameComponent::Str(s) => Ok(s.to_string()),
        crate::image::NameComponent::Num(_) => {
            Err(crate::error::corrupt("ill-formed import: a number"))
        }
    };
    let name = |i: &crate::module::Import| {
        let components = img.name_components(i.module)?;
        components.iter().map(component).collect()
    };
    data.imports.iter().map(name).collect()
}

/// Open the import closure of `roots` with every part of every module (what a non-`module`
/// file, or `leanexport`, imports), in Lean's module order.
pub fn open_closure(search: &SearchPath, roots: &[ModName]) -> Result<Vec<ClosureModule>> {
    let mut seen: FxHashMap<ModName, ()> = FxHashMap::default();
    let mut out = Vec::new();
    // Iterative version of `importModulesCore.go`: (module, imports, next import index).
    let mut stack: Vec<(ClosureModule, Vec<ModName>, usize)> = Vec::new();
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
        if seen.contains_key(&name) {
            continue;
        }
        seen.insert(name.clone(), ());
        let path = search.find_module(&name)?.ok_or_else(|| {
            Error::Io(
                PathBuf::from(mod_name_string(&name)),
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
            } else if p.extension().is_some_and(|x| x == "olean") {
                out.push(p);
            }
        }
    }
    out.sort();
    Ok(out)
}
