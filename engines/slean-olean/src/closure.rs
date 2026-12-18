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

pub fn mod_name(dotted: &str) -> ModName {
    dotted.split('.').map(str::to_owned).collect()
}

pub fn mod_name_string(m: &ModName) -> String {
    m.join(".")
}

/// spec 017 FR46: finds a module held in a `.slean` file or store in a search-path directory (`dir`,
/// the module): the `.olean` its parts are mapped from, `None` when `dir` holds it as `.olean` files
/// or not at all. slean-db's `native::search_path` provides it (this crate cannot read stores).
pub type Resolver = std::sync::Arc<
    dyn Fn(&Path, &ModName) -> Option<std::result::Result<PathBuf, String>> + Send + Sync,
>;

/// Directories searched for `.olean` files, in order (Lean's `LEAN_PATH` / search path), and how
/// modules held natively in them are found (spec 017 FR46).
#[derive(Clone, Default)]
pub struct SearchPath {
    pub roots: Vec<PathBuf>,
    resolver: Option<Resolver>,
}

impl std::fmt::Debug for SearchPath {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SearchPath")
            .field("roots", &self.roots)
            .field("resolver", &self.resolver.is_some())
            .finish()
    }
}

impl SearchPath {
    pub fn new(roots: Vec<PathBuf>) -> SearchPath {
        SearchPath {
            roots,
            resolver: None,
        }
    }

    /// spec 017 FR46: this search path, finding `.slean` modules through `r` as well.
    pub fn with_resolver(mut self, r: Resolver) -> SearchPath {
        self.resolver = Some(r);
        self
    }

    /// The module `m` in the first root that holds it, as `.olean` files or, through the
    /// resolver, in a `.slean` (spec 017 FR44's order within a root): the `.olean` its parts are
    /// read from.
    pub fn find_module(&self, m: &ModName) -> Result<Option<PathBuf>> {
        for r in &self.roots {
            if let Some(found) = self.resolver.as_ref().and_then(|f| f(r, m)) {
                return found.map(Some).map_err(|e| {
                    Error::Io(
                        r.clone(),
                        std::io::Error::new(std::io::ErrorKind::InvalidData, e),
                    )
                });
            }
            let mut p = r.clone();
            for c in m {
                p.push(c);
            }
            let p = add_extension(&p, "olean");
            if p.is_file() {
                return Ok(Some(p));
            }
        }
        Ok(None)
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

/// The imports of `img`'s module as names.
pub fn imports_of(img: &Image, data: &ModuleData) -> Result<Vec<ModName>> {
    data.imports
        .iter()
        .map(|i| {
            Ok(img
                .name_components(i.module)?
                .iter()
                .map(|c| match c {
                    crate::image::NameComponent::Str(s) => s.to_string(),
                    crate::image::NameComponent::Num(n) => n.to_string(),
                })
                .collect())
        })
        .collect()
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
